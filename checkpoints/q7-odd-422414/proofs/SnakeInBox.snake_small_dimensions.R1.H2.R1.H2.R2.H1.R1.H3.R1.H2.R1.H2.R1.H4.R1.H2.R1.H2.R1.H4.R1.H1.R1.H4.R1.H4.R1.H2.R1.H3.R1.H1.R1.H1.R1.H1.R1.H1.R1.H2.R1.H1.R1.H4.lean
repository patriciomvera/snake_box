import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1872410 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 133603213631667) (lf 1612345848116068390) (lf 15369207836)) (node (lf 114910844690577) (lf 466993) (lf 1657386792527724592) (lf 14631256154)) (node (lf 85837127663781805736280076) (lf 1695823) (lf 3227907) (lf 85837127663781805736280076)) (node (lf 8486322021408760414342) (lf 15101272277) (lf 3359083) (lf 8486322021408760414342))) (node (node (lf 13355901063) (lf 12685058197) (lf 66528037642281) (lf 1876126)) (node (lf 954862087250813074) (lf 13490512007) (lf 138005152948435) (lf 136353267253326)) (node (lf 18143888220177) (lf 53331750412305) (lf 3178789) (lf 18143888220177)) (node (lf 129205167038635) (lf 1558296054712582170) (lf 3506547) (lf 129205167038635))) (node (node (lf 13624369291) (lf 8120639513) (lf 131407411962059) (lf 15436374118)) (node (lf 12282224791) (lf 14564270217) (lf 7852433461) (lf 136355146301546)) (node (lf 1008894837687255184) (lf 1728595) (lf 3506497) (lf 1008894837687255184)) (node (lf 15906250925) (lf 1008927827197329564) (lf 3539325) (lf 15906250925))) (node (node (lf 113811198713999) (lf 138001260109995) (lf 132507057627309) (lf 16107552880)) (node (lf 120407194837147) (lf 1053955576194228362) (lf 136905573990584) (lf 120407194837147)) (node (lf 1482925) (lf 14832804051) (lf 3490139) (lf 1482925)) (node (lf 7583703085) (lf 106993846205060452603936802) (lf 133050571571216) (lf 7583703085)))) (node (node (node (lf 1204363) (lf 8929043885775664726162) (lf 131407143526599) (lf 133051376877596)) (node (lf 5570256915) (lf 811075) (lf 132507057660081) (lf 15436562534)) (node (lf 8117288054694580748428) (lf 1504245711217672206) (lf 3350935) (lf 8117288054694580748428)) (node (lf 11342766217) (lf 16711950553) (lf 3285391) (lf 11342766217))) (node (node (lf 900812294652502150) (lf 101717107859607) (lf 136904835915945) (lf 16241639538)) (node (lf 100615582834835) (lf 15503777927) (lf 1126034063570518226) (lf 133055537627226)) (node (lf 53328528777233) (lf 123709085573325) (lf 3211559) (lf 53328528777233)) (node (lf 129205167022219) (lf 1126020867820175514) (lf 3424633) (lf 129205167022219))) (node (node (lf 9887797121270329483274) (lf 101717107875993) (lf 8781713157805590528170) (lf 16241279011)) (node (lf 119309428072601) (lf 58829979623499) (lf 1103514964915290292) (lf 119309428072601)) (node (lf 811043) (lf 14698586323) (lf 3227973) (lf 811043)) (node (lf 97318524510375) (lf 1585320401323098192) (lf 10604380176) (lf 97318524510375))) (node (node (lf 96217938911367) (lf 1126003273486450858) (lf 16175194319) (lf 1491011)) (node (lf 102815008776339) (lf 6241755211) (lf 16846315707) (lf 102815008776339)) (node (lf 1368103) (lf 16443449557) (lf 3408225) (lf 1368103)) (node (lf 97318524526737) (lf 1089997568963535010) (lf 10939990040) (lf 97318524526737)))) (node (node (node (lf 1105927) (lf 7852204085) (lf 1071984270166769830) (lf 1425566)) (node (lf 12013723795) (lf 1745101) (lf 8892402629997261095088) (lf 16644522104)) (node (lf 88521357615247) (lf 1071971074416656526) (lf 3383707) (lf 88521357615247)) (node (lf 12416524425) (lf 16711884953) (lf 3457393) (lf 12416524425))) (node (node (lf 1812062219) (lf 101167352135830) (lf 9150666052578913616040) (lf 1490979)) (node (lf 10671562903) (lf 5973352521) (lf 1126033512673722546) (lf 131956428636256)) (node (lf 6509830169) (lf 132506252353743) (lf 3326251) (lf 6509830169)) (node (lf 1417261) (lf 6510321755) (lf 3187075) (lf 1417261))) (node (node (lf 1171471) (lf 1116994424628740248) (lf 1941613) (lf 1425475)) (node (lf 7969822190145161576584) (lf 113813212455051) (lf 1693419988130136120) (lf 7969822190145161576584)) (node (lf 1859747) (lf 14698569875) (lf 3408207) (lf 1859747)) (node (lf 131403384971407) (lf 123709890961569) (lf 12483428368) (lf 131403384971407))) (node (node (lf 7600770206283894702214) (lf 1548349) (lf 16040943791) (lf 1876150)) (node (lf 120409073901723) (lf 14027432139) (lf 1130536563082215610) (lf 120409073901723)) (node (lf 127005338443943) (lf 14564253847) (lf 3514795) (lf 127005338443943)) (node (lf 132503030849681) (lf 893029) (lf 128653061865496) (lf 132503030849681)))) (node (node (node (lf 10134610055) (lf 16443154611) (lf 62129454243913) (lf 13825720398)) (node (lf 14161436819) (lf 56630151028807) (lf 1666395641519816786) (lf 123159127523406)) (node (lf 87971601793166) (lf 62127843434573) (lf 3244315) (lf 87971601793166)) (node (lf 102816082665643) (lf 1794139) (lf 3359091) (lf 102816082665643))) (node (node (lf 10403045515) (lf 3825639449) (lf 1630362445917274154) (lf 13825761358)) (node (lf 10671546515) (lf 13490512009) (lf 7852679253) (lf 16108003440)) (node (lf 123705863954589) (lf 132506252353737) (lf 3350935) (lf 123705863954589)) (node (lf 12684992683) (lf 123709890977997) (lf 3416479) (lf 12684992683))) (node (node (lf 96216999387275) (lf 103916399648923) (lf 7584194637) (lf 1425509)) (node (lf 1270030489893355530) (lf 120410416439435) (lf 136905641107641) (lf 1270030489893355530)) (node (lf 1482915) (lf 5973385299) (lf 3359067) (lf 1482915)) (node (lf 1071953480082866318) (lf 123709823778976) (lf 15369109520) (lf 1071953480082866318))) (node (node (lf 82209907429036952849072136) (lf 103916399665309) (lf 8855513644349823500462) (lf 16241836146)) (node (lf 8043618171440365453450) (lf 15906513101) (lf 208914457788476) (lf 8043618171440365453450)) (node (lf 127005875364007) (lf 14094483606) (lf 3359079) (lf 127005875364007)) (node (lf 102816619602099) (lf 2007269) (lf 12215091228) (lf 102816619602099))))) (node (node (node (node (lf 1138823) (lf 133602945163411) (lf 1612345298024710182) (lf 126454307012636)) (node (lf 7674638247921714299016) (lf 401441) (lf 1657386792259289136) (lf 15033909344)) (node (lf 88521223397517) (lf 1504246261309063238) (lf 3260675) (lf 88521223397517)) (node (lf 3825606697) (lf 16711885013) (lf 3391851) (lf 3825606697))) (node (node (lf 13356032135) (lf 16443220149) (lf 136905372803303) (lf 15436333158)) (node (lf 954862087519248530) (lf 15503843527) (lf 134706483585203) (lf 123159932829786)) (node (lf 2214830105) (lf 62127843434513) (lf 3195173) (lf 2214830105)) (node (lf 102816082649227) (lf 1558295504352788506) (lf 3252619) (lf 102816082649227))) (node (node (lf 13624500363) (lf 11511308765289616048152) (lf 131407411962027) (lf 15704342563)) (node (lf 12282159239) (lf 1663051) (lf 136905641320661) (lf 133057014022256)) (node (lf 319523) (lf 63228026200147) (lf 3522881) (lf 319523)) (node (lf 12684992653) (lf 1008927827197264028) (lf 3383707) (lf 12684992653))) (node (node (lf 96217938911371) (lf 138001260109979) (lf 1080994217999302828) (lf 16241770610)) (node (lf 102814874558611) (lf 1053962173263995018) (lf 136904768684216) (lf 102814874558611)) (node (lf 1876141) (lf 16443416787) (lf 3539291) (lf 1876141)) (node (lf 3288670225) (lf 106994141370980030466244642) (lf 136349106503696) (lf 3288670225)))) (node (node (node (lf 1335435) (lf 8929061900174174208146) (lf 127008828350631) (lf 136349911810076)) (node (lf 10134659219) (lf 11953940565911115726914) (lf 132506789224625) (lf 15704997994)) (node (lf 8117414157133615939724) (lf 131405666967751) (lf 3449251) (lf 8117414157133615939724)) (node (lf 15637749927) (lf 15101272217) (lf 3375473) (lf 15637749927))) (node (node (lf 900812294652559497) (lf 100617327796375) (lf 136905372803273) (lf 16644292728)) (node (lf 10268893331) (lf 1035941177416278150) (lf 1126034063570518194) (lf 136354072559706)) (node (lf 6509830173) (lf 132505178595533) (lf 3162411) (lf 6509830173)) (node (lf 6862972516324592599178) (lf 1126020317460381850) (lf 3449251) (lf 6862972516324592599178))) (node (node (lf 774704907479523466) (lf 136901614297257) (lf 9224444023324234301610) (lf 16644333688)) (node (lf 119309428007049) (lf 58829979639883) (lf 1117027413064843444) (lf 119309428007049)) (node (lf 1368227) (lf 16309199059) (lf 3293509) (lf 1368227)) (node (lf 97318524477583) (lf 1585320401323098144) (lf 10939924496) (lf 97318524477583))) (node (node (lf 113810124955783) (lf 1126003273486450842) (lf 16175194287) (lf 13825917006)) (node (lf 120407194820755) (lf 5167996941) (lf 16846250203) (lf 120407194820755)) (node (lf 1324080283297005574) (lf 14564368533) (lf 3440993) (lf 1324080283297005574)) (node (lf 132503030849709) (lf 1089999767986790562) (lf 11678187544) (lf 132503030849709)))) (node (node (node (lf 4765048839) (lf 12416622771) (lf 1071983720075411622) (lf 1491102)) (node (lf 14161207443) (lf 1876181) (lf 1085498367919390896) (lf 1876035)) (node (lf 88521357582479) (lf 1071971074416623758) (lf 3293453) (lf 88521357582479)) (node (lf 15637881001) (lf 136904298930389) (lf 3482023) (lf 15637881001))) (node (node (lf 5033517067) (lf 101167352037526) (lf 1925227) (lf 1491107)) (node (lf 100615582834823) (lf 14027399367) (lf 2007157) (lf 15436914790)) (node (lf 6509830161) (lf 123709085573265) (lf 3162419) (lf 6509830161)) (node (lf 3020251149) (lf 53332555816989) (lf 3219847) (lf 3020251149))) (node (node (lf 43431850270727) (lf 1116994424628641944) (lf 7584194667) (lf 13825851470)) (node (lf 1269787) (lf 129207314784459) (lf 1693419987324829752) (lf 1269787)) (node (lf 10773348927599370633250) (lf 16309182611) (lf 3440975) (lf 10773348927599370633250)) (node (lf 131403384938639) (lf 123709622460577) (lf 113259361976336) (lf 131403384938639))) (node (node (lf 7600842263877932630150) (lf 499741) (lf 16040911055) (lf 15436529766)) (node (lf 120409073868947) (lf 14832738507) (lf 208914994790492) (lf 120409073868947)) (node (lf 100616656707719) (lf 14497235142) (lf 3539297) (lf 100616656707719)) (node (lf 1080961228892078224) (lf 1876195) (lf 10604478492) (lf 1080961228892078224)))) (node (node (node (lf 11208351879) (lf 12685090997) (lf 62129454243881) (lf 14631026778)) (node (lf 7748434236364146507923) (lf 56630151012359) (lf 1666395641519816754) (lf 15369617486)) (node (lf 87971601760398) (lf 53331750412361) (lf 3277083) (lf 87971601760398)) (node (lf 96218878664843) (lf 51133398278219) (lf 3391859) (lf 96218878664843))) (node (node (lf 11476787339) (lf 8120639541) (lf 1630361895557480490) (lf 14631067738)) (node (lf 12282159251) (lf 14564335817) (lf 7852679221) (lf 16241279077)) (node (lf 88521357598865) (lf 8855378520966094717072) (lf 3375425) (lf 88521357598865)) (node (lf 11611234445) (lf 121510733455517) (lf 3441021) (lf 11611234445))) (node (node (lf 87420906365063) (lf 138001394393267) (lf 7584194605) (lf 1876142)) (node (lf 87421711769747) (lf 129206509461643) (lf 136904835801273) (lf 87421711769747)) (node (lf 1417385) (lf 7852433491) (lf 3391835) (lf 1417385)) (node (lf 1071953480082833550) (lf 123709555343520) (lf 126453501706256) (lf 1071953480082833550))) (node (node (lf 88520417992845) (lf 103916399599773) (lf 1974385) (lf 16644489336)) (node (lf 1286173) (lf 14027432077) (lf 2056431) (lf 1286173)) (node (lf 127005338427527) (lf 1777753) (lf 3408231) (lf 127005338427527)) (node (lf 100617462112403) (lf 1892455) (lf 12483526684) (lf 100617462112403))))) (node (node (node (node (lf 1204359) (lf 133603213598867) (lf 131407277777095) (lf 128653330300956)) (node (lf 7674638256168252850312) (lf 1441184869865881632) (lf 132507192074449) (lf 1523813)) (node (lf 121506840682651) (lf 1504246261309063182) (lf 3293443) (lf 121506840682651)) (node (lf 11879653543) (lf 14564368537) (lf 3441003) (lf 11879653543))) (node (node (lf 7305658333200028598407) (lf 101717107957927) (lf 132506789404841) (lf 15704768618)) (node (lf 954862087519273109) (lf 13893165191) (lf 138005018468531) (lf 15369715802)) (node (lf 53328528777241) (lf 62127843418129) (lf 3309861) (lf 53328528777241)) (node (lf 129205167055019) (lf 1126020867820241098) (lf 3375481) (lf 129205167055019))) (node (node (lf 15944059559947) (lf 101717107974297) (lf 9224444023324234498250) (lf 15704809578)) (node (lf 1253401) (lf 50033081294923) (lf 136905641320629) (lf 136355548954736)) (node (lf 352291) (lf 63227623530515) (lf 3547567) (lf 352291)) (node (lf 15906349229) (lf 995415378645057692) (lf 83572547584016) (lf 15906349229))) (node (node (lf 113810124955787) (lf 138001260044443) (lf 16175194347) (lf 16644423800)) (node (lf 102814874558603) (lf 1053962173398212746) (lf 16846315755) (lf 102814874558603)) (node (lf 1876149) (lf 14295916693) (lf 3318163) (lf 1876149)) (node (lf 7583703081) (lf 133606435250403) (lf 85772107743256) (lf 7583703081)))) (node (node (node (lf 1335443) (lf 1482805) (lf 1071984270166999238) (lf 1294371)) (node (lf 12013707411) (lf 1679561) (lf 1085498367919587536) (lf 16107651184)) (node (lf 8117414155484147122316) (lf 131405532684431) (lf 3482023) (lf 8117414155484147122316)) (node (lf 12416589993) (lf 16711885001) (lf 3408241) (lf 12416589993))) (node (node (lf 1138699) (lf 828762948696850582) (lf 8855486620552901755048) (lf 1425443)) (node (lf 87421443301511) (lf 5436416071) (lf 1126034063570387122) (lf 15369764960)) (node (lf 2214797329) (lf 114912858316945) (lf 3244331) (lf 2214797329)) (node (lf 8633859947400709554314) (lf 1810525) (lf 3473785) (lf 8633859947400709554314))) (node (node (lf 918820095555379338) (lf 136901614297241) (lf 9224435015574619766954) (lf 1491118)) (node (lf 7969714099905612644488) (lf 50033081278475) (lf 1693419988130267224) (lf 7969714099905612644488)) (node (lf 1400995) (lf 14295916691) (lf 3342661) (lf 1400995)) (node (lf 96218744414351) (lf 1585320401323032608) (lf 11678122000) (lf 96218744414351))) (node (node (lf 113811198697607) (lf 1126003273486385306) (lf 16040943847) (lf 14631223386)) (node (lf 102815008776331) (lf 6241787981) (lf 16846250171) (lf 102815008776331)) (node (lf 100617059377319) (lf 16443482325) (lf 3473761) (lf 100617059377319)) (node (lf 97318524493969) (lf 1876069) (lf 12215058456) (lf 97318524493969)))) (node (node (node (lf 9597689991) (lf 12685058227) (lf 1908841) (lf 1523870)) (node (lf 12013756563) (lf 125358554317000) (lf 1085498367650955440) (lf 15704342595)) (node (lf 720663361889681550) (lf 1071970524325265550) (lf 3244303) (lf 720663361889681550)) (node (lf 1400875) (lf 136904298930377) (lf 3506545) (lf 1400875))) (node (node (lf 9597722763) (lf 100617260679318) (lf 1630362445917470794) (lf 1523747)) (node (lf 12282175639) (lf 14564270279) (lf 8121131123) (lf 15704342629)) (node (lf 88521357631641) (lf 132505178595473) (lf 3326259) (lf 88521357631641)) (node (lf 4094042157) (lf 6241869853) (lf 3375485) (lf 4094042157))) (node (node (lf 1215980696489771014) (lf 1116994424494424216) (lf 62129722712109) (lf 14631157850)) (node (lf 50029725442067) (lf 120410282221707) (lf 136905641238745) (lf 50029725442067)) (node (lf 1384611) (lf 133605361344659) (lf 3457359) (lf 1384611)) (node (lf 792729753094504590) (lf 123709823844560) (lf 119856431841296) (lf 792729753094504590))) (node (node (lf 1187857) (lf 4094074909) (lf 16040911023) (lf 15704965226)) (node (lf 120409073868939) (lf 15906480331) (lf 208914994790460) (lf 120409073868939)) (node (lf 127005875314855) (lf 14497235094) (lf 3162467) (lf 127005875314855)) (node (lf 1466419) (lf 1908965) (lf 10940022812) (lf 1466419)))) (node (node (node (lf 13355835527) (lf 12416622741) (lf 66527500755017) (lf 15033679968)) (node (lf 15944596496403) (lf 13893181639) (lf 1666395641519685682) (lf 131955220676686)) (node (lf 87421510402190) (lf 62127843434569) (lf 3490077) (lf 87421510402190)) (node (lf 129204361732267) (lf 1558296054712647754) (lf 3424627) (lf 129204361732267))) (node (node (lf 13624270987) (lf 3825541145) (lf 131407546245347) (lf 15033720928)) (node (lf 100615985488007) (lf 15638077641) (lf 8121131093) (lf 133056342933606)) (node (lf 123705863954585) (lf 8855446076609906933904) (lf 3440961) (lf 123705863954585)) (node (lf 15906218155) (lf 121510733389981) (lf 3473789) (lf 15906218155))) (node (node (lf 96216999387271) (lf 138001394393243) (lf 132507057873101) (lf 15436464230)) (node (lf 87421711769739) (lf 129207314768011) (lf 136905574121688) (lf 87421711769739)) (node (lf 1482921) (lf 5704933397) (lf 3440987) (lf 1482921)) (node (lf 1071952929991475342) (lf 1859683) (lf 128652524994576) (lf 1071952929991475342))) (node (node (lf 114908697059469) (lf 103915929829532) (lf 1657386792527921232) (lf 1523779)) (node (lf 85835946946058649289785356) (lf 15906611405) (lf 2048238) (lf 85835946946058649289785356)) (node (lf 127005875298439) (lf 66526963769369) (lf 3457383) (lf 127005875298439)) (node (lf 133602945179827) (lf 1612345848116297798) (lf 119857237147676) (lf 133602945179827))))) (node (node (node (node (lf 1335431) (lf 6863008549520194945170) (lf 128108608413863) (lf 131951865233436)) (node (lf 1204243) (lf 614467) (lf 132507057856689) (lf 1876154)) (node (lf 121508719763613) (lf 1504246261309030414) (lf 3326211) (lf 121508719763613)) (node (lf 12416524455) (lf 15101272265) (lf 3506539) (lf 12416524455))) (node (node (lf 22541666230281) (lf 101717107957911) (lf 136904835915977) (lf 16107421808)) (node (lf 87421443301523) (lf 127007486173319) (lf 133605898215603) (lf 128657491050586)) (node (lf 2214830097) (lf 62128917192721) (lf 3326245) (lf 2214830097)) (node (lf 129204361715851) (lf 1126020867820241050) (lf 3408249) (lf 129204361715851))) (node (node (lf 24740957921293) (lf 136901614297269) (lf 9224444023324234498218) (lf 16107462768)) (node (lf 101715631349911) (lf 58829174317131) (lf 136905641074869) (lf 101715631349911)) (node (lf 417827) (lf 63228026183699) (lf 3178821) (lf 417827)) (node (lf 8707709976289488486540) (lf 1843297) (lf 85771570872336) (lf 8707709976289488486540))) (node (node (lf 113811198697611) (lf 846779546229620890) (lf 16175194343) (lf 1523894)) (node (lf 120409073885339) (lf 1679437) (lf 16846315739) (lf 120409073885339)) (node (lf 1026919682631073954) (lf 14832836821) (lf 3375457) (lf 1026919682631073954)) (node (lf 7583703057) (lf 1053968771944571042) (lf 10604445720) (lf 7583703057)))) (node (node (node (lf 89070240874630) (lf 4094107701) (lf 1071984270166999206) (lf 1335454)) (node (lf 10403111059) (lf 1745097) (lf 1085498367919587504) (lf 16241868914)) (node (lf 88521357615255) (lf 1071971074416656582) (lf 3547567) (lf 88521357615255)) (node (lf 15637815465) (lf 14564270233) (lf 3441009) (lf 15637815465))) (node (node (lf 2885787659) (lf 101167352135846) (lf 9150634525732254580904) (lf 1425571)) (node (lf 100615985504407) (lf 7047028807) (lf 1099011914909499570) (lf 128657893703776)) (node (lf 53328528744465) (lf 123709085573321) (lf 3309867) (lf 53328528744465)) (node (lf 8633913990596238000266) (lf 53332555817045) (lf 3506553) (lf 8633913990596238000266))) (node (node (lf 918828891648401546) (lf 833265998702641304) (lf 9224444022773874507946) (lf 1523886)) (node (lf 7969822186296669536392) (lf 58829174300683) (lf 1693419988130267192) (lf 7969822186296669536392)) (node (lf 1466531) (lf 16309248211) (lf 3359055) (lf 1466531)) (node (lf 131403384971431) (lf 1585320401054597152) (lf 12214992912) (lf 131403384971431))) (node (node (lf 113811198828687) (lf 1126002723126591642) (lf 16040943823) (lf 15033876576)) (node (lf 120407194820747) (lf 7315628109) (lf 16846119099) (lf 120407194820747)) (node (lf 96218610196615) (lf 14564352151) (lf 3490145) (lf 96218610196615)) (node (lf 132503030849705) (lf 827491) (lf 12483493912) (lf 132503030849705)))) (node (node (node (lf 13355786375) (lf 12148170901) (lf 66528037642343) (lf 1294403)) (node (lf 14161240211) (lf 1630279) (lf 1990771) (lf 16241279043)) (node (lf 87971601793174) (lf 1712209) (lf 3522833) (lf 87971601793174)) (node (lf 1342096881098178570) (lf 9150593986187708924056) (lf 3539313) (lf 1342096881098178570))) (node (node (lf 10403029131) (lf 1515577) (lf 1630362445917470762) (lf 1523875)) (node (lf 100615985488019) (lf 15638012103) (lf 66528306159701) (lf 15705350250)) (node (lf 88521357631633) (lf 132506252353741) (lf 3211577) (lf 88521357631633)) (node (lf 11879686315) (lf 6510321693) (lf 3391869) (lf 11879686315))) (node (node (lf 87420906365067) (lf 103916399648939) (lf 7315742765) (lf 15033811040)) (node (lf 50029725442059) (lf 129207314800843) (lf 136905641238713) (lf 50029725442059)) (node (lf 1417379) (lf 1089990970819895442) (lf 3490127) (lf 1417379)) (node (lf 1071953480082866342) (lf 123709823844512) (lf 123154966773776) (lf 1071953480082866342))) (node (node (lf 82209907429036952849072140) (lf 4094009373) (lf 16040714415) (lf 16107618416)) (node (lf 8043492070650799079562) (lf 14832771277) (lf 208914994659388) (lf 8043492070650799079562)) (node (lf 100617059360903) (lf 14497136790) (lf 3342691) (lf 100617059360903)) (node (lf 1378130076700524562) (lf 1941733) (lf 11678220316) (lf 1378130076700524562)))) (node (node (node (lf 11208417415) (lf 16443187381) (lf 66528037642313) (lf 1294437)) (node (lf 29139004497941) (lf 15503794375) (lf 1666395090623021106) (lf 133054732320846)) (node (lf 1318945) (lf 62128917192783) (lf 3522845) (lf 1318945)) (node (lf 102815948431499) (lf 1558296054712647706) (lf 3473779) (lf 102815948431499))) (node (node (lf 11476885643) (lf 8120639529) (lf 131407546245291) (lf 1876003)) (node (lf 10671546503) (lf 15638143177) (lf 8121131061) (lf 133056611369066)) (node (lf 123705863954577) (lf 8855446076609772716176) (lf 3473729) (lf 123705863954577)) (node (lf 12685025453) (lf 123709890863261) (lf 3506557) (lf 12685025453))) (node (node (lf 96217938927759) (lf 102816351084699) (lf 130307900154029) (lf 15704899690)) (node (lf 102815008792731) (lf 981897982156300426) (lf 136905574121656) (lf 102815008792731)) (node (lf 1876137) (lf 14564368595) (lf 3473755) (lf 1876137)) (node (lf 1450033) (lf 63229100089443) (lf 131951059927056) (lf 1450033))) (node (node (lf 114909770817679) (lf 499769) (lf 1657386792527921200) (lf 13825949774)) (node (lf 85837127663781805736280084) (lf 8707854109071898132620) (lf 3162371) (lf 85837127663781805736280084)) (node (lf 8486285992611741450374) (lf 66526426767385) (lf 3506535) (lf 8486285992611741450374)) (node (lf 102816619585683) (lf 1612345848116297766) (lf 123155772080156) (lf 102816619585683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa52363c1e70b99 0xacc18846c98576 0xa5c1b946cb862a 0x1b3e2e185788d9b) (w 0x15f4267850d0b59 0x143e28785428b5b 0x163a2a1c5ab0b51 0x1b4624185a90b56)) (q (w 0x69434146d3899e 0xe3c14a46d58cae 0x16a42d5856a871f 0x133236cc3cf0daf) (w 0x1b3c2d246db882e 0x152c2b285248dbb 0x15f236fc28b02a6 0x61c118457d8a1a))) (q (q (w 0x1b8e16b83a48dc3 0x1b222d6c5ad07fd 0x1b9618986c985e2 0xa52373c5c30b15) (w 0x6940ee46e985fe 0xc9c36886da8dd7 0xf3a368c41703ce 0x1852376c327025e)) (q (w 0xc52377c64f00de 0x81400746e58dca 0x16c429946f1829e 0x1bce060811c8a67) (w 0x1bd615b8407085d 0x15e237bc21f0995 0x100423e85798dce 0xa5237cc453082e)))) (q (q (q (w 0x1bee15982ab0656 0x103a364c35f0d91 0x13ac27e46fd82f2 0x16dc2dc85688dff) (w 0x184405881168e03 0x1934037866a8e07 0x18cc031800e8e0b 0x14442da47078c9a)) (q (w 0x1c2e2b8856e8e13 0x155a2aac5930aa9 0x170c2ac45578ae2 0x3a387c5670e1b) (w 0x1c342da463b8c76 0x18f631e800e8e23 0xc3a31bc637001d 0xe141c7430f8546))) (q (q (w 0x1a640378656871f 0x1c4e19482948d33 0x1c5607580ef001d 0x8d2319c633001d) (w 0x11d427e471782f2 0x1c6e2dc85b68e33 0x59a38ec39109c1 0x16cc291471f8316)) (q (w 0x149a29bc1530a6e 0x772284c1530a12 0x772293c1a300ce 0x89400787218072) (w 0x6641368269012a 0x1c9603181188e47 0x1c9e07480a7022d 0x138c1fc84c50e3d))))) (q (q (q (q (w 0xdd238fc14b09c2 0x53c11a472986a2 0x3a431d472b8296 0x47231dc0f101da) (w 0x1cbe076872d80c6 0x1cc607680e90c65 0x1cce27681a50895 0x153a39ac06f0239)) (q (w 0x1ce62b387378b86 0x16e42ad473b860e 0x5c421284108ab7 0x1cf60bc81dc884b) (w 0x3a39fc1a303b9 0x149e23b86150a4e 0x90a3a0c2730bed 0x18bc00742438a6e))) (q (q (w 0x1cae395800e8a6f 0x189231cc639001d 0x28a3a1c62907be 0xfe42544217842e) (w 0x68c0ec474587e6 0xdd23a4c0670e8f 0x5fa1c2c385069a 0xaf4217417f8296)) (q (w 0x137a3a5c493091e 0x8c23a6c3f507f2 0x1d46054874f83fe 0x112a3a9c50d0b21) (w 0x118a3aac1b9038a 0x13423abc3f705f2 0x170c2c04759896a 0x94c0ae82508b03)))) (q (q (q (w 0x94e2d5859c84a3 0x16d22cec5c30b31 0x16742c545ab8b02 0x166638485988b87) (w 0x16a427b850b0b75 0x84c10d826a8a17 0x1c2638d85a68b53 0x148427fc5b109fd)) (q (w 0x18aa3adc1530002 0x16e42cd475d896a 0x1d862ce85a48ebf 0x16e42bd47638936) (w 0x1c6c2c6459b8b36 0x1d9e01083128ecb 0x6ba3b4c4b50939 0x3c41d3476b836e))) (q (q (w 0x5441f983e88edb 0xfc020844e87d3 0x153e373854e8edf 0x14362c8850d0a7d) (w 0x762373c3510755 0x7623b8c1b9037e 0x16e42c14773830a 0x1dd619883d48b07)) (q (w 0x1dde035806f0a6d 0x19823bcc0eb0c6d 0x114c27c477b8d8e 0x8741b580a48efb) (w 0xe0414a409b8136 0x2961bc8375053a 0xdd210ec4530901 0x1b840bf429d87a2)))))) (q (q (q (q (q (w 0x11cc151831486d7 0xc3e239830e8dc3 0x1dfe00f802306f1 0xc423c0c3670529) (w 0xe9a3c1c06f08ee 0x3ac08e429d853a 0x124c0c7842e8f0b 0xe1c14a448d891a)) (q (w 0xa941bc43878702 0xe561ca82948f0f 0x13223b0c76109a1 0x1e2626e84e3043e) (w 0x10b23c5c03b001d 0x1e3626e84e10326 0x7723c7c18f09c5 0xcbc3894791834e))) (q (q (w 0x11dc0378314865f 0x1e4e1b582348e27 0x13e22f4c5e9001d 0x151a288c5110b6a) (w 0x13fe145800109fe 0x1e5623a847107cd 0x3a3cbc2230995 0xce414a415582aa)) (q (w 0x13741fc87888673 0x1e6e02b81188f33 0xf5a3cec2010469 0x137a3cfc3db05ee) (w 0x80413747a1882a 0xf9a3d2c4fb0f47 0xa441e143e787e6 0xc9c1e743c18782)))) (q (q (q (w 0x1e9e1a783a68787 0x1c9a3d4c5710b29 0x64c2704727827a 0xbcc1d347ab89ba) (w 0x80425847ad8756 0x102c1f447af89d2 0x1ec60fd82308817 0xb1616282cd09fd)) (q (w 0xe74288c5110ab1 0x1ece22984348ab3 0x64400b82b90051 0xa61c98394802f) (w 0xd5a15cc3370671 0x9a219cc4eb09ca 0x134a1cac2190446 0x1b6620b837d0db2))) (q (q (w 0xb7a3dac4e909f9 0xde23dbc2950692 0x1dcc0ee47b98546 0xc423ddc4770ee7) (w 0xf2a3dec0410072 0x16823dfc39f0e1e 0x1f062b084990ae2 0x15ba3e1c13b0235)) (q (w 0x80425547a98f52 0x1f1e1a786548f8b 0x45602b813b0229 0x11f23e4c27104d9) (w 0x6a43d147cb863e 0xc842e647a389ca 0x15362a6828a8f9b 0x11bc3e7c4e509f9))))) (q (q (q (q (w 0x1f4e23784fc8fa3 0x105c1fe86dd09a5 0x13f23eac65d0cc2 0x1f6625487d7887a) (w 0x13941b987db86d2 0x11f42bc83fc8fbb 0x1bc60d486f08af3 0x6aa3efc3b50bed)) (q (w 0x1f720d5c2070012 0x1842103c7d10556 0x841ba47dd827a 0x13943ed87e186e6) (w 0x6418a4207840e 0xf223edc787054a 0x45a3f1c47d0f52 0x16dc27c47e5827a))) (q (q (w 0x193a3f3c3b50b72 0x13f23f4c27104d2 0x139410387eb88da 0xc443c5844e840f) (w 0xdca3c5c46f0fb6 0xdec3edc7e10556 0x1e2c329831f0792 0x15a432682030c5e)) (q (w 0x12cc27985b70b72 0x1e2e27284a90962 0x1fb614b837b06e5 0x114427287d70f15) (w 0x117433082f905ea 0x196c10382950762 0xdec20a87e28f17 0x1fbe3c6824b09be)))) (q (q (q (w 0xf523f8c3890f19 0x86426587f38712 0xdec1ba47f58cb6 0x13943fa87d88fef) (w 0xbf417c878b0cae 0x1e2e103865b052a 0x13943c587d70961 0x1e2c1d286548f17)) (q (w 0xa5417e82f509ca 0x6aa3c5c65b040e 0x103c01181750de2 0x59c2658429081a) (w 0x12a4258844f0432 0x117c3c583e508da 0x18bc103829505ea 0x59a0d5c4e50cb6))) (q (q (w 0x81e25181fd0fde 0x1c7c2b4837b0791 0x16dc12585b9045e 0x12cc26284f302ce) (w 0x194c18f82070956 0x196c317843d08de 0x19840d5845109ca 0xf9638783cc840f)) (q (w 0xec4326820709f9 0xa52103c4e508be 0x196c103845f8696 0x47c38142078356) (w 0x15b41cf83cd01a6 0xdf42c985eb0abe 0xc7c23e87e30b22 0xec4332846f0ca6))))))) (q (q (q (q (q (q (w 0x164e01182aa8b23 0x1144272859109f9 0x199420b81ab0682 0x19743308657040e) (w 0x81c22e845e840f 0x6ac3e381ab0cb6 0xbf417c83d4840f 0xbe61a58389052a)) (q (w 0xa417ec3630f19 0xbe4103445d852a 0x193a103c65b0356 0xbe632d84cb072a) (w 0x164632682010c9d 0x10fc14882f90956 0xdda17cc4e5087a 0x80406082350b26))) (q (q (w 0x10f6326864f0c22 0xa2c2ba85b10a8d 0x139417c84fc887f 0x6ac32d845f040e) (w 0x81e20b83fc8357 0x1f3a17cc18d0465 0x6ae0d5845f88da 0x13ca2a3c5490515)) (q (w 0x13722a4c47d0eca 0xd8c26e45758846 0x16de2c884b08b27 0x1fa427b45b989ca) (w 0x16fc2c884ad0966 0xec41e4856f0ae2 0xdec2dc844309ca 0x1984329831f0fb6)))) (q (q (q (w 0x1e7432745b988de 0x16e427e46f18186 0x1c5430845b989ca 0x1c0c3bf86f08e07) (w 0x19543d6862f0c9a 0x196c14a84e50b72 0x1bc63e987da8b73 0x13942dc86570712)) (q (w 0x1c0e26c82308b73 0x1c561ea83bf0e81 0xbdc1eb81390e81 0x62c21642f78e2a) (w 0xa642a5828a8e2b 0xf7429283fd0aca 0x12fc0c184a902a6 0x134c24184b3097a))) (q (q (w 0x16bc2bf85950db6 0xf2422d856f0ae2 0xa2e18f84170fc6 0xec432a82d30749) (w 0x1f6c1bd828b075a 0x194432b87d10ca6 0x197427286590c5a 0x198432d829505ce)) (q (w 0x132a1e4c5b90cca 0x86625484b10432 0xf7433282410fa9 0xff632d84e50432) (w 0x12fe30880c10c99 0x17ac1fe829706f2 0x1f443ed837b0716 0x13321e4c5b90792))))) (q (q (q (q (w 0x11943e743fd8dae 0x1f6a1e4c3c90a97 0x1ce41e6456f8712 0x1cec1e745af860a) (w 0x1bc61c186f08b73 0xf222b0c5710ac1 0xeaa378c4e50de2 0x1f443ed471f81ea)) (q (w 0x1f8a39dc3c906d2 0x19541d8828b08b2 0x19841d2831f082e 0x18b432884650882) (w 0x194c27e84e50cb2 0x19941c086570fa6 0xdec254865d0de2 0x1cec27283c906ce))) (q (q (w 0xa2c23787da8517 0x193a145c4e509fa 0xdca1e4c61101e2 0x1fac14546f18546) (w 0x1cee1a5828b89ca 0x46c00d82350c99 0x18bc00780f70f17 0x1f1c08b86108f8f)) (q (w 0xefc21e836f07a2 0xa541dc835308de 0xa2c253865b0e76 0x1f4607686108f8f) (w 0x1f1c3e9c64f04de 0xa2c22184a709ca 0x18bc3c5800e8f8f 0x9a40e1804a8c5f)))) (q (q (q (w 0x193c09f813905fe 0x1394308862f07a6 0x6ac2218441094e 0x10f4145836f06a6) (w 0x1cec23787c7052a 0x129c27287d30cb6 0x10f2025c28b0886 0x8c432641ab88de)) (q (w 0x6ac1b783890dee 0x12c27285910956 0x12e32d828b0696 0xb7a0d5c297060d) (w 0x70e225826f0082 0xf9a046c08d042d 0x53c105421782a2 0xa2e1fc84c88417))) (q (q (w 0x8221f3c15107d5 0x5340d74209829e 0x6b60a681ac835f 0x1bd20c0c14b0301) (w 0xfe437b43eb87ea 0x11061fc84ca887b 0x10c2216c3f50859 0xfdc231443187ea)) (q (w 0x10be1fa842e88c7 0x1daa253c0650eed 0x5443ca44c9829a 0x18be1b687968997) (w 0x5aa0a3c14703ed 0x5140cb41438286 0x5ae0a483e0828b 0xe120a4c14907c5)))))) (q (q (q (q (q (w 0x11dc3a440ab8156 0x7de0318790832f 0xb121c2c60f0a4d 0x55c39142c5850e) (w 0xf8e282800087c3 0x2282c5070001 0x140c00045018a02 0x140e29081528003)) (q (w 0x54a283c52302a5 0x15c428e41538a4a 0x145e2a285168a3b 0x14aa28fc5450a3d) (w 0x16cc28345218b62 0x14062d185008a0f 0x2291c5a30a8d 0x159428940018b12))) (q (q (w 0xf8e2b283e28a27 0x14d2292c5390a61 0x14e428245278a72 0x52e0a5800e8a0b) (w 0x3a0acc159001d 0x534007415182a2 0x53e0a7800e829b 0x3a0abc157001d)) (q (w 0x1904007452b8c1e 0x14d6323800e8a63 0x3a29cc5f5001d 0x191400745458c96) (w 0x3e2e5800e8a8f 0x59a003c00702cd 0x340b3400b8016 0x59e144816a801b)))) (q (q (q (w 0x59a0a4c2890291 0xfbc0a4416787de 0x5ae1f983e68293 0x132a144c18b07d5) (w 0xfe431743e787e6 0x7de23881f687d7 0x1f3a1f7c4eb0dc5 0x1f6a025c45f0096)) (q (w 0xdb41ea83730616 0x12c10b84a906d2 0x114c23e43f389f6 0xa541a583f287f3) (w 0x156c2a843f38cb6 0x132e274864e88bf 0xfce1f987b50c9d 0x12aa2a8c01d0555))) (q (q (w 0x12c10b85910996 0x2c003814e8ab7 0x15c632d82188acb 0x11e2158c2b10dbd) (w 0x16da23cc3370652 0x1626265804b042e 0x9a40b0803f0359 0x168e1f5844104d6)) (q (w 0x16c600280930f25 0x1e9413581b904f9 0xfc07b45b381a6 0x9c417b87e904d6) (w 0xe7c38685b509ee 0x168c26285b10b66 0x19341ea83ad077e 0xd0425986550c9e))))) (q (q (q (q (w 0xa4427e84790946 0xfcc2ad85890942 0x168c32740f78096 0x87c0c382548b47) (w 0x1f741b78231046a 0x168e2d183d90c9a 0x9ac0dcc1b90359 0x16ce004809704de)) (q (w 0x11e407b83890b45 0xfcc148804b09fa 0x156c2c484a30942 0x11e61b7823081ef) (w 0xe9417887f30ae1 0xee42738291042e 0xfcc07b804b069e 0x9ac16a81b881ef))) (q (q (w 0x164432783a904de 0x12c20dcc4e70792 0x13f216ac4ab06c6 0x102427e43f388ce) (w 0x4fc308440986e6 0xa541c084088943 0x1202204c0f70cb6 0x164416a44a383ce)) (q (w 0x102632d82950812 0x10222adc3b50ab1 0x102632d82950696 0x12022b8c5ab0f65) (w 0x162618b83330d8e 0x10222d1c7110741 0x1d4c24044098996 0x173436385bd0646)))) (q (q (q (w 0x1e7c17b813f09f2 0x1e7c09c87df05ef 0x143628682848b57 0x1c342da827309f1) (w 0x114c17b86108b6f 0xfcc33042f7875a 0x16ac30842f785ee 0xf5419b866108a6)) (q (w 0xf7421a42f785ee 0xd042da82190b02 0xefc3a0855909f2 0x866148865b075a) (w 0x197c20482f701ed 0xbcc18742f78096 0xbdc329832907aa 0x862179c40901ee))) (q (q (w 0x114c17984090712 0x11cc32982cb0cc2 0x12c32f80f709fa 0x12b421e82308433) (w 0x16441a080c105ef 0xed4148839d0c9a 0xbcc1da83890b6e 0x194c30882cb08a6)) (q (w 0x198407b84fd08e6 0xcde025865f0812 0x42c04582210141 0x193a045c1170212) (w 0xbec1c5808b01be 0xcdc2fb813907b2 0x102414882190c22 0x1d9427a410985e6)))))))) (q (q (q (q (q (q (q (w 0xc3c329410b8902 0x3da10cc2c30596 0x14da07bc10907e6 0x426005800d000e) (w 0x3e2110c0c106ed 0x2dc11842f3800a 0x132c07b430f8406 0x12c1dc81b881ef)) (q (w 0x12e20480f70caa 0x53207bc2a906f1 0xa6c18341b98172 0xd1c162433780a6) (w 0xf6622f839c877f 0xe7a204c71b0af5 0x12fc1ba445f8e22 0xa541b083670903))) (q (q (w 0x13b432743678cb6 0x132e27984530cbe 0xa122acc5550611 0x16de2e085ab8a1e) (w 0x172e05e80b70a6d 0xf5c1ea84a10675 0x6f423145f586ce 0xf5a222c445089e)) (q (w 0x12fc1bb446386ce 0xf5427e85f50616 0x6c0a545f586ce 0x142e28584d08c1f) (w 0x18be25a83b504e6 0x196c14a83810be9 0xa541c084628beb 0x18bc2fb44638cb6)))) (q (q (q (w 0x184414b82208c83 0x12642cf85550606 0xb2c1ef8341096a 0x119c32f865d0fb6) (w 0x198c32684fd08ca 0xc5c3ba86530096 0x17d41c0836707aa 0x886332865b052a)) (q (w 0x14da2fac05b0235 0x1041ba87e1011e 0xa541a483a5074e 0x88432a83670cb6) (w 0x88632d82950702 0xb2c1da83d90605 0x13b41bb865f052e 0x17dc1d2c64f097e))) (q (q (w 0xf5c32986110272 0x12041a083d5062e 0x132a1ecc3670442 0x34c25a83b508be) (w 0x4e42fb84bf023a 0x1dd43308611094e 0x12041a0834d07b2 0x198c332865b052a)) (q (w 0x8841b383d70096 0x1954277864e8097 0x12e110804b07b3 0x88622d84590dbd) (w 0x196c14a83810095 0x12061b1856e8097 0xcec233848509ba 0xa541c983d509fa))))) (q (q (q (q (w 0xdca242c4a10cb6 0x13f4239830b08ba 0xd9c242877507aa 0x12c32d82950726) (w 0xb5c222430b88c6 0x12fc1a08374888b 0x184409c85f7074a 0xc5c32d82950726)) (q (w 0xe4c1eb83d50ca6 0xc2c1b3865b052a 0x1d043f343a58096 0x162409c858d0bee) (w 0x13b432f84530c22 0xe943ba86610c9e 0xd9c18583d507ae 0x12c32d82950726))) (q (q (w 0xe7a025c30b07b2 0x1f041ce430b876a 0xe9600e837886cf 0x4221ebc1390c21) (w 0x2c41ba41098cb6 0x117622984f287b3 0xddc1b9809306ad 0x121627684fc88c7)) (q (w 0x3da14fc29f0819 0xba421a40f78186 0x1c041e542e985de 0x1172250c4f705df) (w 0x234067445d896a 0x104c15b840e811b 0x162615483768997 0x9bc13682150411)))) (q (q (q (w 0x163604a82308413 0x11f22d9c0990b65 0x118a322c31908b2 0x120a323c28f0566) (w 0x8ba325c32303ce 0xeec14a46c78402 0x1c0427c43bb877a 0x8cc109820a877b)) (q (w 0x2f40be86df846a 0xddc02881aa8dc7 0xe0c14a41ab823a 0x109c14f4383871a) (w 0x109e0618588853f 0x5122c4c46d07d1 0x1032290c5030a42 0xd041ec46f5882a))) (q (q (w 0x1c460ff82348def 0x91c27047238176 0xa3c148804a8e77 0x10b40ae828a8097) (w 0xefe1a183be8e93 0x1c3e1e5870f0741 0x1cea381c7030955 0x1ea41e6473b898a)) (q (w 0xfe618f83f88ecb 0x10320a4c43f0291 0xfba21fc4730546 0x1bfa1f7c36d06c6) (w 0x4a41e646ff88de 0x88c135476b864e 0x1c0638084f68eeb 0xf2a3bbc4b509ed)))))) (q (q (q (q (q (w 0xd041bc46d78dae 0x7840f285088f17 0x1e4616d831083c3 0x1e561a980bb06e9) (w 0xd2e1a584c30951 0x1e5e100836b0f39 0x9ba3cfc22706ed 0x80417b4205840a)) (q (w 0x11f43d483ce85ef 0x1f1e1af83568f83 0xa8c1bb80930de1 0xff61fe83ce8de3) (w 0xf0c3d4c7a90905 0x2dc08b43c3864e 0x149e293854c8fa7 0xf2a3eac3290051))) (q (q (w 0xa2a1dec3b7077a 0x1f6626f87d786d2 0x51a3eec3b70941 0x59c24c849b068a) (w 0x142428185770a66 0x12d428541678442 0x108420f8166868b 0x133436d827704ea)) (q (w 0x12d427b845d09e6 0x15a438d85670b3a 0x52a0b3c56b0a86 0xdda049c01f0126) (w 0x2e43194275854a 0x107e37b839e84ef 0x1b92210c2410cf5 0x1e1c152837706be)))) (q (q (q (w 0x140e0d4826e88bb 0x18ca299c0f10755 0x15ae338800d0016 0x1efa2bbc3210b9d) (w 0x1c2b546db8766 0x1bd61ee86f48ad7 0x76237bc05d03b5 0x12240ec47df83e2)) (q (w 0x1f860f581d88913 0x7723f1c0bf04ed 0x7723ddc7bb0302 0x1c02264c1db0992) (w 0x4e408c4701896a 0x1bc18947e781be 0xb8e17882e28fd3 0x113c22382f505bd))) (q (q (w 0xbc6338856a85bf 0x105c26986dd0801 0x741bb456b8482 0x9b404a82688dbb) (w 0x1c1402f85768fdf 0x64401545778c9a 0x1d243c6402b8196 0x166c24c41918f12)) (q (w 0x24c1bb47498806 0x7ac3a5409386e6 0x166c24d478d82b6 0x1c7e277871e8b37) (w 0x16f43a981e70439 0x2e43c247f58efa 0x85610a827c8f0b 0x1f1c1bb47f9837e))))) (q (q (q (q (w 0x1ff615287870ff7 0x53a168c2d1067d 0xb8c18940918122 0xdda19fc71305c7) (w 0x1e1c38983130d92 0xad415546c9854a 0x20061bc83750fff 0x8ca104c1a30411)) (q (w 0x52c0ee480382f2 0x2fc3644805829a 0x502364c47700de 0x10c3dd48078192) (w 0x11dc18983110546 0x123417a83108627 0x2543c942f58df6 0x1e1c1af8376891b))) (q (q (w 0x2e408b4809854a 0x203614b84029017 0x13da407c7fb06f1 0xf7425984030812) (w 0xf7627284b1095a 0xdda258c46f0909 0x15ea408c2bf056e 0x204e201843b0b06)) (q (w 0xde41ba801d0ffd 0x6c00e84128fff 0x205e277826c902b 0x8cc11780bd0121) (w 0x1c2638484f49033 0xcbc3ea836d09c1 0x114023875a9037 0x35404e80fe808b)))) (q (q (q (w 0x3561918482808f 0xea23adc31f0f81 0xf12169c2d30772 0xee61ea83db020a) (w 0xe821e2c31f0609 0x14ba1edc3b307ca 0xbc0a280490a26 0x2c0038636805f)) (q (w 0x1a408d40498d0e 0x11d40c043e5815a 0x75a289c1d903aa 0x2c003814d0296) (w 0x168638585a08a5f 0x7640eb80390c1d 0x1f0600680488c1f 0x9b240ec2cb07b5))) (q (q (w 0x1fbc307481f81da 0x14be006852e9043 0x664410c82104d9 0xf82411c6210a5e) (w 0x2096002800d037e 0x1884003800b0a55 0x20941368199104f 0xc8c36948258c42)) (q (w 0x1b43118619082e 0x153c18246d3902a 0x20a619182cb043a 0x14436983850c32) (w 0x1724313822503ba 0x6dc0f481eb04ce 0x18940ef8237104e 0x13bc30d84ed02d6))))))) (q (q (q (q (q (q (w 0x20942748629096a 0x6dc13348258c2a 0x1854412800d03fe 0x3441348258c42) (w 0x16dc3be48278c42 0x20ae1398127076a 0x14ac0bb86d303b9 0x12d441585f301ca)) (q (w 0x18940b586290c36 0x1b4e27684e909de 0x186c071882b0be5 0x13b427786d30c4a) (w 0x172431384fd0da7 0x6fc0f481eb104a 0x185411b81df036e 0x99a412c8270c56))) (q (q (w 0x209c0cc88230da6 0x114c0a446d383ce 0xab43ae84bd064a 0xffc267848308fe) (w 0x1b3c2a187530802 0xa1429d853d0a7e 0x9c413d85f3024e 0x5a430f86170da6)) (q (w 0x75c0bc8623082e 0x79c31588270332 0x99c04b87fe8293 0xab6413819903b2) (w 0x18a43a1875d0b59 0xc9631584ed09d2 0x100616585a30ef9 0x70c1f4829105ed)))) (q (q (q (w 0xed42008625088e 0x34c07980970c36 0x7142f9832504de 0x14ac156827104f6) (w 0x172403080590c32 0x76431584170292 0x5e4311817702d2 0x526413819903ae)) (q (w 0x186c2f987f70c5d 0x183c07180970c52 0x208c13384e909de 0x524313874b038a) (w 0x75c0bc8229044a 0x18843158237104a 0x52630a88270332 0x1d740e1c763099d))) (q (q (w 0x7d410086290e86 0x1c2426742f78c56 0x1d7425586288a7b 0x9a4138853d0966) (w 0x105c312845305ee 0x188c313853f8c56 0x11c423a846b07ce 0x209c0cc814909f6)) (q (w 0x91430882370c2a 0x5263098249049a 0x16b623581eb0c1d 0x2ce0bb80b30469) (w 0x14f622984170a79 0x10f2369c46b0f19 0x13da384c4ab05aa 0x168e1da84b30b46))))) (q (q (q (q (w 0x13fa3b1c46b03ad 0xb1c1678299097a 0xf141838337099e 0x162c2c787370a86) (w 0xc8422984170f96 0x29c074811c859f 0xb2c19083da878b 0x66c034814c897b)) (q (w 0x7ac3b1846b03b6 0x163e064811a89ff 0x1b5c26847cb87b2 0x20b606483d8904b) (w 0x20be00d806f02fd 0x16ba418c0990755 0xdda2d7c3210596 0x1cdc0d5483386f6))) (q (q (w 0x9a241ac3cd0ace 0x61c0eb48378436 0x4ec2fa4839831a 0x20f61d987649077) (w 0x20fe02885af0e09 0xeac3d6806f05c1 0xeae04a823485c3 0x20b60a4882d022d)) (q (w 0x21060ee819d0991 0x210e11a80991059 0x1408e86f100e5 0x6842d948458012) (w 0x4ec42245b384de 0x5fc0a481170192 0x211642180050492 0xf1613781cd0789)))) (q (q (q (w 0xf340f383210d39 0x16fc287870b050a 0x17f2423c4f70b82 0x12d442383b70762) (w 0x212e1d985ae9093 0x1afc36182cf0d3d 0x1a5c35d86490d7a 0x79c41442cf9092)) (q (w 0x1a8436286ab0c93 0x14f2167c2cf0d82 0x177c2ed85dd096a 0x1ac229ec5e10bc6) (w 0x1abc34c86a30c92 0x7143c6853d059e 0x99c138827d02c6 0x4ec02881cd00de))) (q (q (w 0x45c08e811f026a 0x13ec27684ef09d2 0xb3e0438727078a 0x1c6c3bb83530d1d) (w 0x9cc1db83cd0ad2 0xf1608f86910642 0x52229ec6ef0239 0xf143414569823a)) (q (w 0x20b409a813d0bf6 0x15a402f85d1022e 0x5e4167853d0cfe 0x8dc4218225108a) (w 0xb3e12682450292 0x47403480630e55 0xea21e2c2cf0292 0xedc41a453d89de)))))) (q (q (q (q (q (w 0x17dc2e686570642 0x4d409d813d0192 0x129c3298117023e 0x4741e282cf0292) (w 0x11c424242cf8292 0xecc41f8675078b 0x15a60a4864d0cce 0x14418282c30dcd)) (q (w 0xd441d345db89de 0x1cdc2b383cd075a 0x15a433684ef0bb6 0x15dc2fc85cf0e0e) (w 0x4d409d80690e0a 0x52408b811d023e 0x15a616786670c9a 0xb3c2b487e50cdd))) (q (q (w 0x1c1c08c42cf8292 0x2bc05680a7018e 0x20da053c149059e 0xd043df40c78426) (w 0x11dc152833e859f 0x69433a84bd0cd6 0x47c03480ed01a6 0x19bc056883b0b9e)) (q (w 0x1cc432683e5027a 0x3c433680df0bf2 0xcfe05381490cce 0x13ec0ee80230125) (w 0x32403480ed018e 0x199c398864d07ca 0x15a619f80a70292 0x15de0c6818703a9)))) (q (q (q (w 0x176e28782730509 0x79c19383cd0ae6 0x15dc17885ad0cee 0x19bc1d9833f0ad2) (w 0x20ec08f813d0b9e 0x1a433685f907ca 0x3c407480df015a 0x8dc32686670e62)) (q (w 0x158a056c0a70292 0xc9c34e433f8bb6 0xcfc20f45698642 0x105c1938548867f) (w 0x18142e384b508a6 0x182430586030c0e 0x211a19fc3b1067e 0x1aa413983b7096a))) (q (q (w 0xcfc35585fd0baa 0x17fc41586a2867f 0xcfc35886af0bae 0x2bc06980f10f3a) (w 0x120c2ed8596867f 0x17ec3418417064e 0x1a4434686890ba2 0x4d409e80c9067e)) (q (w 0x77c0f483e5023e 0x754238847508ee 0x140bb85ad03ba 0x9340538149046e) (w 0x12f434040c9815a 0x1a2c33f85d10bf6 0x34c07680ef067f 0x3a4075833e883f))))) (q (q (q (q (w 0x12f431d433f81a6 0x151c31c85390c6e 0x34c20f833f001e 0x3b4074863c867f) (w 0x4f419f841f8d06 0x46c08f81350276 0x46a25ec47108ee 0x1d9424145d5827a)) (q (w 0x105c19381330766 0x1a242e885fb0d02 0x36c07586910d1a 0x20f434045d781d2) (w 0x37407784830bf6 0x18dc20b83270266 0x1a4434686890ba2 0x3b440245db8bae))) (q (q (w 0x175420f85d70bb6 0x77c0f581e902f2 0x32425e81d903ba 0x2b4057824d014e) (w 0x5e43ff40c98292 0x52403780ad015e 0x2bc04a8097046a 0x52405380c9015a)) (q (w 0x324034806302ae 0xdec31740c98292 0x8dc02580a3019a 0x33633185f70cca) (w 0xb3c07bc0f70ffd 0x195c1d986dd06f6 0x17343ce8127019a 0x1ac00a805b0036)))) (q (q (q (w 0x2bc12280d30222 0xf2432a80ad049a 0x17dc07480ed0a6e 0x29c0a4864f01be) (w 0x1f341e640158192 0xe7c38685671076 0x55e05787ca819b 0x9360a480ad0682)) (q (w 0x3341bd82750ca5 0xecc095824d0f7e 0x17dc00a85d50cae 0x3b407480df0a6e) (w 0x3241e4864f0caa 0x2b405780a701a6 0x11ac0f940158292 0x1cac0bb81dd03aa))) (q (q (w 0x25c09d804901da 0x92412281570236 0x1a1c00640c9815e 0x1a439540cd81d2) (w 0x3b405780c9049b 0x91412480cd0092 0x91405380150212 0x560a480ad0492)) (q (w 0x8c00d858f0125 0x3a412f814d046a 0x3e2049c0af007e 0x82c09a8157069e) (w 0x1405983e500d2 0x7340ab40b3848a 0x1cac04a8097046a 0xfc049864f0166))))))))) (q (q (q (q (q (q (q (q (w 0x29c05680af002a 0x73432740158292 0x3043958095046a 0x5041c482548127) (w 0x8d408d8187014f 0xe0a056c1610182 0x2b40418255065a 0x61c0b081630376)) (q (w 0x5e415581c9002e 0x2b615a80c1046a 0xed431783dd0d1d 0x6bc123869104e6) (w 0x5e4056800d0d12 0x193c34385fb0d02 0x36c00a82370126 0x8d40c3816901d6))) (q (q (w 0xa5c1ba837b012a 0x304395809706f2 0x2941c082f48127 0x15ac34681f1100e) (w 0x1a2406682470d22 0x36c00a86870bde 0xa5c1bd818702d2 0x5e415584770236)) (q (w 0xdd415a8095046a 0x296060809706f2 0x2940b081e9014d 0x5e4155847703b2) (w 0x8d40c380db002a 0xde41ba82b5012a 0x46c049872b012e 0x1ca049c64f0182)))) (q (q (q (w 0x20ba052c7ff02f2 0x5e432740ad8f72 0x61c04980ad0ffe 0x1cac04a8097046a) (w 0xf9c25540938182 0x91c02440b389f6 0xdf4041869103d2 0x47c1e386db0282)) (q (w 0x20e2fd80150bde 0xacc04183b9083d 0x5c155828d051e 0x24069801506ee) (w 0xe408d803701ba 0x5e44008341030e 0x3bc34080c10c9e 0x9cc2ad40178126))) (q (q (w 0x13f419c868b0596 0xbfc10f84510166 0xf4c1e88387014e 0x1b6c1ab841f027e) (w 0x19fc00b837b06be 0xd0434385fb0d02 0x2406980151002 0x3bc01b80dd0082)) (q (w 0x24c01c811b023e 0x193c0bc81870182 0xbf41974017844a 0x7cc0b0816304aa) (w 0x5041e9833106ea 0x1ef4365860f0102 0x193c0bc801708ee 0x10401f8009002a))))) (q (q (q (q (w 0x24c01c811b01ba 0x174200bc1870182 0x1a2c34681e91056 0x77c2fd86810092) (w 0x7dc0ee81d508d6 0x8d4109864f0aee 0xfc06e80ef002e 0x8dc04980090072)) (q (w 0x20443c440178182 0x95405383770556 0x5434381170107 0x61c1a6835300be) (w 0x1bc3ff8099046a 0x1bcc06080630e56 0x20442174093802e 0x33615c84948193))) (q (q (w 0x1e419b80270089 0x162c28b873700ee 0x79c20b84830b2e 0x324066868d0646) (w 0x83412381410d22 0x45c08f80510126 0x1a14343867d010e 0x19fc00a85ef0c6a)) (q (w 0x1a242fd805f0ba2 0x72c0e98187069a 0x1bc3ff8099046a 0x1bcc06080630e56) (w 0x16dc3bb4027802e 0x154c2a1875880ef 0x174433f8323060e 0x1e6348837b0d1e)))) (q (q (q (w 0x9540c681930199 0xc842dc40938702 0x24c03c868c8193 0xa5c06486830712) (w 0x2641ba837906f6 0x11d411a82130406 0x14400a823702f2 0x1a1c0608117023e)) (q (w 0x17c2e8806f0cfe 0x3643df40798de6 0xb1400083af0a36 0xa6439b8305059a) (w 0xf3c06485670536 0xec41e640018642 0xdec0d587370ace 0x1a0434183210002))) (q (q (w 0xd041a880fb0272 0x1e43ff8689004e 0x1a1431a867f0ba2 0x45c08f80510cfa) (w 0x1cac043806f00be 0x30400b86f300c6 0x9e19386d8802f 0x8d200bc0170c9d)) (q (w 0x193c12a81770426 0x11c40d74079802a 0x193c03481d503b6 0xc0ad818d030e) (w 0x198409780268127 0x17ac2e6865d0cae 0x30403c40278cca 0xaa03cc0170126)))))) (q (q (q (q (q (w 0x3361bb8025071a 0x58c0de833d0dd1 0x11dc1a581af05ca 0x13ec235847107ce) (w 0x1ba2097c1d503b6 0x11c41f3834b05ca 0x58c0e0884109f6 0xa8409781f3067a)) (q (w 0x33408280e10206 0x46c08e80030282 0x136425440e180d2 0x4dc070410386ea) (w 0x40c1a780f90272 0x210436484fb07ce 0x46c024816309fe 0x5dc03486df023a))) (q (q (w 0x24c03c82470c9e 0x30400b8003000a 0x11dc4004017802a 0x16bc2e7407988ea) (w 0x24e33a866b0cde 0x38634183b30bf5 0xde41bd82970191 0xb2c18140c986ea)) (q (w 0x41616583048207 0x1cc200bc0170ccd 0x46608d8119017e 0x3a4405412f802e) (w 0x17c031800e8293 0x304097400f80d2 0x5c0a4800f0236 0x84c10d8266825f)))) (q (q (q (w 0x68c0abc577049e 0x2fc060810f0c66 0x3c0978017002a 0x1dfc01187fa8357) (w 0x13ec27481dd035f 0x74e08e80f1018e 0xf6a122c31f1039 0x9cc2004249863e)) (q (w 0x19b41da86750cee 0x13f4235866b0bf2 0x1b240e98265034a 0x37c07880d302ca) (w 0x6ac08e80ed0c66 0x19ba13ac017001e 0x19dc09f82cb0492 0x19ac2fc866d0cea))) (q (q (w 0x76c0d2846b0b9e 0x6340c385770d92 0x5413a824f02be 0x37c07880d3023e) (w 0x6ac08e80ed0c66 0x9260978017001e 0x1adc2ee81e90ac9 0x1ae412286ac84eb)) (q (w 0x159434d86a50c02 0x91608f813f03d2 0xdd415082fd06ad 0x9142ec80a7019a) (w 0x11c423b825504ea 0x7540ee847508d6 0x8d4109825f0aee 0x92439581770f3a))))) (q (q (q (q (w 0x34c07680f101be 0x5400781ab023a 0x32066c12f002e 0xd4c10d808304f6) (w 0x7340528267069a 0x7fc11a818702f2 0xdd2041c009000a 0x20c2e7409b8136)) (q (w 0x474037805f0bb2 0x4bc06680e90172 0x472066c017002a 0x1e12097c0bf00d2) (w 0x4bc0a6835105c2 0x6940d180f109de 0x4740e884fc8357 0x68c097814d0172))) (q (q (w 0x98404d4245802e 0x53405c8015048a 0x91600b81a3025e 0x93a124c01504a1) (w 0x9240a083890f56 0x92603a80150516 0x19d433686490ced 0xddc40882ab0aea)) (q (w 0x1c140a0838909ba 0x87c0288075002a 0xa5c2ac855e84eb 0x9d41284299873a) (w 0x69406680150492 0x1bc05c80170356 0x2e408e81cd046a 0x9141a9834d0132)))) (q (q (q (w 0x5c0d1812f029a 0x926060872a848b 0x9d6074872b0e61 0xc8c2af85550605) (w 0xa5c16586770746 0xddc335846b0682 0xe2436484fd06ea 0x94433a86710cda)) (q (w 0x6ac0d280cd002a 0x5dc11a429b802e 0x50413a829b058b 0x68c0668075002a) (w 0x97c132810f01a6 0xaa122c017048a 0x961bb80250582 0x472015c321079d))) (q (q (w 0x24a14dc6f304ee 0x1c44337866d0762 0x7340a6805100ea 0x4bc14d806f0226) (w 0x47c122813901be 0x6ac0d281a3019a 0x1a43834093802e 0x4660a481190357)) (q (w 0x916060824d0235 0x68c04981490232 0x13b416f4093802e 0x3b408b424d88e2) (w 0x52408c80c1048a 0x1bcc0ab4245802e 0x9d20abc0ed00c6 0x86c133810f03a6))))))) (q (q (q (q (q (q (w 0x6ac2bb824f0426 0x5c049824502ae 0x164c1ab429b802a 0x11ac1508375085a) (w 0x94053825508ea 0x3c406f820103ba 0xb140bb81d30aee 0x3043958069025e)) (q (w 0x55c06680750536 0x5400b8093048a 0x1a94041866c83a7 0xa740a0429b802a) (w 0xd4413683a7020e 0x324337429d89de 0x1c42064c0510e0a 0x322160c005014a))) (q (q (w 0xdd416082510712 0x55c08f80cd00ea 0x4740378093048a 0x74c05c801701d2) (w 0x435640c9802a 0x137407d813906f6 0x1a4c34d86b304fa 0x58c1f683f50c7e)) (q (w 0x954388808302f2 0x86c1458839049e 0xd4c137826709f6 0x3241a08099069a) (w 0x144037829d0536 0x21c07480b9023a 0x24c122811f03a6 0x5c00a80cd00ea)))) (q (q (q (w 0x1bc426d843e8003 0x26c1a682948107 0xf040b181c505fe 0x4fc03d807f04fa) (w 0x20c03982e5026e 0x5fc08e8267053e 0x1400480e90292 0x13b40b584ef09f6)) (q (w 0x1ee0c3825509d2 0xd7c1bb840709b9 0xdd2049c35706c6 0x52c0498057014e) (w 0x45c08e801b02fe 0x13a4277825d04f6 0x1caa049c18704aa 0x99c07680c9835e))) (q (q (w 0x5403d81090126 0x193411281870182 0x5c27484ef0002 0x3b407480c880f7) (w 0x13a403d821b04ce 0x894060801709de 0x1efa03dc0010c9a 0xe2432a86570762)) (q (w 0xd041bb811f06f6 0x6c3bf80230236 0x3b407880e90e56 0x31c137825501a6) (w 0x5c0c3822500f6 0x432680c1002a 0x9ec3f9814080f7 0x92c1f981090676))))) (q (q (q (q (w 0xd12049c64d002a 0x198c32b837d0762 0x8dc33285eb0caa 0xcea064c271002a) (w 0x24c06483d507e6 0x1cac02b80650556 0xd7c1b08377003a 0x1e741ab828f0522)) (q (w 0x45c12d82130e22 0x8d400b8259023a 0x24e000864d0182 0x33612a815b04f9) (w 0x13f41bb84050f31 0x84c3ce80cd0712 0x193400a823504b6 0xc3415b855082af))) (q (q (w 0xe2427e83770f32 0x193411a825b0f3a 0x84c1eb8157019a 0x3363268015046a) (w 0x30402b805b0e55 0x16e2d0849c80af 0x195c25a8321079e 0x19942e686630ca6)) (q (w 0x1ac00e837706f6 0x42401e824b0e56 0x504083827b0752 0xd040498349019a) (w 0x96c10981f50f3a 0x47402b8117023e 0x304388823504b2 0x43268017002a)))) (q (q (q (w 0x9ec12581088127 0x193400a81410192 0x14ec39b83088193 0x195432982850432) (w 0xfcc236877b0cbe 0xaac06483d309fa 0x1cac01e80650e3e 0xde414b82b5003a)) (q (w 0x14402b809306ea 0x96c08b811d023e 0x1e7411b827104b2 0x8d410980170e22) (w 0x24e000864d0182 0x1ffc0538193081d 0x64c12a40c986ea 0xaac19d840f0aea))) (q (q (w 0xd7c1b0837707aa 0xd5c147829106c6 0x32600180650192 0x1ac00e87fb01ed) (w 0x5ac064806b8e56 0x9b427d84ed09de 0x84c3ce811107ae 0x1c4402b8093046a)) (q (w 0x5c00a80c100f6 0x1aa064c0010c9a 0x32408b80ed01e2 0x30403d87110f3a) (w 0x1ae00b80010c9a 0x1c44078804b06ad 0x32632680c10f3a 0x199432a86410cc5)))))) (q (q (q (q (q (w 0x3241ba856f06f6 0x9415282a10552 0x4fc07680f10e56 0x1ac08d86f30fce) (w 0x5c388879d046e 0x1ec000864d0182 0x145402a8306804b 0xb341df85010636)) (q (w 0x159c39b870d0742 0x1b6c1d983470796 0x198c32985f70cae 0x1964328862d0caa) (w 0xde43c3837b052e 0x113a02ac01106ea 0xc7c32f866108ca 0x159c24f83cd07be))) (q (q (w 0xe7c2ae870d04a6 0x194c2fb86570766 0xfa432e86550cc6 0xd7c40487b7084e) (w 0xd5c14782930522 0x50403a80550682 0x3c406f82630e56 0x1bcc08f80d301da)) (q (w 0x5c388879d0236 0x5403d823503ea 0x94000864d0182 0x45c086814080ab) (w 0x7439580ed006a 0xd7c1b2836106ee 0x205a035c0570182 0x1ac1ab407581e2)))) (q (q (q (w 0x64c26d825480d7 0x13ec276816b081e 0x3b4032826d0ffe 0xdd41bc801d0e56) (w 0x9402a807500d6 0x8d438882130126 0x5400b807b0f3a 0x96000864d0182)) (q (w 0x15601d801d0e55 0x97c395877f0469 0xde402a86f301da 0x4dc052406b8182) (w 0x26c08e8187015a 0x3a40a481ff0e22 0x30403580050012 0x16cc2d4810880d7))) (q (q (w 0xbfa03dc64d03fe 0x4dc09f807f0782 0x6ec041807305ca 0x6f412a829f052a) (w 0x5ac0d6816102c6 0x61c03d84fb09da 0xd341a985b1023a 0x5240ff871106a2)) (q (w 0x304002800901d2 0x4326802500d6 0x432039c015002e 0xe340b181bb0776) (w 0x5412a8109014e 0xf2c25a805a80f7 0xeb436a86630cca 0xe5c146804f021a))))) (q (q (q (q (w 0x6b41bd811f0272 0x5041698386809f 0x57c12581ad009e 0x984050807b02b6) (w 0x24c1ab81f50426 0x6c1af879d046a 0x15c02a872b06ee 0x30408b811d0076)) (q (w 0x1934012806b0682 0x1cc00a80170002 0x12ac22187b4809f 0x9540b0821f035a) (w 0x68410b4055802a 0x15412387030212 0x8c1bb835f06ae 0x1cac11a817d030e))) (q (q (w 0x3b4078826504be 0x940358073009e 0x5c00a864d0182 0x13a440740018002) (w 0x961ef8672802f 0x13e27e826503b9 0x212a02ac1ab0c99 0x464326405b8252)) (q (w 0x1ce0d2824c80d7 0x1bda03dc4710dd5 0x68c0a6882702de 0x1640a5407f8332) (w 0x1fc0ec81d700ba 0x1ae035861280ff 0x103a041c05d03a9 0x24e27684e902d6)))) (q (q (q (w 0x26e00c801f03b5 0x2860f781eb104d 0x112c22484e507d1 0x5842768822814b) (w 0x7140e0847102b6 0x12b42d1861a814f 0x183c04b85f301e6 0x9c40df827b01a6)) (q (w 0x2b6100826904de 0x137c27082bf0e29 0x83c17682b08193 0x13cc23e81b50306) (w 0x188a066c47f09ea 0x9c43be40f787fe 0x46618f83cc821b 0x186a094c46b09f9))) (q (q (w 0xb2c1d041498596 0x114c258862482af 0x138420a84b30a92 0x1f542718627062e) (w 0x6420b7c6210662 0x188426a84810572 0x5bc30a4183857a 0x5be1da84d70306)) (q (w 0x1d0c22986cd0af1 0x5bc30d83ef0c4a 0xd8c26a8415062e 0xcbc26183310c4e) (w 0xe9a0b7c6230c42 0x15220c1c0e709de 0x114c21a84990736 0x12c431486250e86)))))))) (q (q (q (q (q (q (q (w 0x16042ce81830c36 0x79c24186150b16 0x130c1b1816f0be6 0xcbc40d86270b92) (w 0xc5c31083310666 0x188c26b84150966 0x118c00282aa82df 0xe642b7836306ae)) (q (w 0x5be0b784d5057a 0x9cc2f980e70c29 0x6ae16b83108343 0x52a0d6c0990415) (w 0x1cf20dac0eb01de 0x2ec29541bb88ea 0xdcc15b87da837b 0x7ae20483fe83a7))) (q (q (w 0x8c403180990e55 0x304379812f06ea 0x83e01d81d68417 0x186431284010c4d) (w 0x86623b847108d6 0xc4a122c36507b1 0x83c0ed424d80ce 0x3b4074872a841f)) (q (w 0x138a128c0c10de6 0x1d3a12cc373056e 0x18c3a3425d816e 0x474076827484c3) (w 0x9b40d1809084cb 0x4cc30e409184d6 0x11c439942758b92 0xa36233842484fb)))) (q (q (q (w 0x1592102c4e90409 0x6cc0174291801a 0x24e27d8092805f 0x191a149c0c30589) (w 0xe3412c429b8576 0xa76275844484b3 0x1eea14fc0050dc5 0xc12642a188ee)) (q (w 0x3263a680c8849b 0x184a110c3f10441 0x13bc00b405580aa 0xa76237829c802f) (w 0x822154c1630da5 0x79c41542098012 0xaee34387c08563 0xaf616a84410955))) (q (q (w 0x1b7a160c0190749 0xa8c15042c582ee 0xb4e00182f2859f 0xfd40e2852f0211) (w 0x8c216ac4950926 0x2dc3d842df8002 0x1cac04c880085c3 0xdda172c0010462)) (q (w 0x5b43a542ed8556 0x8ca179c46b02f2 0x5e406442f58032 0xbf601f860e8193) (w 0xc0e20784cb0861 0x1f4a170c2e10019 0x13f2184c0b70b1a 0x304172430d89ce))))) (q (q (q (q (w 0xc4e057811685cb 0x137a0a1c5290285 0x5dc0a5431b8846 0xecc387432d9032) (w 0x2dc05e8804865f 0x1b4033852a8667 0x11dc03687668673 0xcf600688048677)) (q (w 0xd160bb80bd0459 0xccc39a80b70b19 0x200a1a3c06f065a 0x3bc379434b8182) (w 0x18c379434d80c6 0x13b40d2882086a7 0x18642d785c886c3 0x14430a819700b2))) (q (q (w 0xe0636b84d286cb 0x12121c1c0b50461 0x13a4134439788ca 0xe9610087088747) (w 0x13d2082c1050c31 0x7ae22983df03d6 0x13ec0ea822504d1 0xebe004860f0072)) (q (w 0xa2a148c1f90521 0x74e27081d306c6 0x105c24d85c308fd 0x11c427e43b387be) (w 0x19e425a867a8773 0x3cc418826a8777 0x514292854c877f 0x3fc1cf81b306ba)))) (q (q (q (w 0x6ce01982870202 0x3fc04e809f0089 0x1ed43a140458202 0x1fc0f48826813b) (w 0x8cc0fc816d01ff 0xd940ec42878462 0xa421aec6150346 0xd96137826d04f6)) (q (w 0xf2613c81f904cd 0xd76312835d0c35 0xf4622585890899 0x8ca1e9c1670795) (w 0x8041d143d58186 0xf5e05d82308747 0x804363801f0461 0x5cc148823087b7))) (q (q (w 0x5dc2954173803e 0x6401e852a87bb 0x2b41f488030376 0x29c13e84470586) (w 0x11c430a81a509da 0x5162968144814f 0xb2c295871f0c35 0x10d4061836f0586)) (q (w 0x1532061c6150b02 0x11f423f831d03c2 0x91c11741e18c8a 0xc7631088270522) (w 0xb0c209827d02d5 0x1441838305052e 0x6640eb81dd0382 0x10a407f430788ea)))))) (q (q (q (q (q (w 0x8bc26f81f903fe 0x75a07fc17908ea 0x92c18e81e90332 0x11d419185c901fe) (w 0x91c05040ff82f2 0x189c211849509be 0xc5c308847501fe 0x741f040ff8c2a)) (q (w 0x6640dd84110126 0xc1a049c17908ea 0x77c07f80d50a9e 0x6fc1d181e90b92) (w 0x6640bc847503ae 0x23c13340ff8c2a 0xc1e19c81ff0e22 0x24c20a80ff0c32))) (q (q (w 0x75c05081bf0c4e 0x66423a81790376 0x18541258247104e 0x7740df830686df) (w 0xc1e0cc847703ae 0x189430d80511051 0x13ec27684ef009e 0x16aa1f0c26904ce)) (q (w 0x87430d85970342 0x4b41f2c3231052 0x8cc11b80150bce 0x111c03886250032) (w 0x18642e482630072 0x20a430d407180a2 0x9b427684ef0c4a 0xf840ee805100e2)))) (q (q (q (w 0x66418386190b92 0x98e27687ea80e3 0x18621f6c0a10c21 0x3fe30a80ff060e) (w 0x17241f0879f09c1 0x6640ef81bf03d2 0xf8630a83070c32 0x14aa1f7c2271021)) (q (w 0x6404783f18072 0xfbc1f9c23504de 0x75c0ea84fb09c2 0x10b415f82b707c2) (w 0x1054308819901fe 0x3fe0ad86270c2a 0x87215bc3f30c29 0xc8c0f3812d0a1a))) (q (q (w 0x16413685c904e2 0xf8630a81990072 0x162c2ce878b093d 0x172419181e70906) (w 0xf84295801d00ba 0xadc0fa81ff044e 0x5431487430bce 0x137c31287c5046e)) (q (w 0x75427d847107ce 0x18640cc862303ae 0x1872113c615060e 0xe343f885e70dda) (w 0x137c26e801506f6 0x172406a85950e16 0x188411381df03d2 0xc1c30c80ff0c4e))))) (q (q (q (q (w 0x6840a442278c2a 0x143c2c082850f66 0x4b410e85970b16 0xf7c11b80150bce) (w 0x189a0a4c3230c52 0x137a0d0c625043a 0x126c259875d01fe 0x5240d0858b0b3a)) (q (w 0x18640fa83df0646 0x9a413686250c46 0x13ec238847508ee 0x5841f6862703be) (w 0xe8c31481e90b92 0x18540df81990c26 0x11c410e86248293 0x68619181e70c22))) (q (q (w 0x133c24c83590199 0x94c2c585b5099a 0x10dc2c285810a86 0x183430b8743082e) (w 0x18a431284530c3e 0xc1e04d81bc819b 0x18440d186130f3a 0x1c8c29543598c2a)) (q (w 0x8d21c6c615102a 0x68c3108291060e 0x184430a86130332 0x18543918612860f) (w 0xfbe3ae84d087c3 0x1e2c24f859d0b4a 0xa4c0ed81f5003a 0x68c295809b02ee)))) (q (q (q (w 0x18ac11b86110c2a 0x13bc1df43f38c26 0x185416182cb0c36 0x18ac11b83ee877f) (w 0x51c25b852687df 0x18620a3c49f0932 0xa5c16183bf062a 0x1b3c2c084030876)) (q (w 0x209c10d83ef0b4a 0xf840b4816d039a 0x18940cc819507e6 0x184c3088615034a) (w 0x73437e8622839b 0x69424b816b0c26 0x3da0e6c6110c2a 0x16940b481790d9e))) (q (q (w 0x10540c984d3060e 0x18ac11b86110c26 0x85c10f84aa81ef 0xd640b68179104e) (w 0x694309820109d2 0x64e30a86110332 0x209c12380f70399 0x188c3a1819902da)) (q (w 0x18540d2861302f2 0x51a07bc4970c22 0x186c2bd82c90ebe 0xd041a884031026) (w 0xdfc1bb8375052e 0x1d0c31580f706f6 0x188c043820d048e 0x5e4114852b104e))))))) (q (q (q (q (w 0x185c0b4817702da 0x68c0cc81950c3e 0x184430a81a50c4a 0x184c24b80150bce) (w 0x26c00e8832810f 0x1d0c1f0852b07e6 0x5ac0ed838d0c46 0x69430981a3010e)) (q (w 0x3de24b86110c2a 0x3dc0a3c24b0639 0x18440cc8613010e 0x51c30a40878c2a) (w 0xde415a878081ef 0x1d74066414786ea 0x3dc384862b0c52 0x6540cc81cf0522))) (q (q (w 0x11c427d86150c42 0x188c235862707ce 0x1872066c61108ea 0x87414183cf070e) (w 0xdec2a682e70632 0x106420d84dd0a12 0x1c2c2c581e1082a 0x12ec21b85870b02)) (q (w 0x1f1431487430972 0x183430b86210966 0x14fc31284530c3e 0x9a207bc2370c2a) (w 0x126c27a81f504e2 0x16142c082530b6a 0x20a0cac3df086e 0x186c07a852b02ee)))) (q (q (w 0x10e40f382cb0b92 0x48c2878581050a 0x13d42f985c10b6a 0x9c413d81bf012e) (w 0x18a41d187a50f5e 0x8dc30a80f7032a 0xf9c27d80150bce 0x11dc30c84750c46)) (w 0x189c238862508a6 0x20e0d8861108d6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1515679),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,788217355763310608),(10,1515673),(11,1130512370671730834),(18,1035927977571737699),(19,614090803521236669991086063672),(20,1121521666642092236),(21,12986944725439192760337),(23,41784327667725),(34,25942769225118331704186684376394212782683042488326),(35,703177750965524787600633831443),(36,837768498281513106),(37,15101239470),(39,8781492448434473623694),(42,12215009423),(43,824246152782291087),(45,32342344752912628822712334),(53,12550848672),(56,21742468650877107869503564429443514740962948423728),(57,71032730812578761746538634),(58,986391685037899935),(59,36574249208843640557142048),(60,1076475771407745158),(61,1058448728514674830),(63,589315982623528591053628260497),(65,72240143841535216697196586),(67,8781483441785310265459),(69,544757696257681158551681302668),(70,534854176828931903333271257224),(72,75564800543955386132258950),(73,574474000631317238950250537133),(77,1071953480082710663),(78,8781704124213492506723),(80,1085466478122492062),(82,8781713157805858963626),(83,71031181128433539816341650),(85,14295441555),(86,41543304083128291118361540613375246410),(89,1099011915781652655),(97,68625797018414086871039289692672245839),(99,1126002723596443818),(100,75264635363083714307678375),(102,8818376933781020147870),(106,13577312602188029493265),(112,1008908581582119003),(127,616567892894602463990108176542),(129,12322906976431257542726),(130,100952906708007475527417870),(132,98967724851368),(133,4280153591237505941552),(134,1711471769833791580),(138,5866758253904959512715),(140,12987016787981905813536),(148,16779190447),(151,96217939001479),(161,215506963718150),(162,217706255441930),(163,1026942225169875094),(164,8818340900586088874142),(165,91819019944070),(166,94018043199622),(167,98416089710726),(168,124804368777350),(169,14905419600110310195234),(170,92918531571846),(171,12765628834750780792858),(172,99515601338502),(179,58654639770331819623806554943829327901),(181,16242262243),(183,5050926655077125077272603242250331),(185,68915671629080378624761991),(191,1035923583082487942),(192,1035927981128999046),(193,990912328639144093),(200,616567288431679170618536394952),(201,8966189578250794393758),(203,932347939015483531),(208,13577880085430174081041),(213,8781708645408662216846),(214,1089987120784113843),(215,8929206008213478195335),(217,31608139749227201690855157985661678662808924037146),(218,986380138286637190),(220,770202957589332102),(221,1040432130981970062),(222,824245603361964166),(225,36574286205938771480215602),(233,616567288173424746988861587636),(245,287236849900968247365374279718),(251,1058442130840871051),(258,1094477525197996179),(259,13208413754460270772294),(260,75566792792319196463841419),(261,7969822202791021764762),(263,1071953480082833547),(266,103915862720668),(267,15705358563),(268,72239774794019216298573850),(272,279807395206457740615961870370),(275,41377170871029536395621367041047642216),(289,297135834677144667480610062360),(290,972894628171948181),(292,824246152782233734),(294,936862534161784971),(296,842273746303697030),(300,136903292166328),(302,842274297670262931),(304,8781492448984833450123),(305,15772475579),(306,842260551560183942),(314,123155906691105),(315,819742553490407558),(318,1062978718233223343),(323,4827676530861130291942984086864017),(324,136355079839911),(325,134706416484532),(326,1085494517078286505),(328,8412557571359201657000),(329,100617260753031),(332,60147454136610015368790030),(333,133055538405577),(334,8855495625552529318092),(335,8929264565456209174663),(336,69520872399639044158505094),(340,9150670557827942441133),(342,21742401721418922923951636011788101632996861460627),(344,4169446095850024706065),(347,75564616035979504416702607),(348,1085492869623087313),(349,102266662387880),(350,9224489063168194543794),(352,14094033031),(354,73146875099735434166681735),(359,62569253788949747051118726),(360,594278926414552330732674613387),(361,981886983818403975),(362,72846562218813131945541800),(367,100617260621974),(368,68915560944106289157628051),(369,589330188904001239532652576906),(370,8486430116045617447046),(372,1630361895557636173),(374,8486475164689026433158),(375,1715924790516842528),(376,100067639132328),(377,614091105974070521880817033383),(378,828762947891355783),(379,5030616994168034204653664420552760),(380,824256049930616982),(382,8781442908837834277003),(385,74962256325246109491724454),(388,828762947488833683),(389,1558295504352419866),(390,16309403867),(391,1094475876803010707),(393,824246703410593945),(397,1121530463808970936),(398,75262532177547534582202526),(402,621520860021870914498206302246),(406,6789226074074862731402),(407,29319808829433623911571482),(409,71937838563618769689755786),(411,12322888955985366491143),(412,932341340737519759),(413,936862533691826311),(414,4827778040735130712100415426609286),(415,4746593926611233867846538387791904),(418,6789226075725204021383),(419,71938724047879900144853130),(421,1040432681274695839),(422,986388935453433995),(425,824254949747802251),(430,39549279498243558031328378201882460192),(432,8781708628364822446255),(434,619038935314314707081465405594),(435,35063091961364546388115530),(437,69519986937908557633470598),(439,75264635322551867417157790),(448,36573843403009611417452576),(449,101167352135833),(450,7637740267720613707910),(455,125358889861273),(458,1126034609567867050),(459,16175161531),(465,1094478076094898346),(466,75567014405473850172580023),(469,824250001677009043),(471,3813556050980778230162225634697355),(473,2454458798891753094050231674617904),(476,16779141295),(477,136355683680373),(478,3984933617467656503325),(480,123160135155868),(481,34155991763778151360233489),(482,15772115119),(484,6899906541816393212058),(488,9224462037722743783594),(489,164715775534333527022287859101859982868509),(490,101167352037511),(491,101167352135827),(492,118761349963929),(493,1094477526137757831),(494,6752296552732311044234),(497,14942159955973048975366),(498,26255396970047445057774326337780195342),(499,16040878255),(500,16242229475),(501,136355885326525),(502,132503232192670),(504,711653963074756742),(508,13577312603838975057999),(510,36574286156395326617550880),(512,34156102421726246828736538),(517,133056142303399),(528,136351656124441),(534,1080992019110232232),(542,136355885252793),(543,127558852821199),(558,8781677113610308010119),(559,1715922041670615066),(561,1089990971088339142),(572,977397129965658290),(578,15973834939),(580,72846562349428515919970446),(582,69519986919883712622649478),(592,4280081524847911862304),(593,1657386792527724561),(595,113810124980367),(600,15772278971),(607,1425559),(612,71939720181062681064751242),(640,14647012050793696149510),(641,9224430485583491711115),(642,15089733908562725388294),(643,14499591230488700059682),(644,15089887040847405711394),(645,4464634533977927417912),(647,3547457),(648,190772515930172),(649,55012618834602977764950150),(654,3514653),(655,3547421),(656,30225064149931420949954570),(657,14647165200672710262850),(661,86871217619078),(664,1035908187906162790),(665,9224358440635448385695),(666,1080944184179867760),(667,95667310641286),(668,702641815480746012),(670,990912328102273178),(671,340323577735451248531716837552245376344120),(673,3449209),(674,1116972981198831736),(675,1053922586415644778),(677,16309428459),(678,15052993570294320398402),(683,3514703),(688,3514715),(692,1080977166776803345),(696,1715933587616579658),(702,3481959),(704,3383659),(705,3416427),(712,16308920494),(716,3121523),(717,1616856045618741298),(718,3383667),(726,8892118868581959295122),(727,264948488252807814147404341262),(741,824254399991963786),(746,1013397337601654926),(749,41210936217145907449569525474930729008),(756,684627416971264024),(762,720663361621205127),(775,8781442908838840983698),(791,4464630029828544200733),(793,100065357152390),(795,102264380407942),(796,927821796849270862),(797,842260551895662682),(798,1008886590141939808),(805,1657386792259280913),(867,1094477526137757862),(868,1026934526239301767),(871,3383655),(872,36574286196931022402813969),(876,299615645461932312132019552281),(880,127007486197902),(882,71939498959765728715653262),(889,100615985512590),(890,1071983718195601507),(892,36574175489444981240283174),(893,72846267160992591470190726),(894,8781695141208057634991),(895,15772377295),(896,1589837196633538620),(898,100066229608526),(901,3514721),(902,3383643),(904,842273746773524627),(905,932356186829086879),(907,1040432131183337622),(908,16779108527),(909,3416445),(910,136905573728409),(912,8781438402490166108299),(914,788217906391629963),(916,120411019985043),(917,824241204979908742),(918,788217356300238987),(919,842269348257251467),(920,842273196547989638),(922,932341340804694166),(923,3383631),(924,2892111),(925,1121529912375042229),(927,8781492448434473517195),(928,11678220349),(929,1089999763288154211),(930,137455262802130),(932,35063091983885842455773222),(936,842274297670213779),(937,3481969),(938,9224444022772263788717),(939,131957301846188),(941,34156139369260888915304480),(942,136350046003315),(944,1670901989993283640),(945,1085464278964977830),(948,1666398390298755122),(949,12987016787981905403921),(950,9224362949183414952095),(951,9224444022773874122891),(952,1071960626908471438),(953,1071952929991499918),(954,9224475521579966939290),(955,1711434386572542012),(956,8080511661237051932806),(958,1711429987989159996),(961,936862535503962271),(967,1121515066820534441),(968,8781708639361280622731),(969,8486326530506415587462),(970,133605159788691),(971,73450729886136376067539078),(973,720663361889640587),(976,136905573728361),(977,8966176068551893532811),(978,8966194082950403145882),(979,1126033512271143066),(980,1589832797848731696),(982,1126020317460406426),(983,1094498968359362743),(986,16309403835),(990,1071971074416271499),(993,716156463458951310),(994,9224471048769685119159),(995,1089990971155439762),(996,1126002722589589565),(999,16309403883),(1000,102816015409291),(1001,824246703410593939),(1003,134706416525492),(1004,9187568547375093317812),(1006,4280081522647009329181),(1007,8892402596457995182222),(1008,8892402596458196713614),(1009,100066229674122),(1011,1013412731167154318),(1012,8781587041620982096031),(1014,14093590599),(1015,1126003273486385299),(1018,4169446096401391386641),(1019,14094090329),(1020,103915862761628),(1021,8929206032405955264658),(1022,8929206030203710750855),(1023,1035943376841785487),(1024,1035943376841785478),(1025,1040432681274695830),(1026,8781438389294415822982),(1030,1612398074918617126),(1031,1089990969879871634),(1036,828762947891486858),(1039,9224218816400468467851),(1040,75566645222872955261149354),(1041,5071191717198030861913505083490462),(1042,36574286124867380446691360),(1043,98967590600862),(1044,34156102417216048050872334)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872410,get4 s1872410 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872410 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x186a07bc2b703a9 0x5dc29580f50616 0x17cc2da870d01ee 0x34c1a0809709ea) (w 0x1ebc138827b037e 0x185410083a30f4a 0x189422983e709f6 0x656235862708e2)) (q (w 0x9bc04f80d301f9 0xb1c0fa8521005e 0x126c0f281e70066 0x16042ce8285086a) (w 0x16d4091850f0a3e 0x9ec27a85f30b82 0x185430f860d04e2 0x114c00a85e7046e))) (q (q (w 0x1742e4402f8362 0xebc3a9852b0342 0x126c0a481d50b3e 0x9b43f781f5044a) (w 0x18a43a1802f04d2 0x189c27d8615032a 0x188c238862508d6 0x184423b861908ea)) (q (w 0x79c1f2402f8106 0x14ac02e85c9025a 0x5240ea83af00a2 0x9a413687ef044a) (w 0x542f382370c2a 0x1894235862709f6 0x184423b861908e2 0x187417380288067)))) (q (q (q (w 0xdec28483bd0a9a 0x89c26e84190836 0x185c310822501fe 0x188c308861f0c1a) (w 0x48c0d8862708a6 0x100202ec0150bce 0x3cc2954083876a 0x20c30d809f81ea)) (q (w 0x9bc07b80d302ee 0x9ec0df85f300ba 0x12e425d803304e2 0xbc25987c50c52) (w 0x334063853f104e 0x189c31286230c32 0x11c41f3847508ee 0x8dc30a84fb08d6))) (q (q (w 0x3cc30d402f8c22 0x34c01c80830a56 0x15c408640338c2a 0x1d0c30d83b50596) (w 0xcc13784e909de 0x185413d85f304e2 0x3cc13740338866 0x1724158861b09de)) (q (w 0xcc30c833900c2 0x9ec2f986110332 0x2b41f440338c2a 0x13b43aa84470586) (w 0x6fc0eb8179038a 0x41202ec6150332 0x1c2c1e6861d0662 0xffc1da857f0aae))))) (q (q (q (q (w 0x13a427787430c36 0xb5420a831709fa 0x18940198627091e 0x5e4112862300ba) (w 0x14400d812302d2 0x7143b885f303ae 0x209c0cc827b037e 0x179c11b86150436)) (q (w 0xce0178611002a 0x99c29580e30099 0x89401a807d05f6 0x124c0ec81c702ee) (w 0x6640b080a10ec6 0xac42e4404d8c2a 0x38c15685f300c2 0x8dc0e580390a56))) (q (q (w 0x13bc30d84ed0c4a 0x394295405d8c2a 0x172415885f301c6 0x99c02e81d903d2) (w 0x8dc0bb82250452 0x6640b08033005e 0x186c27686250c22 0x1c202ec61509de)) (q (w 0x1740eb81df03d2 0x5ac017804d0c4e 0x18440cc83a309da 0x6ca026c6150066) (w 0x100c21b82eb055e 0x160408083a107fe 0x16d428f870d0d9e 0x9cc1da84f90b82)))) (q (q (q (w 0x14ac07185f30246 0x89413380d30072 0x75c0ec816902ee 0x1d0c02684510382) (w 0x542f3861f0c46 0x18440cc83a3005e 0x186c27686250066 0xdba026c61509de)) (q (w 0x17630a809309ae 0x7a411280710c4d 0x9a40ef83ed0382 0x1741f4804d1046) (w 0x5840cc82550746 0xbc30880150c2a 0xa4c295404d8066 0x72402ec235011e))) (q (q (w 0x85c1d28629010e 0x184430a81a50346 0x1c40bc805c80e3 0x1854134826b0346) (w 0xe40dd40718c22 0x2ec29581a304ce 0x5e411a84130042 0x1c84133407d8c2a)) (q (w 0x8a405d852b0346 0x2032041c2930c2a 0x20c11a837902d2 0x1b3c2ce84990682) (w 0x13a427687430c52 0xd043a440938c2a 0x8d41ba829702d2 0x13441bd808306ee)))))) (q (q (q (q (q (w 0x188c3a180930b4a 0x18a40b5875d00fa 0x18ac03884ed09d2 0x1341488827048e) (w 0x1854310802f0066 0x18a2017c611046e 0x61c0eb8193010e 0xce0178611031a)) (q (w 0x61c30a805d04d5 0xbc308803309f6 0x8dc30a81a305ee 0x11d4311841708e2) (w 0x11ac313824b0c56 0x14fc01786110066 0x11c427d82370c2a 0x92c23a862307ce))) (q (q (w 0x1844019846b0c4e 0x14fc30a404d805e 0xf9c23884fb046e 0x189c12584750c46) (w 0xbc308803308d6 0x17614981bc8067 0xcc0d18257046a 0xbc0c38611009a)) (q (w 0xbd2017c6130c2a 0x7e43ec40338036 0xbc30a86c7045e 0x7e4145404d8c26) (w 0xe43b840718402 0xe8c0ca807d84de 0x12cc3eb882709d2 0x1854309836900e2)))) (q (q (q (w 0xdc437286188107 0x17cc095832f0596 0x186c06980e50072 0x13b427782670c4a) (w 0x20c1ca822309f6 0x137c1b480710462 0x5b4295837b0c42 0xe2430e804d0c22)) (q (w 0x13630a802f0c26 0x8ba041c17703b9 0x1f5c038816102e6 0x1341ed84df06d2) (w 0x184c01786150c42 0xf540bb8610809b 0x1d8a038c613005e 0x30c2c540878142))) (q (q (w 0x1724229832308fa 0x11c402c86250e86 0x10b40c781d703aa 0x1b1c15f84150c46) (w 0x189c30a8613005e 0x24c21488268127 0xe1430c808701fe 0x1c4295804d09aa)) (q (w 0xbc11781f90466 0x24e30886150c26 0xe4c15c84610925 0x9d401540298052) (w 0x15fc38580290c3a 0x65c3a1861907fe 0xa442e480a1014e 0x8c4143820103f2))))) (q (q (q (q (w 0x184c01786150c42 0x186a014c46b06f6 0x9ec27785f300b6 0x9bc02886190b92) (w 0x65c03f862504ce 0x28405385ad03b2 0x184c0178615104e 0xedc1ae402b88d6)) (q (w 0x9d42f984ed09de 0x183c02c83c904de 0x1874309861503b2 0x2b607283c880ff) (w 0x1b3c1ff84850139 0x17cc1db83cb0ace 0x1fc0f88275015a 0xdec30a861d0056))) (q (q (w 0x188c014822b08d6 0x135401780c902f2 0x14ac0b4818b0c22 0x184c026841500e2) (w 0x186a014c3890126 0xb5427484ef02de 0x108c30a826704de 0x1341158086809b)) (q (w 0x11ac41380a10b5a 0xa430984e109c6 0x1ef4155404d805e 0x13bc13382b908c6) (w 0xe5411184c7098a 0x11ac30a862103f2 0x138c211842b09c2 0x14ac309802f0052)))) (q (q (q (w 0x1d0c2cd83fe80e3 0x24e0fa82010c52 0x13405381690462 0x18540388827010e) (w 0x188c27084b3082a 0xbc01484e30846 0x5a4049404d8c26 0x209c043802b014e)) (q (w 0xae309802f0c2a 0xf04020803705fd 0x99c14a848b090e 0x131c03f80ad09de) (w 0xac0fc83950446 0x1884295804d0c3a 0x10ac20a846b0c2a 0x108c31184e10966))) (q (q (w 0x184c017802909c6 0xac01980828057 0xae309802f08d6 0x75418e814903b9) (w 0xbc30a803302ee 0x65414540378c26 0x12cc1ca828f104e 0x11d427184e1085a)) (q (w 0x184c017861509f6 0x1c603e8268809b 0x18642e481df1051 0x14419c8059041e) (w 0xa3c21681bb02f2 0x13a4277828b0c36 0x14ac313861509fa 0xa4015804d006e))))))) (q (q (q (q (q (q (w 0xbc053862502c2 0xbc01484e30c26 0xde017802909c2 0x962026c02f09c1) (w 0x1314277819106ae 0x5e40268395098e 0xac01b8827063a 0x184c01786150c42)) (q (w 0x1e3c0eb402b8052 0x184c0b6802f0052 0x74c27140378056 0x1b1c01b847508ee) (w 0x1854015815d02da 0x18440148613005e 0xae0ff83d68053 0x184c01786150052))) (q (q (w 0x7fc01783d68053 0x1dda01bc6150c26 0x1842026c3b508be 0x184c30a80e507ba) (w 0x1fe00c83f080fb 0x9f41cf84510a21 0x12ac25682170682 0x90409182848107)) (q (w 0x17041c1850f0bce 0xe5404186290eee 0x1c4307882703be 0xa431583b50432) (w 0x1f42f980d304e2 0x14ac07a861b0082 0x9bc01b8231003e 0x18440bc816d0c2a)))) (q (q (q (w 0x1c60178613045e 0x172203ec471089d 0x77c0f381d500b2 0x114c1e886248107) (w 0x1724191810b08a2 0x1864041803d00b2 0x14aa041c0370672 0x9c401780830066)) (q (w 0xa410086290eba 0x1c40fc80870c4e 0x20e01b86150c26 0x77c31284530765) (w 0x6ec0ea807b0c46 0x18ac04386270106 0x18a43ae81f903ea 0x185430980710402))) (q (q (w 0xaa431340838052 0x167c2be83ff082e 0x29c0e287430936 0x5b40bc82910c46) (w 0x18843ae808302d2 0xdc014862b005e 0x1c4100862903ea 0x1c630886150c26)) (q (w 0x20e25a841703d5 0xc9412083830bcd 0xbc309822f02d2 0x10ea049c6150c56) (w 0xe6c22b8523028a 0x1c6c3bb84f505d2 0x2761a184b50b06 0x15ec26887ed0805))))) (q (q (q (q (w 0x179c120809d0b4e 0x187c30b83410706 0x5a4277861b0c4a 0x12d40178613045e) (w 0x13b427487430c52 0x9e41f6409d8c2a 0xed422885f305e6 0x16742da877709ea)) (q (w 0x24c20e809d0932 0x188c3a180830c4e 0x14ac016861102f2 0x186c0b4801f096a) (w 0x8bc11886250c52 0x13b427484ef04b6 0x1854310827100e2 0xa43158613005e))) (q (q (w 0x64116401f806e 0x5dc04381dd03f2 0x11ac309802f0c2a 0x13430d40718c22) (w 0x17cc27780d304e6 0x7e4056826904ce 0xe8c31480290c56 0x14ac30a8613003e)) (q (w 0x5a026c03700e2 0x99c201822b052e 0x21c307882102d2 0x7c30986150142) (w 0x20e01b861108d6 0x17cc02682730139 0x18540fc80ad04d2 0xb420e801f0c26)))) (q (q (q (w 0x105c31380710a56 0xb601b80290c56 0x99c04181f50b35 0x28430783610e86) (w 0x1844235802d009b 0xa431584170c4e 0x7c1d18629006e 0x132016c6150c26)) (q (w 0x7c1d18629006e 0x184423586150c26 0x1c60498268809b 0x184c30a804d03f2) (w 0x136016801f0052 0x185400f802900e1 0x114c14083b280e3 0x18ac276862505ee))) (q (q (w 0x7c1d186290052 0x1c40fa86150c26 0x20e016804d0c4e 0x5b4295803303b9) (w 0x11c403e82910082 0x184c0178621014e 0x7c30a826d006e 0x141c0a140418c22)) (q (w 0xffc10384550026 0x8ec11f857d0766 0x126c0e1859f0502 0x20c02086250e86) (w 0x134313807103ea 0x18341fd83e9005a 0x18a4014862b0c3e 0x1854309801f0746)))))) (q (q (q (q (q (w 0x6ec03f88028027 0x184401b8613005e 0x7c009862304da 0x63c181402d8c2a) (w 0x18440bc86fd03ae 0xa423d802d09f6 0xe8c0b580130c46 0xb630a8613003e)) (q (w 0x5e404381f9045d 0x184c01786150c22 0x189c131802c806f 0x18540098623006e) (w 0x7c1d186290eba 0x4e30986150052 0xbc0ff805d0461 0x4c30a81a30c26))) (q (q (w 0x14ac0bb83d4803f 0x68c309802f003e 0x4e00986150c22 0x8c411981750521) (w 0xa62cc8776803f 0x138a016c7010795 0x1dd43e2402f8fae 0x1c0a6403789d2)) (q (w 0x51c1d3400d801a 0x10f2020c34f0f5a 0xcd4248404d86d2 0x1c610084ac80bb) (w 0x6aa03ec05f0fbd 0xf4395407f88de 0x21e0d381d88107 0xc42049c0dd0f35)))) (q (q (q (w 0x4943ee409d85b2 0x29e1d884f68143 0x19da056c06d03b9 0x177a061c6730846) (w 0x31e2b485d3063e 0x3261db81670ed5 0x17b2066c1e903b1 0x8f40a940e38842)) (q (w 0x7b40b681da81cb 0x36005800c81e7 0x46207ac14b045d 0x3d207bc31f0f52) (w 0x62411940f5829e 0x140428c80d881fb 0x4cc2e340898112 0x2a429540d98256))) (q (q (w 0x34607e80d08153 0x3207ec1c5088d 0x2341c1400d836e 0x4c42f3408d816a) (w 0x17bc1be869081ff 0xde401188008203 0x38434041058466 0xe0c252837481c3)) (q (w 0x5f440c410b816a 0x2f42fa410d81ea 0x4b6019872a824b 0xd3c07787450081) (w 0x30416f404189ce 0x1c627480708287 0x1f20a2c4e90f89 0x11a402e407d88d6))))) (q (q (q (q (w 0x2b623b80ac80bb 0xda049c1370125 0x13a41d2403783f2 0x52623b8346828f) (w 0x1fa2022c1210089 0xc84182412188ee 0x3c40d78250829f 0x1fea0aec0c10222)) (q (w 0xf0a00ec2c1003a 0x6b40824167882e 0xc24096416f8462 0x30408b811b0072) (w 0x1a041da85fa825b 0x17440b3868282e7 0x2820b3c68d0d12 0x195c2f585f7096a))) (q (q (w 0x11c43e740a18cc6 0x1a441c08682830f 0x5dc03182508317 0x40ff8233065a) (w 0xff20c7c0c10286 0x12d420b837d064e 0x1a242f786830ba2 0x13425741918d1e)) (q (w 0x18e420b875a809b 0x14d429885450c7a 0x6560bb81b48327 0x4b20d0c3b707a5) (w 0x114c0c941a58002 0x5b60b6820e8327 0x21a0d5c20307ad 0x2ec394405980b2)))) (q (q (q (w 0xf1c1208026810f 0x1d0405040278bd6 0x18441e380270126 0x6240bf40278a6e) (w 0x3e099800e8127 0x17ba050c1310bd1 0x73c1ca41898262 0x2cc0a382bd0d8e)) (q (w 0x2ce274820107ce 0x1e8c10b80370579 0x1a0201bc20109d2 0x19fc1d88477061a) (w 0x1b6420b831f0316 0x1a3434485ef0482 0x9a0c5c3c70c9e 0x18441be814303fe))) (q (q (w 0x63c00940278bd6 0x1e4a013c027035b 0x184205dc1ff0176 0x80405987930182) (w 0x692013c0270f6a 0x68400985fb026e 0x1a3c08081890322 0x1a34342867d0c6a)) (q (w 0x7043ab4191878e 0x19c0ec80a50622 0x68623881a705b6 0x64408081890315) (w 0x3243314027804e 0x196431686510cc2 0x45409a85cd0bee 0x32630880ed022e)))))))) (q (q (q (q (q (q (q (w 0x324080c25d0a6d 0x32630880af002a 0x456057806304c9 0x4540a481930a8d) (w 0xf1400a87510026 0x4540094189878e 0x543a881890a6a 0x46a08ac0270192)) (q (w 0x3e08f80af001e 0x45400a87510026 0x28a064c0270192 0x3440678135048a) (w 0x8cc0fc817f0126 0xdec00a87510462 0x3240d68611015e 0x2d439540a3804e))) (q (q (w 0x5440a380f48193 0x2cc05a8796819f 0x28e01380a30f6a 0x17c3e140b38c9e) (w 0x176c1bd820a81a3 0x3442e881e70da2 0x1a3c25a8013015e 0x45600a868d0d12)) (q (w 0x29e1d882ef014d 0x28c01381150165 0x17440f381668167 0x2bc18780d1001e) (w 0x193c00a868d0026 0x2cc0518027078e 0x1be406880c6822b 0x13f40b4801308ee)))) (q (q (q (w 0x61c08582330d16 0x193c00a868d0d12 0xdec05a8377052e 0x9c05180b3022a) (w 0x7fc1b58710804f 0x2ce10081428147 0x14ac08b80af0151 0x2d42f440a98bd2)) (q (w 0x3ac12440b5811e 0x37405785e4818f 0x3ae23b831481a3 0x952064c0c90bd1) (w 0x3d40aa8159018a 0x4c405440c98192 0x3e00780a08153 0x18aa050c0270cc9))) (q (q (w 0x2860508027031e 0x1cd207ac2b30555 0x28434840b7816e 0x11c402c4027804e) (w 0x28609a831280b3 0xd5c147835f05d9 0x1943cb87ff0217 0x2437983530182)) (q (w 0x2ec06441158026 0x4560d68115026b 0x193c0a3c3530025 0x42e085880082a3) (w 0x19c18884890891 0x19e0d3846b05b6 0x193a0a8c11502a1 0x7bc0b64115822a))))) (q (q (q (q (w 0x56613f882482ab 0x1a3c25a83b1014e 0x4c05b82e4814f 0x2de08a81510192) (w 0x126408ac2410ec1 0x60c05083410bd6 0x1f7425085f7075a 0x197c32e83df096a)) (q (w 0x1f220a8c0130cc6 0x1bcc09a81510076 0x2dc2778013031e 0x2320a8c027072e) (w 0xf6411983490126 0x17ac00080c10142 0xdf405b837b0c22 0x193c046c1ad02a2))) (q (q (w 0x12d40ac802c8127 0x126408a85ee805b 0xe9c2fd83410142 0xf7c01683ad076e) (w 0x1a3c3458013096a 0xb5c17241158d12 0xb41d683a905ba 0x45608a868f0026)) (q (w 0x167424d81f50285 0x17bc12084d10b4a 0xf7c1db85fb0142 0x1a2c00984b5005a) (w 0x45427586890d1e 0x322016c0b7011a 0xb41bd8087028e 0x33a016c0b70126)))) (q (q (q (w 0x139c3d34037806e 0x1c2043c0b7005a 0xdc135835507d6 0x193c01bc4e70402) (w 0x1c605b802d010e 0xc3c256836d0879 0x51c31b408d8406 0xdc00984e7011a)) (q (w 0x21c03880b7069e 0x1f4409a402d805a 0x4a01bc64f005a 0x4a038c02d01da) (w 0xb403880c901d2 0x21e053868080e3 0xdc03884f10251 0x3c404f4037804e))) (q (q (w 0x236077801280e3 0x234049c7790025 0xde016803700e2 0x13b43b783c50269) (w 0xfa401b802708ca 0x21e0438071805a 0x4c03380c10215 0x1c400483e90c9e)) (q (w 0x322033c027006e 0xdf405a87f7012e 0x19e0168067010e 0xfa4275876f0125) (w 0xdc232807100ce 0x31a01bc02d004e 0xe5415e406781de 0x51404b80c9007e)))))) (q (q (q (q (q (w 0xb410084e90f5e 0x193c038c217006e 0x1240fe8142810f 0xfc0aa85ad0026) (w 0x21c235802d0192 0xfe0388027006e 0x25c3ca804d07ad 0xdc016803f012a)) (q (w 0x152c013402d842e 0x17aa016c037005a 0x184408b80af0262 0x4c42e24037823e) (w 0x47c057879b0266 0x47c3e981170152 0xde01b802c807f 0x46c095813101a1))) (q (q (w 0x1caa01cc11f0072 0x184401c80c1091a 0x4a01bc02d006e 0x36201fc02d007e) (w 0x23c06d811b00be 0x3e08f8039001e 0x21201cc2fd0a55 0x2ac37d80cb00c2)) (q (w 0xf5c1bc83751002 0xfdc02e404983e2 0x200402482350512 0x23c04b81f106f2) (w 0x9d40f88039012a 0xf1c01f800f01fe 0xdc235802d023e 0xec379400f804e)))) (q (q (q (w 0x3c348402d80ea 0xde13985fa801f 0x7201cc0050ff9 0xa43b4401d800a) (w 0xea41a880828053 0x3040338801023a 0xfe120862e8077 0x1fd2024c0650f21)) (q (w 0x264137404d84e6 0xfe414b86f480bb 0x16043a98103086a 0xc7c2da85bd0e6e) (w 0x186165877d08a6 0x132038c1f103b5 0x14c04440758646 0xc141ce81570062))) (q (q (w 0xf342b387370e1a 0xa62018c2cb0642 0x14e1ba83770682 0xbe18d8423005d) (w 0x1382041c479095d 0x6400e40858712 0x7610f824e8033 0xa9c131816b0825)) (q (w 0x21e239829f02fa 0xd92044c46b0fc1 0x8e4072408d81ce 0x24e1ad8220811f) (w 0x22204bc0d70741 0x13b4281408980c6 0x2417e409f81da 0x2a6078853c814f))))) (q (q (q (q (w 0xf32055c3db02b9 0xb8c07540b58642 0xf3439c814e816f 0x5ec13240c78642) (w 0x32e027811c8193 0x8c05b40c98192 0x2de23b84b1009e 0x8ca067c17704c9)) (q (w 0x2ae05f80e90156 0x144a05fc1a500d5 0x34610a87f902b6 0x1e00580070679) (w 0x332005c0650139 0x1b405b409d833a 0x137400e84e280db 0x2de0358666803b))) (q (q (w 0x33605b813d0025 0x3660ee87730301 0x9cc142823d0089 0x5dc01340e5876a) (w 0x4a013c8030466 0x10c28940e78182 0x1b84151828d0916 0xc060824d087e)) (q (w 0x6a440f404380c6 0x19423b873e81d7 0x13841b1835680cb 0x20c39d40ff8f8e) (w 0x20e12381fd098a 0x40e01081a3059d 0x76c0cb809b0295 0x1bca04dc47700de)))) (q (q (q (w 0x50c32781ff094e 0x14dc0598038822b 0x3c407480ed0b96 0xe6009864f0c9a) (w 0x194c01c81150c99 0x10c16840398026 0xa8438980810536 0x26c0d18103049a)) (q (w 0x1cc439a80b90c66 0x2dc38286710d92 0xf1c25884e902d6 0xe423b84fd09de) (w 0x10e33380130cd6 0x1cd4397806d0e61 0x1b623b84fd09de 0x456133877103e5))) (q (q (w 0xc5c198804d0ced 0xcec08182768257 0x17e41da812b0242 0x19bc09f81390b9e) (w 0x13bc336806d0086 0x11dc25884fd0cea 0x199c33580b70e0a 0x50a021c0390026)) (q (w 0x2de07c806d812a 0x30439a87bd031e 0x3e607d84770732 0x5dc056825f0469) (w 0x1a02081c7350c76 0x1ef408184c9032a 0x40e23b806f0e6a 0x10cc07c812b8182))))))) (q (q (q (q (q (q (w 0x1a9c005833281f3 0x2e23b806f0206 0x1cd403d81770c75 0x12403f83330d02) (w 0x2e23b806f0016 0x2dc03dc0cf00f5 0x1bc02483330e6a 0x1fe1cc80fb08ee)) (q (w 0x147c02281e301c9 0x20142b180110a1e 0x34c07485f10742 0x30439787350baa) (w 0x1a2c35a86430d2a 0x11dc037812700fe 0x2c3c182c304e6 0xccc03d400b81f2))) (q (q (w 0x2c2ee85d10092 0x2e23b806f01f2 0x460fb81790341 0x21c38b80950299) (w 0x12639a806f0376 0x1241f4829d016d 0x1cd403d81870022 0xcc4194806f0182)) (q (w 0x1cd403688048023 0x12603784770666 0x97c0f9818d0689 0x2b40ed84c90332) (w 0x11dc199873502ee 0x1a32024c04900de 0x1362e8868b009a 0x1943b9822b0229)))) (q (q (q (w 0x1cbc04d80ed0346 0x124004804d00cb 0x2c18b83310022 0x11dc009806f0086) (w 0x192005c0fb0072 0x26004847700de 0xcc4004834d02e5 0x4ac00980430072)) (q (w 0x2601c80130086 0xccc02483310205 0x4c03780430012 0x5ca004c03908ee) (w 0x24060807b0dfe 0x1bc021800b076a 0x2607d80390026 0x13a005c0e70085))) (q (q (w 0x1cbc074853902ee 0x1cd408d81390bf6 0x4c03780090016 0x2601c804308ee) (w 0xe3c1c8832b004d 0x1c341cf834106ea 0x50418b83cd0ace 0x3743de868101c2)) (q (w 0x422e814900ce 0x34c23b86870d06 0x1bc08d811f0e6a 0x5412f83448023) (w 0x20140a08177015a 0x4439780e901be 0x10c00587350236 0xe423b801300de))))) (q (q (q (q (w 0x2043de40098012 0x52a005c477014e 0x2012008c17700da 0x4423b82a50756) (w 0x204090806f0e6a 0x1cd4037811b0016 0x440ed40278182 0x1cd408d800b004e)) (q (w 0x1bc23b80090182 0x2602180390026 0x10c004818f0cfd 0x552004c0130072) (w 0x13bc3b6400b88d6 0x9e27680ea8023 0x22201cc0050175 0x16c00440438336))) (q (q (w 0x13600280a28093 0x232027c0c70011 0x16bc004405b89de 0xb6076802c80cb) (w 0x14ca033c12301c9 0x584017406d89de 0x1be055812c805f 0x18203dc0e902b9)) (q (w 0x90434840618762 0x61417c407f8bde 0x21e12086d88103 0x1e5a044c1370249) (w 0x4009408d87b6 0x25619184a28003 0x112012c0250ce9 0xed4139806703c6)))) (q (q (q (w 0x1600282c4808b 0x1992033c0e30c5d 0xfe2fb85eb007e 0x19e432684e90e31) (w 0x2cc331409b8cce 0x41a540a38c9e 0x36109800c8157 0x4c04d80ab0145)) (q (w 0x6a407e82908137 0x5f4080809f004e 0x9e276865b02ea 0xdec1c4838b007d) (w 0xb2c03280530cae 0x47c2fb83b50012 0xfe3278013017e 0xfc32f846d004d))) (q (q (w 0x94402880570b9a 0x304015823302fa 0x4c055864f0002 0x102c40740278136) (w 0x4060802b0466 0x9c00983990c9e 0x4c055809b092e 0xe24033867a804f)) (q (w 0x19bc066805306f6 0x14402f85cf00ca 0x17e41da811f0136 0x19341e286750596) (w 0x9c009866700d6 0x193423a80c90012 0xfe01380130cce 0x77401081a30371)))))) (q (q (q (q (q (w 0x1da010c4750826 0x72032c67b01c6 0x19ba00ec40d06e2 0x30c1b980610712) (w 0x19407f801d080e 0x2c4319826103be 0xfec1cc80010172 0x9cc1da8475023e)) (q (w 0x5c40bd86750bf2 0x5ac01f81130042 0x26c24b806b078a 0x193400980090cce) (w 0xc433a401d804e 0x19bc2e783c50762 0x19a408f8139026e 0x1ac32680218c62))) (q (q (w 0x3ec00980090cce 0x98c3274027803a 0x195c02785cc807f 0x47c09c813700a2) (w 0x197c16580bf0de6 0x193c06f8009007e 0x9c00e80130156 0x22c01a85ca807f)) (q (w 0x12c3f380a1022e 0x193c32b80df0272 0xfc1d683b10156 0x76009801d004e) (w 0xcb411a80810019 0x1a2c23881dd03b6 0x4e434183b10062 0x22408d85d1023e)))) (q (q (q (w 0x19f431a80fb0012 0x2f403481770d0e 0x4c06d80dd0c6e 0x343798012801b) (w 0xc603482e4804f 0x241808013004e 0x341a98667003a 0x1aa006c0130cce)) (q (w 0x3407d80090042 0x4c006818f0026 0x32c0118016801b 0x100433b846b0252) (w 0xe641f480730cea 0xed400e80090602 0x34c00685f904e6 0x1ac088873101d2))) (q (q (w 0x19da00bc013035a 0xee409486750802 0x24069801709d2 0x6b42fc8273076a) (w 0x7441024017801a 0x13a408e84fd00aa 0xeec1b340218026 0x1ffc02983410712)) (q (w 0x17c2e780490cde 0x94165811d00a2 0x19e41f480730cea 0xc041cc80170042) (w 0xed4009801d0012 0x1cbc00681ad0bf2 0x34404840178026 0x68c06c84fb04de))))) (q (q (q (q (w 0x4c089810f0006 0x6b400b87e300d6 0x5e006801d0026 0x13c2010c0e70ccd) (w 0x175403f84fd0106 0xcfc2878683050a 0x55c0ef81f10ac6 0x1c1a980d3014e)) (q (w 0xc031800b0086 0x2418080130732 0x10cc01b86870cce 0x5dc172400388d6) (w 0xc0400984c9000f 0xc423584330012 0xc0400980210006 0x5c1cc81730cce))) (q (q (w 0x85c004811f001a 0x1a0a001c01d0866 0x1744385813f0232 0x1a343be80750b7e) (w 0x17ec00980090006 0x5c01b839902e6 0xf8a001c11f001a 0x11411c815301ae)) (q (w 0xcdc142841b08b6 0x79c06a8095008e 0x4f42e885ef0646 0x1c2c08c8683027e) (w 0x143c28f87370ea6 0x17042da85bd0b7e 0x1a1431a80130012 0x54a005c11f0cfa)))) (q (q (q (w 0x106420d854d0982 0x143c04782848043 0x1414010864b0b2e 0x860f3800907c6) (w 0xcdc01082cd012d 0x14742ab8561008e 0x1fa010c0090646 0xa1406a82370f42)) (q (w 0x79c01085410b2a 0x4fc09e85d10bde 0x1a1431a80130012 0x116c22c811f0cfa) (w 0x2c27b84b309f2 0x106c10882428043 0x3540628285082e 0x242e8814103ce))) (q (q (w 0x8e08f86850c6a 0x106420d80930739 0x77c05280f70586 0xb841968059034e) (w 0x8340438691048e 0x4ec07982bb0bde 0x1d4c011805f013a 0x159c2b6850f0e1a)) (q (w 0x1a0c08c831f0ae6 0x13dc228845b0042 0x4c004800b09f2 0x18d4333801d0d12) (w 0x5cc2fd86870cfa 0x47c00680370732 0x5c001868b08e2 0x1c40d380068017))))))))) (q (q (q (q (q (w 0x24180805f00fa 0x4042400788e2 0x1f3c34784b50d22 0x5c001868b08e2) (w 0x5438e40218966 0x12cc1198177001e 0x50400980af002a 0x4c00380210d06)) (q (w 0x1a2c0068667003a 0x5c005868d0006 0x1a0c05a85d0800f 0x3e08f813d0276) (w 0xddc24a82d301e9 0x105400080c10416 0x142c26781df06f6 0x4c348807f050a))) (q (q (w 0x5cc33380090602 0x26407f4015806e 0x40608143020a 0xe643e780090602) (w 0x150c00780150cce 0x16fc2dd850f0e16 0x1a3400384f70b82 0xc34584710016)) (q (w 0x740098009023e 0x5c01b839902e6 0x5c33381a5001a 0xcc08540038026) (w 0x4c1cc811d009a 0x193c32680090602 0xc25f4007892e 0x2c00080068017)))) (q (q (q (w 0x1932003c003003a 0x4c003800b8146 0x403740078006 0x1c07480ed0a6e) (w 0xc327864d0026 0x42c00c86f28007 0x2418080c10072 0x2c24b864f0c9a)) (q (w 0x198c0c78678800f 0xd3c005c68f0026 0x3e2c8800a801b 0xf4200ac4970411) (w 0x125c0b74017892e 0x76020800a8033 0x2a010c49700f5 0x125c08540238356))) (q (q (w 0x9e24b802e804b 0x12005c08d0015 0xc3364005892e 0x63c09780f1005f) (w 0xc4001863a8063 0x74402e80788067 0x924319403589fa 0x4740188034806f)) (q (w 0xba01ac0330172 0x63c01a803989de 0x34201ac031006e 0xc40068011020e) (w 0xd4c00a872500c6 0xd40d1826d04de 0xd41a9802f0066 0xd41a980390066))))) (q (q (q (q (w 0x1cb40a5400d8066 0xc32a4011825e 0xe0018680802b 0x1a1a017c00d0c99) (w 0xbc40848013031e 0xc60b1816502be 0xc402d401f803e 0x76060801c8063)) (q (w 0x1a32019c0ab0025 0x4201ac661035a 0x8cc01b802501de 0x4002801903f6) (w 0x2418080c10286 0x1632786670026 0x4c06080010465 0x7400140118cce))) (q (q (w 0x4c0008023006e 0x440bb8667000a 0x199c01986670c9e 0xa433240038c9e) (w 0x197c03a8035004e 0x17dc1a083ad002e 0x2a42e68271038a 0x13bc016803100da)) (q (w 0x1bcc00a803d00ae 0x4340ad819f0042 0x7c11981f5001e 0x6940a1800d0056) (w 0xc00980090182 0x56c0838214800b 0x14dc0bf803b005a 0x1bcc003801b09de)))) (q (w 0xac119800b0042 0x3040d28143001a 0xc00980090602 0xc0178001000a) (w 0x26 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h31 h32 h55 h59 h61 h62 h95 h96 h97 h107 h111 h123 h126 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have good : Claims4 f s1872410 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1274,(R (R Z2619 u55 55) u59 59),Z3954⟩,⟨Z399,(R u32 (R u31 Z1611 31) 32),(R (R Z2883 u55 55) u64 64),(R Z4055 u29 29)⟩,⟨Z695,Z1958,Z3321,Z695⟩,⟨Z967,(R u107 Z2250 107),Z3801,Z967⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1331 82),Z2665,(R Z3974 u15 15)⟩,⟨(R Z509 u66 66),(R u107 Z1781 107),Z2944,Z4112⟩,⟨Z788,Z2020,Z3488,Z788⟩,⟨Z1058,(R (R Z2300 u47 47) u61 61),Z3840,Z1058⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1413 32),Z2738,Z4006⟩,⟨(R u107 Z557 107),(R u98 Z1840 98),(R u62 Z2984 62),Z4160⟩,⟨(R Z829 u96 96),Z2064,Z3618,(R Z829 u96 96)⟩,⟨(R u82 Z1115 82),(R Z2378 u126 126),Z3879,(R u82 Z1115 82)⟩⟩,⟨⟨Z336,Z1491,Z2795,(R Z4030 u23 23)⟩,⟨Z648,(R Z1901 u97 97),(R (R Z3120 u123 123) u128 128),Z648⟩,⟨(R u82 Z910 82),(R u98 Z2148 98),Z3739,(R u82 Z910 82)⟩,⟨(R u32 Z1197 32),Z2511,Z3915,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1285,Z2632,Z3958⟩,⟨(R u1 Z424 1),(R u34 (R u1 Z1669 1) 34),Z2901,(R Z4059 u29 29)⟩,⟨Z719,(R (R Z1984 u47 47) u55 55),Z3328,Z719⟩,⟨(R u82 Z999 82),(R u107 Z2255 107),Z3823,(R u82 Z999 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1375,Z2682,(R Z3978 u15 15)⟩,⟨Z541,(R u107 Z1792 107),(R Z2959 u123 123),Z4130⟩,⟨Z792,Z2039,Z3500,Z792⟩,⟨Z1069,(R Z2326 u111 111),Z3860,Z1069⟩⟩,⟨⟨(R Z270 u2 2),Z1428,Z2749,Z4011⟩,⟨Z610,Z1860,(R Z3016 u126 126),Z610⟩,⟨(R u18 (R u1 Z840 1) 18),(R u107 Z2091 107),Z3635,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1156,(R (R Z2456 u47 47) u64 64),(R Z3897 u15 15),Z1156⟩⟩,⟨⟨Z343,(R Z1495 u95 95),(R u127 Z2840 127),(R Z4036 u27 27)⟩,⟨Z656,(R u34 Z1910 34),(R u127 Z3163 127),Z656⟩,⟨Z917,(R u98 Z2157 98),Z3759,Z917⟩,⟨Z1211,(R Z2538 u97 97),Z3921,Z1211⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1303 18),(R Z2645 u123 123),(R (R Z3963 u15 15) u23 23)⟩,⟨(R u65 Z446 65),(R u98 Z1739 98),Z2908,(R Z4063 u29 29)⟩,⟨Z752,(R Z2008 u111 111),Z3341,Z752⟩,⟨(R u82 Z1010 82),(R u107 Z2259 107),Z3829,(R u82 Z1010 82)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1390 u95 95) u123 123),Z2699,(R Z3983 u27 27)⟩,⟨(R u107 Z545 107),(R u34 Z1810 34),(R Z2964 u123 123),Z4137⟩,⟨(R u32 Z796 32),Z2045,Z3525,(R u32 Z796 32)⟩,⟨Z1076,(R u62 Z2332 62),Z3866,Z1076⟩⟩,⟨⟨Z300,(R Z1443 u96 96),Z2753,(R Z4020 u23 23)⟩,⟨Z616,Z1882,(R (R Z3094 u59 59) u64 64),Z616⟩,⟨(R u82 (R u65 Z866 65) 82),(R u107 Z2103 107),Z3682,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1171,Z2474,(R Z3902 u29 29),Z1171⟩⟩,⟨⟨Z348,Z1500,(R u127 Z2847 127),(R Z4043 u27 27)⟩,⟨Z660,(R u98 Z1932 98),(R Z3175 u126 126),Z660⟩,⟨Z950,(R u107 Z2205 107),Z3763,Z950⟩,⟨Z1218,(R u34 (R u18 Z2560 18) 34),Z3935,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1323 82),Z2653,(R Z3969 u15 15)⟩,⟨(R u65 Z452 65),Z1752,(R (R Z2933 u59 59) u61 61),Z4105⟩,⟨(R (R Z774 u95 95) u111 111),Z2014,Z3445,(R (R Z774 u95 95) u111 111)⟩,⟨Z1051,Z2276,Z3833,Z1051⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1406 32),(R (R Z2724 u55 55) u61 61),Z3994⟩,⟨(R u107 Z551 107),(R u98 Z1829 98),(R u62 Z2971 62),Z4146⟩,⟨Z807,Z2054,Z3613,Z807⟩,⟨(R u82 Z1107 82),Z2357,Z3875,(R u82 Z1107 82)⟩⟩,⟨⟨Z329,Z1479,(R u62 Z2767 62),(R Z4026 u23 23)⟩,⟨(R (R Z639 u15 15) u29 29),Z1893,Z3113,(R (R Z639 u15 15) u29 29)⟩,⟨(R u82 Z903 82),(R u34 Z2119 34),Z3733,(R u82 Z903 82)⟩,⟨(R Z1179 u95 95),(R (R Z2485 u111 111) u128 128),Z3911,(R Z1179 u95 95)⟩⟩,⟨⟨Z378,Z1532,Z2855,(R Z4047 u27 27)⟩,⟨Z669,(R u98 Z1943 98),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z669⟩,⟨Z961,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3784,Z961⟩,⟨Z1262,(R u98 (R u82 Z2587 82) 98),(R Z3944 u27 27),Z1262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1277,(R (R Z2620 u55 55) u59 59),Z3955⟩,⟨Z402,(R u32 (R u31 Z1614 31) 32),(R (R Z2884 u55 55) u64 64),(R Z4056 u29 29)⟩,⟨Z699,(R (R Z1979 u47 47) u55 55),Z3323,Z699⟩,⟨(R u18 Z981 18),(R u107 Z2252 107),Z3803,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1332 82),Z2678,(R Z3975 u15 15)⟩,⟨(R Z510 u66 66),(R u107 Z1789 107),Z2948,Z4124⟩,⟨(R u32 Z789 32),Z2021,Z3489,(R u32 Z789 32)⟩,⟨Z1063,(R (R Z2302 u47 47) u61 61),Z3854,Z1063⟩⟩,⟨⟨(R u65 Z239 65),(R Z1418 u27 27),Z2739,Z4007⟩,⟨(R u107 Z558 107),Z1852,Z2994,Z4162⟩,⟨(R u18 (R u1 Z833 1) 18),Z2070,Z3619,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1119 82),(R Z2379 u126 126),Z3881,(R u82 Z1119 82)⟩⟩,⟨⟨Z340,Z1492,(R Z2805 u126 126),(R Z4031 u23 23)⟩,⟨Z650,(R Z1903 u97 97),(R (R Z3122 u123 123) u128 128),Z650⟩,⟨(R u82 Z912 82),(R u98 Z2151 98),Z3741,(R u82 Z912 82)⟩,⟨(R u32 Z1199 32),Z2513,Z3916,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1286,Z2636,Z3959⟩,⟨(R u65 Z434 65),(R u34 (R Z1729 u2 2) 34),Z2904,(R Z4060 u29 29)⟩,⟨Z721,Z1990,Z3333,Z721⟩,⟨(R u82 Z1000 82),(R u107 Z2256 107),Z3826,(R u82 Z1000 82)⟩⟩,⟨⟨(R Z193 u66 66),Z1381,Z2690,(R Z3979 u15 15)⟩,⟨(R u107 Z542 107),(R Z1795 u97 97),(R Z2960 u123 123),Z4131⟩,⟨(R u32 Z793 32),Z2040,Z3517,(R u32 Z793 32)⟩,⟨Z1070,(R Z2328 u111 111),Z3861,Z1070⟩⟩,⟨⟨(R Z294 u66 66),Z1429,Z2750,Z4014⟩,⟨Z611,Z1866,(R Z3017 u126 126),Z611⟩,⟨(R u82 (R u65 Z859 65) 82),(R u107 Z2093 107),Z3639,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1161,(R (R Z2458 u47 47) u64 64),Z3899,Z1161⟩⟩,⟨⟨Z344,(R Z1496 u95 95),(R u127 Z2841 127),(R Z4038 u27 27)⟩,⟨Z657,(R u34 Z1912 34),(R u127 Z3164 127),Z657⟩,⟨(R (R Z938 u23 23) u27 27),(R u98 Z2158 98),Z3760,(R (R Z938 u23 23) u27 27)⟩,⟨Z1212,(R Z2539 u97 97),(R Z3922 u23 23),Z1212⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1316 82),(R Z2646 u123 123),(R (R Z3964 u15 15) u27 27)⟩,⟨(R u65 Z447 65),(R u98 Z1742 98),(R Z2909 u128 128),Z4088⟩,⟨Z755,(R Z2009 u111 111),Z3378,Z755⟩,⟨(R u82 Z1011 82),Z2261,Z3830,(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1392 u95 95) u123 123),Z2700,(R Z3984 u27 27)⟩,⟨Z546,(R u98 Z1826 98),Z2965,Z4142⟩,⟨(R u32 Z797 32),Z2046,Z3553,(R u32 Z797 32)⟩,⟨(R u18 Z1082 18),Z2333,Z3868,(R u18 Z1082 18)⟩⟩,⟨⟨Z307,(R Z1445 u96 96),(R u62 Z2755 62),(R Z4022 u23 23)⟩,⟨Z618,Z1886,(R (R Z3096 u59 59) u64 64),Z618⟩,⟨(R u18 (R Z900 u2 2) 18),(R u107 Z2106 107),Z3683,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1174,Z2479,Z3906,Z1174⟩⟩,⟨⟨Z349,(R u62 (R u32 Z1516 32) 62),(R u127 Z2849 127),(R Z4044 u27 27)⟩,⟨Z663,(R u98 Z1936 98),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z663⟩,⟨Z951,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3764,Z951⟩,⟨(R Z1234 u96 96),(R u98 (R u82 Z2577 82) 98),(R Z3940 u15 15),(R Z1234 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1325 82),Z2654,(R Z3971 u15 15)⟩,⟨Z455,Z1765,(R (R Z2934 u59 59) u61 61),Z4107⟩,⟨(R (R Z775 u95 95) u111 111),Z2016,Z3446,(R (R Z775 u95 95) u111 111)⟩,⟨Z1052,Z2281,Z3835,Z1052⟩⟩,⟨⟨(R u65 Z232 65),(R u32 Z1407 32),(R (R Z2726 u55 55) u61 61),Z3998⟩,⟨(R u107 Z554 107),(R u98 Z1836 98),(R u62 Z2972 62),Z4147⟩,⟨Z808,Z2060,Z3614,Z808⟩,⟨(R u82 Z1108 82),Z2362,Z3876,(R u82 Z1108 82)⟩⟩,⟨⟨Z331,Z1480,(R u62 Z2768 62),(R Z4027 u23 23)⟩,⟨Z645,Z1894,Z3117,Z645⟩,⟨(R u82 Z906 82),(R u34 Z2125 34),Z3735,(R u82 Z906 82)⟩,⟨(R Z1180 u95 95),(R (R Z2486 u111 111) u128 128),Z3912,(R Z1180 u95 95)⟩⟩,⟨⟨Z381,Z1534,Z2859,(R Z4048 u27 27)⟩,⟨Z671,(R u98 Z1944 98),(R u127 Z3254 127),Z671⟩,⟨Z962,Z2223,Z3786,Z962⟩,⟨Z1264,Z2594,(R Z3945 u29 29),Z1264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1280,Z2626,Z3956⟩,⟨Z404,(R (R u32 Z1632 32) u64 64),Z2891,(R Z4057 u29 29)⟩,⟨Z701,(R (R Z1982 u47 47) u55 55),Z3325,Z701⟩,⟨(R u82 Z997 82),(R u107 Z2253 107),Z3805,(R u82 Z997 82)⟩⟩,⟨⟨Z139,Z1369,Z2680,(R Z3976 u15 15)⟩,⟨(R Z511 u66 66),(R u107 Z1790 107),Z2957,Z4126⟩,⟨Z790,Z2027,Z3495,Z790⟩,⟨Z1064,(R Z2323 u111 111),Z3858,Z1064⟩⟩,⟨⟨Z249,Z1423,Z2747,Z4008⟩,⟨Z565,Z1854,Z2995,Z4163⟩,⟨(R u18 (R u1 Z836 1) 18),Z2074,Z3620,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1120 82),(R Z2380 u126 126),Z3895,(R u82 Z1120 82)⟩⟩,⟨⟨Z341,Z1493,(R u127 Z2834 127),(R Z4032 u23 23)⟩,⟨Z652,(R Z1904 u97 97),(R u127 Z3161 127),Z652⟩,⟨(R u82 Z914 82),(R u98 Z2152 98),Z3756,(R u82 Z914 82)⟩,⟨(R u32 Z1200 32),Z2525,Z3918,(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1288,(R Z2641 u123 123),(R Z3961 u15 15)⟩,⟨(R u65 Z440 65),(R u98 Z1735 98),(R Z2906 u128 128),(R Z4061 u29 29)⟩,⟨Z722,Z2003,Z3335,Z722⟩,⟨(R u82 Z1007 82),(R u107 Z2257 107),Z3827,(R u82 Z1007 82)⟩⟩,⟨⟨Z194,(R Z1388 u95 95),Z2696,(R Z3981 u23 23)⟩,⟨Z543,(R u34 Z1800 34),(R Z2961 u123 123),Z4134⟩,⟨(R u32 Z794 32),Z2041,Z3521,(R u32 Z794 32)⟩,⟨Z1072,Z2329,Z3862,Z1072⟩⟩,⟨⟨(R Z295 u66 66),Z1430,Z2751,(R (R Z4017 u23 23) u27 27)⟩,⟨Z613,Z1867,(R (R Z3092 u59 59) u64 64),Z613⟩,⟨(R u82 (R u65 Z862 65) 82),(R u107 Z2094 107),Z3641,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1167,(R (R Z2459 u47 47) u64 64),(R Z3900 u23 23),Z1167⟩⟩,⟨⟨Z345,(R Z1497 u95 95),(R u127 Z2843 127),(R Z4040 u27 27)⟩,⟨Z658,(R u34 Z1916 34),(R u127 Z3165 127),Z658⟩,⟨Z948,(R u98 Z2160 98),Z3761,Z948⟩,⟨Z1214,Z2541,(R Z3923 u27 27),Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1319 82),Z2647,(R (R Z3965 u15 15) u29 29)⟩,⟨(R u65 Z449 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2910 u128 128),Z4093⟩,⟨(R Z771 u95 95),(R Z2010 u111 111),Z3385,(R Z771 u95 95)⟩,⟨Z1023,Z2266,Z3831,Z1023⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1393 u95 95) u123 123),(R (R Z2721 u55 55) u61 61),(R Z3985 u29 29)⟩,⟨(R u107 Z548 107),(R u98 Z1827 98),(R u62 Z2966 62),Z4143⟩,⟨Z804,Z2047,Z3561,Z804⟩,⟨(R u18 Z1087 18),(R u62 Z2339 62),Z3873,(R u18 Z1087 18)⟩⟩,⟨⟨(R (R Z321 u15 15) u23 23),(R Z1446 u96 96),Z2757,(R Z4024 u23 23)⟩,⟨Z625,Z1887,Z3111,Z625⟩,⟨(R u82 Z901 82),Z2109,Z3684,(R u82 Z901 82)⟩,⟨(R Z1176 u95 95),(R (R Z2482 u111 111) u128 128),Z3908,(R Z1176 u95 95)⟩⟩,⟨⟨Z353,(R u62 Z1519 62),(R u127 Z2850 127),(R Z4045 u27 27)⟩,⟨Z664,(R u98 Z1937 98),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z664⟩,⟨Z952,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3765,Z952⟩,⟨Z1235,(R u98 (R u82 Z2583 82) 98),Z3942,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1328 82),Z2655,(R Z3972 u15 15)⟩,⟨Z460,(R u107 Z1777 107),(R (R Z2935 u59 59) u61 61),Z4110⟩,⟨(R (R Z776 u95 95) u111 111),Z2017,Z3456,(R (R Z776 u95 95) u111 111)⟩,⟨Z1053,(R (R Z2297 u47 47) u61 61),Z3837,Z1053⟩⟩,⟨⟨(R u65 Z233 65),(R u32 Z1411 32),Z2727,Z4000⟩,⟨Z555,(R u98 Z1837 98),(R u62 Z2977 62),Z4155⟩,⟨Z810,Z2062,Z3616,Z810⟩,⟨(R u82 Z1109 82),Z2364,Z3877,(R u82 Z1109 82)⟩⟩,⟨⟨Z332,Z1483,Z2782,(R Z4028 u23 23)⟩,⟨Z646,Z1898,(R (R Z3118 u123 123) u128 128),Z646⟩,⟨(R u82 Z907 82),(R u34 Z2126 34),Z3737,(R u82 Z907 82)⟩,⟨(R Z1181 u95 95),Z2488,Z3913,(R Z1181 u95 95)⟩⟩,⟨⟨Z383,(R (R Z1552 u96 96) u126 126),(R (R Z2880 u55 55) u64 64),(R Z4051 u29 29)⟩,⟨Z692,(R u98 Z1948 98),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),Z692⟩,⟨Z963,Z2242,Z3789,Z963⟩,⟨Z1265,(R (R Z2615 u55 55) u59 59),Z3951,Z1265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1282,Z2630,Z3957⟩,⟨Z406,(R u34 (R u1 Z1666 1) 34),Z2898,(R Z4058 u29 29)⟩,⟨Z713,(R (R Z1983 u47 47) u55 55),Z3327,Z713⟩,⟨(R u82 Z998 82),(R u107 Z2254 107),Z3808,(R u82 Z998 82)⟩⟩,⟨⟨Z158,Z1370,Z2681,(R Z3977 u15 15)⟩,⟨Z539,Z1791,Z2958,Z4128⟩,⟨(R u32 Z791 32),Z2031,Z3496,(R u32 Z791 32)⟩,⟨Z1065,(R Z2325 u111 111),Z3859,Z1065⟩⟩,⟨⟨Z261,Z1424,Z2748,Z4010⟩,⟨Z597,Z1855,Z3007,Z597⟩,⟨(R u18 (R u1 Z838 1) 18),Z2083,Z3632,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1126,Z2435,Z3896,Z1126⟩⟩,⟨⟨Z342,(R Z1494 u95 95),(R u127 Z2837 127),(R (R Z4034 u27 27) u29 29)⟩,⟨Z654,Z1905,(R u127 Z3162 127),Z654⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2154 98),Z3758,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u32 Z1202 32),(R Z2537 u97 97),(R Z3919 u15 15),(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u18 Z1299 18),(R Z2642 u123 123),(R Z3962 u15 15)⟩,⟨(R u65 Z443 65),(R u98 Z1736 98),(R Z2907 u128 128),(R Z4062 u29 29)⟩,⟨Z751,(R Z2005 u111 111),Z3339,Z751⟩,⟨(R u82 Z1009 82),(R u107 Z2258 107),Z3828,(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1389 u95 95) u123 123),Z2697,(R Z3982 u23 23)⟩,⟨Z544,(R u34 Z1802 34),(R Z2962 u123 123),Z4136⟩,⟨Z795,Z2042,Z3524,Z795⟩,⟨Z1074,Z2330,Z3863,Z1074⟩⟩,⟨⟨(R Z296 u66 66),(R Z1441 u96 96),Z2752,(R (R Z4018 u23 23) u29 29)⟩,⟨Z615,Z1868,(R (R Z3093 u59 59) u64 64),Z615⟩,⟨(R u82 (R u65 Z864 65) 82),(R u107 Z2102 107),Z3680,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1168,(R (R Z2460 u47 47) u64 64),(R Z3901 u27 27),Z1168⟩⟩,⟨⟨Z346,(R Z1499 u95 95),(R u127 Z2846 127),(R Z4041 u27 27)⟩,⟨Z659,(R u34 Z1922 34),(R u127 Z3166 127),Z659⟩,⟨Z949,(R u107 Z2200 107),Z3762,Z949⟩,⟨Z1215,(R u34 (R u18 Z2551 18) 34),(R Z3924 u29 29),Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1322 82),Z2652,(R Z3967 u15 15)⟩,⟨(R u65 Z450 65),Z1746,Z2912,Z4097⟩,⟨(R (R Z773 u95 95) u111 111),Z2011,Z3399,(R (R Z773 u95 95) u111 111)⟩,⟨(R (R Z1044 u23 23) u29 29),Z2275,Z3832,(R (R Z1044 u23 23) u29 29)⟩⟩,⟨⟨(R u65 Z225 65),Z1394,(R (R Z2722 u55 55) u61 61),(R Z3986 u29 29)⟩,⟨Z550,(R u98 Z1828 98),Z2968,Z4144⟩,⟨Z805,Z2051,Z3582,Z805⟩,⟨(R u82 Z1103 82),(R u62 Z2345 62),Z3874,(R u82 Z1103 82)⟩⟩,⟨⟨Z328,Z1478,(R u62 Z2762 62),(R Z4025 u23 23)⟩,⟨Z627,Z1892,Z3112,Z627⟩,⟨(R u82 Z902 82),(R Z2115 u97 97),Z3686,(R u82 Z902 82)⟩,⟨(R Z1177 u95 95),(R (R Z2484 u111 111) u128 128),Z3909,(R Z1177 u95 95)⟩⟩,⟨⟨Z377,(R u62 Z1520 62),(R u127 Z2852 127),(R Z4046 u27 27)⟩,⟨Z666,(R u98 Z1942 98),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z666⟩,⟨Z960,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3774,Z960⟩,⟨(R (R Z1256 u27 27) u29 29),(R u98 (R u82 Z2586 82) 98),(R Z3943 u23 23),(R (R Z1256 u27 27) u29 29)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1329 82),Z2664,(R Z3973 u15 15)⟩,⟨Z471,(R u107 Z1780 107),(R (R Z2938 u59 59) u61 61),Z4111⟩,⟨Z777,Z2019,Z3458,Z777⟩,⟨Z1057,(R (R Z2299 u47 47) u61 61),Z3839,Z1057⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1412 32),Z2730,Z4002⟩,⟨(R u107 Z556 107),(R u98 Z1839 98),(R u62 Z2978 62),Z4159⟩,⟨Z812,Z2063,Z3617,Z812⟩,⟨(R u82 Z1113 82),Z2370,Z3878,(R u82 Z1113 82)⟩⟩,⟨⟨Z334,Z1490,Z2789,(R Z4029 u23 23)⟩,⟨Z647,(R Z1900 u97 97),(R (R Z3119 u123 123) u128 128),Z647⟩,⟨(R u82 Z909 82),(R u98 Z2145 98),Z3738,(R u82 Z909 82)⟩,⟨Z1182,Z2499,Z3914,Z1182⟩⟩,⟨⟨Z388,(R u32 (R u31 Z1607 31) 32),(R (R Z2881 u55 55) u64 64),(R Z4053 u29 29)⟩,⟨Z694,Z1955,Z3317,Z694⟩,⟨Z966,Z2243,Z3791,Z966⟩,⟨Z1273,(R (R Z2616 u55 55) u59 59),Z3952,Z1273⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
