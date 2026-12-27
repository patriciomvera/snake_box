import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2577932 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1080961229026295952) (lf 1035953273856082082) (lf 15033720928)) (node (lf 114908697043081) (lf 1548349) (lf 132506990543024) (lf 15033983072)) (node (lf 6936696433977169445004) (lf 13758980235) (lf 1056887) (lf 6936696433977169445004)) (node (lf 8486285992611741450374) (lf 7986634775) (lf 126453501706256) (lf 8486285992611741450374))) (node (node (lf 10134610055) (lf 8929043885775664726162) (lf 1044962122311188646) (lf 15369355310)) (node (lf 12013756563) (lf 4362592287) (lf 1126033512673722546) (lf 868442)) (node (lf 35736342749209) (lf 14966907023) (lf 8658067569) (lf 35736342749209)) (node (lf 6862972516324592599178) (lf 136903762026649) (lf 15369175064) (lf 6862972516324592599178))) (node (node (lf 11476770955) (lf 4353710854812276670486) (lf 9150666052578913616040) (lf 12214681654)) (node (lf 100615582834823) (lf 1630403) (lf 7986896951) (lf 16108003440)) (node (lf 123156108116120) (lf 14027399313) (lf 3227941) (lf 123156108116120)) (node (lf 1433647) (lf 68725987057755) (lf 15369207836) (lf 1433647))) (node (node (lf 1171471) (lf 1531963) (lf 7584211047) (lf 136351925076026)) (node (lf 32437673631771) (lf 15503794375) (lf 8389615707) (lf 16107143280)) (node (lf 1876137) (lf 116562394103954) (lf 3309941) (lf 1876137)) (node (lf 96218677297294) (lf 6376087583) (lf 1875998) (lf 96218677297294)))) (node (node (node (lf 1597575) (lf 63225878470707) (lf 1876195) (lf 16107462768)) (node (lf 7674566190327676371080) (lf 68723839311931) (lf 67627817787443) (lf 868419)) (node (lf 8117414155484147122316) (lf 15906480331) (lf 1007727) (lf 8117414155484147122316)) (node (lf 11342766217) (lf 531476438579724310) (lf 136349106503696) (lf 11342766217))) (node (node (lf 13355901063) (lf 1482931) (lf 66528037642343) (lf 133052584837166)) (node (lf 10182981059645553156114) (lf 4228309039) (lf 112434676543674628493180980) (lf 1015898)) (node (lf 53330676293663) (lf 122059750949006) (lf 8658034785) (lf 53330676293663)) (node (lf 3288703019) (lf 136903761928345) (lf 133051108442136) (lf 3288703019))) (node (node (lf 13624270987) (lf 100617327796375) (lf 61030076604459) (lf 12214829110)) (node (lf 100065692762246) (lf 11953940565911115726914) (lf 2039929) (lf 1876092)) (node (lf 417827) (lf 132506252353741) (lf 3309875) (lf 417827)) (node (lf 61026049810447) (lf 68725987057693) (lf 133051376877596) (lf 61026049810447))) (node (node (lf 25840603750411) (lf 4501284809600976371738) (lf 7449927727) (lf 15033172032)) (node (lf 50029859659787) (lf 5973352521) (lf 8255332411) (lf 50029859659787)) (node (lf 1026919682631073954) (lf 14564368595) (lf 83572547584016) (lf 1026919682631073954)) (node (lf 62125695688721) (lf 4722803383716721393744) (lf 16241279006) (lf 62125695688721)))) (node (node (node (lf 1335443) (lf 102816485367955) (lf 1892455) (lf 1335420)) (node (lf 7674638256168252833928) (lf 103916399599773) (lf 4501537042520552914994) (lf 16241942642)) (node (lf 3468267126628559273998) (lf 14027432077) (lf 974911) (lf 3468267126628559273998)) (node (lf 1908905) (lf 6510288969) (lf 10939990040) (lf 1908905))) (node (node (lf 92919001391241) (lf 1548469) (lf 132506789404873) (lf 12214337590)) (node (lf 117108525703317) (lf 576496490592567328) (lf 1103514964915290292) (lf 131956428636256)) (node (lf 35736342700049) (lf 62128917192777) (lf 8657838145) (lf 35736342700049)) (node (lf 15906218155) (lf 67626206978075) (lf 10940022812) (lf 15906218155))) (node (node (lf 7453250302387237781643) (lf 12282306713) (lf 4501501008774590709802) (lf 12482986042)) (node (lf 119307817394327) (lf 1679561) (lf 576527280676601944) (lf 136354877866086)) (node (lf 1859747) (lf 123709085524113) (lf 3227973) (lf 1859747)) (node (lf 4058562945234340462606) (lf 123160135106716) (lf 11677319198) (lf 4058562945234340462606))) (node (node (lf 96216999387271) (lf 138001260109995) (lf 4722875450107926216752) (lf 868416)) (node (lf 85772310036618) (lf 15638012103) (lf 16846315707) (lf 85772310036618)) (node (lf 96218610196615) (lf 14832836821) (lf 95667175669776) (lf 96218610196615)) (node (lf 132503030849709) (lf 123709890961617) (lf 12214255651) (lf 132503030849709)))) (node (node (node (lf 9597689991) (lf 133603213631667) (lf 128108608413863) (lf 11677491246)) (node (lf 12013707411) (lf 103915929829532) (lf 1126034063570518226) (lf 1597564)) (node (lf 18144022470673) (lf 14027415751) (lf 4722915986902753198142) (lf 18144022470673)) (node (lf 102816082665643) (lf 8120901657) (lf 10201071640) (lf 102816082665643))) (node (node (lf 900812294652559497) (lf 16443220149) (lf 136905372803273) (lf 123157516910646)) (node (lf 2080579607) (lf 581699) (lf 991351) (lf 15436914790)) (node (lf 123705863938201) (lf 16174948557) (lf 3326211) (lf 123705863938201)) (node (lf 12684992653) (lf 4501428942383386017818) (lf 10469507100) (lf 12684992653))) (node (node (lf 112710479126669) (lf 16711491737) (lf 131957302001868) (lf 126456320278586)) (node (lf 14563942553) (lf 1876173) (lf 136905574121688) (lf 16643981418)) (node (lf 1417379) (lf 1728595) (lf 3244363) (lf 1417379)) (node (lf 96218744414351) (lf 6510338139) (lf 548894) (lf 96218744414351))) (node (node (lf 11745222791) (lf 1126003273486450858) (lf 132506789224625) (lf 1015872)) (node (lf 1286173) (lf 8560262142083443769480) (lf 4722929499901061333052) (lf 1286173)) (node (lf 127005875364007) (lf 16443416725) (lf 13087408144) (lf 127005875364007)) (node (lf 132503030833297) (lf 1013431976446263456) (lf 524323) (lf 132503030833297))))) (node (node (node (node (lf 1138823) (lf 1080961228892078224) (lf 1089996469384528034) (lf 15436374118)) (node (lf 114910844559501) (lf 35738222026805) (lf 132506722107568) (lf 1876163)) (node (lf 8117288054694580748428) (lf 112163810721930) (lf 1056879) (lf 8117288054694580748428)) (node (lf 8486322021408760414342) (lf 531476438982475846) (lf 9664544784) (lf 8486322021408760414342))) (node (node (lf 11208351879) (lf 8929061900174174208146) (lf 127558852591782) (lf 126455514972206)) (node (lf 14161240211) (lf 4228341815) (lf 2007157) (lf 16107044954)) (node (lf 53328528793625) (lf 122059750981830) (lf 8658067553) (lf 53328528793625)) (node (lf 783720904639398026) (lf 136904298930377) (lf 126454038577176) (lf 783720904639398026))) (node (node (lf 13624254603) (lf 12282388647) (lf 61030211084363) (lf 131953610063926)) (node (lf 83573018345606) (lf 1663171) (lf 974951) (lf 16242221170)) (node (lf 123156108116112) (lf 16175079633) (lf 3309861) (lf 123156108116112)) (node (lf 26941189349391) (lf 53332555816989) (lf 126454307012636) (lf 26941189349391))) (node (node (lf 17043571204107) (lf 33539064487963) (lf 7584210991) (lf 12483264570)) (node (lf 50029859676187) (lf 13490512007) (lf 8389615675) (lf 136355683172466)) (node (lf 1482925) (lf 133055068520594) (lf 3252619) (lf 1482925)) (node (lf 1450033) (lf 778271) (lf 15435874334) (lf 1450033)))) (node (node (node (lf 1204363) (lf 92487031319405306755432466) (lf 1908965) (lf 16241680498)) (node (lf 7674638247921714299016) (lf 68723570860061) (lf 64329148424243) (lf 1597546)) (node (lf 8117414157133615890572) (lf 13758980237) (lf 1007711) (lf 8117414157133615890572)) (node (lf 15637749927) (lf 1777753) (lf 9664692240) (lf 15637749927))) (node (node (lf 13356032135) (lf 12685058227) (lf 62129453998121) (lf 136351119769646)) (node (lf 86321931657363) (lf 4228309023) (lf 136905641320661) (lf 15369764960)) (node (lf 35736342732825) (lf 122059348295822) (lf 8658034753) (lf 35736342732825)) (node (lf 11879686315) (lf 1117015867454554312) (lf 136349643374616) (lf 11879686315))) (node (node (lf 11476885643) (lf 100617260679318) (lf 4501501009324950700106) (lf 12482773050)) (node (lf 396334361072549908) (lf 1646787) (lf 4722911483303528562776) (lf 15435907174)) (node (lf 1368227) (lf 123709085556881) (lf 3350935) (lf 1368227)) (node (lf 61026049777679) (lf 123709890928797) (lf 136349911810076) (lf 61026049777679))) (node (node (lf 25840603750407) (lf 103916399648939) (lf 1974385) (lf 827456)) (node (lf 50031738740763) (lf 7047028745) (lf 8255266907) (lf 50031738740763)) (node (lf 1368103) (lf 14832804051) (lf 85771570872336) (lf 1368103)) (node (lf 35737416572945) (lf 4722803383716721393696) (lf 16643981342) (lf 35737416572945)))) (node (node (node (lf 1597587) (lf 133603213615283) (lf 4353927054535982596134) (lf 100067235512366)) (node (lf 1204243) (lf 103916332548268) (lf 4501537041969656250418) (lf 16643981379)) (node (lf 3468267126078467915790) (lf 15906611405) (lf 909407) (lf 3468267126078467915790)) (node (lf 1400875) (lf 8120967257) (lf 95667712540696) (lf 1400875))) (node (node (lf 110511187435657) (lf 1482901) (lf 132506789404841) (lf 12214362166)) (node (lf 954862087519248530) (lf 4722659250934311682080) (lf 1117027413064843444) (lf 133055940280416)) (node (lf 53330676293657) (lf 53331750363153) (lf 3162371) (lf 53330676293657)) (node (lf 12685025453) (lf 4501428942933745877066) (lf 95667980976156) (lf 12685025453))) (node (node (lf 86321394720907) (lf 16711606441) (lf 1941613) (lf 123157785346106)) (node (lf 14563877015) (lf 1745097) (lf 16712114409) (lf 15436054630)) (node (lf 434217) (lf 132505178546321) (lf 3260741) (lf 434217)) (node (lf 97318524510375) (lf 123160135041180) (lf 12214255646) (lf 97318524510375))) (node (node (lf 9731956871) (lf 138001260109979) (lf 4722875450107926020144) (lf 16107044928)) (node (lf 102265051635858) (lf 14564335817) (lf 16846307514) (lf 102265051635858)) (node (lf 127005338443943) (lf 16443449557) (lf 100065222246416) (lf 127005338443943)) (node (lf 97318524493969) (lf 1013431976714764496) (lf 12215148598) (lf 97318524493969)))) (node (node (node (lf 10134560903) (lf 133602945163411) (lf 127008828350631) (lf 13087653934)) (node (lf 10403111059) (lf 4362592315) (lf 1126034063570518194) (lf 15033172058)) (node (lf 35736342749213) (lf 14966988999) (lf 2056415) (lf 35736342749213)) (node (lf 96218878664843) (lf 66526963769369) (lf 13087473688) (lf 96218878664843))) (node (node (lf 5033385995) (lf 1499191) (lf 136905372803241) (lf 12214640694)) (node (lf 3691192343) (lf 614467) (lf 8121147447) (lf 868453)) (node (lf 123705863938193) (lf 14027432081) (lf 3178773) (lf 123705863938193)) (node (lf 15906349229) (lf 1810525) (lf 13087506460) (lf 15906349229))) (node (node (lf 918820095555379338) (lf 100067639099544) (lf 131957302001836) (lf 12483117114)) (node (lf 14563877001) (lf 1876181) (lf 2056315) (lf 1015914)) (node (lf 1482915) (lf 7718264915) (lf 3318163) (lf 1482915)) (node (lf 96768768688294) (lf 794719) (lf 1597470) (lf 96768768688294))) (node (node (lf 783705509597364358) (lf 1126003273486450842) (lf 132506990739664) (lf 737347)) (node (lf 103914654638235) (lf 1663051) (lf 4722929499901061201980) (lf 103914654638235)) (node (lf 127005338427527) (lf 9003002018649834406036) (lf 9664413712) (lf 127005338427527)) (node (lf 132503030800529) (lf 1013430876934635680) (lf 1335360) (lf 132503030800529))))) (node (node (node (node (lf 1204359) (lf 1466419) (lf 860261) (lf 1335402)) (node (lf 114910844690577) (lf 35738222026797) (lf 1085497268139327664) (lf 15435874371)) (node (lf 8117414157133615939732) (lf 14027432139) (lf 1056831) (lf 8117414157133615939732)) (node (lf 11879653543) (lf 531476438982475798) (lf 131951059927056) (lf 11879653543))) (node (node (lf 13355835527) (lf 7852171315) (lf 127008761233574) (lf 11677810734)) (node (lf 14161436819) (lf 4228341807) (lf 68727597867123) (lf 16241279066)) (node (lf 35736342749201) (lf 114362766901390) (lf 8658067521) (lf 35736342749201)) (node (lf 837764100167843978) (lf 123709622395033) (lf 10201415704) (lf 837764100167843978))) (node (node (lf 10403045515) (lf 12282388631) (lf 59930565173323) (lf 133053121708086)) (node (lf 100065759912082) (lf 1728707) (lf 7986798647) (lf 16644874360)) (node (lf 123156108083344) (lf 15101206673) (lf 3244331) (lf 123156108083344)) (node (lf 61026184060971) (lf 68725718605901) (lf 10469851164) (lf 61026184060971))) (node (node (lf 17043571204103) (lf 4501284810151336230938) (lf 7449960551) (lf 1597504)) (node (lf 50031738724379) (lf 15503777927) (lf 8255332459) (lf 16241361010)) (node (lf 1876141) (lf 7852466261) (lf 3187075) (lf 1876141)) (node (lf 35737416622097) (lf 1843423) (lf 868382) (lf 35737416622097)))) (node (node (node (lf 1335435) (lf 102816619602099) (lf 1941733) (lf 16644333688)) (node (lf 7674638256168252850316) (lf 68723839311901) (lf 4501537042520553046098) (lf 16107044931)) (node (lf 3468267126628559306774) (lf 14832771277) (lf 1007679) (lf 3468267126628559306774)) (node (lf 1450153) (lf 6510288981) (lf 85772107743256) (lf 1450153))) (node (node (lf 7305658333200028598407) (lf 12148170901) (lf 108807456308923179341512744) (lf 11677958190)) (node (lf 99516339626131) (lf 4228243487) (lf 136905641320629) (lf 126458870415456)) (node (lf 35736342732817) (lf 1712209) (lf 8657969249) (lf 35736342732817)) (node (lf 12684992683) (lf 1008925627771322520) (lf 10201563160) (lf 12684992683))) (node (node (lf 13624369291) (lf 12282405017) (lf 4501501009324950700074) (lf 12482797626)) (node (lf 396334361072549896) (lf 1679555) (lf 576527280676700264) (lf 131956831289446)) (node (lf 1400995) (lf 132505178579089) (lf 3178821) (lf 1400995)) (node (lf 4058562945784431853582) (lf 123709890863261) (lf 10469998620) (lf 4058562945784431853582))) (node (node (lf 96216999387275) (lf 138001394393259) (lf 62129856716849) (lf 1876032)) (node (lf 102814874558611) (lf 14027399367) (lf 8255266875) (lf 102814874558611)) (node (lf 56628540203047) (lf 16443416787) (lf 9663922192) (lf 56628540203047)) (node (lf 62126769446929) (lf 4722803383716721328160) (lf 1015838) (lf 62126769446929)))) (node (node (node (lf 873787397950750854) (lf 133602810945683) (lf 128108608643271) (lf 102266258800686)) (node (lf 3422724115) (lf 103916332548252) (lf 134706483716275) (lf 16644595832)) (node (lf 1318945) (lf 14832738445) (lf 909375) (lf 1318945)) (node (lf 58827831894059) (lf 6510288921) (lf 100065759117336) (lf 58827831894059))) (node (node (lf 756688309946753158) (lf 2007221) (lf 136904835915977) (lf 13087719478)) (node (lf 1237015) (lf 576496490592469024) (lf 8121147507) (lf 136354475212896)) (node (lf 53330676293649) (lf 62128917192721) (lf 3187075) (lf 53330676293649)) (node (lf 11879686285) (lf 4501428942933745877018) (lf 100066027552796) (lf 11879686285))) (node (node (lf 112709673787531) (lf 16711606425) (lf 68727060930667) (lf 12483076154)) (node (lf 10805780629) (lf 1876169) (lf 16712114393) (lf 16107044970)) (node (lf 10773348927599370633250) (lf 132506252353681) (lf 3293509) (lf 10773348927599370633250)) (node (lf 97318524510351) (lf 121510263619740) (lf 12482723870) (lf 97318524510351))) (node (node (lf 11745239183) (lf 138001260044443) (lf 4722875450107657584688) (lf 16241279040)) (node (lf 102265051635850) (lf 15638077641) (lf 68727731888189) (lf 102265051635850)) (node (lf 127005875314855) (lf 14564368533) (lf 102264245534736) (lf 127005875314855)) (node (lf 132503030849705) (lf 1013431976714764448) (lf 12482723875) (lf 132503030849705)))) (node (node (node (lf 11208302727) (lf 133603213598867) (lf 127558852821190) (lf 11677679662)) (node (lf 12013723795) (lf 4362592311) (lf 1126034063570387122) (lf 1876058)) (node (lf 53328528793629) (lf 14027382927) (lf 2048222) (lf 53328528793629)) (node (lf 102815948431499) (lf 136904298930389) (lf 10201284632) (lf 102815948431499))) (node (node (lf 9597722763) (lf 531458844581576726) (lf 8855486620552901755048) (lf 15369420854)) (node (lf 3691241495) (lf 680003) (lf 7986896999) (lf 1876074)) (node (lf 123705863905425) (lf 15101206729) (lf 3277077) (lf 123705863905425)) (node (lf 15906218125) (lf 53332555817045) (lf 10469720092) (lf 15906218125))) (node (node (lf 918828891648401546) (lf 136351657132200) (lf 130307430383788) (lf 131953878499386)) (node (lf 7969714099905612644488) (lf 1026937276964864194) (lf 8389615731) (lf 133057014022256)) (node (lf 1417385) (lf 133604958691475) (lf 3211625) (lf 1417385)) (node (lf 96768768688270) (lf 6510338079) (lf 737310) (lf 96768768688270))) (node (node (lf 114908697059469) (lf 1126003273486385306) (lf 132506990739632) (lf 1597530)) (node (lf 121506840682651) (lf 58829979623499) (lf 4722929499900524331068) (lf 121506840682651)) (node (lf 127005875298439) (lf 7986683987) (lf 123154966773776) (lf 127005875298439)) (node (lf 797232803100295312) (lf 1859683) (lf 1597603) (lf 797232803100295312))))) (node (node (node (node (lf 1335431) (lf 32439284441139) (lf 958565) (lf 16107044899)) (node (lf 6493974569610265067656) (lf 35738222026781) (lf 1990771) (lf 15436636262)) (node (lf 8117414157133615939724) (lf 14832738507) (lf 1007735) (lf 8117414157133615939724)) (node (lf 1384615) (lf 531476438982377494) (lf 133050571571216) (lf 1384615))) (node (node (lf 11208417415) (lf 7852236853) (lf 1908841) (lf 131953073193006)) (node (lf 7748434236364146507923) (lf 4228341791) (lf 112434528969722038816768052) (lf 16643981402)) (node (lf 53328528793617) (lf 122059750981774) (lf 8658034801) (lf 53328528793617)) (node (lf 837765199679471754) (lf 136904298930329) (lf 131951596797976) (lf 837765199679471754))) (node (node (lf 11476787339) (lf 12282290327) (lf 61030076801099) (lf 136351656640566)) (node (lf 100065759912070) (lf 1859779) (lf 974903) (lf 1015909)) (node (lf 352291) (lf 16174948497) (lf 3162419) (lf 352291)) (node (lf 61026184060943) (lf 68725718605853) (lf 131951865233436) (lf 61026184060943))) (node (node (lf 25840603766799) (lf 4501284810151336165402) (lf 7449960495) (lf 737344)) (node (lf 50029859659795) (lf 1035937878814244998) (lf 8255332443) (lf 16644014200)) (node (lf 1876149) (lf 7852433429) (lf 3219847) (lf 1876149)) (node (lf 62126769446959) (lf 1843297) (lf 16107044894) (lf 62126769446959)))) (node (node (node (lf 1597579) (lf 133602945179827) (lf 2007269) (lf 1015843)) (node (lf 7674638256168252850312) (lf 103916399665309) (lf 4501537042520553046066) (lf 16107724912)) (node (lf 3468267126628559306766) (lf 15906513101) (lf 974959) (lf 3468267126628559306766)) (node (lf 15637815465) (lf 5973385241) (lf 10200793112) (lf 15637815465))) (node (node (lf 84122371432583) (lf 16443154611) (lf 136905372803303) (lf 102266795671606)) (node (lf 99516339658901) (lf 576496490592567344) (lf 136905641074869) (lf 15033253984)) (node (lf 53330676293661) (lf 62128917192781) (lf 8657969217) (lf 53330676293661)) (node (lf 11611234445) (lf 1117012018828214424) (lf 10469228572) (lf 11611234445))) (node (node (lf 13624500363) (lf 16711606453) (lf 4501501009324950503466) (lf 13087752250)) (node (lf 10805780631) (lf 1745091) (lf 576527280676700248) (lf 133056342933606)) (node (lf 1466531) (lf 132506252353737) (lf 3195205) (lf 1466531)) (node (lf 4058562945784431820814) (lf 123160135106764) (lf 1335326) (lf 4058562945784431820814))) (node (node (lf 9731956875) (lf 102816351084699) (lf 4722875450107926216784) (lf 15435874368)) (node (lf 102814874558603) (lf 14564270279) (lf 8255135803) (lf 102814874558603)) (node (lf 100617059377319) (lf 14295916693) (lf 10939924496) (lf 100617059377319)) (node (lf 97318524526737) (lf 4722803383716452892704) (lf 11678277678) (lf 97318524526737)))) (node (node (node (lf 2617319431) (lf 102816619585683) (lf 128108608643239) (lf 11677466670)) (node (lf 10403094675) (lf 103916332482716) (lf 138005018599603) (lf 1015875)) (node (lf 18144022470681) (lf 15906480269) (lf 778303) (lf 18144022470681)) (node (lf 90068884478223274941366282) (lf 5973286937) (lf 102264782405656) (lf 90068884478223274941366282))) (node (node (lf 900812294115631238) (lf 12685058197) (lf 136904835915945) (lf 12214550582)) (node (lf 30238650343447) (lf 576496490458251296) (lf 8121147495) (lf 15033401440)) (node (lf 88521223381137) (lf 15101206733) (lf 3293443) (lf 88521223381137)) (node (lf 15906250925) (lf 4501428942933745811482) (lf 102265050841116) (lf 15906250925))) (node (node (lf 95118293082253) (lf 16711590041) (lf 132507057627309) (lf 15369453626)) (node (lf 10805780617) (lf 1745101) (lf 16712016089) (lf 16241279082)) (node (lf 1384611) (lf 8855446076609772716176) (lf 3342661) (lf 1384611)) (node (lf 97318524477583) (lf 1826911) (lf 524318) (lf 97318524477583))) (node (node (lf 11745222795) (lf 846779546229620890) (lf 132507057856689) (lf 16643981376)) (node (lf 102264984453258) (lf 15638143177) (lf 4722929499901061333084) (lf 102264984453258)) (node (lf 100617059360903) (lf 16443482325) (lf 9664200720) (lf 100617059360903)) (node (lf 132503030849681) (lf 1013431976714698912) (lf 12483584058) (lf 132503030849681)))) (node (node (node (lf 13355786375) (lf 6863008549520194945170) (lf 127558852821158) (lf 123156980039726)) (node (lf 14161207443) (lf 4362592303) (lf 1099011914909499570) (lf 15435874394)) (node (lf 18144022437905) (lf 14966988943) (lf 8658067577) (lf 18144022437905)) (node (lf 102816082649227) (lf 123709622493337) (lf 123155503644696) (lf 102816082649227))) (node (node (lf 10403029131) (lf 531458844581478422) (lf 9150634525732254580904) (lf 126456051843126)) (node (lf 100615582834835) (lf 811075) (lf 974963) (lf 16107044965)) (node (lf 88521156264080) (lf 16174948553) (lf 3293461) (lf 88521156264080)) (node (lf 8707709976289488486540) (lf 53332555817037) (lf 123155772080156) (lf 8707709976289488486540))) (node (node (lf 918828892453707914) (lf 136351522816152) (lf 7584211051) (lf 133053390143546)) (node (lf 1269787) (lf 1630279) (lf 8389615723) (lf 136355548954736)) (node (lf 1482921) (lf 133055135768770) (lf 3285391) (lf 1482921)) (node (lf 96768768655502) (lf 778331) (lf 15033171998) (lf 96768768655502))) (node (node (lf 88520417992841) (lf 1126002723126591642) (lf 1085497268139327664) (lf 15033172035)) (node (lf 121508719763613) (lf 12175328511995280900106) (lf 1056891) (lf 121508719763613)) (node (lf 6715398561535624495238) (lf 7986683927) (lf 15369109520) (lf 6715398561535624495238)) (node (lf 1080961229026328720) (lf 63229100089443) (lf 1335386) (lf 1080961229026328720))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x7a60f481ed0c2d 0x7a42b881e70aed 0x188c03a858083d3 0xb72374c46108c6) (w 0xbb419346eb85e6 0x118c31146ed8656 0x11a431346ef8d9a 0xad2377c6ef08c2)) (q (w 0x3ac08646f183ca 0xf6409482a10de7 0x1bd635385eb0cc2 0x1bde03a833b064d) (w 0x184a37cc1ed0569 0xfba37dc29f053a 0x196237ec12907ba 0x146237fc69f01d6))) (q (q (w 0xa84088470189de 0x1c1623085188e07 0x12ec2664707896e 0xcec1a082dc8e13) (w 0xd060f382b48677 0xf6c09480bd0de5 0x18c415585d68de7 0x13ac27686508e17)) (q (w 0x117c23286cc8e1b 0x12e426186d08e1f 0x1c4e075810e8e23 0x12e431547158252) (w 0x12e426386468e2f 0x12dc25d863e8e33 0x191c26286d08e37 0xf742ee471b8e36)))) (q (q (q (w 0xf842ef471d87b2 0x73238ec71d0d36 0x4942be471f832a 0x87400a47218252) (w 0xd141944723829e 0x151e2b285468e4b 0x12ca2b2c289055d 0xd0c23d4727846a)) (q (w 0x1cae0bc841e8e53 0x18c4337872d885e 0x1cbe33b86730c2e 0xfe2398c2a10565) (w 0xa6c15947338686 0x1cde1a783f88e6b 0x4e42ef85310bad 0x1cee1ef85dc8e73))) (q (q (w 0x5239ec5250d6d 0x3bc2ffc67d0bfe 0x5239fc65101da 0x523a0c6110d32) (w 0x522fdc6650bf6 0x52300c6010d02 0x3ca2fbc64f0bee 0xb72079c0f50016)) (q (w 0x81413240f5866e 0x1d1625c86e68e87 0x1d1e14d82a70bad 0x174a3a4c4c70c61) (w 0x17cc00a474b898e 0x131c32445f38c6a 0x1d3e0bc824a8e9b 0x1d4631c83930c8d))))) (q (q (q (q (w 0x13ea3a9c4b90d69 0x1534164475589ba 0x1b2430881688a9b 0x1d5e25c86608c23) (w 0x17aa3acc4b90bd5 0x7823adc5d30976 0x7823aec19f00ee 0x90c00a875f808a)) (q (w 0x66413e82790142 0x1d8e14e85d28ec3 0x9e23b2c40f0935 0x185a3b3c27b0096) (w 0xa7431c47698552 0x12fc33a476b8cd2 0x1dbe1f2851c8edb 0x17b23b8c3db07d9))) (q (q (w 0x147c33b47738a3e 0xd6c2ee47758a4a 0x14a433b47778bd2 0x14ac35a47798cd2) (w 0x108a3bcc7790a62 0x17423bdc1730866 0xb04173477d87c6 0x196c27786a08eff)) (q (w 0xa9c30a470d8e1a 0xa942ea47818ba2 0x1cea152c781055a 0x117c2f2473b87c6) (w 0x5e421147838bce 0x1e1e0bc81e08f0b 0xca419382e7009e 0xd6c34f478980ee)))) (q (q (q (w 0xa2414385cc8f17 0x1e3e26e85188f1b 0x176c2ea875d0029 0x1dde27887768f23) (w 0x13c4333835b0ce9 0x175c14f85d08f27 0xa8415686168f2b 0xb1c21247958f2a)) (q (w 0x6c40ed47978582 0x1e661a181f10902 0x146c0cf875f04f9 0x17bc30d80148ebf) (w 0x17a41ff85e48bdf 0x102420784988f37 0x1e7e0cf81dc8f3b 0x115c23d47a180ee))) (q (q (w 0x6060a581808f47 0x120423e82f5087d 0x119423086d48f4b 0xbcc17b84828f4f) (w 0x1b5423386268f53 0x118c22f86248f57 0xe4c31547ab8f56 0x1ebe23386ae8f5b)) (q (w 0xf1c34d47b18c3e 0xd5a3d9c5bf0d6e 0x133a3dac2d305ae 0xb9419447b7894a) (w 0x1eee14682b08f73 0x9923dec399099d 0x11c04347bf8412 0x115422647c18082)))))) (q (q (q (q (q (w 0x11f4187845c8f87 0x1f160b081910906 0x13da3e3c39b099d 0x103422e47c988aa) (w 0x8a4118827a8f97 0x1f3e21384cc8f9b 0x1f462f684a50bd5 0x14ce29a85330001)) (q (w 0x13f229ac2ed0efd 0xa419447d388aa 0x1f5e25284908fab 0x14d61958535064d) (w 0xaca3ecc1ab0349 0x81411e47db83c6 0x1f7e14082b08fbb 0x18aa3f0c1e30569))) (q (q (w 0xb723f1c661032a 0x5b40e847e5867e 0x1f9e22984fc83a3 0x8f23f4c2870561) (w 0x6cc0ee47eb816e 0x6140ee47ed835a 0x1fc61a183f28fdf 0x9ea3f9c42709a1)) (q (w 0x7942c247f58fbe 0x7040f387f78c4e 0x1fde0f487f68ff3 0x11ca3fdc28b0fa5) (w 0x115423941e983d2 0x6060c3818088e7 0x13323fec28b0b71 0xdc416e44cd8852)))) (q (q (q (w 0x20060b182028fff 0x11ec240818f087d 0x20161d182dc9007 0x97a403c4a50919) (w 0x8d4258480982ba 0x5740ff480b89b2 0x8a412d41ff8402 0x13640c8843c8403)) (q (w 0x203622a846e887b 0xc8a07ac33d01e9 0x164400a480f8686 0x55c00a45918b36) (w 0xd3e1a782dc82af 0x204626c840f1015 0xfd2409c2190495 0xb5c1d783f9061a))) (q (q (w 0x86413f481585a2 0x20661e384fc902f 0x19e2200c4090801 0xf4a40dc5230a62) (w 0xfba1e8c3d105ae 0x13419543d3866a 0x207e0c884d8903b 0x208630980670ae5)) (q (w 0x432411c4ef0d45 0x37c086450b8a16 0x1f1e25d87c6904b 0x209e1f180b90219) (w 0x20a627882190941 0x996153828904c9 0xed2415c4b50a31 0x14943dd482d86b6))))) (q (q (q (q (w 0x20c629582b0905f 0x112a22ec31308b9 0x112e26f845f08aa 0x120a407c3e5101d) (w 0xa9c0864833885e 0xdfc1f5483581d6 0x3ac1db48378a02 0xe941cf82dc9073)) (q (w 0x20161ce88049077 0x11721a7c349069d 0x20f6241847b036e 0x20fe15380e10219) (w 0x2106214839b09a1 0x782421c4f10a39 0x11419347ef8fde 0x12dc28c4845809a))) (q (q (w 0x212610c849a908f 0x1264250822f0965 0x2136071810c9097 0x185a427c0bd070d) (w 0xf0c1f548518252 0xaac05e810c90a7 0x5d4219841e90ab 0x21661e083ea90af)) (q (w 0xb2242dc0df104d 0x138c28c45578aae 0x1fae15587ea90bb 0x217e14481330561) (w 0xfba430c32d07d9 0x138428c4863824e 0x219e1e385b290cb 0xc8a132c0eb04c9)))) (q (q (q (w 0xd0c434c327004a 0x219e433883890d7 0xb9e191886905cd 0x21b615284c30a31) (w 0x164c437c0b9070d 0x184a438c38b074e 0x21ce15282ab0432 0xeca43ac0eb0769)) (q (w 0x156c2b0487787b2 0x21e616484a90aaa 0x185a43dc7ad07d5 0x61c20f487d8a4a) (w 0x5d420f487f886e 0xb22441c4371103 0xb9421245518aa2 0x221e0758266910b))) (q (q (w 0x10bc26c48898512 0x21de1e088769117 0x18722aac5550591 0xf8428c488d8782) (w 0x149c265488f89c2 0xfb2214c429096e 0x13bc41c48918782 0x224e43e862c9073)) (q (w 0xfaa439c8730ba1 0xdc41fc48958252 0xf943f8489787ee 0x2266217847a8fe3) (w 0x146244dc5210a31 0x38c1da489d90e6 0x10060a88400913f 0x5fa111c14f0445))))))) (q (q (q (q (q (q (w 0xb141b0417f8296 0x12c620784b086c3 0x882201c1510805 0x5340d04221829e) (w 0x6960a681a48343 0xd7a0d1c14d0345 0xb141b1435f858a 0x60e0a5818286c7)) (q (w 0x1c9a10fc14f043d 0x103c2594727881e 0x69e0a681a68967 0x1102181c2c30605) (w 0x103422c44418816 0x116e206845a88b3 0x1f6221fc40b087d 0x51c0cb47d9829a))) (q (q (w 0x1016202842c832f 0x1bf2216c4070951 0xaec17f44a98a62 0x129e20384a685ff) (w 0x1f1a0a4c1490415 0xf8441a420b8a52 0x1f1e1f2886a8dfb 0xf4a2b2c29b0ac9)) (q (w 0xf6c41b43d38a5a 0x1c561ee8714906f 0x1e42379c2ab0de5 0x3c3c447918b9e) (w 0xa8e15182408f13 0xfaa435c2ab0479 0xf6442c48a18a62 0x22961ee810c9147)))) (q (q (q (w 0x213a453c3d90769 0x5643b0484f898e 0x1e3e292878e8ec3 0x1462420c5291081) (w 0xa6c42f48a9898e 0x21c61f1887090bf 0x229bc5370001 0x15040aa40018a72)) (q (w 0x5562a181548a73 0xb222a0c54f0591 0x159c2a042c98aa6 0x14e62b185388a83) (w 0xb222a1c5630aa1 0x156c29f42c98abe 0x14de2ad85368a7f 0x22a7c55b0aa9))) (q (q (w 0x52c00a40018a96 0x56e0ad80148297 0x520a8c1510029 0x53c00a414d829a) (w 0x5660ac8014829f 0x522a5c5cf0029 0x182c00a45518c06 0x155630480148aa7)) (q (w 0x522adc5b10029 0x181400a455f8c1a 0x562b780148ac7 0x5a2003c00702d1) (w 0x440b4400d801a 0x5a62fe81688023 0x100a2b3c2c70801 0xb1c0a844038812))))) (q (q (q (q (w 0x5a6341816882a3 0x15422a5c5db0a95 0x1a442a945518d0e 0x155634785548aa7) (w 0x157a2adc5bb0ab5 0x1a2c2b1455f8d2a 0x562bc80148ac7 0x21522b2c5250ac9)) (q (w 0xa9c38a456f87c6 0x173e1f088388b63 0x228a2fec0030f11 0xf8c42746038a46) (w 0x1826291888e8c0b 0xc8a305c4b71081 0x2941b0460d85be 0x1c5623285188d07))) (q (q (w 0x6dc0ae843f0905 0x210c15247898f96 0x210627882a49073 0x213e0068007029d) (w 0x164c2e880eb104d 0x174242ac1150272 0x13ac28c488f87c2 0x22ae18984809147)) (q (w 0x1474278877d10d9 0x1874275862308ca 0x12c0d1486d8c4a 0x9ec0d681a2915b) (w 0x22be00580a304fe 0x21b2458c2890e69 0x38c2b7486d9126 0x126c1b684a09167)))) (q (q (q (w 0x130c232889d116b 0x22bc1b0489d89d6 0x146443982a50942 0x119430d8401113a) (w 0x188c261851b07ae 0x1894436861d09d6 0x21ae05e886a90db 0x1462436c89310d9)) (q (w 0x12418148738f56 0x146244ec3290646 0x12e428c48af8e2e 0x120c0db87ca916f) (w 0xd140f448b988f6 0xa2c40c41e9865a 0x22ee255888a9033 0x189a45ec8410a31))) (q (q (w 0x22fe312828b0fa6 0x20e420a8743093d 0x22fc1a1880f1172 0xdac1bb83bb05f6) (w 0x16cc072862d0516 0x16cc07283b70796 0x7a23a1c3bb0796 0x189c0f4c7ab08aa)) (q (w 0x18943a183f30fe2 0x1eac45e47438c5a 0x1fcc45c483989b6 0x18ac38b88390686) (w 0x21b43a1838b100a 0x136c30d862105ba 0x147430e84f10c2a 0xfda3a1c3e50efa)))))) (q (q (q (q (q (w 0x20e61e6834b0276 0x22f61e3828d09f9 0x112442188890c29 0x22262e884eb1146) (w 0x17ba45fc7e10901 0x17be0068011000e 0x209a460c3370e85 0x48441348c381c6)) (q (w 0x2106420876e918b 0x13ac457844309f9 0xf342d9828b0776 0x3941dd84eb076e) (w 0x18943a183cd0b66 0x1dbc27886150c5a 0x222430b48af9082 0x210431686250e2e))) (q (q (w 0x174238bc76f0a36 0x13ac1d7813910ce 0xfdc38b862d0c4a 0xb5c45788c107e6) (w 0x13c430a851b0e86 0x10bc41e47178ede 0x1fee27587fa9083 0x210431384551031)) (q (w 0x18841fb83cd0b66 0x2066316862509d6 0x219e21787db0905 0xf1c43387fb0c4d) (w 0x21542d947fb8512 0x206408a86170ff6 0x185438b82a51182 0x1dbc28d84f10c5a)))) (q (q (q (w 0x1c5e3a1886d0c4a 0x1c0a3a1c0bd0221 0x137c28c47fb817a 0x215614088309033) (w 0x1c5e3be87170c39 0x1c5a436c39d1175 0xffc24647179126 0x20b6273882c9113)) (q (w 0xeec2e8835b113d 0x187427383cb0b66 0x186c31082dd0c52 0x223e30e888f0e2e) (w 0xecc246844509ed 0x224e05c8384888b 0xa3427d489f8732 0x22be25284e7078e))) (q (q (w 0x224c2e848c18c56 0x8c0a54893896a 0x1ede25a87b6918f 0x1232464c4e71055) (w 0x46408748cb8946 0x233e1cc87b6919b 0x10a2202c55d0809 0x139428c4429894a)) (q (w 0x234608f88268abb 0x136c25a879510e5 0x1c5c314862b0fe2 0x224a469c76f111e) (w 0x164c1c5862b06b6 0x188416e88d3073e 0x187438b86290c36 0x224e14488308c57))))) (q (q (q (q (w 0x442315c77d0c55 0x37c2b7477d8172 0x189c0f4862491a7 0x146c1f987f10c5a) (w 0xb741ce888f0ede 0x7a6315861b0c42 0x189e07183c70769 0x17ba315c4e70765)) (q (w 0x4bc45045ef8c42 0x235625284f6911f 0x9ea46bc4310839 0xff424748d9845e) (w 0xbc4176847a891f 0x1f2625287c885db 0x107a46dc4db0a39 0x88246ec42505e2))) (q (q (w 0x237e13f827d0456 0xfda470c0ef04f9 0x8d424d48e3869e 0xb4421888b891cb) (w 0x23a6196877091cf 0x65a433c86110cd 0x5fa0cbc5390a8a 0x14e620f841d0056)) (q (w 0x88e12582290445 0xb722a2c0df021d 0x10d420e48eb8872 0xea41d082dc91db) (w 0x23be1bb880a8753 0x1baa478c42f1116 0x202a375c371061a 0x882405c2d30872)))) (q (q (q (w 0x23ce13c827d0142 0x9ea47ac2170495 0x7a247bc28f041a 0x14e247cc2d305ae) (w 0xa24433487f90fe 0x23f617988e691f7 0x9ea47fc4570bdd 0x84c24e49018432)) (q (w 0x15c0434903895a 0x24160d98278810f 0x1a0e24c86830935 0xe0c1d982fb0c19) (w 0x1eac21786228c1b 0xe0a483c62508ca 0xbbc173438386b6 0x1bc19549098646))) (q (q (w 0x21fe12a887e9217 0x9ea486c4e50e29 0x8e413d490f813a 0x244e02383269223) (w 0x1d5246ac4dd11a9 0x1c543114755894a 0x153c2b084a6922b 0x153e18387fe894f)) (q (w 0x184a3ffc4270845 0x164c28c84c704aa 0xd942534917872a 0x12ac24c4227844e) (w 0x13f411384f686cb 0x129e184847a844f 0x1f9248cc3eb0c3d 0x10e445c47e58672)))))))) (q (q (q (q (q (q (q (w 0x1e8a48dc2dd067e 0x93c48d85ef0672 0x184c21788bb04a6 0x186c26184c70c46) (w 0x63447f47a38c42 0x11ec24188b9095a 0x120a47fc42f1116 0xb5c1d5491d831a)) (q (w 0x2f437e491f85a2 0x1e2618487889243 0x200a253c4a71171 0x87413f47898f12) (w 0x12fc27088729247 0x249630e862d0c52 0x164c48a842f10fd 0x189420183eb072a))) (q (q (w 0x18b4270861f0c36 0x249430e8629097e 0x21fc3d6860290ff 0x214430e862d0c3e) (w 0xfaa43fc5d10c3e 0x18b427087ab122e 0x246a48ac87b0c3a 0x188c25588ff0672)) (q (w 0x186c483846509b2 0x1e8c28c86250c42 0x18b427089190716 0x187c43f89150c3a) (w 0x187c428861f10f6 0x5f444246238ba2 0x5f417284228c4b 0x187c446862c8f47)))) (q (q (q (w 0xb8447646238c46 0x21ee0c2817e90a3 0x174243fc35b0709 0x48430b488d8efa) (w 0xca403085d1111a 0x7a441d82ef0b26 0x3d41f283f91072 0x4ec30d862111f2)) (q (w 0x1c4428c48ed8c46 0x241e391827a91ff 0xf9419482ef075d 0x188431188f901ea) (w 0x12fc43849158c36 0xbbc38b8629122a 0x3d41f2832905be 0x186c310862311f2))) (q (q (w 0x12fc05c887e90e3 0x245e030877c922b 0x4e42e8859310e2 0xf941f983f7022a) (w 0x188431188f901ea 0x22342c948718c36 0xbbc19480611076 0x21c41e681e907f2)) (q (w 0x188c47c80f507ca 0x17420f4c61b0c42 0x20ec2c981e9023e 0x23e407a83e507f2) (w 0x23b42b8861b0c42 0x7a63118871079a 0xecc1ad88430c51 0xc9c17d85cf0c2a))))) (q (q (q (q (w 0x188447c80f507ca 0x18b427086230c36 0x4e42e88593122e 0xeec30e81e9022a) (w 0x18320f4c62310e2 0xf941c5835b097e 0x188431188f901ea 0x18741e384dd0c36)) (q (w 0x15c60f485b30c5a 0x18b426e84bf10e5 0x173c47888c08b9f 0xb4418382e70c2e) (w 0x18742b883f307aa 0x188c47c80f507ca 0x7a42d9861b0c42 0x22322b8c62d090e))) (q (q (w 0x4542c9832900c2 0xfcc1fb83a505de 0x23e407a83e507aa 0xb440f4861b0c42) (w 0x188c2b886290e2e 0xf56177889c83d3 0x7a6316887d03d1 0x11ea2b8c35b0c55)) (q (w 0xa8a2c9c2dd0626 0x10bc20e42a38412 0x173e19b88048b67 0x52a306c30b00b9) (w 0x100230ac027013e 0x1922200c1df02f6 0xf04450461b8782 0x188e42c86488c43)))) (q (q (q (w 0x180a315c3c91141 0xa34324462d8736 0x21c61e086368e2f 0xfba239c45f08e5) (w 0x21ce1ca83db87b6 0x7723e9c4df0fa5 0xf2c16e47db8fb6 0x22361f9887d879a)) (q (w 0x9fa447c3c3111d 0x17ca460c27d0456 0x23b631e8011001a 0x18c247cc7170b69) (w 0x21c43244895912a 0x8c0eb887a90e3 0xe2c44a85d290f7 0x225643885130a06))) (q (q (w 0x225431c83e51139 0xbce16882ef05e6 0x190c241887b0845 0x1904232863f08be) (w 0x1204184889c9233 0x2272492c42510f6 0x100c492492785ae 0x18fc22f86430c6a)) (q (w 0x1904194832308ca 0x78c28188b0924b 0x192431781250902 0xc24318851d09e2) (w 0x15cc492892705ba 0xc8c19480750ba6 0x184c179863d0c6a 0x190422f864308ce)))))) (q (q (q (q (q (w 0x249e1848324924b 0x247c217891908f6 0x119431f845f0c86 0x2466320892507ca) (w 0x1924289850310b1 0x1d42b981271253 0x18c439089289257 0xc0c02781dd03ee)) (q (w 0x18dc48c892b064a 0x24941f285d30c72 0x119c22f86130c86 0x23b248cc38b0c82) (w 0xda424c48ed800e 0xe2c311437386e6 0x18e2311c5130a06 0x43a492c5951076))) (q (q (w 0x1c40ef492980c2 0x24b60fb81dc9257 0x140c1c5887107d1 0x7721f4c32d0a26) (w 0xe2c431487183e2 0x18e419685130a06 0x190c1a385730686 0x174c320891908be)) (q (w 0x246603b832a90c7 0x18e2497c36906c1 0x7821f4c34307d2 0x1652498c7ef0306) (w 0x18f431a883b10de 0xb7c289850f0716 0x782431c5d310c6 0x23323ecc1df0fb2)))) (q (q (q (w 0x16d4030857301c6 0xf941e683270dee 0xc1c2e988990756 0xdc437582dd0626) (w 0x144c28a863d0c6a 0x190c233861305e6 0x1904232863f08be 0x1c5c15946f78c6e)) (q (w 0x192238bc48103c6 0x16d438b8453117a 0x238c08a81390c62 0xb5c48f83af07ca) (w 0x1454281863d0c6a 0x117c32182f30a12 0xbce37b86370c82 0x18da281c1a503b5))) (q (q (w 0x188e43186390c46 0x188c09081291249 0x18d417985d30c62 0xfa432142f38c7a) (w 0x16521f4c64108be 0xf941d38327122e 0x174c09288950c72 0x18c42b988b90612)) (q (w 0x10bc44c848303ee 0x190c31f83e905e6 0x119c22f84650c26 0xbce28985150c82) (w 0xc0a1f4c1f703bd 0x18f44764513860a 0x188e10e827a8c27 0x41237bc8391075))))) (q (q (q (q (w 0x14c428c471781da 0x1c5a437c2a110c7 0x25c0854717815a 0x62c0c14097820e) (w 0x84c256849a912b 0x23b60b981da919b 0x245e13e80a104f1 0x43a43fc4bf10fd)) (q (w 0x10b248fc0e307c2 0x15242b0814909c6 0x864359442d844a 0x152627184dd0ca6) (w 0x13622b0c8ef09b1 0x7c43d248cb9196 0x2740a748ef82ba 0x1264117821e924b))) (q (q (w 0x144c19449338942 0x24d60cf88de8a27 0x78249bc16b0481 0x11f249cc14d0296) (w 0x62c0bf493b8362 0x11420bfc41d084a 0xc341ab493d85f6 0x24fe02381a686af)) (q (w 0x250601180250849 0xcfc45c82f10651 0x250e217841e867f 0x25161fc83cb01e9) (w 0xc0a0e7c061039d 0xbc43bf4947860e 0x252e177877e9293 0x18c24a6c52110b9)))) (q (q (q (w 0x199a37dc6fb0ed2 0x131c1c247698c06 0x49c2bb494f817a 0x18da4a8c6690bae) (w 0x131c4324953898e 0x255e29786e092ab 0x1b0c00680070aa5 0x256e2f0801092b3)) (q (w 0x195c00680070bed 0x3400385fe92bb 0x5340a581da92bf 0x25860b4800d000e) (w 0x258e2a585e10019 0x258e4b185e1000d 0x114463495b92b6 0x2572463c1dd03b6))) (q (q (w 0x13c4110495d8022 0x5324b2c27d04ee 0x245c463496782d2 0x2586008896092d3) (w 0x6644b4c96904f9 0x176c2f0896112d7 0x1c2c150876292db 0x440d987608e17)) (q (w 0x4b415b4763800a 0x9f40cc8962856f 0x1d8e2f085db0ec6 0x14144a084cd0bc5) (w 0x7843c8896f8a22 0x7c413b85e70486 0x176c20189630356 0x13c42f485ed094a))))))) (q (q (q (q (q (q (w 0x9da3b1c5d50ec6 0x1d8c00882170356 0x1f4a3b1c5e10baa 0x7823c8c28d078e) (w 0x3bc2a5817712de 0x177425287910b5e 0x17b42f284030bd2 0x258e2ed850509e2)) (q (w 0x1434252848f12dd 0x7842f485ed0a22 0x9e40bb82050432 0x25be2f585db0ec2) (w 0x177407687910b5d 0x258c2f689718bca 0x7c43b185e712de 0x175428281ab0366))) (q (q (w 0x258a3b1c95b0bd6 0x14144b6827712e2 0x16ba4b1c95b0332 0x258c1408291056e) (w 0x7b42f5895b0a0a 0x13c43cd8412856f 0x258e28287d28827 0x77415b80750ad9)) (q (w 0xade2f6895b0332 0x16bc3e8828d09f1 0x13c446380ed0bd2 0x114c0dd896d04ee) (w 0x17b415b85e70f4a 0x1d8c0ed81790486 0x17842ed850d0a0a 0x175c2ea895b0332)))) (q (q (q (w 0x95412687950e8e 0x17ea15bc70b04a2 0x67c00384f98022 0x13323b1c66d0332) (w 0x2502266c5110a0a 0x3427c448f891e 0x231a27cc66d000e 0x123c3b0496f83e2)) (q (w 0x19cc266866f03c2 0x90c33a84a512de 0x9e413e82050432 0x19dc33285110a1a) (w 0x1d1c325876304aa 0x93412884f90f2a 0xadc15086790e16 0x5dc060824a891f))) (q (q (w 0x16e41e384f692e3 0x9cc4b885fb01de 0x1294333850d0a0a 0x19c422a84f10cea) (w 0x25ce03b85fa84e7 0x9dc12181e100f2 0x1d8c12a867704e6 0x1c2c12682510f2a)) (q (w 0x1d1c325848f0cf2 0x9da139c2b70542 0x25bc0ed848f8486 0x1994139867303e2) (w 0x1e543a3864b0ec6 0x94415b82a109f2 0x189a139c70b049a 0x16e428b850d06b6))))) (q (q (q (q (w 0x13c407686750cce 0x9cc10b891704ee 0x1e543a3864b0ec6 0x19e4385824d04a2) (w 0x19ca139c2b70542 0x129433787a5099a 0x13c40ed867502f2 0x19ca28bc6770cda)) (q (w 0x19b425284cd11de 0x1336150866f0cee 0x23be24d88b50e4d 0x19e42b384cd0cea) (w 0x76c0bc82430542 0x9cc0d981bb0a2e 0x192c3b184f90cf2 0x95412882b70542))) (q (q (w 0x1d1c3ca870b049a 0xade18787ca84e7 0x9ea266c47d0906 0xb228bc27f035a) (w 0x8c413c496f85ca 0x6340c381da92eb 0x25e61b5836092ef 0x25ee0cc87ed04f9)) (q (w 0x17324bac22912e9 0x92a4bec3c10786 0x182c339497f8296 0x26061a784828c17) (w 0x13624c1c3c1114d 0x214c2dc49858832 0x188e278862290a7 0x25f42de83c90d51)))) (q (q (q (w 0x144428284ce930f 0x224619a88909313 0x15da4c5c31500b9 0x1eca4c6c573053a) (w 0x1f444c447b3930e 0x263e1fe844c9313 0x188c27880a30939 0x17a43e887bc9323)) (q (w 0x265622a85e49327 0x24aa4cbc17b03bd 0x5344ad899982e2 0x266e2ed8199033e) (w 0x76c038806d0295 0x266e2ed899b03ba 0x107a4cec3c70bb9 0xb724cfc4f10806))) (q (q (w 0x77a1a5c34b06a2 0x256a4d0c021004e 0x17924d1c1f503e2 0x118c23a49a589be) (w 0x131c12a85d288eb 0x26942f649a78eb2 0x77c02381a49353 0x6340c3815d12ee)) (q (w 0xb2c1a788e69357 0x10bc23e48e785a6 0x26be1a783f2935b 0x24f238ac7150bc9) (w 0xd4c16e49b1832a 0x2036290880c9367 0x1c761f3871d0c41 0x135c0c882f70881)))))) (q (q (q (q (q (w 0x26d61e085dc85ef 0xc9a4dbc437083d 0x26e61f2834500ea 0x26ee2ea84e30bd9) (w 0xa5614a8163052d 0xb9c3bf83071139 0x1cf433442978a36 0x1eb430f473d9036)) (q (w 0x206e17a84408f5b 0x26f61c983990b3d 0x26f42d583950d69 0x1abc1ca85a4937f) (w 0x16a41ca86b29383 0x77c02381da9387 0xb4441d8736938b 0x63c0c581de8e6f))) (q (q (w 0xcfe168833e938f 0x272616883030dd9 0x13624e5c43b0999 0x103c16d840b075a) (w 0x67c49249cd85aa 0x177a4e7c27b04fa 0x1c86390856d026a 0x11d202fc04300bd)) (q (w 0x119c38f49d18a5a 0xb4416b83ac8e3f 0x100e1638402875b 0x183230ac2c50c29) (w 0x103422e460d8086 0x2546390895088bb 0x22c22a7c2c30a9d 0x148423949d38a4a)))) (q (q (q (w 0x248e278892288e7 0x213a38bc28f0e2d 0x13c4466484f8022 0x10b6244842c919b) (w 0x1f4a244c51f0ea9 0xf8c4a747558a42 0x253e1ef887e8fa7 0x1c4a313c3e10c4d)) (q (w 0xb54405471387c2 0xe0e25f83829017 0x1d0a461c1171185 0xf74437474387c6) (w 0x142e286850a93ab 0x217a425c79d1095 0xf7c416485f8a46 0x1ede28f87b6905b))) (q (q (w 0x18aa3e4c4e50f91 0x5744e5462b825e 0x20ae28f882a9397 0x227a457c51f115d) (w 0x149427d489f87c6 0x276629482b093af 0xeca1dcc3df0771 0xf641f643b387be)) (q (w 0xf861f0891487db 0xad248ac29f0399 0xa6c42e49db853a 0xf8e1f1877c93bb) (w 0x20323bec52f0f21 0x14a41f7479188be 0x277e14f8340901b 0x23ea45fc52b117d))))) (q (q (q (q (w 0xf641f5429b8536 0x232e26088ca91f7 0x3160628005018d 0x189a063c169109d) (w 0xa9c389462789c2 0xe0e1ef8382854f 0x26423a1c2ab0e85 0x149c3e4484f843a)) (q (w 0x223e1ec888e8f93 0x20aa49ac00b1269 0x12e444f482b89ba 0x22c629888b0913f) (w 0x10024c8c13313b1 0x14944ee44018012 0x243625e890c93b3 0x277a1efc3df0ae1))) (q (q (w 0x14c414d45718a5e 0x219e29888668537 0x25722aec4bf0ab9 0x12cc24d495d8cae) (w 0x5dc11144b3916a 0x277e14689d693bb 0x278601584191129 0x102c0dd89610bdd)) (q (w 0x6922f7c4830902 0x278e0ed89c50362 0x279600780130bf5 0x199a4f3c16b03bd) (w 0x103423e49e98706 0xc7421249eb8816 0x5e40b787a493db 0x27be05184a08f4b)))) (q (q (q (w 0x86c27c819b02b1 0xee24f2c9e5041e 0x231a4f8c32705f6 0x237422049f38096) (w 0xd6c1dc49f5883e 0x1e403b854a93ef 0x27ee4a785dc93f3 0x157a4fec0111271)) (q (w 0x1b14003800d0022 0x2806441820293ff 0x280e359894f0d35 0x3c2502c40313e9) (w 0xc0c1924a078136 0xf1c2444a0985a2 0x283627882789417 0x20b2477c21911dd))) (q (q (w 0x1b22416c0e3078e 0x283e36286c3094a 0x157c3a084a512b1 0x283c003800d0022) (w 0x116402d81be941f 0x284e00280f09423 0x1c006801102a1 0x5e44fa4a158812)) (q (w 0x286610680c6942f 0x124a50dc0110295 0x129436e43ff87fe 0xb0419144938dc2) (w 0xf1c3aa49099212 0x287e1e08754943b 0x2862510c28d0ea9 0x288e13f827d0522))))))))) (q (q (q (q (q (q (q (q (w 0x2896147820d04ed 0x9da506c2191419 0x93c4ad4a2781da 0x23d404d82769453) (w 0x7840d989f9042e 0x152a515c19903b6 0x1142a54a2d80e2 0x17aa517c0210136)) (q (w 0x128c4ad82530f7a 0x27c04d849d0f9a 0x13c440989a10a96 0x1c2c28885050432) (w 0x17543ca819f0332 0x28c6139858f0e8e 0x23d405a839913f5 0x1c2c2f482730b1e))) (q (q (w 0x17ac51887470baa 0x26264c485ea9467 0x5e44ad856711c9 0x8642788a3102de) (w 0x17543ca81990e16 0x94c51448e58e8e 0x28a451989f89453 0x17540cc870b03be)) (q (w 0x2622514c7950e8e 0x256c12785eb0732 0x6643858a2902de 0x163c3ca87470baa) (w 0x25dc3ca498984e6 0x17741e389629453 0x175414082910b5e 0xc7c28e49638e8e)))) (q (q (q (w 0x11f42f784270826 0x178c2f289630bce 0x1fb40ed816b02f2 0x256c0cc81b30376) (w 0x175428a85110462 0x175c14f87950e8e 0x152c076805a8827 0xf403e831104ee)) (q (w 0x7740df81770486 0x58c4d181db0902 0xf63a385d50332 0x16bc07680ef0a95) (w 0x5dc12182770efa 0x1e540cc84130bae 0x1d1c2ea85dd0bca 0x1e5401e85e71456))) (q (q (w 0xf63a385d50826 0x152c07688bd0b5d 0x5dc1218277008a 0x114c0db81db03ba) (w 0x175c2868505007a 0x177420987950332 0x264a01ec7470baa 0x1444282856711de)) (q (w 0x17542f582730b1e 0xe643f9405b8e8e 0x26c2a580290f0a 0x67c02d81790496) (w 0x1444282827904f6 0x9cc2c787470baa 0x253a02dc5eb0f2a 0x1f3c20f407d8732))))) (q (q (q (q (w 0x17be288850502f2 0x144428687770919 0x1754278879b0bd2 0x1f442f785e30e8e) (w 0x16c27885e90806 0x28644ad824f0bd6 0x17542f08413007a 0x17a201ec7950e8e)) (q (w 0x17b202dc8e51312 0x16c0ed403d807a 0xf43ca818d030e 0xb8c192403d8e16) (w 0x9fc02287ec80b7 0x104e0bb81e085c7 0x9e2246c0ef1449 0x6cc4e242e385c6))) (q (q (w 0x1df61e387c88bdf 0x17723cdc3990f6d 0xe4c1f547b78c06 0x25d44bb8a148f93) (w 0x93c1298a148f9f 0x13c44888848917b 0x34008859091cb 0x24462d080070b42)) (q (w 0x4400680070ac5 0x66448b49638d7a 0x44003814c9313 0x8c40c381691327) (w 0x1d1c1334a2b8496 0x11a423386ca84cf 0x1e063c081e89463 0xa9c519c0e10b79)))) (q (q (q (w 0x1d1c38f4a35821e 0x28de23381cc8e3f 0x1efa29cc42f0a71 0x3ac51947bf89d2) (w 0x13a4272865a9467 0x44003860089d3 0xfc02e4a39801a 0x16ba51dc10b020a)) (q (w 0x16da072c0e501d6 0x2e42ea4a3d81c6 0x2e42ca4a3f8b2e 0x1d1c0e64a41817a) (w 0x291600680149487 0x154251cc6ab1471 0x1ae40068011000e 0x25660088958948f))) (q (q (w 0x119c0ca80671485 0x29261a384829487 0x292e007801301ed 0x8fa4a6c7471299) (w 0xa243aa4a4d817a 0x294609082b0949f 0x294e35885210d6d 0xf3a52ac4e10d6d)) (q (w 0x295e082810100b2 0x1c0a52aca550d35 0xa8401e4a5980ce 0x2976156803c94b7) (w 0x297e207840b09b1 0x29862d181210bc5 0xb1c16282cf1095 0x298e10c849c9097)))))) (q (q (q (q (q (w 0x232404c1631011 0x77a0dec1bd036e 0x19c087417182e2 0x1841534a6581d6) (w 0x22160bd888494cf 0x27d2534c21104f5 0xb8a535c41f138e 0x18419442e3833e)) (q (w 0x29be03987b894db 0x1e7a4a6c45f1299 0x1dc0ee479f80da 0x29ce03c87d894e3) (w 0xa242718747110d 0x29d60f189d2910f 0xac24dbc173136d 0xa242928a778e8e))) (q (q (w 0x26b40d884cc94f3 0x29f61aa848094f7 0x14623e1c50f0f85 0x1cec4ec4a7f8e8e) (w 0x2a0639d851893b3 0x2a0e1f2834507f1 0x2a161f286f78dee 0xfe41fa83cb0695)) (q (w 0x2a2629282b0950f 0xd82545c4e313a9 0xd3a546c4a1116a 0x14844484a8f90da) (w 0x2a4619b883a9123 0x10921eec3dd1069 0x225241ac1df0642 0x1d1c38048958046)))) (q (q (q (w 0x2a4e29782b48e03 0xfd254ac0f507e5 0x1efa54bc8e3073a 0xe7c1a547bf8e8e) (w 0xc9a1a5c3f507ee 0x274a1abc6ed06ae 0xa245444a9983ce 0x1ea418982dc9513)) (q (w 0x20e440247a98902 0x2a761f28a9b9506 0xfe2399c3e50e65 0xf2c1e680f5100a) (w 0xfe41e68804953f 0xcb42394aa187ee 0x1ac03485369547 0x296052821e8a6f))) (q (q (w 0x120a10fc3710f51 0x29d40ef47a98686 0x23aa53aca6702f2 0x23ae240848308ae) (w 0xd36475834d1365 0x232430c53110c1 0x271428149b380ae 0x22060c888808a07)) (q (w 0xd4e21883530905 0x10c614487471061 0xd2a552c80507e9 0xd3c550434b827a) (w 0x36c0484aa78796 0x1c3c3d386ca8123 0x1b2e26f86a081b7 0x1c3e26f84e10d41))))) (q (q (q (q (w 0x1a92554c7690cf1 0x12fc3714aab89ba 0x29342ee4aad8972 0x17b2557c70b0c6e) (w 0x2abc1e08649149a 0xf043534aaf8e16 0x2abc1f54ab18dce 0x2abe0ef816b0e32)) (q (w 0x1772559c51b0fe9 0xfac1e086370e86 0x184a55ac0610e7a 0x17b255bc28f0522) (w 0x18455a86490e86 0x2ae63018636956b 0x2aee37887430bad 0x2aec03386f10bad))) (q (q (w 0x1c2c39e8ab91577 0x1fee03387fa957b 0x2af433c86490bda 0x2afe0338742957b) (w 0x78c38582b50ed1 0x1c2c15a86788ed3 0x199a3b4c1e30ed2 0x67c4704ac190b2)) (q (w 0xfaa561c51b11c3 0x215413d4ac58f66 0x37c563c20510ab 0x15b405e856f047a) (w 0x146c08a8573131a 0x15ea11ec4b90aee 0x15bc322498d8c06 0x2abe55a8aae9593)))) (q (q (q (w 0x1cf43b48abd03d2 0x5ac5264ab584e6 0x1f8403387ad03be 0x1d442f5874300c2) (w 0x9cc39e8ab50726 0x2abc30b47ad8e32 0x18c41c98abb0ed2 0x1cf408a87ad0cee)) (q (w 0x8f42c4476984e6 0x1e44b3423d8ed2 0x23d40ed81df0332 0x90c42a47698f42) (w 0x66450784ce8f5b 0x146c3d681db1026 0x6640b489388f5b 0x1843b481dd02ee))) (q (q (w 0x37c07780ed021e 0x3ec4b647698f5a 0x4543f087ad0ed2 0x1bc40f447698a36) (w 0x1cf408a87690f5b 0x344bf47698286 0x28640b48011000e 0x12e41c9876890ab)) (q (w 0x24e603c81e08ed3 0x146c0cc876102ee 0x6bc08447618522 0x1eb24bfca2312cf) (w 0x1da434a89ff0ec2 0x1da60a1873d022a 0x2b0c3b080090bf5 0x1eb6148851b1312))))))) (q (q (q (q (q (q (w 0x1514148851b12fd 0x13e43d681e900ce 0x50c3b4866d0bae 0x3540678273022a) (w 0x33e11e824d04a2 0x162c2c483931319 0x2922067c115019e 0x6b414c423d8866)) (q (w 0x146c14cc27b04fe 0x1da645986a68a8b 0x1eb61c9873d1589 0x25fe0dd81b104f9) (w 0x20624c6c4670ab9 0x20bc2e5481988ce 0x9cc3d686770dce 0x33e08a80cf026e))) (q (q (w 0x296c3ee8a5b1565 0x1f763a985df017a 0x1f72507c07903bd 0x177c39e863911a6) (w 0x94451c47dd8cd2 0x146c13d828f0522 0x12441ad869a9447 0x12942a482050ea6)) (q (w 0x1ad451182190d66 0x1d84378861e8923 0x1f74128824d1472 0x19a439e811514b6) (w 0x50c067857d0d02 0x19a441785be8a93 0x152409b8a5b0d6e 0x33e08a80cf0cd2)))) (q (q (q (w 0xae615c82bd0711 0x7a441081e51229 0x288e033857a8a93 0x1cc2557c43b0905) (w 0x1e44cb473183ca 0x79446381e8932f 0x4542b74ab383c6 0x119c2f24ab581be)) (q (w 0x2af60cc81e91577 0xad2562ca5b0a31 0x17cc0048ab39566 0x37c137856f0ae6) (w 0x2b362b786369597 0x6640f484670c81 0x14642b78acf8c26 0x37c28d8acb04f2))) (q (q (w 0x2b2c2708acc9597 0x37c07780ed01f6 0xb6402e40fb822a 0x4240d78041018e) (w 0x2b2e28d87df04fa 0x146c08a80fb0fea 0x2af455940fb94b6 0x3b42ee84e10a32)) (q (w 0x9f23fac5db14b6 0xa443fa896792ce 0x35407d856d12b6 0x146c08a825704b2) (w 0x3ee09b80cf0e7a 0xdfe1f5837f0219 0x1fd606f89530782 0x2ace14882590c25))))) (q (q (q (q (w 0x35455989670c25 0x174c3fa825704b2 0x146c08a80fb098e 0x3ee52d80cf0e7a) (w 0x1fd63248ab50bd9 0x9ea3e9c38b0fa5 0x35456586110522 0x3ec3fa825704b2)) (q (w 0x33c39e851b022a 0x33c12a8a5b026e 0x131c25f864481ab 0x1fd62708aaa81f7) (w 0x16d24b3c56f0c91 0x37c2b78aab905e 0x1b844d686d29567 0x4545598966956b))) (q (q (w 0x2ace52d80d501be 0x2b2e2f184650bc9 0x296c28c878310ce 0x26742ee84e1051a) (w 0x131c2f685af0e7a 0x33c08a8ab30ba6 0x119c2e2499d81aa 0x2b36263886a9567)) (q (w 0x15145558ad1840a 0x33c08a82a104ae 0x179a569c99d01aa 0x11a423185e310ce) (w 0x7a403a897a95ab 0x256c146851915aa 0x146c08a81430b5e 0x16f256bc29d098e)))) (q (q (q (w 0x96456b84e1105e 0x33c39e811504ae 0xa74569899d01aa 0x25f41e485bc933b) (w 0x25f44ce85d292fb 0x1aa24bec0d515a6 0x6cc4d6499d9166 0x4544ce4ad38376)) (q (w 0x22cc2e6499d8b9a 0x2b660f9899895af 0x3544be899d0c91 0xdfa06ac97d0bda) (w 0x139c354497d81c6 0x35256dc6e5133b 0x44206ac0cf04aa 0x21ac3184add80ce))) (q (q (w 0x2b7e2eb82050e92 0xa44570c25909f1 0x146c56f827b051e 0x175c31880bd104a) (w 0x13843334adf8e16 0x2b7e08a8ade95c7 0x22cc3334ae58286 0x2b9e2eb85b9022a)) (q (w 0x2b9a574c0bd1049 0x354067863115be 0x2b7e12a80ce81ab 0x2ba42ef40d581aa) (w 0x2ba655f861e95cf 0x28e230fcadd0c3d 0x67c03b82910fde 0x28e256ec61f1586)))))) (q (q (q (q (q (w 0x2ba403c897b04b2 0x84c10e8add0c02 0x2b7605e851b022a 0xc9423282e50d59) (w 0x183402e83110d5e 0xa3c05780790212 0x886110860102c6 0x28e43a180610fdd)) (q (w 0x183628d89170522 0xc5c35888990d59 0x174188845f08ca 0x9ac0cc81090d5e) (w 0x88405582110c1a 0x7a445489350c72 0x146c08a8add157e 0x2b9c31c85df0afa))) (q (q (w 0x209202ec639022a 0x7d42664221822a 0x1ac4356842f0c1b 0x1464357845f08ca) (w 0xa4451c873103d2 0x88413d8281051e 0x1742ef851b022a 0x1cf42ef8143017a)) (q (w 0x131c3b58669019e 0x17606a857d0c72 0x1adc02e84e10d35 0x22cc34d405d81aa) (w 0x177c08a80cf8b7e 0x35431c805d026e 0x117c351405d95be 0x886511874281ab)))) (q (q (q (w 0x1462398c75107d5 0x10bc321476b81b6 0x1fd456d48258c7e 0x33e06786388feb) (w 0x19da3b3c51b0ecd 0xe4c3534abf8f92 0x2b763e485ea95b7 0x146c07f80fd04f5)) (q (w 0x6642a44adf87a2 0x2b442b98613159e 0x3fc07e827d0326 0x1c2c28d814315ca) (w 0x152612c825700ba 0x2aae5688aab0c61 0x4dc5558acd0c91 0x1c2c08a82050a92))) (q (q (w 0x1cc22a4c05d15be 0x1cf41dd811510d6 0x1524102871900ba 0x269455e8ac48a93) (w 0x256c12c8adc8e63 0x3fc07e827d0e62 0x17b41dd851b022a 0x16ba398c9a70bae)) (q (w 0x17b42eb8731105e 0x1c2c56f82290a92 0x152639e805d022a 0x79451b473184aa) (w 0x1d840f486d900ce 0x83434a858913fe 0xeec08a87c90326 0x3fc13e81370e7a))))) (q (q (q (q (w 0x9cc28d805d01fa 0x2afc2a4873104a2 0x17439e83bb022a 0x2b7c02e83d10e62) (w 0x1cc456e454980ba 0x152439e83bb022a 0x66430f454980ba 0x1cc61e8805c8c3f)) (q (w 0x1f3412c861f1471 0x4dc07e827d0afa 0x45405e873101fe 0x19a452d85df0a36) (w 0x18e230fc05d0a92 0x187e2a4861f04aa 0x1cc62a481150fb9 0x1cc41e880fd0921))) (q (q (w 0x1742a486b70c3e 0x131c261863e80bb 0x10ec0fd848281fb 0x7bc0ee4491868e) (w 0x118c35145498332 0x290405d858e8c3f 0x7cc0b781de8e63 0x5a400689928f93)) (q (w 0x88611086368fbb 0x18c433388b30b71 0x2696378856c9327 0x31a3b4c7690b95) (w 0xe0a51bc1f903f6 0xb7c3ff4aab85be 0x5b434f838709a2 0x2f41c98a4d02d6)))) (q (q (q (w 0x1c642ee86a70c6e 0x944126885482db 0xdfe1bf85188fff 0x146c13c87670345) (w 0x25663618958957b 0xfb2304c4c50c11 0xf042bd43ed8782 0x146c4bf4abf8b16)) (q (w 0x26d64da85ec92ff 0x2b3e2e3828d0dc1 0x2b462e380e30d45 0x236628d828f11b1) (w 0x2b7631b891f0b69 0x1eee2de87bb0d51 0x7242ba88870b15 0x15d256fc0671446))) (q (q (w 0x13bc1bf47fb8ff6 0x25543314ae581d6 0x2f437e857492ab 0x18ba573c82100ce) (w 0x88457382a70e86 0x88602e81150f02 0x26d4562828915a9 0x177427784c70bda)) (q (w 0x177c39c85d30baa 0x1e0408a81430442 0x1a7a110c05d054a 0x1944354861f0536) (w 0x219a39cc78108d2 0x16dc32e8659051a 0x7244434ac58cc6 0x3ac2b7810f0c92)))))))) (q (q (q (q (q (q (q (w 0x118c2348739158a 0x255432841c98f02 0x217435447398c5e 0x72439c8ae512a6) (w 0xa9439e87b3019e 0x72645985b6819f 0x1ce634d89210ca5 0xf0c2988ad50a31)) (q (w 0x175426384ef050e 0x177c2e985dd0b5e 0x4541108137019e 0x33e02e82a50f02) (w 0x17ac2f683930f6d 0x18bc3fd85d48443 0x248452c857a8f6f 0x15ca3fdc9a5017a))) (q (q (w 0x1fec31b85d314ca 0x1e0408a87b70ef2 0x1ede02e80cf054a 0x1fee2da888f0c6d) (w 0x1e040b689210391 0x5b63bc8739054a 0x5b431c87510ff5 0x16bc3f485d482db)) (q (w 0x4dc3bc82a502da 0x17408a80cf0f6e 0x199c49085d6819f 0x33c32581150c62) (w 0x2b92067c25500ba 0x19c511816d957e 0x5b60b6857a8393 0x1cd414482a70d51)))) (q (q (q (w 0x7240b681e50e73 0x7261c9885882db 0x4543dbc6030cc5 0x17433083930ca2) (w 0x221c2bd47e9819e 0x1ce40f281c50b16 0x1e3415941c595be 0x1ce40e38a348e73)) (q (w 0x71608a81c5026e 0x4dc4c38ae50f75 0x5b608a81c502da 0x1fa20e2c70d0a31) (w 0x174152878102da 0xa9c0e389d282db 0x1eee27785190e73 0x1d4c329869b0d6e))) (q (q (w 0xa943c0811502da 0x8820b6c0cf00ba 0x177c0b680cf022a 0x15da0b6c73d02da) (w 0x214a110c11514ca 0x4543338221026e 0xe4c32582a50f02 0x19a402e80cf0cee)) (q (w 0x1cf40b685d702da 0x33e4e986a880bb 0x1d0a0b6c1290add 0x14c437842218252) (w 0x160c15081e90252 0xa9615081e908ce 0x19223c0c0bd0c6d 0xa8437847e989c2))))) (q (q (q (q (w 0x162a3fdc1290a62 0x218a429c57b09c2 0x7a43fd8573098e 0x7a43fd88530542) (w 0x1fd428c48538542 0xa9412a885290bb 0xe4c55f83ea854b 0x4a429887fb0b12)) (q (w 0xa9615081e9054a 0x71c09485310569 0x10723fdc2a103d2 0x1902429c2c70582) (w 0x7a43fd84670442 0x1b2c43742218542 0x254c11086cb8d52 0xec61d8850a910f))) (q (q (w 0x1922285c1f91365 0xec41f5488f8c06 0x255627586da8763 0x88443149a589c2) (w 0x269644389a50542 0x1dc24d9c1290e05 0xe441c6854d065e 0xdfc073853310b2)) (q (w 0x18cc2f8863b0782 0x19240f4806900d6 0x88409485310542 0x26942638507110e) (w 0xa3c1098abc81cf 0x124429c850b142a 0x39c3214391868e 0x3ec07e80610722)))) (q (q (q (w 0x26ca073c9a5098e 0x131c30d80e7106e 0x39e0948887134a 0x2b5a07dc7fb0d95) (w 0x3ec094886f09c2 0x1fa41bf40fb8ff6 0x16d407183c30ff6 0x14c415080fb0c6e)) (q (w 0x186c4be40fb8252 0xe4626389530b6a 0x4a41c880fb0e85 0x17407382a10a62) (w 0xe4407d8add054a 0x39c09485310542 0x2932073c05d054a 0xa840f481cb0542))) (q (q (w 0x1aa427a883081f7 0x1a9c1c983eb0a32 0xe4609485310542 0x21bc27ac4e10dcd) (w 0xec428c45398726 0xa8407d83910a72 0x1d0c05e81290a62 0x4a431040fb8252)) (q (w 0x3ec31b87510c92 0x172a073c0e70e32 0xf041bf40fb9166 0x14e612a80e68723) (w 0x28c20cec19d04f9 0x544060824b02fa 0x146c07780ed151a 0x94450a45f18432)))))) (q (q (q (q (q (w 0xa3c14884b30c37 0x146c10c85f104f6 0x18861c988fa8be3 0x18842af46cb8da2) (w 0x1cc28580068c43 0x1a7430f873f068e 0x1cc0be896e8fd3 0x18843fdc02f0182)) (q (w 0x1fec3a046218d96 0x188631083c10da6 0x3b4128824d0fd2 0x1b2e234826101de) (w 0x258a3f4c51b11ed 0x1bc3d583470a16 0x94435087e90c42 0xa4416d8a2a8c43))) (q (q (w 0x29c13d827f06be 0x2c10b80ab017e 0x11a428d86cb0c42 0x159a2f8c5f108ce) (w 0x86454681510ff6 0x188607680ef0a36 0xa84365caad0a31 0x188441bc7f50a62)) (q (w 0x9ec148861a8c43 0x1fa428d82190966 0x21661c986028c37 0x17c4310861b106d) (w 0x4a429882a103d2 0x186e0018a128be3 0x119c09487ad0db1 0x14e42f882a103d2)))) (q (q (q (w 0x188602e82a501ce 0x1eb629887df1419 0x14c415087f506fd 0x1eb21bfc9870252) (w 0xd0456747ad8096 0x24a419243418562 0x1c9c16b830310c2 0x28c0c08a630836)) (q (w 0x1eb407880bf11ea 0x146c4c3837f11de 0x186c06f81290542 0x39c29c85f10c42) (w 0x1b2a1bfc05d054a 0x9342a282190fea 0x17c429882a10c42 0x17415280e70a72))) (q (q (w 0xa440ce405d86fe 0x4452240e78a36 0xd1c285419d800e 0x254c1c88648854b) (w 0x7121bfc507098e 0x18ba0e2c5310542 0x131c4a9837f01d6 0x1742988129038a)) (q (w 0x40a0e2c2210542 0x9540e2422180b2 0xdfe0f28a42838b 0x198c32881c90cc1) (w 0x27521c8c1290a62 0x4a4067453989de 0x33c3dd86da819f 0x119c09485310542))))) (q (q (q (q (w 0x119c35040cf8a1e 0xe4406781c70b62 0x1740e282a103d2 0x194442c8660819f) (w 0xf0457241c78cc6 0x1aa21c8c6a70dce 0x12e429c84b91516 0x14c415081c70722)) (q (w 0x1f8c36c41c78252 0x71406781c68723 0xec17f405d80ba 0x33e3d885188077) (w 0x18e4263873d0542 0x17435a825500ba 0x71e1c5894e838b 0x33a0fdc1fb0479))) (q (q (w 0x71415084b90a56 0x3b430040cf80ba 0x17452a41c581de 0x14943dd405d819e) (w 0x1742ee40cf8542 0xbfe55d85d0847b 0xa7c298851900ba 0x1742e984c70ba2)) (q (w 0x14e427085ec8a73 0x179211ec23d00ba 0x9543ac85311032 0x152a29cc5ed053e) (w 0x5422a2c0c1017e 0x17422f8c56702fa 0x8f611e805d0a72 0x1aa229cc3c10da5)))) (q (q (q (w 0x1a8a2e8c70f12aa 0x256a310c6e109c2 0x156a365c291051e 0x1c3e00680070022) (w 0x1eb626184bf0d9d 0x1eee2f584b70bc5 0x3400380110aa9 0x1b6c1e086a08fc7)) (q (w 0xa4c0dc81029033 0x21860f182ae906f 0x146c24c80a50935 0xffe25f83fe814b) (w 0x17602e823d0bbd 0x9ea11ec8a30ccd 0x21be2508a8d0146 0x19e2443c11d1165))) (q (q (w 0x1d2411e48a395c6 0x1bec30b867108ce 0x16e211ec73d00ba 0xf0c2dc46fb823a) (w 0x10741c58aaa91ef 0x8f612a823c9253 0x8f433b8779116d 0x19e426f861708ce)) (q (w 0x1763ca805d0ce2 0x1f7211ec0ef0bf5 0x13042e947798356 0x12f431f48b78bd2) (w 0x13b436b49558982 0x2672274c4e90cbe 0x44546496f89ba 0x31c546497d818e))))))) (q (q (q (q (q (q (w 0x8ac11c849a930f 0x148c370422b8a36 0x13b432042398a5a 0x15bc2ef449b8c5e) (w 0x9ec3b380f08a5b 0x4a409185988ecf 0x4a4099858e933b 0x14641ca83b0934b)) (q (w 0x28544c343b18172 0x444af49878022 0x12e405c85aa92bf 0x1f8e36087e29367) (w 0x6724afc69d12bd 0xc0c02d419d8afe 0x284e1ca85ac80b7 0x1a7a511c0b90df9))) (q (q (w 0xe542d14a2b8986 0x290e25c86a6946b 0x1b7a522c4b90b95 0x2b0433c4a658972) (w 0x70402e85d7133a 0x1742cc839507ce 0x11ca545c3e70382 0x3ac3544335866a)) (q (w 0x12dc3304aab8cc6 0x3ac2ba4abd8cb2 0x44408680670af6 0x12d425b86ce9583) (w 0x2b5625e86e2958b 0x20ae370882b0db9 0x2b165628ad50da1 0x1b32415c82b0dbd)))) (q (q (q (w 0x286a56ac6dd097a 0x286e0068169000e 0x197256bc0eb1149 0x10cc26648239046) (w 0x2b7e19a856c95bb 0x2b8e41f86fd0b79 0x107a573c0ed0b21 0x2bae0ba8ae9831e)) (q (w 0x169a387c5c10e1d 0x130c2e14aed872a 0x2bc61ca859695df 0x1672579c8470da5) (w 0xc3c0de4af5872a 0x122222cc45b08b2 0xf5c02e43c98792 0xf5e2788a6280bb))) (q (q (w 0x39a398c23b0e61 0x1d1c13440e781de 0x239e16a88e684d3 0x240a424c4f11091) (w 0xb2c39b490389e2 0x29362638a4c8e6f 0x23923dec4b90f79 0xa7452848e5841a)) (q (w 0x22461ec8890853b 0x23ba378c29f0de1 0x4dc54248ef89e2 0x1bde09b86f694a3) (w 0x133a52cc12514b1 0xa7c1574a638a52 0xabe1f28a9e853f 0xd32475c16511d5))))) (q (q (q (q (w 0xf64426434d82ca 0xf661ec887e909b 0xac21ffc4e507fd 0xf415844e58a02) (w 0x226e26e889a90ff 0x293216ac2d50e6d 0x27ac10f47378556 0xd360fc834c843f)) (q (w 0x1392426c11d1099 0x6c43ee44e58a22 0x2a1625c8588949b 0x68a54fc4b913fd) (w 0x11543574af78356 0x111626e844495f3 0x2bee34d86fd0ca5 0x17a257ec2c50931))) (q (q (w 0x225c1d74aff897e 0xa2c505489787f2 0x282e41d83f88517 0xe7e1fa839f11c5) (w 0x225a501c0b91405 0xf5640a83f907aa 0x53a40ac3990b49 0xe4c3294b01842e)) (q (w 0x1b5c23286ce9607 0x1b6c23286d28d9f 0x2c1e2018940960b 0x1ada584c19113e9) (w 0x119432c4b0b8726 0x11942e24b0d8cb6 0x11943504b0f8b86 0x2a8c1934b118d3e)))) (q (q (q (w 0x2c4e30186a29547 0xcaa38ac7150bc5 0xb0400782c300f6 0x118432c407b8012) (w 0x11843564b158cba 0xe4c3584b178d62 0x2c0c3304b198dbe 0x2c6e1ac889e9607)) (q (w 0x30c009809b139d 0x1f7258fc9a1163b 0x5bc4e24b218332 0x26744d285d69647) (w 0x19e42148674964b 0x9da214c66f0ce6 0xa842144b278522 0x23942594429807a))) (q (q (w 0x239610c84f10ace 0x1d1c594ca5b0c95 0x10a61c984289657 0x60605f818111e9) (w 0x2b1421487f50ed5 0x239407785b88853 0x1dae2eb85fb023a 0x152c2d780ef11c9)) (q (w 0x1dae3b5812f0252 0x19ba214c8430851 0x180c32848e5908e 0xa242728518965b) (w 0x1c1c2f14b2d965a 0x2cb457947078252 0x236c06d88e50e0e 0x179a214c4291656)))))) (q (q (q (q (q (w 0x1b8458987078252 0x10a61c984290ce6 0x4742dc80ed0479 0x864546423d8bae) (w 0x17dc27785fe91cb 0x2c4e277866695e7 0x9a237dc6fb0bad 0x11b415a4b2d840a)) (q (w 0x2c4c32543ef87de 0x23de47b866688db 0x16ba1f7c3ef0a31 0x4be37d812f0252) (w 0x178a37dc1290a95 0x1bea589c66f0252 0x8f6097823d01da 0x11b237dc6fb0bf5))) (q (q (w 0x17aa597c9bb0252 0x13c440b4b318542 0x19dc59888fe902f 0x10a436f86d108c2) (w 0x10a427a86a691ff 0x210c562442991fe 0x2cc609485ea91ff 0x2cce1f583c11609)) (q (w 0x19c259acb110a31 0x37259bc66f08ca 0x13c4894b398286 0x2cee036892c9227) (w 0x72652d81c90cf1 0x2cce1c98b330a31 0x11942b14b3d958a 0x72459e4b3f8aa2)))) (q (q (q (w 0x12dc59a41c99086 0x724333869f14b6 0x139614484e48393 0x2ca65868b290a31) (w 0x2ca659487471665 0x12dc33784e50da5 0x13960e48b29157a 0x200a591c1f51645)) (q (w 0xc8c16882d90612 0x1c7437242d9913a 0x7d40b781da9007 0x199c44986a89653) (w 0x72427286510e8e 0x2cdc28c41c991b6 0x224e3f2832289cb 0x28ea46dc35b1305))) (q (q (w 0x11429a4983828a 0x28c1b04b33809a 0x27be05089ee966b 0x2c4c2348ac510b9) (w 0x21760e4879503d2 0x8f259ec12909f1 0x1daa11ec12f01de 0x14620c0cb250302)) (q (w 0x12dc2348181165e 0x7243ca81e91626 0x10fc266418190ba 0x2cec3e0819b0066) (w 0x7dc59281151646 0x139228cc3e712a2 0x1dae3fa84e5896e 0x9cc3b581290e29))))) (q (q (q (q (w 0x2c9458984b70fea 0x10fc23f47158392 0x40c1e782d1061a 0x295c14980570376) (w 0x92c1ae816f049a 0x1c54421821b014e 0x146437d80bf0156 0x2c944a8812f03ee)) (q (w 0x6040e4811507ce 0x27cc37d43cf8852 0x1466019877e88ff 0x4a44ad80750549) (w 0x92c0b7824d09ca 0x2cbc23f80a10136 0x8f40fb8b2b1496 0x2c944a8812f1626))) (q (q (w 0x72408a83e7079e 0x19b20c0c4290302 0x28420e4c5e10252 0x5dc5394295852a) (w 0x7840c68b20879f 0x68c4ba447f83be 0x1c56446813e89cb 0x1dae16082c30645)) (q (w 0x1e263c4840b094d 0x1f06205840d08f5 0x76a238c1e708e1 0x58412d485d83c6) (w 0x6144e549f382ce 0xdac1bb849e9397 0x24c60cf89309423 0xb1c16280131265)))) (q (q (q (w 0x37411980b29267 0x292e39d8ae28167 0x15ae092811b0ad5 0x175a43ac73b10e9) (w 0x4a433848b19162 0x4a43334a578d5e 0x295c2f24ae38bba 0x2cae0f3871e9643)) (q (w 0x2cee2ee811b0b79 0x16e42cc81170bad 0x2d0e090858c9683 0x19921f5c73b07d5) (w 0xd643134b458242 0x2d26256888a968f 0x29fa571cae30d35 0xc344554a7f8e76))) (q (q (w 0x19dc25b866e9157 0x10f652f843c9697 0x2d3629085250ce5 0x2d0a4cac9950bcd) (w 0x2be43584b438236 0x2d3e2628a8095f3 0xfe21dac73b0769 0x177a1a8c351027a)) (q (w 0x4bc33485bf0236 0x43639d810c96a3 0x1c021a9c1f706a5 0x13bc43a47018e76) (w 0x2d4e37e85de90eb 0x19e25aac4c50c71 0x14ae3ba86e70a56 0x2d0c2c7812b0b5d)))))))))) (q (q (q (q (q (q (w 0x28842f3412b9682 0x173408d86788eeb 0x2d0631385d69443 0x2d0e35485250ccd) (w 0x13de22a852109ed 0x2d5e1098199018d 0x241a56ec15d15b9 0x2d5c13d490791c2)) (q (w 0x1f044204b5784fa 0x24ae0bd892a96b3 0x3bc076814d118d 0x43e39d810e96b7) (w 0x240402580ed0299 0x4a42ea4b5d941a 0x1ab25afc64b0ca6 0x3b40a84b5596aa))) (q (q (w 0x3b40a6827896c3 0x241e47089070e46 0x1ada5b0c0ef16c1 0x39c0064af995f2) (w 0x2d344ab867881cf 0x2d360cf814c92af 0x178211cc23914a5 0x15b2529c5c10236)) (q (w 0x4b62b585af025a 0x174a2b5cb310d69 0x2832598c6390252 0x4b25b1c9010096) (w 0x2d9608a83f906aa 0x2d9e25d84c10dc5 0x2d9c32284b50c8d 0x44639d811096cf)))) (q (q (q (w 0xeda089c73b0225 0x1cec1c343b78e76 0xe2639d8388870f 0x1c0a1c2c73b0709) (w 0x1cec3c747038e76 0x228639d88a08f1f 0x20fa1e9c73b07a5 0x1cec454483f8e76)) (q (w 0x232639d88c89153 0x219a14dc73b0535 0x1cec0f448678e76 0x18ae39d862a83d3) (w 0x2032486c73b1219 0x1cec2ae480d8e76 0x219639d88648abb 0x226a4a6c73b1299))) (q (q (w 0x1cec4c6489b8e76 0x2b9639d8ae4931b 0x218a52cc73b14b1 0x1cec06748638e76) (w 0xec639d83b0819f 0x211a545c73b1515 0x1cec38248478e76 0x20ae39d882a8e0b)) (q (w 0xae2560c73b1581 0x1cec22242b98e76 0x60639d8180888b 0xfba214c73b0851) (w 0x25d442a43ef8e76 0x2da64bb873b8a36 0x1d7a209c0210825 0x119454045ef8bde))))) (q (q (q (q (w 0x2dae29186e48ebf 0x2db637285250ce9 0x80257ec2c715f9 0x10bc24188bd031a) (w 0x175a100c4570ace 0x135c23d4b6f87c6 0x12641a788050402 0x2bf41d3879d093a)) (q (w 0x290439885d28403 0x2dc605d83848f3b 0x2dce28085990c62 0x14942d68b710c91) (w 0x115c45e850116e6 0xd3c40285671132 0x2bf41d3838b0812 0x16b2100c20106b2))) (q (q (w 0x1a0a5b8c5990a4a 0x149433642018402 0x14943324b738d92 0x2ec1c34b758d32) (w 0x2de61ac838496ef 0x24245bdc4d7094d 0x2dcc5ba834f16fb 0xc9c0308b6e96ff)) (q (w 0x10bc25381150a0a 0xe9c292859916fe 0x2dcc5ba834f0a36 0x1841f185ec96df) (w 0x141421784a7064e 0x4545b98b75069e 0x238c5b785ad16fa 0x146c5b98b75069e)))) (q (q (q (w 0x80626a83a70402 0xd3e2eb811f07c5 0x25f21f1c79d070d 0x261a5b7c683095a) (w 0x8043f84b7d831a 0x17b429285d68403 0x2e0608f857696ff 0x2db4100839d0fe1)) (q (w 0xb9c00189468403 0x1dbc4208b6d852e 0xf945b98b750402 0x210421c883c9083) (w 0x8061a18b730402 0x96012801905f1 0x772011c0230305 0x28f2420c1db112a))) (q (q (w 0x44244ac10d0dfa 0x1bdc2e44a3d80ce 0x2e1602981029707 0x267a5c3c23504b5) (w 0x1fc24e5c42f1396 0x73a5c4c6c311e2 0x18a41f2832702d6 0x129c395841f03c6)) (q (w 0xe741a484031302 0x1a443618b89100a 0x131c322850f0a22 0x19d20e7c7ad085e) (w 0xf2c2e481190df2 0xd1407a83f50b0e 0x140434886c30b9e 0xf940e786dd0a22)))))) (q (q (q (w 0x16a446186a48693 0xfe455083a70b92 0x144434886c30692 0x184088434987ca) (w 0x2e2614686e49303 0x140433a82b10b92 0x17a41a481150a22 0x6ac2018a008a03)) (q (w 0x2e2e03087029403 0x2e3626386450f0e 0x21f417b831d07e5 0x2144395842503be) (w 0x5e45c684031402 0x19d41f286910d86 0x73e2638645039e 0x2e40e78a590c51))) (q (q (w 0x4ec33a85a90b0e 0xd2408a85010272 0x10920e7c5e90f5a 0xd260be82e50806) (w 0x99a0e7c1cf1559 0x15c0a041c38386 0x9544e141418116 0x73c2638645155a)) (w 0xa03 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(17,1035927981128999055),(18,8560262142083443318919),(29,1486246156249423899),(30,516126),(45,7674764379497606234247),(46,123160269013145),(47,918845935957803149),(61,122058878337168),(62,544998782937538582),(67,53199119357155448965939336),(72,65591900352349801517555852),(75,8117414157133615882380),(82,73753441132048326315131060),(89,534854175943384603354314457224),(98,12215058583),(99,1026919683100868776),(103,309520676490623888115099762719),(106,131948845293658),(109,16108011631),(114,85768014356507),(115,68916999808162835058630795),(121,12483526811),(122,1026944424327389378),(125,74959156740739992966660127),(126,15436529783),(134,279240771163602966),(135,279240771163602958),(136,279240771163570190),(137,279240221072211982),(149,10470228001),(150,85771571175457),(151,10469777441),(160,4543774787473436254814842137985160),(164,11289920815357093109778),(165,873790146729820294),(166,873792345753075846),(167,873796743799586950),(168,124804368777350),(170,14905419600110310195234),(171,873791246241448070),(172,873793445264703622),(173,873797843311214726),(180,107214464712872),(182,436884901674082330),(184,792729753027199111),(191,8523413684433464967302),(192,614087780911355058662230925409),(193,1035927981128999046),(203,2150183021712667094620374800023562),(206,810742502202146832),(208,837765199746654346),(209,95669055742090),(210,102266125508746),(211,102266259726474),(222,8744693534779314937998),(225,36874451373274354178801679),(226,8264983604474263158880),(227,119304729878550),(228,15368724513),(231,133056007430258),(232,33249260347934903093248014),(244,11677450286),(253,132506654679185),(255,131953275027600),(256,1121528813466951794),(261,544999333096251417),(271,8892326058356624605360),(272,66498483964537087903039633),(273,8929061901822569136274),(275,1427417854162581457445396562946634865632149570),(277,1094498969231794357),(284,16107962497),(286,842258351462817825),(306,37783433278374451018612767),(307,549472143847800858),(308,549471593488007194),(313,1253439),(325,4612231017210325721117),(330,4868283440633973982109906030952586),(331,75868581678501767388086406),(332,9224214308953087246490),(333,5050916748228279694518374927654944),(334,4722659249834464370713),(335,576496490458251311),(337,4353949547791886106646),(338,8892109854235006476430),(339,409860003831472142),(343,75264044999739702894657693),(347,15906513068),(348,7919394838),(356,14794739153262386675778),(362,8892344075503443116185),(364,9150670554528870957254),(369,9224214307853374431371),(371,8486502187386436911298),(374,132506990485703),(377,119309226336310),(379,16108036313),(383,11677851678),(385,13691871370),(410,4612194984015662809105),(413,1026937277300359313),(415,132506050961550),(416,72541305137525238454935584),(420,133056410607751),(421,68917073752787108832157841),(422,9187564032778806075537),(423,288264462690033678),(424,8302034751047320412305),(425,1085494517279613073),(427,72543814318143399229784206),(431,16242082003),(432,14228807826),(433,16242073746),(434,9224493566767822184658),(441,1126033512673779925),(447,3947895998188370518033),(449,63228026224710),(450,64877092290582),(451,64877092192278),(452,64876689539094),(456,1116994973847191595),(463,596756016009306079610210091161),(468,9187505488733100589209),(470,123159866613912),(472,2596440616365724281624379414274073),(473,549489738181656650),(474,549489738181656602),(475,549489738181591066),(476,549489187821797402),(484,4612231017210728382493),(487,837770147750035591),(488,15034196124),(489,508960090112655377),(490,9150598492535846600856),(491,1099011913835569335),(492,517967289569181718),(493,576514084523606048),(494,3579078210303484485654),(495,63228093358154),(496,517963990832504857),(497,819738702984708166),(500,1085463728604979342),(501,576514084792107040),(502,4722929486155488034848),(503,2596450522304480526742089292562464),(511,517972787932577842),(512,1022413884181561479),(513,1982691),(514,14462751814677760114728),(521,824254950485975175),(532,9150666050929242931297),(534,14905523218638552064018),(536,563016478237351968),(542,9187577558973267247304),(543,1117020816129196200),(544,1117024664621220008),(546,2596457949944827000563421409927250),(549,563012083009732682),(556,1080994213435416718),(557,16108069036),(558,15906611372),(566,12483256384),(568,38689795687284131567771695),(569,563012083009585200),(570,4722875446807511826479),(575,8412557569709665730702),(580,563016481593065532),(582,6899906541816393212043),(583,6936818045461833506970),(584,136905372278929),(585,1090003059340124272),(589,102266796204086),(595,132506722107595),(596,436897547735801887),(600,134706416484532),(601,9224489063168194543794),(614,132506721845420),(626,9224214309502574755978),(628,16241868923),(634,136347697217627),(635,4612235521361185693788),(636,98967590600768),(640,133048893849689),(641,837766299459616934),(645,72845455256526777952116878),(649,999910730995187850),(651,1126002723126616218),(652,8486398574354611904646),(661,2031745),(662,1008859096780374042),(665,14351864145614343323654),(666,1035949973643051142),(667,122406174417886809864421391),(668,1035883995898552411),(671,3318037),(672,14499591248083033849922),(673,14647165200672710262850),(674,824242854582894622),(675,3186995),(676,842269349196734606),(677,80273610948638),(678,14315123807345938333762),(679,1026942225639629000),(680,1035908187906162790),(681,1089951383434608754),(682,1080944184179867760),(683,15052993570294320398402),(685,702641815480746012),(686,576523981604872254),(687,1116972981198831736),(688,9187568547375831818456),(689,80273610948714),(690,68723839295536),(691,1884387),(693,1117015860943790113),(695,30238717501466),(696,62126769430560),(712,684627416971264024),(713,596757225045801650684908077250),(728,3579078213603831308302),(729,1121528813870399686),(743,9187505493132019638466),(744,123),(759,8228090126223656927371),(760,1022417731935420554),(761,819735405792378934),(763,837749804301860922),(765,80273610948672),(766,8191291227412979114123),(767,80273610948698),(768,1008886590141939808),(769,563003285842886688),(770,48383209693215),(772,309518259081850649407048310815),(773,8854982147566855520281),(774,1085495065290571945),(776,98967590600828),(777,819754099772031030),(778,116009685147786),(781,10470252679),(783,131948845154351),(784,16107135088),(785,1094478076094660755),(786,127008761110663),(787,562999986703556637),(789,563003285641371677),(790,4612231007314720849945),(833,1126034063570518228),(869,851283145185796126),(871,133056342933615),(884,1035906536960811024),(885,1026942225639678146),(886,122059348320398),(887,131956831797359),(888,576496489585704977),(889,3579078213603831504927),(890,9150422796067836272662),(891,68917073752772812697968785),(892,4722875425365826994193),(893,657601420891791393),(894,409860003831472150),(895,1035930175721955355),(896,576525630872182843),(897,292751570045681678),(898,4722915986902954598462),(899,1080925489730166817),(900,576527280542384183),(901,1491007),(902,1523835),(903,810742502202245148),(904,16644882551),(905,3357586677029776121870),(906,37887561971741591115318282632255701136),(907,8117409665079062012051),(908,16644489335),(909,136354878374007),(910,4612122917624928018464),(911,481917598943272974),(912,123154966519841),(913,8965991420966902775942),(914,1013431975237787790),(915,16645005524),(916,132506990739681),(917,1044962122311065775),(918,9187564043226314105007),(919,68308736531263476317208622),(920,10200997911),(921,132506252411040),(922,4722659249834732945440),(923,3691298847),(924,309518560870439562514044026911),(925,564568062428483457799081492630),(926,1835137),(927,707150362641645626),(928,80273610948732),(929,30238717501454),(930,16644014199),(931,516155),(932,12214788160),(933,12214788126),(934,12214829175),(935,1040432131183337622),(936,1117015865104736310),(937,136354475204704),(938,563012083009683516),(939,136351925067834),(940,16643973150),(941,136351656632350),(942,102816082608267),(943,4722915986902551945278),(944,67404772622489923173589149),(945,6899893027719043416128),(946,1126033512875180210),(947,75566091820550744108662930),(948,9150287688076196315167),(949,14899871939),(950,16241320000),(951,2048225),(952,576514084792041504),(953,8658034718),(954,72540161344831919896117277),(955,138001259323422),(956,1026919682966642856),(957,1085494517078286505),(958,37783396492999086157029405),(959,126457260597382),(960,100061598179351),(961,16107036702),(962,1044962120432017583),(963,1040432130981970062),(964,9150670554527931392200),(965,126451555549267),(966,85766269542459),(967,4612217506412718727230),(968,563012083009781840),(969,138001259323456),(970,1425471),(971,15503745190),(972,1085491216999882918),(973,68727597850649),(974,12215058455),(975,842269899086766219),(976,102816149790859),(977,127558852468871),(978,614091105974070521880817033383),(979,16107036775),(980,132506722246832),(981,16107552879),(982,16242229367),(983,123152752181295),(984,123156980162656),(985,15033663581),(986,1080987070167130256),(987,6862625694617493258272),(988,1040453573673074823),(989,136354877857822),(990,70376865300505),(991,517946946456313882),(992,16175112400),(993,37783433404501632085671978),(994,132502963716265),(995,132506252296327),(996,824254950418817166),(997,15906472108),(998,137451504312474),(999,9224394456786271568042),(1000,136347294523422),(1001,119302514991135),(1002,999913476620140679),(1003,37783433413511580656222258),(1004,837765749099577482),(1005,433330398336668531378723717152),(1006,1026919682631098536),(1007,851250702679785504),(1008,797207507151339552),(1009,1080962878159519856),(1010,1085492868750647490),(1011,8744333220418295660604),(1012,8228090130622240235674),(1013,531454995955179545),(1014,103915594293390),(1015,96218677321870),(1016,132506252443864),(1017,1049409090042642520),(1018,1982587),(1019,1080959577744744497),(1020,1080943079768596527),(1021,1040432129505370247),(1022,702630265642000443),(1023,8412557571358731739286),(1024,1080963428250878096),(1025,73144218381233068387606560),(1026,9187505493132019597506),(1027,37783433413511580656353362),(1028,16644415640),(1029,1121529364297220297),(1030,544988887132012576),(1031,132506252296390),(1032,1121529363693240532),(1033,1094477526070509718),(1034,83571004751961),(1035,1094477526070542490),(1036,7114334301),(1037,1117024664621293736),(1038,999907979330437259),(1039,136905573990569),(1040,6715398548333900587023),(1041,131953878589552),(1042,9187527987483609186358),(1043,279240771163602969),(1044,1094498968359362743),(1045,9150675063618673688638),(1046,563013181447069725),(1047,562985691710226461),(1048,544971293200973856),(1049,1121528813870252208),(1050,8523413698176957669542),(1051,544750745893543643508466991252),(1052,1013431975707648145),(1053,8412728726838417309849),(1054,1085495068847743184),(1055,265729972281516054),(1056,8597218666330316988586),(1057,16309272763),(1058,122059750596747),(1059,4722915988552020713534),(1060,1099011914909311159),(1061,137455598461123),(1062,3579078211952684802070),(1063,1099011912359174291),(1064,136904701657289),(1065,15571148995),(1066,68915671624575129729958038),(1067,1085494518957400233),(1068,563016480385097760),(1069,698092029250625561),(1070,96218677297201),(1071,563003284097818649),(1072,797207507151339580),(1073,4501537039220809932862),(1074,4722929497701635285054),(1075,5050916748227246654317405447618592),(1076,122059750981767),(1077,64874877435935),(1078,9187573055923462873301),(1079,9224466535821658775730),(1080,1085463729074946190),(1081,576514083986341913),(1082,414381199000559647),(1083,4612235510914348630090),(1084,2515308503280075497729613917339700),(1085,100067437764751),(1086,8412728729037172129949),(1087,576496490458120222),(1088,127008761110697),(1089,1121523315976364201),(1090,127008761045127),(1091,436899195325243421),(1092,36876591452328371157786706),(1093,1121530463808970968),(1094,564568668182813988854263464093),(1095,6715051742027816812576),(1096,4612194978517701885969),(1097,72846193346994698397991106),(1098,56220806406092907102855190),(1099,74961702850853658038632600),(1100,1121528814205984976),(1101,4612217506412920422462),(1102,122059750998214),(1103,66525956661273),(1104,436899747295928352),(1105,1007680),(1106,3578947591070816616470),(1107,4501442453732627988506),(1108,576527829895200823),(1109,132505983885488),(1110,95669055742107),(1111,4612231017210325770269),(1112,4612122900030057349150),(1113,409857804808216605),(1114,1126033512673747122),(1115,133053121749022),(1116,132506722107596),(1117,9187573055923462799573),(1118,136904432869548),(1119,72846488431799445993537568),(1120,1126002723327918234),(1121,409861653031788569),(1122,292768062720131097),(1123,7158129430352400441490),(1124,4722911481653858361406),(1125,616564265231199967617458257975),(1126,1121529913046163637),(1127,576529479901274137),(1128,279240221072236561),(1129,85215842402335),(1130,4722929499351238410332),(1131,1085494518957547718),(1132,9039909001651069100186),(1133,4612235520810356006938),(1134,127008761258150),(1135,75566792792319196128297106),(1136,9224218816400803995787),(1137,596756016009306079611418329248),(1138,9224466535821591634066),(1139,132506655137993),(1140,941322697374924832),(1141,75264524556531677361733805),(1142,1040428282691272873),(1143,1117026313418793143),(1144,75264561580636860640370904),(1145,75566792796825545340256426),(1146,842273746773524627),(1147,85768417288256),(1148,819740898450972726),(1149,4722803382617142657056),(1150,132506655072457),(1151,1117019166324777079),(1152,9224466514930870706330),(1153,1121529911972421813),(1154,9224214307853508649130),(1155,619043469044415206317259726982),(1156,1035949974650224842),(1157,999910181239398539),(1158,576523981403512894),(1159,9224218816399394660499),(1160,810742502202212376),(1161,122059750727819),(1162,4058576456583313965070),(1163,1126003273486385299),(1164,999910181239644299),(1165,9187564041576107311298),(1166,132506722107561),(1167,3357586662186302021646),(1168,409860005374984223),(1169,1094477525197996179),(1170,873796744135131270),(1171,1067467474655035534),(1172,8560329705974532038747),(1173,1040428282691068039),(1174,1085463728873414798),(1175,14564352146),(1176,69520134529876093897367686),(1177,1126033510593151158),(1178,75566792792319196463841419),(1179,6161743979463571816470),(1180,96218677297287),(1181,1085495065357689003),(1182,7489927593560938135594),(1183,102266259726479),(1184,127008760782983),(1185,1121528813870399654),(1186,564568668182836511250043895965),(1187,14832722058),(1188,128108541304966),(1189,126458401448070),(1190,563014832191529019),(1191,63228026224662),(1192,15033565217),(1193,12214788186),(1194,126456051982451),(1195,1966209),(1196,1089970077414260850),(1197,98967590600734),(1198,837768498281513018),(1199,98967590600794),(1200,8412526042313250930856),(1201,98967590600810),(1202,56826413423925238221193362),(1203,819723304050090010),(1204,75565021909394468820607146),(1205,75565021909394468820607149),(1206,619026846056105053289840967710),(1207,1007731),(1208,824256600088977543),(1209,788210208736329792),(1210,137451504312490),(1211,11745444009),(1212,14832787602),(1213,9224214306203972616334),(1214,75566829870479118196637864),(1215,1067475719784079514),(1216,644048833722179606),(1217,4543804506497413293108400376414352),(1218,9187577554024525258919),(1219,9224466536920633409704),(1220,9224218816400804126867),(1221,995390085313699978),(1222,576523981403177007),(1223,8375371309099063795754),(1224,4464548950739855573017),(1225,819740898383626271),(1226,131949784834078),(1227,127005405601927),(1228,792729753027223687),(1229,56523923687580200839815198),(1230,83569393541151),(1231,9261310487122358526118),(1232,96768768532615),(1233,1085466478122491934),(1234,83569393803297),(1235,10268631070),(1236,1007646),(1237,12483682473),(1238,1121528814205984944),(1239,596756016009306079611686912194),(1240,61357486846451205206925359),(1241,1116976278457802775),(1242,6510321694),(1243,1121523315976298665),(1244,123708615549073),(1245,12483256350),(1246,123155503849561),(1247,136354475475033),(1248,123155503726681),(1249,1089994265327452249),(1250,96768768655499),(1251,128104850071694),(1252,122059280728202),(1253,75869282744861204879466665),(1254,136904567423128),(1255,619028659481759488027248484486),(1256,4169432588351288246319),(1257,562985691509030944),(1258,4501537039220809932831),(1259,4612235521359776063548),(1260,563014831989858363),(1261,576496490122706976),(1262,73146875099735434166681735),(1263,4612235521359776063517),(1264,128106460790951),(1265,1067455378080784550),(1266,601694174053664785228046057536),(1267,96768768458791),(1268,63227824750656),(1269,16175112368),(1270,1040455772763635855),(1271,1126033512673271955),(1272,67103057473724805773148186),(1273,15369420952),(1274,9150666051479267508390),(1275,549502382565310490),(1276,96217066496030),(1277,63227824422934),(1278,4624869764775942602002249773301894),(1279,1116991675178483832),(1281,8929232990774417940505),(1282,9150675063626660118694),(1283,85772310077578),(1284,936859236700373130),(1285,564568668182777957857818312857),(1286,1094478076094898346),(1287,96768768655495),(1288,1094498969097773234),(1289,83571206004825),(1290,124806650757288),(1291,74962256293718160435437736),(1292,8412557571359201657000),(1293,1026919682631073959),(1294,4612194984015260254237),(1295,4612194984015663161404),(1296,85770228736031),(1297,409860003831472153),(1298,6899906541816393212058),(1299,6936818042713054355603),(1300,11409891391),(1301,15436013658),(1302,6457018031068129869854),(1303,85222285762590),(1304,15435948079),(1305,85765866643483),(1306,1035911484024823897),(1307,8892357563211104788625),(1308,1008905284121591904),(1309,544755279439118145865691332752),(1310,2287607951916737413137),(1311,102264782405655),(1312,100065758928919),(1313,16643973210),(1314,136349911801884),(1315,1035926881885814886),(1316,132506721845393),(1317,702593979610554390),(1318,1067478468093370536),(1319,4612194984015327404091),(1320,8412728714190879137937),(1321,125904550895649),(1322,15033393248),(1323,123152416120863),(1324,292759816382890001),(1325,532543),(1326,516143),(1327,16711983320),(1328,1035911484024561697),(1329,545000433883291736),(1330,136355548946544),(1331,644064778452729887),(1332,9224218816401206624403),(1333,74962256293718159898493070),(1334,122059750948879),(1335,1040453573673099399),(1336,96768768688267),(1337,837765749099544711),(1338,4685689757393031021134186086137887),(1339,576496490458341408),(1340,68723839295520),(1341,9187564043776405405867),(1342,1085497267669303441),(1343,576527830432464955),(1344,576527830432464958),(1345,123709554950289),(1346,136349106495504),(1347,564568668182813981154997411985),(1348,562985691710447648),(1349,1004373092157882415),(1350,1126033512673460370),(1351,616567590700032066023480500418),(1352,8412728726838752854169),(1353,508942496181911584),(1354,68917073752787110309036226),(1355,616566985757479887895810031776),(1356,4612194960923368480800),(1357,616563056637872149712663191697),(1358,75264044999724857205956753),(1359,1116991675178483831),(1360,616563056637872157411526312093),(1361,67102836112797572002570288),(1362,616563056637872164009267445920),(1363,5050916747325275241643025536123037),(1364,53332220051488),(1365,102262903136283),(1366,16644980855),(1367,1121528812326486185),(1368,136347495702621),(1369,85769356435484),(1370,9187541494984761802854),(1371,6973711533059362496566),(1372,6715177846115918069792),(1373,7449468958),(1374,1117019163908300858),(1375,79171347521552),(1376,56220363553622502542663702),(1377,8228094636420488208523),(1378,136355684073591),(1379,619026542606899267359222423584),(1380,8929043849481914933274),(1381,15435948062),(1382,3691397151),(1383,1080949679992610877),(1384,1080949679992332315),(1385,1121528813870096557),(1386,1090003066655006832),(1387,29319808712331787262746646),(1388,96218610016391),(1389,136345952141401),(1390,132506654736553),(1391,43525941701110665952231454),(1392,1121495274805731392),(1393,15033122849),(1394,2596420805395902334351700926922783),(1395,56523075042764573104979992),(1396,1040455770616176806),(1397,1040455771018895529),(1398,1080947480969617497),(1399,126454307151900),(1400,837753100084912186),(1401,837749804301860987),(1402,83569394008153),(1403,97318457401482),(1404,131956428611680),(1405,8264979067331275907094),(1406,137455330025667),(1407,16241319966),(1408,7158178974346951868550),(1409,1117015865373171770),(1410,15436054639),(1411,133056410280071),(1412,9150666052579115155622),(1413,123153624801369),(1414,126456320352314),(1415,126454307086364),(1416,15435948122),(1417,126450683093025),(1418,1080990366889271354),(1419,1080990369439408224),(1420,1117024664016519257),(1421,116006597156889),(1422,75564800543955385998041222),(1423,75564800543955937297367191),(1424,15033253921),(1425,1085468127255666827),(1426,10201341985),(1427,6899884019420209848474),(1428,1085468127255675049),(1429,4169446081556575019022),(1430,806211407468380186),(1431,102262836568097),(1432,1008906376451637281),(1433,1035949970488909958),(1434,14228807835),(1435,15435948096),(1436,554662425350182837343914950792),(1437,85767947296801),(1438,6641602578036832870431),(1439,1035908187906162799),(1440,562999986703826973),(1441,1056858),(1442,107204598554649),(1443,950328246959071261),(1444,9187573055923462799541),(1445,136354877857856),(1446,7158178969948368552070),(1447,4722915982504236662839),(1448,15033663521),(1449,8264573740617845440534),(1450,1035951071812313184),(1451,619043470298793803329509327002),(1452,1121528813870358736),(1453,58639802126322834567553158),(1454,619043469044415206317796597894),(1455,123157785034785),(1456,1022419930287661190),(1457,9224466514930870706315),(1458,72846082666532452075839521),(1459,136355683680375),(1460,564568062428483459448483168406),(1461,133049564938337),(1462,75868581683012514377957570),(1463,619045284241105712912612556968),(1464,10201604120),(1465,1876097),(1466,1597569),(1467,531473139239411737),(1468,116006396297238),(1469,1121528812930728139),(1470,9224466536920633450668),(1471,1056798),(1472,648553532928286745),(1473,4908907692751886957474657011122204),(1474,66496823744058005491163275),(1475,134702389592216),(1476,1089933786349019165),(1477,644050482989621270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577932,get4 s2577932 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577932 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a428088030d49 0x73c35986750bd2 0x140610b8a26839f 0xf6a401c1290bd1) (w 0x2c0614a01865a 0x5040474a278006 0x22640db88328283 0x2e360e78a80836f)) (q (w 0x19d25c7c0eb0225 0x20c08548039006 0x2e4e10f83f69723 0x2a025cac7f51501) (w 0x3ac3524b9788be 0x19d409285e89733 0x46c5c14b9b8b0e 0x2e6c34886750bd2))) (q (q (w 0x200e40186b30d86 0x200c2d481210bd1 0x9344ac48038cea 0x2e6e05c83849707) (w 0xfea5cec6030d49 0xe541f54b9f9076 0xf0c28282730b32 0x2e8e11a847e9743)) (q (w 0x212433a83e10ccd 0x192c2b3870b046a 0x175c13985990e8e 0x1d1c325866d08fe) (w 0x93c23f4ba58f2a 0x19b45d283990cee 0x1c2c3ca87470c96 0x22225d2c2730b32)))) (q (q (q (w 0x19d41ac8671094a 0x8c433b884f014e 0x143412782350466 0x192c38582170a22) (w 0x1e423f450d8e8e 0x92c0a6820d1113 0x1fa25d3c19f11ea 0x5bc0e984f916b6)) (q (w 0x1d845b48ba702ee 0x1d1c32586650cda 0x15225d4c70b0f2a 0x281c13f4bab80da) (w 0x146c0cc876105c6 0x2eb6123870a8ec3 0x2ea42dc8b511741 0x2e863348667175a))) (q (q (w 0x2ea649c8077029d 0x23d45d3820d08fe 0x9143854ba78496 0x1e143f98676975b) (w 0xa423f8ba5049e 0x2e9c28885050042 0x1d1c32587950e16 0x19ba3f9c66d0cca)) (q (w 0x1e1433b84830c16 0x94c0c68321063e 0x8c4008847f0322 0xe543f985fb163a) (w 0x2eb43b082730b32 0x1e543858ba70a36 0x19b433287470c96 0x1d1c3258ba10eba))))) (q (q (q (q (w 0x9fa305c6690f2a 0x16623aec2170136 0xf943054761823e 0x144e289832a8c17) (w 0x12340778b2709f1 0x1472246c7470c96 0xc59947f38c16 0x9d42868678963b)) (q (w 0x1d1c32587630fe6 0x1e540bc866f02de 0x20b42dc450d8e16 0x13c428086750cce) (w 0x132412f89750462 0x1c2c2eb87470c96 0x1e4c31347f384e6 0x1d1c3258667164f))) (q (q (w 0x140614885009743 0xd6c33a85670941 0x9fc05186671682 0x13e428085b91742) (w 0x19e43f98677049e 0x5e40b7814b0a1a 0x192c332824b02ee 0x1c2c3ca85d70e8e)) (q (w 0x1e5403c8ba48a1b 0x85c332814f0486 0x1fce3a3864b0e16 0x53c3f98b0708fd) (w 0x83412182170cca 0x1e54385850d0432 0x53e33687470c96 0x2a8a286c79500ee)))) (q (q (q (w 0x1fb43398277009a 0x7740f1860b10e2 0x1c2c0f082430cf2 0x192c0a7819f0a1a) (w 0x25d23f9c7950e8e 0x199c3f9800d164e 0x12342dc85d70cda 0x1c2c0f082430cf2)) (q (w 0x53c0cf850d0fde 0x19c43ca87470c96 0x12360d984f8829f 0x1232286c0770f29) (w 0x17ec04d82770462 0x28a40f081db0a1a 0x1e543a3864b0826 0x1c2c0a78245048e))) (q (q (w 0x19dc4678674891b 0x8c412786790c46 0x9cc2cc85050ec6 0x1e543a3864b0e16) (w 0xe12282c14f0136 0x1d1c32585110f26 0x16641cc814f016a 0x9ce33b851d04e6)) (q (w 0x842fd850504a6 0x67c385814f0c16 0x1e543a3864b091a 0x11fc1278272891b) (w 0x1d1c325866d091a 0x53c123860b0f2a 0xd6c1d9414f8e16 0x12360bc842484e7)))))) (q (q (q (q (q (w 0x6da282c02b0a25 0xcb4406450d8686 0x188e54586688c17 0x11f2273c4e71501) (w 0x247223ec43b031a 0xf9439e443b8876 0x8041f08b7e8f27 0x14ac1d38b710716)) (q (w 0x1e565a1873d12ae 0x121c5b985610fe1 0x255c3ca852b0402 0xbec13945618e7a) (w 0x10e41738b4304e7 0x1fc41dd88f10ac2 0x2dd43c984ff0686 0x255c100848716e6))) (q (q (w 0x13fe3ca873d0a56 0x14ae006800713f9 0x15860f8893b10e1 0x1cf612c82570fb9) (w 0x214a3c9c9210c61 0x4c00a4795885e 0x48433447f3801e 0x296c0a748cf964a)) (q (w 0x24ee26d8a80923b 0x2a024abc067021d 0x13fc54049759462 0x28a64ba81e893fb) (w 0x2a0252dcac103d1 0x22543284a8b8986 0xa742cf48959496 0x292e27f86690c72)))) (q (q (q (w 0x27f2551c4650d5d 0x7c44b54b079462 0x276e09089da964f 0x2a025a0c0ed1519) (w 0x146c28b4b438a42 0xe061c0810c8a2f 0x13fc5b8c91d1501 0x2dd652e89fc96e7)) (q (w 0x24025bfc3470901 0x1c645404ba189e2 0x1c4017808e974b 0x8861e68220974f) (w 0xe7e16a887d073d 0xfaa5d6c061021d 0x2ec61c58baf89fe 0x56a5d9c4c70c81))) (q (q (w 0x24ba5dac9030146 0x2e1c26c4bb7909e 0x2ee65698b26970f 0x2eee22f84df1501) (w 0x21ba5a1c4df1685 0x8ae27882130456 0x21be0b98ae911d9 0x8e0ee802303b5)) (q (w 0xd42574c79d0e05 0x37c3e64351874a 0x2efe0bd8938977b 0x10825a1c45f1685) (w 0x2f060ef8483063a 0x10724b4c1d912d1 0x4e41cf4bc3863a 0x2f162338a80873f))))) (q (q (q (q (w 0x22b613d88ad04f1 0x2f1259ac36b1669 0x110c1db44df89be 0x11a4540444389fa) (w 0x12b45db8902978f 0x1dcc2f544ad9692 0xa4414789608ee7 0xca4177854e976f)) (q (w 0x35c01a4bc9864e 0xca40c3807f0032 0xb841fc82f90846 0x661f283a3086a) (w 0xd635881290ce5 0x2a0203fc51b0ded 0x243436a40d781b6 0x5bc11887e285f3))) (q (q (w 0x247408d882e9797 0x171c33986e10bce 0x123a5e5cbcb0522 0x93c415448f8332) (w 0x36c48e848f0fc6 0x2f2c0bc816f1742 0x3b40778554891f 0xbe627f82f89057)) (q (w 0x1b7433980db0f1d 0x5e40cc8a0d15aa 0x1b7256acbcb0dc2 0x1b340258a0d05f2) (w 0x1b7c24989de85f3 0x8d41278673109e 0x18841e385c70dc2 0x1f8c17c85550d46)))) (q (q (q (w 0x1b840b7817915aa 0x123c41585c71796 0x1f8a17cc91d02ee 0x8c40ed89770366) (w 0x19cc09282b4891f 0x76c03681e30b0a 0xbe40cf85e703c2 0x2222036c91d09fe)) (q (w 0x85c2aa820d0d82 0x1e1a036c2f900da 0x9443f144939282 0x1b41254889849a) (w 0x260423f406d85f2 0x48448e80b50d82 0x91c33985a70bce 0x36a17cc88900da))) (q (q (w 0x1f8458f84f1140a 0x169c2f381210a2a 0x57c444806d048e 0xbe433984ff0462) (w 0x136c42d87cc9283 0x179c48e812116e6 0xbe4339894114ca 0x1f8a17cc8890b4e)) (q (w 0xbe617c824f04a6 0x9dc4158045140d 0x1b0423f848f0826 0x58c0368245048e) (w 0x199a036c2f90332 0x2f2454142f99676 0xfdc1f2834500ea 0x1772209c3e5068a))))))) (q (q (q (q (q (q (w 0x123e1c183870f02 0x2a0226dc0e30b89 0xf941fb485b8f06 0x153c4a0c3451113) (w 0x1b5a4efca83074a 0x1b6c36c85c5115e 0x2ab45e286a10ce2 0x28162e8891d09fe)) (q (w 0x247427f87591501 0x19dc08d85ca95ab 0x210c1c88914963f 0xe9c1f284b90cee) (w 0x174448e81e916e6 0x196c27884a08723 0x46c0678215168e 0x17942b18011082a))) (q (q (w 0x20f435086710db6 0x28c419181fb03f2 0x143c55987ab08ce 0x78c1a28a050722) (w 0x2a0c1d38a5113be 0x1cc03083e50696 0x104c48e81e900de 0xc8e25c8a80842b)) (q (w 0xd141f28215064d 0x200c3a1421593be 0x19721c8c6450bd2 0x19a2209c6a301d6) (w 0x2f4086499d933a 0x1f0e28387c293bf 0x2dda502c1f511d9 0xe4c1f54ab38732)))) (q (q (q (w 0x1b7410086e29677 0xf2100c5210a3e 0x13a45cb45218556 0x197c3a381cf0dae) (w 0x243e04d890e89d3 0x2e425a3c0ed0201 0xf9402e4b77810a 0x2f2e3bc89ac9723)) (q (w 0x31a10fc6eb043d 0x9c40f04bcd83e2 0x2bfc5404bcf8a3a 0x167c46785de95ff) (w 0x79c23948cf964a 0x2f4e25f81ce97a3 0x13fc5ca4bd59502 0x20e409d8aa497af))) (q (q (w 0xc2c02f4aa590fa 0x22c0d781a280bf 0x13fc5e381e88117 0x2f662348b72978f) (w 0x2dd25edca130d6d 0x2be42384bdd8fea 0x11c627f86690d62 0x2e52576caed0d61)) (q (w 0x79c33c4bdf97a6 0x26d42ef4be18dc2 0x25440778b84936b 0x2dd25c2c11516a2) (w 0x7243554be38f5a 0x1fd43d58bd48393 0x86448e83e50472 0x1dc12181e08473))))) (q (q (q (q (w 0x8e611c8be5833e 0x2f9e3fa87ad12e9 0x10bc211831b036d 0x864063824317ce) (w 0x13fc48e81e9041a 0x2f9402e89cd04a6 0x273211cc3e50472 0x4342f5424384aa)) (q (w 0x2f960c987c2939b 0x177a25bc4b70e09 0xffa382c59f1406 0x115433843ff86b6) (w 0x11d42378be103ce 0xe04313446f89fe 0x29345e5438181c6 0x2d8c30d8bb504a6))) (q (q (w 0x16dc2788ba1141a 0x1e542e082810512 0x175a1a0c3410562 0xe0648e882f0702) (w 0x11d6332866d0fc9 0xf041eb8ae50c95 0x12ac45d866906d2 0x19cc44c847510da)) (q (w 0x19c422984ff08aa 0x19dc5e9850f123a 0x175c26386310972 0x113a229c4c30cde) (w 0x2b92227c5070a1e 0x2a942bb44758782 0x1c4c03080670dda 0x65422783e505f6)))) (q (q (q (w 0x199433684b90cee 0xd0c1298202889f 0xf944dc86ed0bfa 0x1f640ef819b009e) (w 0x5e425c86770f0e 0x130c33784c70c62 0x19a42278617175a 0x13fc13080eb08ea)) (q (w 0x2832227c6710a1e 0x93c4c387630522 0x1706278866d04a6 0x3b40c9898f1519) (w 0x141c2878901141a 0x186e5e9821909e2 0x1bb6456828f09f1 0x94c37682910c35))) (q (q (w 0x192c27882190b82 0x175c2298671089e 0x247433b85b90c62 0xe0425c8bd3098e) (w 0x2bb42548af8889f 0xcac19283e5065a 0x11443e1899505f6 0x64c283850f0c36)) (q (w 0xa401083fd141a 0x2a340a8817d1026 0x2d8c48080ed0432 0x1b52228cbd309e2) (w 0x26b412a84510ae2 0x664526877903d2 0x5740b18291141a 0x281a228cbd302ca)))))) (q (q (q (q (q (w 0x7a2171c74f05c6 0x114414c82e30682 0x113c1c0891d09fe 0x2f4c10c816309e2) (w 0x24042b38b408533 0x8642788aef0522 0x30440942e397a6 0xa445ae817d04be)) (q (w 0xb8c14c85cb0d2a 0x2f4c27883810972 0x6da14cc15d02c6 0xf04448864311d2) (w 0x22ec1d0825a85c7 0xd060ae8163069a 0xed422a85590075 0xdf411385430766))) (q (q (w 0xfac1978331071a 0x12e425f85070ee2 0xf04263863b0c66 0x15cc1a086430077) (w 0x12e43238bd305c6 0x18e427f863501fa 0x6da14cc4c70532 0xfd2171c165151e)) (q (w 0x1dbc14c437d87ca 0x25f214ccbd309e2 0xe3627888cd136e 0x2f4c1d9c4f10edd) (w 0x114401d863888a3 0x2adc2564451898e 0x209426681f50c26 0x130c5e984510c86)))) (q (q (q (w 0x131c07e84b90c8e 0x2df412b8ae888a3 0x191c2e9842f099a 0x3f45e9863d0972) (w 0x4e45204453898e 0xf941968aa10222 0x190c01d8bd10c72 0x191c2e9864108a6)) (q (w 0x131c31a863d0972 0x2f4c278845103d2 0x1834248882088a3 0x2f943204453886e) (w 0xe340b983fd03c2 0x190c030863d17a6 0x12e432380fd08a6 0xf94552438d898e))) (q (q (w 0x108c170803b0c72 0x18d431e84b90c8e 0x12a607e84c70c86 0x18e4196813b011d) (w 0x2ecc263803b17a2 0x208425481850312 0x114c321838d03d2 0x3f425c8647086e)) (q (w 0x22b201dc061098e 0x10020c2c21309e2 0x23340c289070fc2 0x18401d8613156e) (w 0x191c2da863508a2 0x13c425c84c70ba6 0x1f840ef403b97a6 0x2dba0c2c56702f2))))) (q (q (q (q (w 0x22d4207872704a6 0xe3610c84f11092 0x1840c287df1159 0x6165e9821909e2) (w 0x1b442e5817d16c1 0xe3425c84c3117a 0x1c0c2f5440197a6 0x100440988bd016a)) (q (w 0x2f4c1c681850972 0x61c3e687dc830b 0x6143ef8ba0871b 0x247427f82990076) (w 0xee227838117a6 0xf040c2caf107d5 0x100637c85748533 0xb8c19683ed0ca5))) (q (q (w 0x7a21f6c64f036e 0x11465e8847310ba 0x11441968b8b064d 0x112c1f2819305f6) (w 0x115414c8653089a 0x95451f83ed0cba 0x141c287891d09fe 0x196c1fe85d5089e)) (q (w 0x196425c8661117a 0xec263862f0986 0x15c432e429997a6 0x22f422784ff07da) (w 0x7a45e984b90cc2 0x131c317829902f2 0x2474261803b0cb2 0xfb609d8a9c8533)))) (q (q (q (w 0x22ec1d48af11401 0xb8c3f283390ca6 0x215c127895d036e 0x612171c6570c9e) (w 0x18bc25c866104aa 0x61632983c1098e 0x193c0c283ed0801 0x2f4c171865d0cae)) (q (w 0x130c32c84b90cc2 0x16dc14c84c70c5e 0xe0448e84ff0076 0x1444413403b889e) (w 0x9542d1418581d6 0x130c07e8711030a 0x1a3a0c2c4c30bc6 0x148408942998f2a))) (q (q (w 0x12c3c38b328227 0x25840b7850285c7 0x6160c28a2a8753 0x100616082c30655) (w 0xc1619583050651 0xca2100c2010dc9 0x6b4487444d80ea 0x28543b2444f8eba)) (q (w 0x13c440b81ad071a 0xe3611881870432 0x13fc158810f0bad 0x544162882888a3) (w 0x28344878453829a 0xe345d044a989e2 0x29321c6c2190496 0xe4c53144ad881a)))))))) (q (q (q (q (q (q (q (w 0x175c08c85768a23 0x2d8a2a1c12d0b72 0xcf400c455989e2 0x15d615088c48033) (w 0x188a110c13b0441 0x1564254460d89fe 0x60629481808953 0x241a294c4b50fad)) (q (w 0x13c45ae461389e2 0x188e2788b568c37 0x2ee210ac13d0429 0x27ac10f463b8f2a) (w 0x1bb63e0883c843f 0x218a173c76b05cd 0xab40e646f98e8e 0x1c4e1568ac0839b))) (q (q (w 0x74227dc52309f5 0xaac08641d188d2 0x139e25f84e68557 0x14aa156c2ad1479) (w 0x51c0cb452382d2 0x65e3ca8340828f 0x2b92171c04505c5 0x48c1d843418e8e)) (q (w 0x14ae29782b08763 0xaca1f7c53107dd 0xa44a5452f89fe 0x60626481808a63) (w 0x272a26ec4dd0a51 0x149c25b45298f2a 0x74615481d0896f 0x2352154c8bd1105)))) (q (q (q (w 0xc171451f8a3e 0x123e25f848e85c7 0x26b44198197056d 0x5c603c8170832f) (w 0xade33e84eb0d15 0x1372275c56f0c8d 0x13762ee85eb06b6 0x149e35b84e30ca5)) (q (w 0x7a2393c4c30bc5 0x61432c4747923a 0xe54301475d8986 0x284c1e0859c8ecb) (w 0x1f061ed8771072a 0x3dc079803f0215 0x3ce41b8104807f 0x1f0e2ea88b10bd9))) (q (q (w 0x1f5e3a7805d04bd 0x1f7e3ec819b03c1 0x19da01ac0350bcd 0x11b4540456b8ad6) (w 0x1d9e28d87668fc3 0x254402e80710a91 0x208628b823d164a 0x15b2412c9d30d6d)) (q (w 0x20de2eb85e703da 0x182433747c38f86 0x19a433c86310cce 0x20f63dd8a808c13) (w 0x8d4118884f0ecd 0xa3433147678426 0x4123c6c78d0b6e 0x7d45e6403f807e))))) (q (q (q (q (w 0x21765d481e0909f 0x244a0e8c06103a1 0x2cdc54048638686 0x220e2338a7e90db) (w 0x226633984610cdd 0x22b637084610da5 0x22c631f80bd0bc5 0x164e1b886eb0b25)) (q (w 0x235634e84ef0cad 0x256a474c1f5155d 0x1792480c1ef03e6 0x13342f3803d1686) (w 0x96412881910eb6 0x241e48085ed02ba 0x8844a5c3031371 0x3b4005827b0132))) (q (q (w 0x20e44a542218256 0x2c09582210a36 0x20e601e8a808443 0x174c2f18acb169d) (w 0x26a401e816f02e6 0x77a0b7c4ff0d96 0x24040b7894b80ea 0x2a720b7c12b051e)) (q (w 0x20f24b0c5db0bc2 0xf408a89610ee6 0x1dce46789a91596 0x1e7c2a58221119d) (w 0x5be0b787731256 0x14c13b822d0201 0x2bfa110c0ef033e 0x233c1d985d1007a)))) (q (q (q (w 0x5bc0fb878309fe 0xd442a7416f8256 0xf944dc8a830696 0xece50e85dc86a3) (w 0x1d542f387e714f9 0x17742f2828d078e 0x175c27f85ed1352 0x241a2a7cb510b5e)) (q (w 0x17923aac16f02be 0x17b414685e70766 0x16bc2a781f70bae 0x84c45b8a808767) (w 0x83627f803d041a 0x1e0c4d484ff1071 0x25c439e875a8a9f 0x9ec076854b0a9e))) (q (q (w 0x17843c1820d04f2 0x1d5436588e11352 0x8360b783b302c6 0x176c5ad8347174d) (w 0x45410687cd03ee 0x1162106c3b302de 0x6fc4c48b27145a 0x24044ad819900ae)) (q (w 0x176c08a88e1041a 0x6fe1d987550d96 0x266c02b80ab168d 0x2ae365890112b6) (w 0x1f445bf84f70bcd 0x17b438b845d04ae 0x13c42f489a90bca 0x17842ed807f136a)))))) (q (q (q (q (q (w 0x1bac082420d82c6 0x26840ee80dd04ea 0x152c038802f174e 0x2bc2ed85e1041a) (w 0x128c27b41058442 0x147c12b85ea841b 0x2ac08281f7132a 0x13c403f85e9136a)) (q (w 0x176c2f085ed037e 0xecc365811502de 0xbc043407f8eaa 0x1e3c2f6407180e2) (w 0x27f2055c5d7007a 0x1dd2082c03d0e4e 0x21f42d785ed0776 0x5be2eb85e10bb6))) (q (q (w 0x6fe217859311e1 0x5bc29288611155 0x21f42f685af051a 0x88601e85e10bb6) (w 0xb741b88b65105d 0x16bc01e83e50442 0x17940b785ed10fa 0x5be2eb85e10bb6)) (q (w 0x8864d4803d10b5 0x4ac1d9c3a71505 0x2a0222cc115025a 0xf426184ff1596) (w 0x27f201ec5e31352 0x117c32d451f8982 0x3942db45258cba 0x396519865101c6)))) (q (q (q (w 0x164e2dd811b0cc9 0x15ca2ddc91d1129 0x15ea375c631024a 0x108a3aac667024a) (w 0xadc191475b8322 0xade48e84ff0d2a 0x16d20bac1750eb5 0x171a3adc91f0e86)) (q (w 0x163a3b9c5e70236 0x28323bac5eb0732 0x202a0dcc1b9035e 0xfdc4a8478f890e) (w 0xc3c41947e7822a 0x14b431c480b935a 0x20be011805c8a5b 0x13e241cc3930709))) (q (q (w 0x4942f3483d849a 0x174a42dc6730b0a 0xe7c3b046eb8dd6 0x218633686650aee) (w 0x15a42bc857f073d 0x15e64308121024a 0x1c8a305c3930c15 0x18340f448619332)) (q (w 0x1e428e876f1157 0x2474125802d092e 0xb6172817d084a 0xf94334839507a5) (w 0x16643d1842f0ce6 0x19bc25c867704aa 0xb401085130986 0x9542cc8039023e))))) (q (q (q (q (w 0x1e8c21b843505ca 0x12e433b84c30cde 0x26c40f4402d8aee 0x210c195864b0fb2) (w 0x1cc21283fd123a 0xe6172817d0ce2 0x21343ec85c10b71 0x1834334866703d2)) (q (w 0x166405c803907ca 0x175c01680730ff6 0x130c33b866f02fa 0x143c28384b90eda) (w 0x19c2016c5fb123a 0x16641d8803988be 0x7dc3bc8673049a 0x5dc49c81df0f92))) (q (q (w 0x175c334866703d2 0x13fc48e83e50c1a 0x2e521e9c0730cda 0xe421ac4ff123a) (w 0x1cc19483470ce6 0x7a224bc5fb07a6 0x19bc44c846907d2 0x24740398bd70a0f)) (q (w 0xb424b82e50056 0x13b45cb44978bf6 0x210c32584ff123a 0x19c41a3867307a6) (w 0x13fc3f044ed8bf6 0x24743dc85071086 0xf4c27683290056 0x125c2fd8073005a)))) (q (q (q (w 0xee607583b887a7 0x183224bc3931019 0x24745e244ed87ca 0x1d84088450789fe) (w 0x1d8628386708b83 0xf3c0f447b988da 0x1ee62fd891d0f72 0x2f723f0c24d0ef1)) (q (w 0x7a423384ed1086 0x19c401687b9123a 0x100c312886c89db 0x260a406c4ff123a) (w 0xdbc3b3823105ae 0x1dbc23f836106d6 0x86427883d712e2 0x24e40cc80791086))) (q (q (w 0x5dc03c8ba302ee 0x13b433688a3101a 0x17ec01683d30f72 0x13b61b480dc805b) (w 0x1d9e2f185750b45 0x1eb2045caf70115 0xd223dcc8430692 0x7c451443499086)) (q (w 0x120422b8302901b 0x25d222bc00310d2 0xbd402d48a3923a 0x177202dc00305a2) (w 0x173c1fa47558eaa 0x160a2e7caa1055e 0x228a1ffc58107fe 0x7a442187f509fe))))))) (q (q (q (q (q (q (w 0xd261a487b9123a 0x144c0148bcf0495 0xc1a4807902ee 0x161c1ff857a8693) (w 0x203450781e90de2 0x1fd420186250f5a 0x92c40982051432 0x1401684ff123a)) (q (w 0x90c12989510006 0x7a21ffc34907ca 0x1eb2378c5d1160e 0x17c4378c6f111ca) (w 0x24741ff817702fa 0xd2428d8003000a 0x159c45a87ac87ff 0x12044d687e51146))) (q (q (w 0xa4413c8af70362 0x11fc28b81e9140e 0x9c122824f000e 0x13fc48e83ff0042) (w 0x174428d80030012 0xd241f2824304a6 0x77c0cc82028487 0xffe03c81771272)) (q (w 0x146c00285670de1 0x281c148810a8de3 0x145c1b08b3506de 0xf5c10c81b91026) (w 0x18942698403117a 0x514378817d0f46 0x94c12183ff00ba 0xf940018005123a)))) (q (q (q (w 0x139412f41b98692 0xc17281751012 0x5d61f2805d0a36 0x7a40ba871112e9) (w 0x17441a484ff123a 0xad20dcc1b902eb 0x77c0f1824389fe 0x24740dc807902ee)) (q (w 0x25440018005005a 0x28620dcc34907ca 0x97e205824b0322 0x1a9c2d583e10bd5) (w 0x16ac09085ea856b 0xffe43985a68693 0x35a02dc05b0881 0x174402d87a30e22))) (q (q (w 0x5d40bb87c907d2 0x6e403984ff123a 0x50206bc25500b7 0x1eb421a414187ca) (w 0x2a7409541758432 0x10d60048115119e 0xc920bac6ef02e9 0x115c1818141003e)) (q (w 0xd1c1a68a3705ae 0x1cc001800902ea 0x93c00381b901ae 0x115a00fc05b04a6) (w 0x6c40dd82790a36 0x5061a381f916fe 0x17442b38a8d17c5 0x2f720bac0050a36))))) (q (q (q (q (w 0x1bbc0ba88430f72 0x93c003801f0282 0x16c48e81e904a6 0x210c201401f8372) (w 0x11c423783fe8283 0x9e404587ab065a 0x6c28b8a070522 0x7a400184ff0496)) (q (w 0x2f4c1d8401b8a36 0x169c35185e70d62 0xf82045c91d0ae2 0x169c36e85e715da) (w 0x86404584630d46 0x22f40a083e50036 0x1e8c3128427085e 0x13fc21a801f02fa))) (q (q (w 0x1cc0018005005a 0x7a406b805b0372 0x1fd45ec401b923a 0x18944248a4717a6) (w 0x59c204840f02ca 0x94c48e81e90036 0x36c545401b80b6 0x22f41278625148e)) (q (w 0x5dc2a483e90ba2 0x1cc02d82530036 0x6e27f891d0372 0x1e40bb80030fb2) (w 0x2140418100803f 0xc34183886880b7 0x22e5ba81e8810b 0x6c06bc70d16e5)))) (q (q (q (w 0x5d621787a28283 0x118c234865d0cb2 0x1fdc38f81e882ef 0xc14537806100f2) (w 0xf94172891d066e 0x18442d82a682fb 0xc0c44e832b068a 0xb9400183e502fa)) (q (w 0x11d20bec6a30daa 0x5f412a86b1119e 0xb427f891d0dc2 0x19742878003000a) (w 0x179c0ba86a30036 0xbdc3d1417d82ea 0x15c401641b982ea 0x24740f48003000a))) (q (q (w 0x7e612a88cf003e 0x1a8c0be83b10bcd 0x1eac0fc86b10b4e 0x13fc48e801f04aa) (w 0x21444e41f982ea 0x2a0217bc3e507e6 0xfd408a8a9302fa 0x7fc3fb82950796)) (q (w 0xcac03c893f0f56 0xd1407a83370606 0xf94127800705ee 0x2448e81b903f2) (w 0x102c21b82e509fe 0xc002802d0f46 0x5d60ba801b0e1a 0x2403980250e29)))))) (q (q (q (q (q (w 0x2db2012c3e507f2 0x5f600480031392 0x1dba045c75d0115 0x134c1f9802502fa) (w 0x103c25580f509aa 0x9541f281750012 0x6e6377808a804b 0x135c08a87d9094e)) (q (w 0x21a41f983f70056 0x159c24c817d0652 0x1c341f28175123a 0x141b080250006) (w 0x22a015c00901ea 0x28c424c8b6d0fce 0xf940ba83a30ace 0x141b080250e1a))) (q (q (w 0x7a4039800901ea 0x22e48e802b00f2 0x4fc43e84390371 0x13641fc83f3022a) (w 0xac03980790116 0x5d4004891d01ea 0x9412a870d07ca 0x10f418187c68057)) (q (w 0xac16982d7073a 0x9601281750006 0x1784308812114f1 0x5840b286570b42) (w 0xb412a802502ce 0x71a012c003000a 0x297c34e86c30172 0x2772015c5a10bc2)))) (q (q (q (w 0x43405a8bc7000a 0x1c3448e80eb0ece 0x1eb40018005005a 0x1c345ec408b82ea) (w 0x5f600183ce81eb 0x16b42f68aab104d 0x1eb43868b748373 0x940be81e902ea)) (q (w 0x22c34f41f9923a 0x95401281750bc6 0x22c23481f88117 0x22e48e817d03d2) (w 0x1eb404580f50cb1 0x940be81e902ea 0x173c095408b923a 0x94015808b022a))) (q (q (w 0x6c12a83e50012 0xae033858a804b 0x1c02045c0210fa9 0x3d636986a908d2) (w 0x7e62f180cf0d3d 0x5040bb846901ea 0xb40ba84ff0eba 0x7a400d8003000a)) (q (w 0x954467891d003e 0x210c3fa4025804a 0x3741b88b768283 0x6cc044833b0162) (w 0x1a043c08700ae 0x724126808704a2 0x2544039802f16a2 0x21e0608009022a))))) (q (q (q (q (w 0x13b2044c7e505b1 0x79c4e840b186de 0x21e04388ce81bb 0x103c3fa884911a9) (w 0x27c1c641758812 0x8644148a8d0146 0x167427085ac8147 0xc03b893082ef)) (q (w 0x7fe529866c8393 0xa565a8811507f1 0xa5441d83150121 0x4c10a8345022a) (w 0x7fc0958b510a86 0x7fc09580130696 0x156a048c54316a2 0xbde1e982958236))) (q (q (w 0xc0402a891300a1 0x23a180c06f108a 0x24039802f042a 0x154505402f868a) (w 0x3c0378215011a 0xd14048802f05ee 0x150c0958b51022a 0xa542fd402f83fe)) (q (w 0x1ce0af880080ab 0x107a048c4b51135 0x6040c142959612 0x22a00ec01d0312) (w 0x2442e54189868e 0xbde22f85c48123 0x2a441fa40918122 0x28544a1430587ee)))) (q (q (q (w 0xa2450f430d9436 0x155454c85fa862b 0x28d435643378e82 0xe760cf8786869b) (w 0x11121d1c20f1519 0x17943bb85e90fa2 0x5e436843cb89e2 0x29da1e7c46503b6)) (q (w 0xffe33b83d389fe 0x19dc21ac2890dcd 0x24745c643ff87fe 0x2e5221cc7f5086f) (w 0x10f648e81cf16d6 0x10da222c2e50aa5 0x2f1436b44578402 0x11be48e81cf0fea))) (q (q (w 0x11c63fa84ff086d 0x18a2269cb930e65 0x87a237c4ff08de 0x87e1a58a83042a) (w 0x322272c3e5027a 0x13b623786cf0f0e 0x24740e780771502 0x67c005800316d6)) (q (w 0x1b8a2adc7f508de 0x19d41e088671676 0x9dc14086e50d4a 0x1b742a989250136) (w 0x10dc367845f177e 0x2dac237891d0d22 0x2f0221bc6d70fea 0x10ce219817303ea))))))))) (q (q (q (q (q (q (q (q (w 0x10bc4a181d30999 0x1a941e08b3b0dc6 0x1b3c22f86dd0dca 0x66436b840316d6) (w 0x156c2378803086e 0x2dac48e81cf1502 0x11e436e44378fea 0x1b3c22f808b0842)) (q (w 0x9c01486d70806 0x13b2045c46f1342 0x11bc0cf800b00ee 0x1fd421b86b308ae) (w 0xc9c20c84a689db 0x17a44c081e10a26 0x1b3c22f86dd0686 0x200c237891d08ae))) (q (q (w 0x1fd421b86b3016a 0xeba22bc4ed0dae 0xfdc16b80d181a2 0x120422e87cb0fe2) (w 0xd0c0ec81d51286 0x34454a455b91ce 0xb5c183842f11c6 0x156c1938303094e)) (q (w 0x117c36e834311ce 0x1acc34886c30d9e 0x13b436b8403086e 0x2a0423784570332) (w 0x247421b86b30402 0x10e404581cf0fea 0x22e21b86b30402 0x256422f84330db9)))) (q (q (q (w 0x11bc0cc84030dae 0x10cc0f8895881a3 0x100c36b845f0dba 0x2f241fc420188de) (w 0x4a433a443787ca 0x115e1288b828873 0x3ac2e48bb70cbd 0x13b623786c301c6)) (q (w 0x6cc13e8b990cbd 0x156e06f851b0356 0x3ac276896b0cbd 0x1a440ae855b0d4a) (w 0x154a2adc51b08de 0x1b3c06889970422 0x11bc3d0827d04f6 0x34606886ce8b9f))) (q (q (w 0xa3c06888ed0d9d 0x146c23785cf09da 0x38c2e480df08e2 0x34635280eb0cbe) (w 0x2f42d484570c89 0x74c20f44578172 0x13b628d827d0806 0x84420184450849)) (q (w 0x9f413d893503a6 0x172432f828f0fd2 0x146c23780e301d6 0x256435280d101be) (w 0x3442ad846f03ea 0x1b7422f86d681a3 0x1b3c23880d1088b 0x1b3c23840d188e2))))) (q (q (q (q (w 0x20d40bc8ac88ab7 0xf9435984390806 0x10e62ad80d108de 0x270c1c982570dc5) (w 0x115c086455b87ce 0x4940f880d1123a 0x11bc0fb85870cea 0x34623884450872)) (q (w 0x17a221cc2290e9d 0x13c28940d181a2 0x13c4e444458656 0xe4222bc77f0a6a) (w 0x10bc53d439180c2 0x161e0bc88f48a6b 0x173e0ef89e10651 0x120a1c8c0d10721))) (q (q (w 0x5e406446258b9e 0x18a64cb800b138a 0x1a9437183c11675 0x34440186e50a6a) (w 0x1b5c22f86dd16d6 0x2f0a352c43d0d9e 0x772377c833085e 0x11bc0ed81790722)) (q (w 0x1a96352843d0d9e 0x1b9406888031739 0x1b3c2ad82008de3 0x10f6378843d0d4a) (w 0x1f3a2adc8bf0dc5 0x13fc14e46a58366 0x1722371c645053b 0x13a441f86dd073e)))) (q (q (q (w 0x34440186910d86 0x16a4130843d0d66 0x13fc32280bd0dc6 0x117c36e44e98512) (w 0x27140d28a810f32 0x73c274817903b6 0x11bc21e86b3123a 0x98427f86d70fea)) (q (w 0xe442e744e98dca 0x1e841a185530b0e 0x197c04587a9132e 0x1acc23780d109d2) (w 0x2e5c36e408b887a 0x1fd448e81cf0116 0x19d42f484ff0dae 0x17245c486748117))) (q (q (w 0x344401891d0566 0x22c33a84ff03c6 0x4e44ed85a88567 0x78c21e86b30566) (w 0x17a4045867509fe 0x93c23b855a8567 0xd0c15986450e56 0x11c422f82010dba)) (q (w 0x1acc0688803123a 0x1b5c201846f087a 0x156a159c6750116 0xfdc47e81bf08ba) (w 0x1b740b183430e66 0x1a44361845f0402 0x1acc0688803123a 0x19d404586d7087a)))))) (q (q (q (q (q (w 0x1fd427f8a810566 0x2a02045c91d039e 0x22c48e81cf0d9e 0x9e2045c7f509fe) (w 0x3460bc81db0d4a 0xa54246831d0901 0x6fe30b840302f2 0x6fc2648b970e5d)) (q (w 0x10440a784ff0476 0x1db420187f50ce2 0x185c0bc81d513c6 0x1cbc22f855c837f) (w 0x53c27f823b0992 0x100c04586710822 0x2544075810c839f 0xc9c1f286670bae))) (q (q (w 0x7dc23c8201829e 0x88c05a81cf13ea 0x77c3ec800b009e 0x5e43258881037e) (w 0x6fe30b84030e56 0x97c4e78aeb1341 0x9c4135826f1432 0x19b433281bf0332)) (q (w 0x185c201872b02f2 0x16641cc89e8837f 0x1d8c127824d0cee 0x56405f8808839f) (w 0x11c100426b834a 0x271402781f708f2 0x1cac332829504d6 0x22040e7864b016a)))) (q (q (q (w 0xb7c0df874f0052 0x5e40458403091a 0x1d45c040478c2e 0x1840e7c5d70222) (w 0x93c2cc877903be 0x5e4336814f04aa 0x6fc440874f016a 0x11e02386170806)) (q (w 0x16620dfc34f0b31 0x1840a780bf039e 0x100c2498973016a 0x73e30b80470f0e) (w 0xa542bb8255037d 0x8a427c884f03de 0x21bc03081cf0e9e 0x100c023878703b6))) (q (q (w 0x185c0bc866d029e 0x2d405f85c0808f 0x175c2fd821b0e9e 0x185c0a7807900ee) (w 0x289c3a741bf808e 0x15da0e7c20f049a 0x63410141bf837e 0x6fc0ef87870356)) (q (w 0x13e2100c61702f2 0x6ac10081f5039e 0x5e40df81df0f0e 0x175a0e7c617008e) (w 0x73c3ec83d71636 0x8d412686770b32 0x8040fa84f9049e 0x6fc3c381df0356))))) (q (q (q (q (w 0x6fe023861702f2 0x11fc3e6809b0059 0x19b43ec84f11026 0x63441e41cf80c2) (w 0xc0ef81ab0186 0x5e402381cf0016 0x185c0df80610f0e 0x83e5cb86728403)) (q (w 0x11c3a7818d13c9 0x185c0bc81df0f0e 0x11c0e780030402 0x185c0bc81bf00c2) (w 0x93c1918676808f 0x19cc27c845f0ba2 0x13fc0fb81ef03e6 0x11c3388617029e))) (q (q (w 0x185c0bc80471296 0x6fe5698292808f 0x11ac23180471131 0x80625a8b42839f) (w 0x22a135c5671421 0x26942cf426f89ce 0xa56156857a8527 0x22a156c4f10115)) (q (w 0xd0c26942b39086 0xd0c193432387ca 0xe46250808a869f 0xe6616082c3101d) (w 0x10fc16982f10111 0xbc642986868113 0x1b621fbc4ff1749 0x2eb40f0443d8ebe)))) (q (q (q (w 0x24745d6443f923a 0x13fc48e843c88df 0x1ad41a88588887b 0x45c08e81190b56) (w 0x172c34a86c5022a 0x50447f843c822f 0x1e9c540411d8822 0x2da40d981bb0f4a)) (q (w 0x146c48b891d0d8a 0x191a0a0c4ff0986 0x10fc0a0843d910e 0x10f20a0c3e50d6a) (w 0x37c0a086d10e9e 0x17ac08b80a10136 0x3b42e583e50d6a 0x50635384f50d4e))) (q (q (w 0x474368874f09d5 0x3b42f581170282 0x26e06f809b0142 0x3bc171811709d5) (w 0x37c5df855f0bd6 0x157c00d84ea8143 0x47605080df163a 0x210c045890d0db1)) (q (w 0x50627f86d1123a 0x247403081110bd5 0xa0448e87da887b 0x10fe21e84ff0cee) (w 0x11c636884650db1 0x247454084938f0e 0x9da250c4ff0ba2 0x1e42af809b042e))))))) (q (q (q (q (q (q (w 0x128621f84a100ee 0x247421e893703c1 0x9dc10284a10c8e 0x141449c443d887e) (w 0x24744e6443f80f2 0x24ea21ec43d01be 0x2f432344a1923a 0x128627f84a08993)) (q (w 0x45c274c0bd0879 0x85c566864689d7 0xf3c25044f5840a 0x8c44ff825d0366) (w 0x26c4bb84f504ee 0x17aa12ec5eb0db2 0x27fc323829109d6 0x245c13f88c1042e))) (q (q (w 0x85e4bb809b04ba 0x1fb4538807902b1 0x230413e89ff0366 0x97610b89770d2a) (w 0x47405a873b0991 0x27fc1478117087a 0x231c4bb86c50366 0x27fa08bc695042e)) (q (w 0x45c13c89770452 0x124c137411d84ba 0x13a432386a7141a 0x7bc33b8589024a) (w 0x9e442e81d7023a 0x974463891d022e 0x17ac27f8695042e 0x47621f855e822f)))) (q (q (q (w 0x45c28d80a10281 0x243436840a1842e 0x206a0a0c4ff123a 0x97620e832908f2) (w 0x4d421e80bd0bd5 0xd0c2c486770d6a 0x11cc02886df0106 0x191c0f1832d0632)) (q (w 0x100c538825d02f2 0x784050814112ee 0x1b6410b811d00ee 0x146c37384f10116) (w 0x2eec36f4051822e 0x27840288327094e 0x7840a0817904ba 0x100c08e807714e2))) (q (q (w 0x13c4373808b0db2 0x25dc10b81170a36 0x2b12028c4ff123a 0x1dc38c88170f0e) (w 0x248c2af408380a2 0x14438d8b67177e 0x205c55640838106 0x1c42041c0510106)) (q (w 0x5e438c40a1977e 0x157c03b81e10e22 0x144041809b0142 0x20e2e88b7080a3) (w 0x1f7204dc9230115 0x191c2d58251049a 0x17ac36280bd0172 0x19da050c0510332))))) (q (q (q (q (w 0x16240508111024a 0x18448e85eb00ea 0x4044c587168143 0x58c076828f015a) (w 0x19ca08bc1150a86 0x47633c86710402 0x2340ee81af00bd 0x26e41a28401042a)) (q (w 0x4540ff854300ea 0x95458f405f87ca 0x1d2409585d70972 0x118c02f81e88283) (w 0x17e5a8812b123a 0x1392100c6731502 0x4ac2a181ff0cca 0x504540421796a2))) (q (q (w 0x247410b867300be 0x17e27f867909c6 0x291426382550b69 0x50609589a70236) (w 0x85e0db8b490619 0x9763ac84b9163d 0x50412e82550e91 0x26a454041418256)) (q (w 0x504110425d8f06 0xbdc540422189fe 0x13fc270811b0ee6 0x288417c84e10402) (w 0x13fc0a0891d0442 0xb540b7834a8283 0x7fc08a83e50bb6 0x8060a0812b0a86)))) (q (q (q (w 0x13845b8422196a2 0xf945a8426f89fe 0xc4c10a848085ab 0xb541a58b651076) (w 0x4ac0ff82210b26 0x150c5a8814106aa 0x50408a821e8443 0x4ac2a181ff0cca)) (q (w 0x2d441f2822116a2 0x7fe27f88648283 0x19ba10fc1f309f1 0x1d24261860d008e) (w 0x16e444386668443 0x166216ac6690c62 0xe4c1ca867704aa 0x19a416a88f707d6))) (q (q (w 0x5042eb83e509fe 0x20e27f808285ab 0x2542189c4ff0885 0x1e7c430421f843e) (w 0x87c4a884f90cca 0x1c4391421f8426 0x4bc3328bab03de 0x45410f899d12a2)) (q (w 0x2672097c12907ce 0xf9c094812f00ba 0x17943a58bc4825f 0x1c2c0f4812f0ba2) (w 0x166210fc4ff0432 0x1fc4a843198526 0x4be1f3812f043e 0x208403f812915c1)))))) (q (q (q (q (q (w 0x95c09783e712a2 0x233a097c3e7119e 0x4bc10fc3e700ba 0x190c0fb8196825f) (w 0x18dc2b98289143e 0x2ecc07e874d0c5e 0x88409a84c7025e 0x2c9412a83e7043e)) (q (w 0xfae12a8b24879f 0x240221ec3e712a1 0x10fe0f781f3167a 0xf9c094820f14ad) (w 0x25342f3420f89fe 0x83c2f285ed0baa 0xf3c09785d103ee 0x83e48e821f087a))) (q (q (w 0x13fc48e83cf04b9 0x65c56589d8843f 0x175c2f685d5043e 0x10f409783eb079e) (w 0x65c436412f841e 0x19ca0cbc4ff0ba2 0x295c33c81971776 0x2474107812f0252)) (q (w 0x10f41f583cf07ce 0x1d402e412f89fe 0x7cc0f78522832f 0x1604092866e841f) (w 0x97627f88a8843f 0x28ea02fc05f0c95 0x8cc118810b0622 0x15b409085688217)))) (q (q (q (w 0x4c4092858e8623 0xa243df41318622 0xf3e1478a148623 0x22a1f5ca1d0e1d) (w 0x126404542138426 0x11ce24e808a8887 0x12c2249c49f0115 0x1c8c0454499890e)) (q (w 0x100e2438402893b 0xf6a24ac4950115 0x13fc26743db89fe 0x128627f84d0893f) (w 0x22a258c4ff0995 0x121c1af435d86ba 0xd8e243836286bf 0x1dc2264c4ff09f9))) (q (q (w 0x121c27944cb89fe 0x86610c808a899f 0x22a255c4ab0115 0x86c045421d843a) (w 0xac627f82b08437 0x2042268c4ff0e69 0x20a404544e3890e 0x13ae409808a89d3)) (q (w 0x29fa278c8bb0115 0x22d404544f389fe 0x13f627f88c889eb 0x22a113c4ff044d) (w 0xdcc04545058d06 0x154e27f88fa86e7 0x22a111c4870445 0x121c49a455b919a))))) (q (q (q (q (w 0xa7e27f829e8abb 0x22a2b4c8ef0115 0x212404544b38966 0x1606506808a8adb) (w 0x1ef22c4c84b0115 0xf5c04545a989fe 0x16ae481808a87af 0x1c022e0ca8d0115)) (q (w 0x13fc4c645c989fe 0x17a627f887e8b9f 0x2ab21a0c4ff0681 0x13fc1d84617890e) (w 0x191624387ac8763 0x211a052c0a50115 0x121c562465f89fe 0x10a627f84288cdb))) (q (q (w 0x2d9a33ac9ef0115 0x184c0454683890e 0x15662ac808a8c27 0x22a30dc61b0115) (w 0x24cc04546238c46 0x139e27f84e68d23 0x22a352c8170115 0x121c47946b3930e)) (q (w 0x1b3e27f89da8d87 0x22a368cafd0115 0x13fc384422b8456 0x1b765d0808a8daf) (w 0x2f5226fc4ff09bd 0x11d2371c48709fe 0x13fc3e0447589fe 0x114e229808a8dcb)))) (q (q (q (w 0x22a1c6c38d0115 0x121c46f44a98952 0xd961b2808a8de3 0x2f7a380c4ff1105) (w 0x3d2384c4ff090e 0xe8c04540f589fe 0x1c1624387048747 0x22a1e5c4ff0795)) (q (w 0x121c5ca40a38146 0x121c27644ff89fe 0x9ae135808a890f 0x22a10bc2170115) (w 0x12f44fe408b825e 0x13b60ae87c4825f 0x16b2387c95513f9 0x7bc00647158c06))) (q (q (w 0xcb426541f383e6 0x1c7e34189fc8e2f 0x422391cadb0d35 0x74c29a472f815a) (w 0x119c0f445359286 0xb443bf45158a2a 0x21a420682d71126 0x1f2c19c8309059a)) (q (w 0x1d6a168c1b10a36 0x1cd608880b50e9e 0x17b42d783c70795 0xf2e15686170e6a) (w 0x1cd605a874f0f01 0x45c1e585dd0222 0x14d456e84ad0e5e 0x9b4138840305a2)))))))) (q (q (q (q (q (q (q (w 0x7540a68275055a 0x6940d1806100ea 0xc5c489832710d2 0x1f2c16683390612) (w 0x24740d8851b08ba 0x1a8208bc1b108b6 0x3dc08340d581aa 0x117c3214097812e)) (q (w 0x36c4fe40f78c82 0x4ce0998292820f 0x28e20d1c4bd0b91 0x18da0d8c4f90266) (w 0xb3638582f309ce 0x192438581ff0c6d 0xb4638c82f303ff 0x16d4318811b0ba5))) (q (q (w 0xf2e5988630862f 0x18f418b86350ded 0x1640408b9e862f 0xf2a019c03310fa) (w 0xf2a02cc6eb062e 0x18c202cc05907ca 0x1642ca85d30242 0xb4654d82d08103)) (q (w 0x2a1a0ffc71903fd 0x4ec16843178276 0x18f431a83e5062e 0x204544863085a3) (w 0x184c18188688797 0x296415681e911c2 0x165431a879d00fa 0x11762e98637123a)))) (q (q (q (w 0x3fc22e83cb0c5d 0xf34324833d07f2 0x15cc31a863d10fa 0x24741f2864705a2) (w 0x90a07fc63105e6 0x1fc4318864303da 0x247416885730102 0x3fe0ff80ff05e6)) (q (w 0x19020ffc94506f9 0x1c2c38782d188ca 0x13fa179c96f0c7e 0x6407f433d8e16) (w 0x18f41fc888d0272 0xf9417982cd0c6a 0xbce25f833c81ff 0x3fa19eca790c91))) (q (q (w 0x3fe17980f70686 0x204179c33d0c61 0xab43b7433d8c5e 0x1f2a07fc33d01fe) (w 0x29245bf89e1124e 0xdf603a81df068e 0x1a021e5caf309e5 0x2400780130df6)) (q (w 0xbb617688d6879b 0x194432988870ba9 0x66c538445d8b6e 0x5740cc80228c7f) (w 0x1c2e58986ac8dd7 0x1cee02e819707d1 0x49e30081270029 0xf6a28fc5210a3d))))) (q (q (q (q (w 0x2ae43244521865a 0x234029814a8e93 0x1d6e0fb83e9174e 0xd7a1b4c36906bd) (w 0x1104178435f86d6 0x202c16e42cb8596 0x11a178c3ab0f2a 0x8d4186436b8c1a)) (q (w 0x8d60fa81f11116 0x27f21d5cab10d69 0x13dc5ed460d88be 0x19da3afc9c115da) (w 0x1ff433c411d823a 0x11944fe47638f1a 0x1db62e781e88ecf 0x79424283550339))) (q (q (w 0x5940b0816703c6 0x79c360840d0816 0x195c144829e833b 0x67425f856d0c22) (w 0x103c204872b03d2 0x58448e84f90816 0x291a0cec16702ca 0x5840b3819d0986)) (q (w 0x15b432b419d82ca 0x103c20486fd129e 0x16841c581210172 0x1a7427c825514be) (w 0x59c0b2816112b6 0x118439486c0853f 0x13ca242c40d0816 0x12140ce865711aa)))) (q (q (q (w 0x59c0b08165148e 0x168427e856c8b43 0x291c14f86c5090a 0x59c0b0840f0812) (w 0xa7e34e891d02ca 0x11ec4f5835503f9 0x1034205816502c2 0x118c0ba89fc83fb)) (q (w 0x1cac0f481fd0d82 0x102c204819d053e 0xe9c52f4175923a 0x1384364419d93e6) (w 0x1cdc31e41fd8d3a 0x107c35c429f82ea 0x27f42058409090a 0x247414f816b03fa))) (q (q (w 0x18f40ce86c50976 0x2dca0bac5e102ea 0x4d4121419d83fa 0x13e40f181f70afe) (w 0x24740b2816702c2 0x4d64f581750d56 0x180a14fc5150d79 0x138c12a838b0266)) (q (w 0x130425a863d0d8a 0x102c16d829f033a 0x18440ba86ab09f2 0x1a740b3816502c2) (w 0xab42824135826a 0xb6c2078409026a 0x6760be8180826b 0x584308856509f1)))))) (q (q (q (q (q (w 0x27ac0f1816702ca 0xfba09ac1350cae 0x2474306429f8726 0x1aac50f869c85b7) (w 0xa2409a86c102ea 0x59c0b084f90c22 0x102e35e865702ca 0x103c20484bf0ad9)) (q (w 0x131c31e44098816 0x117c4ea44098812 0x58427c86bd12b6 0x5d4355816502ce) (w 0x102409a86c103fa 0x58637d8600826b 0x4120b2c95100de 0x943ba410588d2))) (q (q (w 0xaca0b3c54b0a8a 0x1d641c2417586c6 0x289c0618167004a 0x59e04f8359016a) (w 0x7f62f587591071 0xf940b382550bbe 0x7f21c2c359016a 0x177c1ac80b504aa)) (q (w 0x1e1c431878283fb 0x27c04182ff13f2 0x59c2a28385007a 0x59c4d3816703fa) (w 0x59e55186ac807b 0x7f633386fd0c95 0x11a432c81f901e9 0x1c4448e81e916e6)))) (q (q (q (w 0x30c012801b02fa 0x3d604f802d0ba2 0x25742618b3f0b91 0x56c2a885ff0ada) (w 0x3040ab815102b2 0xd841b1836d01ea 0x196a07ac09f058a 0x14543d886a115ae)) (q (w 0xc0c1958b7307ca 0x24741b082d702fa 0x10940a8801b0ba2 0xdb637e875685ff) (w 0x6c01082ff1486 0x3d42128151004a 0x185401e809f016a 0xf94497831681eb))) (q (q (w 0xb14467812b0262 0x5217fc135013e 0x30402a860114a2 0x3d4094812505fe) (w 0xf404f82c5005a 0x2074081402d826a 0xc0b2895100a6 0x40a02ac141022a)) (q (w 0x152021c043009a 0x32026c11507ea 0x1f2401f87ed049a 0x1740b28951170a) (w 0xdbc0a0804d07ca 0x454497897906c2 0x7ca026c1350006 0xe8a02ac135049a))))) (q (q (q (q (w 0x18fc31487dd0ace 0x146c3e4805514e2 0xf94513805d00ee 0x1f7c3594055826a) (w 0x2c8c126824708fe 0xd8c1b080550f6a 0x17403b851b013e 0x4d401683e5144e)) (q (w 0x9242b385c080ab 0x1dc02a832481eb 0xb41f28a2700ba 0x1e1c07a81e080ab) (w 0x17403b8055009e 0xb4513851b07ca 0x78202ac09f06c6 0xb4024804f048e))) (q (q (w 0x10c09b87128093 0x247402481e9112a 0xf4513804d016a 0x5d41b0836f12f2) (w 0x10e04f802d00aa 0x24640f4890b0e25 0x1540ba8043123a 0xb4513804d016a)) (q (w 0x172016c09f007a 0xacc156876f073a 0x9541b686a68087 0xd1409e83fa8093) (w 0x9542b58048809b 0x1341c484b90086 0x1bc1ac82df125e 0xd8c1b082d30efe)))) (q (q (q (w 0x2d0c2c1404992f2 0x2e3a027c58b150a 0x494023864b00ce 0x24743aa885b009e) (w 0x40c0208786809f 0x37c03081e90272 0x4340888713112a 0x1fc412a8175009e)) (q (w 0x25e4497891d07ca 0x296a020c36106de 0x80a027c91d0bfa 0x5e40ef819b1356) (w 0x13c02e83210f0e 0x13e4a882d30f6a 0x1f8202ac91d14b5 0x1e1c0bc81df1646))) (q (q (w 0x2544027805500ee 0xc84021404f826a 0x124020804f0566 0xd841b182d30efe) (w 0xa4061803d016a 0xe2201ec02d013e 0x56c0ac8157153e 0xb7c1ac82c504aa)) (q (w 0xb401480c3007a 0x1b9a016c0b5013e 0x17444fe403d9616 0x1d8c3c6864a8083) (w 0xcac1f287b48087 0xb5c1814049864a 0xa401080030092 0xb404f83610192))))))) (q (q (q (w 0x13e37a86768093 0x108c02ac5670455 0x29cc0fa84790ef2 0xc9402e89a11272) (w 0x9c00183030656 0x1fc409a80210052 0xb406480c50092 0xb5c1b18979125e)) (q (w 0x622024c09f06c2 0xcaa07ac0270e76 0x8401480030606 0x27c064836105ae) (w 0x1545394103805a 0x95c22084230006 0x1744d08ad9041e 0x12402680f50206))) (w 0x25e41b0836305a6 0x9c0148021125e 0xb404f80c9018a 0x3826a)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(1,1728663),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,136904701649097),(13,12550856839),(14,8486502164842085818465),(15,12282355847),(17,8486322025807343861928),(18,16711606407),(21,648586519216644111),(23,999899733059444767),(25,4624946521289065194346043797512329),(26,131956428636193),(28,7584211008),(29,563015380470546464),(30,136354475245657),(31,66497856892333821558685842),(32,7919747134),(33,12483526717),(35,127005874454574),(39,1116994970223124502),(40,1116995523670524024),(42,1035950522392551538),(44,100065826226209),(45,63173310847859545213141137),(46,123160269013145),(47,102265050890273),(54,1080966727188471920),(56,435807790716356108556700885127),(57,131953543487632),(61,122058878337168),(62,544998782937538582),(63,842269347316768798),(64,12214255649),(65,966766),(66,122060623421575),(67,123157584338977),(68,614091105863399089379913253032),(69,1121518910412955681),(72,74959156763271189135605788),(75,66497856892333821558620298),(77,842266599142613106),(80,1116995523670302840),(81,1126024164207419506),(82,73752813929218680074698866),(85,64878904459294),(88,7859263322892843270280),(89,534854175943384603354314457224),(98,12215058583),(99,1026919683100868776),(103,309520676490623888115099762719),(104,619039843484436965496116863146),(106,16107036762),(107,12483215470),(109,16108011631),(110,4169432588351288385583),(114,102265050619931),(115,68916999808162835058630795),(121,66497783078335928956305556),(123,131953610055734),(125,74959156740739992966660127),(126,15436529783),(127,123707273224246),(130,1035894991417106462),(131,1080990362594361406),(133,66498631633073516494168208),(134,279240771163602966),(135,279240771163602958),(136,279240771163570190),(137,247715023680618510),(139,16846266539),(142,1117024656701259838),(147,67705232996282978609143839),(149,10470228001),(150,85771571175457),(151,549502383840616510),(152,83572547919905),(153,1008889885924794401),(154,229),(160,1277985),(163,262473513392659557448776220682),(164,11289920815357093109778),(165,873790146729820294),(166,873792345753075846),(167,524351),(168,124804368777350),(170,14905419600110310195234),(171,873791246241448070),(172,873793445264703622),(173,873797843311214726),(176,1008886590141939745),(179,126458870489184),(180,107214464712872),(182,436884901674082330),(183,123709890822174),(184,96768768680071),(187,10201554968),(190,102266863739015),(191,8523413684433464967302),(192,8486502173637977514081),(193,1035927981128999046),(194,126451823632416),(203,1008928922346332303),(206,69521425819980052336418913),(208,837765199746654346),(209,517974437200093243),(210,102266125508746),(211,102266259726474),(216,8264952087524081336353),(219,1121528813870252205),(220,837753101896630304),(222,8744693534779314937998),(223,9187564043223831101620),(225,36874451373274354178801679),(226,8264983604474263158880),(227,119304729878550),(228,1035930730847658123),(230,4058499894839557218318),(231,100612898152512),(232,644071375254183978),(244,11677450286),(249,8412526042863006523531),(252,569490201357028887910840393760),(253,132506654679185),(254,837704717210738710),(255,68917073752784909808959645),(256,123705527377950),(261,544999333096251417),(262,9039467613148895076444),(263,8412526042863006523534),(265,102816485367922),(266,8412728714192221315217),(267,616566985868173859837609050226),(268,102816619585650),(269,100617327632498),(270,102816350888050),(271,1035907085977788447),(272,123160268562496),(273,6863013045421294633075),(275,170161456621576387110593497139729249402946),(277,1017936123883069554),(282,75264524642111066874454191),(284,9187482954240879911051),(286,842258351462817825),(289,35738289045536),(302,67077591777335),(303,8597025012095827361942),(306,37783433278374451018612767),(307,549472143847800858),(308,549471593488007194),(309,1035949424625729650),(311,68727396483163),(313,914297802283778139),(325,4612231017210325721117),(329,1008889883777048600),(330,5313067643035485200406),(331,75868581678501767388086406),(332,136904701403248),(333,5050916748228279694518374927654944),(334,292766964819157017),(335,302093943945616691091944751136),(337,4353949547791886106646),(338,8892109854235006476430),(339,409860003831472142),(340,1121523313090592937),(341,247715573772009494),(342,16845856882),(343,75264044999739702894657693),(344,35738289143840),(345,14899699826),(346,1116976278525599832),(347,16644595822),(348,7919394838),(356,14794739153262386675778),(357,1117024662070820966),(358,119309226369078),(360,100063008055350),(362,14966554688),(364,9150670554528870957254),(365,67078129066091),(369,999899734335512715),(371,1035949974046195912),(374,1085497268072366281),(376,596756922814360260575544017072),(377,100059517992992),(379,85769491177500),(380,10469720097),(384,999913480244043915),(385,13691871370),(386,68917073752787108832215193),(390,75264524642111064458494120),(392,4612203968122623287322),(393,309521886154502435021900972058),(394,37783101309056312618262587),(396,123155503128600),(401,1085491218274975904),(410,4612194984015662809105),(411,72540936247717693487439904),(413,1026937277300359313),(414,12483739702),(415,132506050961550),(416,33249039122133799414267935),(420,1116976278525190177),(421,68917073752787108832157841),(422,1035951069798907993),(423,1085491220154237070),(424,68917073626661577972457617),(425,1085494517279613073),(427,72543814318143399229784206),(430,117112149532786),(431,14832787571),(432,14228807826),(433,14161166451),(434,9224493557421100908658),(436,14564352115),(437,1040454674191671360),(441,1126024166220931186),(446,8892150395428954013841),(447,3947895998188370518033),(448,563015380470333469),(449,63228026224710),(451,64877092192278),(454,842273745968218226),(456,1126024165750882418),(460,16175079619),(463,72846193360510994301034649),(468,68915634731086982579347628),(469,136354475212893),(470,123159866613912),(472,35667370399226972550193177),(473,1121520013012050065),(474,549489738181656602),(475,549489738181591066),(476,4501415426636164587551),(484,4612231017210728382493),(485,56220437682920203588845627),(486,15033983009),(487,8375673092609590755485),(488,15034196124),(489,35738154917920),(490,9150598492535846600856),(491,1098993770350174322),(492,517967289569181718),(493,53332220182560),(494,3579078210303484485654),(495,63228093358154),(496,517963990832504857),(497,819738702984708166),(500,1085463728604979342),(501,3651259630811455218102576257654844),(502,9187505493130475708561),(503,302093037066712476841127952416),(507,1116992771334193214),(511,136347495391264),(512,14899765390),(513,1859699),(514,14462751814677760114728),(521,1080966172666748955),(532,1117024664420073569),(534,14905523218638552064018),(536,563016478237351968),(537,1085494518957334697),(538,1116958682648125499),(539,8412728729037708722318),(540,1040432131384664214),(541,136905372598441),(542,9664471073),(543,6641625099886482169889),(544,1117024664621220008),(545,1126034062429536370),(546,122059079639182),(549,563012083009732682),(550,999913479774527633),(551,9224214310602019102867),(552,279256164393500686),(553,56524034345510701504708722),(555,8486502182436553736326),(556,1121520012742893601),(557,16108069036),(558,1008908581581832247),(566,12483256384),(567,78617229123610),(568,136354877866095),(569,1126034061355532402),(570,309518258860462682981649350687),(574,136905372827817),(579,4706091023749888645600505817677939),(580,563016481593065532),(582,1040455772025577647),(583,100063276367942),(584,136905372278929),(585,1099002567986659442),(586,134705409581170),(587,66526963695648),(588,134704402956403),(589,102266796204086),(590,7158178972145177116786),(591,66528373276760),(592,66528373178456),(595,132506722107595),(596,6936818045460558168178),(597,136905641074802),(598,130304208887976),(600,545000433883349080),(601,9224489053819258683506),(603,549505682576826430),(612,563017030879117372),(613,53332488618016),(614,132506721845420),(615,16845848691),(616,292766965087731744),(617,72846082666528056580374688),(621,702619822093230107),(622,1116961434782547998),(623,563014831788507183),(626,8892357587951122849937),(627,63229301317694),(628,1017928977057505394),(629,842273746773524594),(630,16174678185),(632,9187564043225643262066),(633,67078129041467),(634,1126024165952209010),(635,4612235521361185693788),(636,98967590600768),(637,4612235521360111829052),(639,64878904459326),(640,6899906537418346700947),(641,837766299459616934),(642,1126034062429552754),(643,67078129016879),(645,72845455256526777952116878),(646,1121528813870391469),(648,66528373276769),(649,122059079401610),(650,11677851755),(651,1004405533187612826),(652,8486398574354611904646),(655,67077927714871),(656,114905475383328),(657,8412526041763293757582),(658,131953878491194),(659,123157785567328),(660,9261387053816064991401),(661,508942496182009888),(662,1008906378531831834),(663,292768064666468384),(664,126458401448087),(665,14351864145614343323654),(666,9187564043226314039467),(667,122406174417886809864421391),(668,1035883995898552411),(671,3318037),(672,14499591248083033849922),(673,10470162465),(675,3186995),(676,842269349196734606),(677,80273610948638),(678,14315123807345938333762),(679,16107094046),(680,1035908187906162790),(681,436899747497443360),(682,1080944184179867760),(683,15052993570294320398402),(684,846779546564911218),(685,1121520564580032626),(686,75564763627949240576204915),(687,1116972981198831736),(688,1085495065290580110),(689,80273610948714),(691,1884387),(692,1117016964952678514),(693,136354475212833),(695,30238717501466),(696,62126769430560),(698,35736208490521),(700,72846082666500015677251615),(704,846779546565165170),(707,8523238035801190350995),(708,137455598067826),(712,684627416971264024),(713,107212852961311),(724,8121122841),(725,1121511768487010418),(728,3579078213603831308302),(729,1121528813870399686),(733,837755294745616406),(736,1126024163603136626),(740,64878568759355),(743,63229099753519),(744,123),(756,35738154696734),(759,8228090126223656927371),(760,1022417731935420554),(761,819735405792378934),(763,837749804301860922),(765,80273610948672),(766,8191291227412979114123),(767,80273610948698),(768,1008886590141939808),(769,563003285842886688),(770,48383209693215),(772,69521499588901809041162271),(773,114907086069792),(774,549504033309417534),(776,98967590600828),(777,58639839069350577887559794),(779,16643973235),(781,58639839069354975934070898),(783,131948845154351),(784,16107135088),(785,68915708536074926610923634),(786,72845971922998924680749198),(787,562999986703556637),(789,563003285641371677),(790,4612231007314720849945),(797,75567051289957547115929773),(799,96768768712843),(802,15436013683),(815,549505682375499838),(822,136354877857907),(826,1126024162059640946),(833,136351656632435),(840,1126007121710071922),(850,842273747041992818),(857,9224398956537406881906),(865,75564800543959236167942259),(869,851283145185796126),(871,292764215570325529),(872,137455329632370),(875,66528238960695),(878,846779546565034098),(881,67077927714878),(882,83569393926176),(884,1035906536960811024),(885,8486344547104082747565),(886,132506722214096),(887,9187564043226314047631),(888,75564763627946491797192819),(889,3579078213603831504927),(891,68917073752772812697968785),(892,4501537039220809932859),(893,657601420891791393),(894,409860003831472150),(895,1035930175721955355),(896,549504032906371119),(897,292751570045681678),(898,1008889887133007960),(899,1080925489730166817),(900,7718420542),(901,126458870415393),(902,1523835),(903,8486321996116502888510),(904,16644882551),(906,5608247097605243535384),(907,114905475416096),(908,16644489335),(909,136354878374007),(910,4612122917624928018464),(911,9150404782770046746686),(912,123154966519841),(913,136354474967129),(914,1013431975237787790),(915,15436013598),(917,1044962122311065775),(918,9187564043226314105007),(919,66497856869814173953056908),(920,10200997911),(921,132506252411040),(922,8523197499000792277015),(924,309518560870439562514044026911),(925,8892339572451222691985),(926,1121521663084945561),(927,707150362641645626),(928,80273610948732),(929,30238717501454),(930,16644014199),(931,1425454),(932,819708464401399840),(933,12214788126),(934,12214829175),(935,1040432131183337622),(936,1117015865104736310),(937,136354475204704),(939,136351925067834),(940,16643973150),(941,40047212594591781869676308257458757774),(942,126456320417824),(943,72543814002836993716486233),(944,67078128664623),(946,563003285842427929),(947,549504032906731582),(948,9150287688076196315167),(949,14899871939),(950,95665230012478),(951,2048225),(956,1026919682966642856),(957,1085494517078286505),(958,37783396492999086157029405),(959,126457260597382),(961,16107036702),(962,1044962120432017583),(963,1040432130981970062),(964,9150670554527931392200),(965,126451555549267),(967,1121528812863561843),(968,563012083009781840),(969,6715024705584699277343),(971,15503745190),(972,1085491216999882918),(973,68727597850649),(974,12215058455),(976,102816149790859),(977,127558852468871),(981,16107552879),(983,123152752181295),(984,123156980162656),(985,15033663581),(987,6862625694617493258272),(989,136354877857822),(991,517946946456313882),(993,8855274904082622709790),(996,824254950418817166),(997,15906472108),(998,137451504312474),(999,9224394456786271568042),(1000,136347294523422),(1001,119302514991135),(1003,5030609577711838081359729759944854),(1004,837765749099577482),(1006,1026919682631098536),(1007,837765749569536142),(1009,1080962878159519856),(1010,1085492868750647490),(1013,531454995955179545),(1014,103915594293390),(1015,96218677321870),(1016,132506252443864),(1017,107212048482320),(1020,1080943079768596527),(1021,1040432129505370247),(1023,8412557571358731739286),(1026,9187505493132019597506),(1027,37783433413511580656353362),(1029,1121528813870227632),(1031,132506252296390),(1034,83571004751961),(1036,7114334301),(1037,1117024664621293736),(1039,136905573990569),(1041,131953878589552),(1042,8264573726324194410528),(1043,279240771163602969),(1045,8855279414832968810608),(1046,563013181447069725),(1047,569520126145240954462455267481),(1048,544971293200973856),(1049,1121528813870252208),(1050,8523413698176957669542),(1051,131951059410974),(1056,8597218666330316988586),(1058,122059750596747),(1062,3579078211952684802070),(1064,136904701657289),(1065,15571148995),(1066,68915671624575129729958038),(1067,1085494518957400233),(1068,563016480385097760),(1069,131951059927073),(1070,7158142941151282643090),(1071,563003284097818649),(1077,64874877435935),(1079,1040455770481967273),(1080,1085463729074946190),(1082,414381199000559647),(1083,4612235510914348630090),(1084,2515308503280075497729613917339700),(1085,100067437764751),(1086,8412728729037172129949),(1088,127008761110697),(1090,127008761045127),(1092,123709823778976),(1094,564568668182813988854263464093),(1095,6715051742027816812576),(1096,4612194978517701885969),(1099,74961702850853658038632600),(1100,131956831281216),(1102,122059750998214),(1103,66525956661273),(1104,436899747295928352),(1106,3578947591070816616470),(1107,4501442453732627988506),(1109,1008928923754954814),(1110,131956831387759),(1111,4612231017210325770269),(1112,126456051843095),(1113,409857804808216605),(1116,132506722107596),(1118,136904432869548),(1119,72846488431799445993537568),(1120,1126002723327918234),(1121,409861653031788569),(1122,292768062720131097),(1125,616564265231199967617458257975),(1127,15033630753),(1128,279240221072236561),(1129,85215842402335),(1132,9039909001651069100186),(1133,4612235520810356006938),(1134,127008761258150),(1139,132506655137993),(1140,1121528812326477993),(1141,75264524556531677361733805),(1147,85768417288256),(1148,819740898450972726),(1154,9224214307853508649130),(1156,1035949974650224842),(1159,1126003273486229651),(1160,810742502202212376),(1162,4058576456583313965070),(1165,9187564041576107311298),(1166,63),(1168,409860005374984223),(1172,8560329705974532038747),(1174,1085463728873414798),(1182,7489927593560938135594),(1184,123709823385745),(1185,1121528813870399654),(1187,14832722058),(1188,128108541304966),(1191,63228026224662),(1192,15033565217),(1193,12214788186),(1194,126456051982451),(1195,2287607951916737445905),(1197,98967590600734),(1198,837768498281513018),(1199,98967590600794),(1201,98967590600810),(1202,56826413423925238221193362),(1203,819723304050090010),(1204,619028659481759488578413715599),(1206,619026846056105053289840967710),(1207,1007731),(1213,9224214306203972616334),(1215,1067475719784079514),(1217,4543804506497413293108400376414352),(1218,9187577554024525258919),(1220,9224218816400804126867),(1224,4464548950739855573017),(1225,819740898383626271),(1227,127005405601927),(1231,9261310487122358526118),(1233,1085466478122491934),(1236,1007646),(1237,12483682473),(1239,596756016009306079611686912194),(1241,1116976278457802775),(1242,15033147422),(1243,1121523315976298665),(1244,123708615549073),(1245,12483256350),(1246,123155503849561),(1247,136354475475033),(1248,123155503726681),(1250,96768768655499),(1251,128104850071694),(1252,122059280728202),(1257,562985691509030944),(1259,4612235521359776063548),(1263,279253415614472218),(1267,96768768458791),(1270,1040455772763635855),(1272,67103057473724805773148186),(1274,9150666051479267508390),(1275,549502382565310490),(1276,96217066496030),(1277,63227824422934),(1278,67078129041470),(1279,1116991675178483832),(1282,1085494515534741673),(1284,936859236700373130),(1289,83571206004825),(1291,74962256293718160435437736),(1292,8412557571359201657000),(1293,1026919682631073959),(1297,409860003831472153),(1298,6899906541816393212058),(1299,10201784459),(1303,85222285762590),(1304,15435948079),(1308,1008905284121591904),(1311,102264782405655),(1312,100065758928919),(1313,16643973210),(1315,1035926881885814886),(1316,132506721845393),(1317,8264961083723387207711),(1319,4612194984015327404091),(1322,15033393248),(1323,123152416120863),(1326,516143),(1328,1035911484024561697),(1329,545000433883291736),(1330,136355548946544),(1331,644064778452729887),(1332,9224218816401206624403),(1333,74962256293718159898493070),(1334,122059750948879),(1338,4685689757393031021134186086137887),(1340,68723839295520),(1346,136349106495504),(1353,508942496181911584),(1355,616566985757479887895810031776),(1356,4612194960923368480800),(1363,5050916747325275241643025536123037),(1364,53332220051488),(1365,102262903136283),(1368,136347495702621),(1369,545000430795939865),(1370,9187541494984761802854),(1371,6973711533059362496566),(1373,7449468958),(1374,1117019163908300858),(1375,79171347521552),(1377,8228094636420488208523),(1379,619026542606899267359222423584),(1381,15435948062),(1382,3691397151),(1383,1080949679992610877),(1384,1080949679992332315),(1386,136347630026782),(1388,96218610016391),(1391,43525941701110665952231454),(1393,15033122849),(1395,56523075042764573104979992),(1398,1080987066072694873),(1400,837753100084912186),(1402,83569394008153),(1405,8264979067331275907094),(1408,7158178974346951868550),(1409,1117015865373171770),(1410,15436054639),(1414,126456320352314),(1415,126454307086364),(1416,15435948122),(1417,126450683093025),(1418,1080990366889271354),(1419,1080990369439408224),(1420,1117024664016519257),(1424,15033253921),(1425,1085468127255666827),(1426,10201341985),(1427,75566755930359545776693421),(1428,1085468127255675049),(1429,4169446081556575019022),(1430,806211407468380186),(1431,102262836568097),(1435,15435948096),(1436,554662425350182837343914950792),(1439,1035908187906162799),(1441,563014832191529022),(1442,107204598554649),(1445,136354877857856),(1446,7158178969948368552070),(1448,15033663521),(1449,8264573740617845440534),(1450,1035951071812313184),(1452,1121528813870358736),(1453,58639802126322834567553158),(1455,123157785034785),(1456,1022419930287661190),(1465,8188248174),(1468,116006396297238),(1469,1121528812930728139),(1471,132506990280849),(1475,9187523502580377649304),(1477,644050482989621270),(1480,14966702233),(1485,531473140044521497),(1491,62870636662092568835793031),(1495,53332488683552),(1496,119303521927200),(1499,68915745429563624255717533),(1502,137451504312347),(1503,127005338452103),(1516,67078128984111)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577932 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd82010c4a50dad 0x17a42eb402785ae 0x1264b7870e805b 0xb72026c5670925) (w 0x4d4402409f826a 0x4609a801081eb 0x1a006c1350019 0x4d448d4007826a)) (q (w 0x4f609a888c8207 0x26ba063c135018d 0x4d43f24165826a 0x62609a8a1882eb) (w 0xd2a0cdc135055d 0x4d437b4247826a 0xabe09a88548493 0x1f72169c1350ffd))) (q (q (w 0x4d431142dd826a 0x39e09a80e685ff 0x1cf218bc13510f9 0x4d4291434b826a) (w 0xe1609a86b286db 0xe7a1c4c135176d 0x4d410a439d826a 0xe7e09a8778842b)) (q (w 0xfb219dc1350675 0x4d41d443a3826a 0xfb609a8a1a8753 0x10da1a8c13506a1) (w 0x4d418643fb826a 0x102609a84e4861b 0x2a5a182c1350609 0x4d4044440b826a)))) (q (q (q (w 0x83e09a820e8113 0x2a9a10bc135042d 0x4d40f9440d826a 0xce09a803283e7) (w 0xbc20ffc13503fd 0x4d411a42f1826a 0x2be0578100826b 0x1ac2080c7b109e5)) (q (w 0x2b3211ac6af0c1a 0x1c82150c2a1158e 0x1b2c4b6440f80fe 0x1fe03f812c886f) (w 0x201a096c0bd0571 0xae634b82bd057e 0x4b6263812d0bb1 0xa742ba82631599))) (q (q (w 0x11ee0fb84d284c7 0x13bc15e82bb0771 0xaec22543b98bb2 0x7d40ef42bf857e) (w 0xaa6154830c8897 0x1a5a1b9c3730a09 0xf942e8867f10ee 0x19ec15e82bb0566)) (q (w 0xaec1dc864c8577 0x297437182bb8cf6 0x1a2215ec6190ba2 0xaf630c82bd08ce) (w 0xaec34984b50571 0xee625f82ba8573 0xafe34b82bf0d11 0x1a121dcc3b916e5))))) (q (q (q (q (w 0x1a341dc84650e5a 0xae43448403057e 0x4b431982bd0576 0xfca096c2bb12de) (w 0x86c0a542b987ca 0x27a0a5c2cf09ea 0x3ac155409f85c2 0x53e0a788aa8557)) (q (w 0xab215dc28f14d1 0x5cc22542bd8806 0xb3e1e782fe857f 0x1702170c253000d) (w 0x86415680ed16c2 0x6443d185668773 0xee417080070ad2 0xb862c0828f0522))) (q (q (w 0xee648e80d513f9 0x94c4a943cf88d6 0xf3e2e883ce87e7 0x2bd41ed444b87e6) (w 0x1a84233804087b7 0xfce1f9861d14ba 0xf9434d825907b5 0x1a8c1f988e9065a)) (q (w 0x4842ee43db8896 0xf6c12c86670b3a 0x15dc08f85d687b7 0x233a08fc1310b32) (w 0x2d142cd43f387ca 0x9641f9444b8bb6 0xdce28d837288ff 0x18e42ca885f0075)))) (q (q (q (w 0xf8c11084c70e9a 0xf6c2b3842305be 0xe2c1f2825908fe 0x13541b981870322) (w 0x6463018638830f 0x1b6a0c3c253030d 0xc3c23e43e388be 0x5d421d430f8876)) (q (w 0x116c34c881f0956 0xf8c1d8445b82ba 0x11f43a686e10bda 0x247435b85ad08b6) (w 0x9641f2818704a6 0x13dc2d2445b87b6 0x207c25187650b4e 0x1b92242c3c109c2))) (q (q (w 0x61c242843b065a 0xf6c22d847f04b2 0xc3c3e5847c830f 0x18e4263823502ba) (w 0x247422d84e1030e 0x61e1ed83e504a6 0x1adc01e83ef0cf1 0x18e43a8888e861f)) (q (w 0xc3e18786e087b7 0x10648e87190081 0xfbe36c860d0dbd 0x1c641c98603061d) (w 0xc3e2e8891d030e 0x8d62e8891d0469 0x4b41df83bd10f1 0x11f616f860488b7)))))) (q (q (q (q (q (w 0x28c27580ed0be1 0x30415685590dba 0xaec06340c18c36 0x9ec13e897b169a) (w 0x121605e894e88ff 0xe12252c0b5070d 0x146c30d828f0522 0x13dc2038226896b)) (q (w 0x85c5768455065e 0x26fc19682e9030e 0x132c1c589c1137a 0x13841b58133175e) (w 0x4ce09683c107ce 0xf9c4e087670699 0x7c42404227923a 0x89e270822685d3))) (q (q (w 0x1b8a024c91d0091 0x1d3c083432f923a 0x101e06d8b72820f 0x27f225dc3a5062d) (w 0x247441844e18c42 0x23c019808c89c7 0xc12019c345042a 0x231433943058976)) (q (w 0x24742f382b30826 0xc140ff44bb8b4e 0x12ee25d8013060b 0x139632e82890539) (w 0x169c48e88270bcd 0x4e408a85e70826 0x972209c2b30976 0x186c32e425d923a)))) (q (q (q (w 0x4c00282810512 0xf9420940058ce6 0x19cc53c865c8827 0xc1609c83048977) (w 0x1eac277c91d0e11 0x1b8420984bb00da 0x216c00982488977 0x179c25d81210b4e)) (q (w 0x179a124c3e50ce6 0xd6c12486430fa6 0x7fa25dc6a30826 0x12ec00981ff87ca) (w 0xf7a09cc1390977 0x14cc2a683c505fa 0x1d0c07486d500ca 0x1afc303809311a2))) (q (q (w 0x247409685e70d46 0x16144a78397071e 0x2f425d81150276 0x179c20982490c86) (w 0x1b8409c85a70d46 0x4e6267851c80cb 0x171c351882d0dc1 0x190a09dc0650bce)) (q (w 0x277c32142499166 0xbf648e83f5022a 0xbf410d80bf020d 0x18841c0895703d2) (w 0xfd42c281150dc2 0x171c3518013048e 0x4ec2f3806515a2 0x922083c3e5123a))))) (q (q (q (q (w 0x1d3c06d42498232 0x1b8406789fd03d2 0x2fc159865d1046 0x46433982490436) (w 0x29941f282470b0a 0x1a8c0098107074e 0x4ec2f380650b8e 0xc4c36a4107923a)) (q (w 0x19cc56786e10a12 0xeec2f38ad10d46 0x2474032810709c2 0x41c1c086e0820f) (w 0x1942e386a30282 0x171c46186a2820f 0x247403285a70bce 0x4a41584065820e))) (q (q (w 0x19435885e70ce6 0x1ce423a4107923a 0x2b3a08cc91d0252 0x41c33986e1000a) (w 0x190c0b68672800b 0x1403286b10bce 0x41e48e810c800b 0x14ba086c91d0485)) (q (w 0x2474088413b923a 0x43e48e810e8223 0xac20b6c91d047d 0x247412041e9923a) (w 0x90648e8826847f 0x22fa121c91d1149 0x4b40004247923a 0x92609682c88003)))) (q (q (q (w 0x1502158c12d0aad 0x4b429942c9825a 0xe3e48e899085fb 0x173a096c12d0a6d) (w 0x24744264397923a 0xec648e83b0878b 0x12da1fac91d0cbd 0x24745494413923a)) (q (w 0x12ee48e84e6896f 0x255a267c91d0a55 0x24745a144e1923a 0x137e48e84de89cf) (w 0x114223ac91d08e9 0x24743044451923a 0x6e648e81b889e7 0x13fa048c91d0121))) (q (q (w 0x247438f44f5923a 0xa7e48e829e89ef 0x1db2097c91d025d 0x24741fb44fd923a) (w 0x47648e811c87ef 0x1a921f7c91d07dd 0x37c08342e185c2 0x14163d58b7289ff)) (q (w 0x1552291c7070ce5 0xaf43e7452b80ee 0x28e15680a28a5f 0x1442299c4b91565) (w 0x131c11f45118972 0x42e0b1810a8a6f 0xa7a205c40d0815 0x1b43d5440d8972))))))) (q (q (q (q (q (q (w 0x25442bc854280db 0x15f427085de8a83 0x15163228b7289c3 0x2d442a183510255) (w 0x1e0c5b94351822a 0xa8e05e82a28a9b 0x155e5b981070f05 0x15663c180bd01ed)) (q (w 0x155e25f855716e6 0x4422b2c4df0bc9 0x25bc097456d816a 0x18440d680c08aeb) (w 0x16b4170824d04a2 0x19e434c81210282 0xb8614081e88183 0x12a42bcc28109c5))) (q (q (w 0x1b9c33c874f0036 0x2dca254c5670432 0x174425485150e8a 0x12a633185690db6) (w 0x37c3f6806108a1 0x7a433c44518502 0x15c455a45698502 0x1d1c33c8b730986)) (q (w 0x17442c084ad073e 0x93c12986db0a2a 0x15a62b482610952 0x18440cc82e104f1) (w 0x984254824f04a6 0x15a433c8219055a 0xb8406085ec85c3 0xb8607181068183)))) (q (q (q (w 0xfa2254c0df0485 0x2dca2b4c17900ea 0x78c08645718e22 0x15fe4b785448afb) (w 0x3a41df848b114d 0xbf4124842d0292 0x14ec29e853f0a8e 0x5c04a83670152)) (q (w 0x48c06680cb05d6 0x82c250816d044a 0x5e1cd80b70fd6 0x19e204ac369014d) (w 0x2542054c5ed0252 0x23a05bc3e700ea 0xf9c4a88031068e 0x2dc0fa8115164a))) (q (q (w 0x10940ec84008063 0x544348851b02fe 0x176a05bc14d0582 0x13040b5823f017a) (w 0x1092065c14d0412 0x2f411f40cd8582 0x54406580cc81d3 0x17dc2f980b7029a)) (q (w 0xeec04b40cb8476 0x33c43a81150b26 0x1d0425f835b0bb6 0x6840d781ad0bfe) (w 0x18d424685fb0e8e 0x53416081510196 0x12340d340cb8bee 0xb040a880cb016e))))) (q (q (q (q (w 0xe6434740b7829a 0xb0424684fc8197 0x2dc229856302a2 0x62c1f640cd829a) (w 0x5fc42984250332 0x117c06541238582 0x8601086948293 0xa643c8832d0649)) (q (w 0xb040a8822b0042 0x76420085630586 0x5fc4298425084e 0x53416081510246) (w 0x1d0406685f3016e 0x1d1c23484f48043 0x2de0108551097a 0x16442ff83b10a95))) (q (q (w 0x74420040cd9722 0x69c22985f30326 0x1d1c0108551016e 0x3343004123829a) (w 0x17cc262812307ca 0x11a405b81a708a6 0x2de01085510e8e 0x6640b481870b11)) (q (w 0xf2c2fb40cd8a36 0x110c11784c3019a 0xb140a8851b0722 0x2dc0a680210aa2) (w 0x17fc26185c8816f 0xacc01085510bee 0x2de0108b3f016e 0x2da066c021167d)))) (q (q (q (w 0x33401085510aea 0x2de25e826e8043 0x146c0d581b304f9 0x48e10781de819b) (w 0x192a0a6c7850e8d 0x11fa0a8c66701d6 0x5cc0bd838912d2 0x7bc4a841698a36)) (q (w 0x2b64038800682ff 0x2d444a886fb087e 0x2dca003c05d022a 0x2442e3418b9376) (w 0x49c2ed40918b9a 0x49e004800f0026 0x1d1a0c9cabd16e5 0x6341cf41a18fb2))) (q (q (w 0x149a0d3c1df03c2 0x2a435b41ab965e 0x5409285fa8153 0x4942c141ad8a96) (w 0x1eec5b941af8bca 0x136255804c83a3 0x19da0f7c0750e8d 0x7dc3a3420b8692)) (q (w 0x8be2368b72844b 0x1a6a124c3e71641 0x16f433386a90c56 0xbae22f89c084fb) (w 0x167a17ec59d0976 0x284c2cf43498996 0x8e611c8b0086cf 0x24440738ae70a2d)))))) (q (q (q (q (q (w 0x189c2c6824f04a6 0x9443a8af10472 0x167c1e0859b137e 0x163c2ce835b06ce) (w 0x207c3e6825a86d3 0xe464df838b0a36 0x3344bf848115d9 0xd24488832d05fa)) (q (w 0x2bc406f839111b2 0x41c071858d0dfa 0x1e741b3859f0782 0xbf62c7859d06d2) (w 0x12444c1828113ad 0x16643af815d137e 0xddc1bc82d70946 0x16341c888d90932))) (q (q (w 0x5dc08380df01c6 0xf043ce86fd15e2 0x167c2c7859d06ce 0x5de18c82fd06d2) (w 0x11d417ec03b04dd 0x146c3e6432d8b1e 0x167c196859c8693 0x4cc113432d86ce)) (q (w 0xd9c2cf859d044f 0xda6196850f02ee 0xda42ca89210b1d 0x2ef408343698b3a) (w 0x7c43a343778a36 0x1e741bb825a86f3 0x163c196850f044e 0xd9c2cf836915e2)))) (q (q (q (w 0x5dc4df81870b3a 0x6643a341778632 0xcb61ca8176844f 0x177c3298a230d35) (w 0xda6196817706cf 0x1adc130803b0d35 0x1adc137832d06d2 0x145a1c8c32d0d36)) (q (w 0x233c1c8439589fe 0xe6e12789be8723 0x177c05c88cf0df9 0xec619681770d36) (w 0x233c51c82390729 0x26fc129839b004a 0x5dc2ef80b90d02 0x8e619683b10ca6))) (q (q (w 0x5dc2ef80b906ed 0xe5619683b10ca6 0x292a1cdc1990f61 0x146c1cd86c30502) (w 0xbac35843cb8bbe 0xbac0c684ec85d7 0x194c11c83cb1472 0xe5419683910762)) (q (w 0x233c1b4418d919e 0xbae06f82408473 0xe441cd825b0d4a 0x5dc19685df0472) (w 0x61c28d8395070a 0x5de467818d137e 0x5da0c6c61709e9 0xec5b9417787ca))))) (q (q (q (q (w 0xcb653c85d68473 0xad21b4c5d50bda 0x7f42eb42b582ee 0xe460bb894e83fb) (w 0x1aa21cac4310bd9 0xe4615a83910f36 0xe4405c87d114c5 0xad615a81770c2e)) (q (w 0x1a6c2ef835b1735 0xad60bb8617056a 0x9021c8c2df091d 0x1b1c00b415182a2) (w 0x12e4027439b8c1e 0xec62e88b730172 0x984521803b0181 0x174456a83b116e6))) (q (q (w 0x2e402740c1856a 0x128c1eb404f8bd6 0xe3414084fb0006 0x2d8430d86e71562) (w 0x172c02780a30036 0x1a542f580b9078a 0x175a001c5090d4e 0x18b4331404f82a2)) (q (w 0xe3642f85ec82a3 0x28fa0a8c1510dfa 0x13c0a880b9071a 0x54615a80c10006) (w 0x19441c6ca790d51 0x13e02781510763 0x16a4251835907ad 0x186c2d74151913e)))) (q (q (q (w 0x17b41c7862b0502 0x6c05182c702a2 0xd641b58b3686b3 0xad40608003009e) (w 0x5442ef400382ee 0x13c0018366809f 0x233c00186b5056a 0x2ec15585ea8007)) (q (w 0xc35386470cc2 0x5e07c8016809f 0x17d432a845d0baa 0x1bf42f640c18c5e) (w 0xec438c80c10c06 0xc0bb804f0f3a 0x18dc1318650809f 0x198437e85ea81f3))) (q (q (w 0x1bf44da41518d4e 0x5445d786670182 0xc38c81770f3a 0x18b4324404f809e) (w 0xc02040c18c6e 0x5b40f189e682a3 0x1b6428a80a1021a 0x98e3ce87190c8e)) (q (w 0xc02781510182 0xf0c1cd85ec8183 0x1c645d782610782 0x177425482a08557) (w 0x1e7413180c10556 0xc02781770a36 0x180c37340c182a2 0xc0bb888e82a3)))))))) (q (q (q (q (q (q (q (w 0xb5400b85d684c7 0x98c13085f90cd6 0xc38c817702a2 0x30433380c1009e) (w 0x1a6c5a98652802f 0xa82027c6390176 0x13c33485df11a6 0x146c00b86b50c72)) (q (w 0xa4417f40038006 0xa027c2cf002f 0x20b42da4003919e 0xe1f280028177) (w 0x3062ce81770e29 0x16642cf82930006 0x93c001c3e50006 0x6e609981b882a3))) (q (q (w 0xec2131c4ab02e9 0x8843ae8afb0372 0x6e61f284ef0172 0x5441c282eb0a2d) (w 0x86400182530a36 0xea0dcc4ef0372 0x18e43a6803b88ea 0x6e41f284c70c6e)) (q (w 0x30c11141b98106 0x1942110c3ed0022 0xf64588422387b2 0x9412782208527) (w 0x88600182530006 0x58c0bc8b8b034d 0x253c35042a186d6 0x2e40bb82a10a2a)))) (q (q (q (w 0xad611186528557 0x5dc155894f1621 0xf9411080b90372 0x69c03081108443) (w 0x4cc36d42ab82f2 0xaac28a87b10d42 0x2c42099c003049e 0x2e40998b0d1446)) (q (w 0x4ce0dc822107ca 0x2e437e87b70ca5 0x4cc05c81fd01f2 0xaba07cc3e502ee) (w 0x54412980110186 0x30a099c003004a 0x100c20e40c3889e 0x1b40db842f0636))) (q (q (w 0x2e4150874708c6 0x2c42036c0030266 0x28c43a3413387c2 0x5dc036813282a3) (w 0x1b61f280f90372 0x3e40368a4106ed 0x26dc1f0895e83fb 0xc0bb81fd0806)) (q (w 0x29241f0857a83fb 0x53c36781e303ca 0x5dc2178b87059a 0x57c3a3806d0006) (w 0x7961f0861e829f 0x5dc0dc8747029e 0x1c141ec8294829f 0x7940a7830d03f6))))) (q (q (q (q (w 0xc0bb81fd0e8e 0x53e0368a410372 0x53c0dc81770265 0x58c0ae825a8267) (w 0x1b61f2806d0266 0x943a780c30709 0x61c28d8219049e 0x2de42d540c38006)) (q (w 0x4ce520800302ee 0x17bc0ed849d1209 0xbfa0a7c1990a36 0x1ecc45041e589fe) (w 0xa041488a4b05aa 0x2904099838503ca 0x143c0bb851b0186 0x1b40c380f90372))) (q (q (w 0x2e41e240c38006 0x12d43d886a10b8a 0xa6428a8187004a 0x796001874708c6) (w 0x30c0f2813304b5 0x61c07c81b90a1e 0x28a061c00300da 0x159c2ad41338ace)) (q (w 0x33446980f683cb 0xe140cc802303e2 0x6e428d813303ca 0xc036818701f2) (w 0x6e406181510186 0x26d42a9400387ca 0x5dc2ee83e50bbe 0x1d1a001c3f30006)))) (q (q (q (w 0x23a43a3406d90e2 0xc060859e8187 0xe1f280030632 0x25ec1b640c184aa) (w 0x13320a8c34901f3 0x5de21781350ac2 0x13320a8c51b02a1 0x146c21781350c76)) (q (w 0x796126839e8373 0x5e43c387c903be 0x1e1a0fdc0750006 0x20d40c7832103ca) (w 0x5e4201872b091a 0xad20c7c00300ba 0x796581862f017a 0x13fc15d82e10b95))) (q (q (w 0x1440cc8b4d13fe 0x1c8c1c980bd0d2a 0xc02e851b0ea2 0x794219874903fb) (w 0xc02e8403110a 0xaec0104221831e 0x15745d787b31182 0xc02e810701be)) (q (w 0x18407c80218a36 0x2f4083874301be 0x146c21981fd0442 0xc02e8403110a) (w 0x1b6207cc18f03ca 0x7f658c839308be 0x37c0b9897b07d9 0x84030810714d6)))))) (q (q (q (q (q (w 0x3e42ac81fd0222 0x63c201888503ca 0x13bc001805d0a36 0x43c03081a681f3) (w 0x5e439180eb049a 0x10e20f2c00300ba 0xc840f8836d094a 0x1234440883505be)) (q (w 0x285a0fec1790806 0x7f420182219102 0x143c001805d03ca 0x1d44490872283cb) (w 0x253c1c6866683fb 0x7940fe8749017a 0x1a8a07cc4ef01f2 0x7f44a741e5881a))) (q (q (w 0xaec0ad41fd8ca6 0x189c2df81c50aba 0xc02e851b0d6e 0xa5634d835b0d02) (w 0xa5451c8579164d 0x1a04001805d0a36 0x117c358843303fa 0x2f420186af110a)) (q (w 0x1a6c334818f0c72 0xc02e80f90d6a 0x95c00140f989de 0x7f60b5823e831f) (w 0x3da11fc9210c71 0xa5631782cd0372 0x5de09a86ef02ed 0x1b0c14884db020d)))) (q (q (q (w 0x146c1bb89630332 0x27404c8b388543 0x262428b80370522 0x5442aa87e300ea) (w 0x117c27f855d0692 0x146c0bb85250542 0x100c4db888510a2 0x3e40608295017a)) (q (w 0x71c001805d09de 0x3e40608295017a 0x276001805d09de 0x6e4186838b0041) (w 0x27432880d50c76 0x100c4db88850a36 0x3e40608295017a 0x86001805d09de))) (q (q (w 0x8c42b780df090d 0x18ec1d08a3905e2 0x117c358842f0372 0xa5401086530d5e) (w 0x214427780c10a36 0xc02e8403136e 0x248406a402181f2 0xe2c1c8409d81ee)) (q (w 0x2742178177083a 0x3e406084030042 0x86277800300ba 0x17b204ec0ed0575) (w 0x175c2f583930e3a 0x8407cc5dd0bbe 0x5dc217892882a3 0x17740a884030f06))))) (q (q (q (q (w 0x13bc001805d0042 0x1cec5ad81688043 0xc02e803503ee 0x27dc224826882a3) (w 0x5445af80eb0412 0x7ec4428ae300b2 0x174590840308be 0x2d4427785090006)) (q (w 0x16601083cd12a2 0x2340de80530349 0xd1c5bf807503ba 0x175c207878303ee) (w 0x4545a8895100b2 0xc02e84ef0042 0x16658187b68043 0x94400141518ca2))) (q (q (w 0x3ac29c88a682d3 0x178c34f878b0cb2 0x1a8440c834082ef 0x6f6010857e8373) (w 0xd6c588881910e9 0x11945658b0d1622 0x25bc0108177037a 0x7ee010854482ef)) (q (w 0x5dc0b384bb0d35 0x67c02841778042 0x2fc1c982550abe 0x13ba134c00305a6) (w 0xb4c05a82690526 0x9a6001805d003e 0x26243a088db0cf9 0x25fc0dd80df164e)))) (q (q (q (w 0x1e840ee831f0902 0x7c13481f10332 0x25bc001805d0a36 0x6ee0b38b72803f) (w 0x843228177003e 0x2f4168401f92de 0x1bf40bbcacb1162 0x6f45868b111596)) (q (w 0x1baa134c01f0042 0xddc523429383e2 0x11c412c82a108ca 0xc02e82930726) (w 0x5dc565816704d2 0x7c01081bd1622 0x59c588817707b2 0x7e010801f037a))) (q (q (w 0x190433886f30cb5 0x7c20341778d42 0x7e010864512de 0xa943ad800b0349) (w 0x696001892d068e 0x8458984650491 0x7e4b781fb003e 0x8400f81670379)) (q (w 0x863a180fe803f 0x16d205dc0bb0c6d 0xa2414587bf01fe 0x7ee1268002837b) (w 0x15ca00fc3e5003d 0x14945b94259866a 0x10bc18f856084d3 0xbdc2e34295836e))))))) (q (q (q (q (q (q (w 0x12cc10d81588543 0x159c0be85890c7e 0x146c0b4838503e2 0x2fc3eb4169803e) (w 0x1f7c03b81590436 0x7c28d838502fa 0x1740bc879703f6 0x95400182510006)) (q (w 0x54432942518006 0x944388808282a3 0x1740fd816901b6 0xc12a82510006) (w 0x5cc0fa850282d3 0x164329425192ba 0xa96379875080b3 0x3ac152860312cd))) (q (q (w 0x1dea11fc23f0f26 0x162152c2bf0642 0x199a02cc169047e 0x16602c823f8762) (w 0x9460c7829504a1 0x9a2155c70d04d1 0x1c34001805d04a2 0x9bc3314251898e)) (q (w 0x131c3288b0d04d3 0x94631782510c5e 0x146c0c782950709 0x1922137c01f030e) (w 0x1b8214ac0f708ea 0x248414a42af87c6 0x1abc26384e6852b 0xad631c86b10d6e)))) (q (q (q (w 0x254c15dc3cf0d45 0x17413782b5052a 0x5a402c82510006 0xba413180a4857f) (w 0x7c441784ad0ace 0x7c348800300ba 0x2c4406b40a58a36 0xe1405282b5052a)) (q (w 0x94415f80fd031e 0x146c0b48059030e 0x52c19d4059803e 0x148a046c08d0ace) (w 0x1ac20a5c4b905b6 0x2a452b814b09ce 0x50408a805d034a 0x25440cb81ab079a))) (q (q (w 0x1642b584b90006 0xc0d2805c8297 0x19a41dd8a4e82d3 0x2a40458097000a) (w 0x15c3f6863f02c2 0x83c1c28a57132e 0x17428d826f031e 0x25440cb8141022a)) (q (w 0x2d7c57180eb0006 0x7c0a5818700b2 0x18fc0468182800b 0xe140ef807100ae) (w 0x61c002818f041e 0x25441e681970296 0x146c02c81150282 0x1600f800300ba))))) (q (q (q (q (w 0x5a42a6405781f2 0x4540a08951032e 0x176c001875900ae 0x1be202bc0051376) (w 0x9bc3c180c10e96 0x177c2eb800300ba 0x15c00289bb0baa 0x304052854c80b3)) (q (w 0x164393818f12b6 0x15c0c380051376 0x1dc2294005803e 0x13ac0d380d1017e) (w 0x7ec05182190036 0x7c001851b02f2 0xe4c07d85ea80af 0x15c5d787230ea2))) (q (q (w 0x17400287b30282 0x65c09140598006 0x1c8a038c00300ba 0x12c2045cbaf076e) (w 0x128c04583ab0726 0xbec181802708e6 0x11e42138951064a 0x265c0bd842303ee)) (q (w 0x184c06f82e500f2 0xb1c02785d11586 0x8ac109809d051e 0x1402b87190a36) (w 0x17400f82a500b2 0x234c2f940278006 0xbfc4c484370df6 0x66414881f1177e)))) (q (q (q (w 0xa9401380e7070a 0x1400f80570a36 0x9e02c800300ba 0x108c40d8a090881) (w 0x184c172807902f6 0x57c14782cb1586 0x184a045c01f0822 0xe140cc8291177e)) (q (w 0x104400f851b0596 0x794333408d8116 0x25442e883ef061e 0x22c046817300e2) (w 0x15c38c8059004e 0x14001805d003e 0x57c027822a804f 0x95c013404f803e))) (q (q (w 0x114413c40598006 0x146c26c84950a2e 0x2ec40cc801f0282 0x504163814f082e) (w 0x146c1c28199177e 0x1643d9801f030e 0x14013800300ba 0x2cc058836480e3)) (q (w 0x7c001851b0192 0x146c33a809a8117 0x13541b94097803e 0x25c0a180370116) (w 0x61c28d83850332 0x14001805d003e 0xdc0cb8548806f 0x6645df807110a2)))))) (q (q (q (q (q (w 0x95428d8059070a 0x61c001800500ba 0x83201bc01f004e 0x1d042b186d10782) (w 0x2efc309882b0e7e 0x39c130826f0ba2 0xa444c482ff0332 0x63c1c2800300ba)) (q (w 0x61c28d8005006e 0x152013c01f004e 0x7c0994037803e 0x6cc4c480f080ab) (w 0x1540e48023019a 0x7c28d83850332 0xadc0ab4059806e 0x8742594071967e))) (q (q (w 0x7d40b880710117 0x7c02a81c90a36 0x25c06d8082812f 0x17401b80590ace) (w 0x9c38880050006 0xc02c805c812f 0x7c04b8187000a 0x12dc2794059804e)) (q (w 0x3f45b989a90c42 0x26240f180e7000e 0xa4402a80230526 0x16401b83850332) (w 0x14001805d004e 0x3da04bc01f0a36 0xa4c04b87830ade 0x262400382ff01be)))) (q (q (q (w 0xe1402a829101ce 0x7c02c80370a36 0x14001805d004e 0x7d406d8040800f) (w 0x7240c3807102e2 0x14013800700aa 0x22c001805d003e 0x146c00381870ace)) (q (w 0x140138037003e 0x146c00b8384800f 0xd444594017803e 0x177c34d86810b7e) (w 0x17400280570c72 0x41a013c0070006 0x2344cb81f712a2 0x13c0c7861301be))) (q (q (w 0x18e405e8681051e 0x174002801f00ae 0x9c00385df0006 0x7140cc8bbe803f) (w 0x17400f80171472 0x9c00380050006 0x5c1528234802f 0x17402b8639098e)) (q (w 0xe00380050006 0x1ab42618a550375 0x274a001c0070006 0x7743a34005906e) (w 0xe1f28002800f 0x5e0bc8439034d 0x19dc32383110dcd 0x4841ce859c803f))))) (q (q (q (q (w 0xc333867d05f2 0x7e075801e804f 0x16e201bc04303d1 0x1061458599073a) (w 0x9a2013c02715c5 0x14b2027c6170b92 0xc4f840558726 0xa9c030860b00af)) (q (w 0x3ac02a84850c72 0x2c0c301405586b6 0x28fc03e40598ca6 0x16dc02c83050b2e) (w 0x1984327835b0c4e 0x1d1a02ec6630006 0x22e067807194ea 0x43a046c6770dce))) (q (q (w 0x5c3a383470056 0x253c03080b500ae 0x3ac1c982a710b2 0x10c1e9402b86b6) (w 0x1adc34c85ad073a 0x15e001850f0116 0x199433480410cf1 0x25bc120802b00ae)) (q (w 0x1b6a015c00301d6 0x232020c6710116 0x13c287805d0056 0x1540de89668057) (w 0x17400f879301d6 0x26ca00fc96f0056 0xd1c03d402b8812 0x1f62027c0030ed6)))) (q (q (q (w 0x15600185fd1716 0x25741268a3f0686 0x26ac02c88e70f32 0x1d1a02bc66302f2) (w 0x196c3ab805709be 0x101202bc64b0cc6 0xccc22d82c902a6 0x2ebc24b83bd077e)) (q (w 0xf435b849f0942 0xf63a286c70dce 0x15430880b50871 0xf41a188e70f32) (w 0x11c4d58a750b16 0x10440e0856902f2 0x12e4020403d88d6 0x2a1404540558db2))) (q (q (w 0x1d14380405d8b16 0x1bf40158752811b 0x174046808b0232 0x12e42e4402b86fe) (w 0x1454015867700bb 0x15c01e874700aa 0x13a00fc01f0e1a 0x7c16382c1091a)) (q (w 0x22741848246803f 0xae0018343101e 0x16ec1ce85330b2d 0x2f402c802b05be) (w 0x192c33086630c5e 0x642015c003003e 0x29e44b3403d8ea2 0xac00f879301d6))))))))) (q (q (q (q (q (q (q (q (w 0x193c5338400803f 0x7e11f8003003e 0xc5af839d0b2d 0x1563a981008057) (w 0xac02a839d07a9 0x1dac08a81290242 0x15042b4802f068e 0xae001801f0ba2)) (q (w 0xac33b84b90ec1 0x15042b487470ba2 0xdf2015c003003e 0x15403a81f70a16) (w 0x5043868347022a 0x1dac20483d480ab 0x15202bc003068e 0x15c5af802b0252))) (q (q (w 0xc00f81150a82 0x11f4536811280ab 0x3ac02a86690726 0x2f402b8b5f0ad6) (w 0x9c1a3802b0102 0xc00f81150a82 0x162c0f6810c803f 0x1fec03785548057)) (q (w 0x216c03285a70066 0x1d1a02ac1150d1e 0x10ac06e4057802e 0x10d426740598662) (w 0x7c53287570972 0x23600f82ab00df 0x23404582af16e5 0x22e03785d1003e)))) (q (q (q (w 0x7c045806f0575 0x25e03c852a8117 0x23449080f716e5 0x1bc045801f0e1a) (w 0x22c38683b88117 0x172037c01f00de 0x19dc3258667039e 0x17600f806f0ce6)) (q (w 0x18c432589210ccd 0x2ba02ec06f00ba 0x12c0298a270462 0x1f643c3801703e6) (w 0x5e03a817903be 0x1d4c025c2db1641 0x174094801f0d62 0x2cac3a3406f8ba2))) (q (q (w 0x1b64019801700c2 0x2a143ab86950416 0x15409281150972 0x174090814100de) (w 0x139c2c5408b803e 0x1412046c1250b06 0x154045808d002e 0x45400f85d100de)) (q (w 0x15602e81210282 0x1c64094804b0d61 0x1d43d5404b8e1a 0x216c2d383f70066) (w 0x4840a081150d1e 0x22e03a803280df 0x23602a870d07ed 0x6bc345808b0b49))))) (q (q (q (q (w 0x1bc046845f0f56 0x48402a870d0096 0x1740a08115003e 0x12e416d86708097) (w 0x12c23686770ce6 0xc28e401f803e 0x15611087468097 0x1b7a02ec48d0e8d)) (q (w 0xa82037c6d908be 0x2dcc083852501c2 0x250408f408b8e1a 0x2360018115060a) (w 0x113204dc0030339 0x36c27a40a38006 0x26e04d8746814b 0xc2e1839d0b45))) (q (q (w 0xe641ce40a98d0e 0x7c0c940af8006 0x1b4a058c3ff0e1a 0x1c3400f80b107ea) (w 0x2ce0be87468163 0x2c453c870d0325 0x1e241a740b1803e 0xc1a1833f0006)) (q (w 0x2c400f8b0c817f 0x7c58280b08183 0x143c23481f88163 0x30453c80b08193) (w 0x199c59b85c88163 0x7c0588b4b0c96 0x2e9c28c80a28163 0x7dc1a38075011e)))) (q (q (q (w 0x28e2348b170e8e 0x1b32060c01f0ae1 0x170c53080330dd2 0x45410f86870152) (w 0xce090811b024a 0x47c2d3834508f5 0x2a600180cb022a 0x32e00184090a81)) (q (w 0x28c05881ab0181 0x7c38588cf12a2 0x28e0588129022a 0x1d1c05480af01b5) (w 0x304019846108d2 0x7c0a080a30e1a 0x8ba019c0b10242 0x28e019801f0e22))) (q (q (w 0x134c047801d0cd1 0x1d1c03a81f707d2 0x22642348541068e 0x199433b866f0146) (w 0x7c05881150066 0x1c34197401d8006 0xce21d8216803f 0x23e06f80f301c9)) (q (w 0x35a051c1170901 0xc2c08440a9898e 0x2c60b582a2815f 0x1492060c3db0c6d) (w 0x4e2066c0d51242 0x2c644a740cf8006 0x145412487b081a3 0xd1c03a862481bb)))))) (q (q (q (q (q (w 0x2d540dd40758006 0x3965658b7281c3 0xca2073c00307f1 0xc19540f38006) (w 0x3ee001832681f3 0xaca07ec0030bf9 0xc42241018006 0x44e00182e6820f)) (q (w 0x4f2090c0031211 0xc0b241238006 0x4ce001833e8253 0xd5a09cc0031391) (w 0xc44b413d8006 0x52e00183d48287 0x10a20a7c0030301 0xc16c41538006))) (q (q (w 0x57e001851282af 0xb8a0b2c0030739 0xc3b541698006 0x216001808482e3) (w 0xc02017c003005d 0xc04441738006 0x5f600184568113 0x134a0c0c0030889)) (q (w 0xc20541878006 0x1ee001807a831f 0x15020c8c0030609 0xc39241938006) (w 0x1184263818a8007 0x1e603c87468317 0x1d1a0bdc17b0e8d 0x77c3a3419783b6)))) (q (q (q (w 0x6760fa87468333 0x1d1a0d2c1e10e8d 0x5e43a3419f833e 0x6ae0ec874682f3) (w 0x1d1a0d7c1d70e8d 0x7543a3407780ee 0x6ee0e987468367 0x1eaa0dec7a10e8d)) (q (w 0x3f43a341cf8382 0x74e3f6874681fb 0x1d1a0eac7ef0e8d 0x26e43a341d79346) (w 0x76e4e2874683b3 0x1d1a0eec9f90e8d 0x271c3a341df8f0e 0x796395874683c3))) (q (q (w 0x1d1a0f4c52f0e8d 0x15243a341ed8f92 0x7ce594874683e3 0x1d1a0facb230e8d) (w 0x26dc3a341f796b6 0x7ee1a9874683f3 0x1d1a105c8410e8d 0xe243a3420d86da)) (q (w 0x84e5d38746841f 0x1d1a10bc74f0e8d 0x28143a340238046 0x8765df87468433) (w 0x1d1a0b4c1690e8d 0x21743a3421f8752 0x8ae43787468443 0x1d1a117c4330e8d))))) (q (q (q (q (w 0x7243a3423587d2 0x8fe2c387468393 0x1d1a050c0a10e8d 0x70403d405180a2) (w 0x9065a6874680f7 0x1d1a124c7350e8d 0x22143a34135826a 0x9461498746849b)) (q (w 0x1d1a130c63f0e8d 0x1fc3a342638a6a 0x9a61a8874680ff 0x1d1a137c5690e8d) (w 0x5fc3a341a7834e 0xc6018874682ff 0x13a06ec1c101b9 0x1d43a3404f8382))) (q (q (w 0x25e04b874680eb 0x60a00bc0170e8d 0x7bc11282350426 0xd1c5b984690062) (w 0x163c196811512a2 0x178c2f585df071e 0x17542f682891376 0x62c00e85e70bae)) (q (w 0x74263823b0bc6 0x60e1c588a08063 0x178a0c5c01d06d1 0x89409841c18826) (w 0x179c134832302ca 0x4542eb85db0382 0x74018818b1376 0xc44dd8bd88063)))) (q (q (q (w 0xc600e84c70bc6 0x17aa0e0c3fb1111 0x17b2018c031003a 0x232109c5e71532) (w 0x5040cdc1150336 0x1d611280748283 0x324337423592a2 0x7ec0a140c988d2)) (q (w 0x7ee08a813106aa 0x9f213cc4dd0bd9 0x1f0c2ef428b8706 0xa561e0829a8527) (w 0x17a151c1ef000d 0x9a202fc6650336 0x7640d642a58336 0x2400780130586))) (q (q (w 0x142f641ad854a 0x117c20686ae800b 0xe601c867283b3 0xd2152c1910b49) (w 0x7201acb2108be 0xace01a8783035a 0x972155c4c70555 0xe4c554425d806a)) (q (w 0x2a215bc6690cee 0x8ec0bb42bb8072 0x117c2f280d708be 0x33406b417781ae) (w 0xafe27285a6819b 0x131c0bb80cd0bcd 0x2a2066c23b056a 0x73c06b4177839e))))))) (q (q (q (q (q (q (w 0x334386825c856b 0x5260a4868a819b 0x22e0a481910115 0xa2422f829d0b49) (w 0x22c15782bf055e 0x153c06b823b0ab2 0x131c15580cd0576 0x22c15980a88117)) (q (w 0x994565408b82ee 0x2cdc582870d1622 0x3360548b0d0412 0x8a0bbc37911d5) (w 0x61a011c0c30146 0x16c2051c355044a 0x6a40f5814700c6 0x3ac103826713a6))) (q (q (w 0x1aec2c18b1104ca 0x2c3458282890e1a 0x28c411d8075166e 0xc4a031c08b0152) (w 0x119458886ff0782 0x2c14144870d00c6 0x18e0548b37161a 0xae41bc826b11d5)) (q (w 0x95c1d38963028f 0x291a0c3c0c30b4a 0x168c12b83a7028e 0xa74102818708ca) (w 0xd0c0618b1104ca 0x1c3403181670292 0x2c3458282891462 0xc404580a9166e)))) (q (q (q (w 0x18e0548acb019a 0x10f40b381490281 0x28c4018807500c6 0xc6045823b0152) (w 0x8d2031c1650a85 0x742f640cd81ba 0x33415b815114f2 0x336054808b0476)) (q (w 0x175c0fd816504d1 0x74018808b0292 0x2aec0c580a9019a 0x199a066c0a9003a) (w 0x175c33480bd07ba 0x111c46541478c96 0xe2c1e0835b07be 0x175405e82230ca2))) (q (q (w 0x1c3432d86630ca6 0xc4066842f0152 0x2c44a141518116 0x21ec07d40b18806) (w 0x61e2178833094e 0x62e2f682950bb9 0x143c0a880b10bbe 0xc406681470152)) (q (w 0x95c1d640b18116 0xcc06188b9061a 0x260a019c42f036e 0x42c0df825b02ba) (w 0x334018808b0476 0xe841ba8037028a 0xce40ba84f106e2 0x1d40a380b10066))))) (q (q (q (q (w 0x11ac06682990476 0x8d2019c0310116 0xce019808b0476 0x196c36d82950d41) (w 0x119c3d780dd0ce2 0x22c06680a90066 0x1cc41c340338062 0xe9c1c580a90a1e)) (q (w 0x203c16f8b590572 0xcc1a1842f094e 0xc606680310116 0x174c2f5809b0bbd) (w 0x1ad2019c01d0062 0x17440a986ad07ea 0x1d6414f403781b6 0x26ec2f585d70bbe))) (q (q (w 0x22b2045c01d0bce 0x35c58a889914f2 0x98410f409b8eba 0x180444880148153) (w 0x7bc04b85ff0e82 0x954513401580ee 0x15e0bc80570342 0x190432483150c6d)) (q (w 0x18c431786430c72 0xbf432840978062 0x25a058c5250cc6 0x336045809b00ae) (w 0x5410d856d042d 0x33403081ef0526 0x25c04580cf004a 0x5f40af40158136)))) (q (q (q (w 0x8340bf8261000e 0x25440f781ed049e 0x540408087006e 0x5c5a840378062) (w 0xc4040811512a2 0x5600a8037002f 0xde0af81390efd 0x17fc0ee82a70bed)) (q (w 0x6b400e81d0810f 0x5406d809b0ba2 0x11541e384c88117 0x126c32086490c6e) (w 0x190c07f85b5050e 0x5401886310c5e 0x20dc0f78198812f 0x17b4144813b03c6))) (q (q (w 0x11c0bc801d0baa 0x39a066c08b012e 0x95426b8123027e 0x1740f281ef063a) (w 0x5e43cb840300ae 0x540668019012e 0x8e433140198116 0x1b82073c5250ca2)) (q (w 0x1c0a015c0470056 0x1c42ff821b0492 0x1dc00280470056 0x39c02b806103de) (w 0x11c2e880cd0032 0x1604b80b30116 0x6b4159801d15a9 0x1600285d1002a)))))) (q (q (q (q (q (w 0x5601882f30c5d 0x174400e87bb01c9 0x341bc80a88033 0x132006c00503ea) (w 0x30c008402b86ba 0x86c015817502ee 0x21c015c24f0026 0x93c006803700c2)) (q (w 0x140678019004a 0xe542ea4019802a 0x6400e80470bd6 0x11e407e404d802a) (w 0x100c4a1405783b6 0x69c18e81b680e3 0x93c4a188bd029a 0x640bc804d085e))) (q (q (w 0x5ba00ac005002a 0x1ccc4448131074a 0x175c2ed83430146 0x5408a80050066) (w 0x5bc4444019803a 0x68418e80170067 0x1740f288dd00ae 0x7400c81790806)) (q (w 0x540408115000a 0x1194277404d8062 0x1340d6870b1642 0x5e40384057802a) (w 0x204002804d00ae 0xca026c031002a 0x45400b834311ce 0x1400a8019003a)))) (q (q (q (w 0x5c01581608033 0x94127800d035a 0x54040804d0032 0x1792002c031000a) (w 0x17443ac80050a0e 0x141c32d400d803a 0xc419e4015800a 0x66097866e802f)) (q (w 0x16e200ec1190d45 0xae03385770746 0x5c018c255119d 0xd140b84033801a) (w 0xad4002404d80f6 0x1c64e986da80af 0x1ee2ea82130bad 0x15c333803b0cf1))) (q (q (w 0x20600281cf0cd2 0x2aaa043c4bf00ad 0x284c290408b9532 0xfc0848137020e) (w 0xfe029836106de 0xcec0798173013d 0x24f407c4053801e 0x34c51340978e1a)) (q (w 0x106c20a824b09b2 0x5c24983fd012e 0x2cb400680530956 0xd042c583bb007e) (w 0x18403382810086 0x274c0e684d10d52 0xcdc0ca88250116 0x34012870d00e2))))) (q (q (q (q (w 0x2c400281e7039e 0x5c04d8081010e 0x19e0dc86ae807f 0xefc1de80590561) (w 0xa141a0800102aa 0x1ac034812d0506 0x134430786c70d52 0x65441289d3039a)) (q (w 0x2c401f809300ce 0x20400281cf03ce 0x197400e80048003 0x20400086b10dc2) (w 0xaa000c00500f6 0x15c33382a70702 0x3400286650cf2 0x162a00ec0b10002))) (q (q (w 0x13441bf80430746 0x274c00680050db6 0x740f380b10002 0xe8c2e3402b800a) (w 0x1b844e983810ff2 0x1340158b730d46 0x3438680b1003a 0x1ec0008005039e)) (q (w 0x340188001800a 0xecc3f9401d802e 0x17c0cd81250896 0x5c012802f003a) (w 0xae0008115001a 0x74017c19b08b1 0x401585d70bb6 0x11a405b4001801a)))) (q (q (q (w 0x1432c86510cc6 0x1b4c23481a2803b 0x274a015c0050d52 0x1bfc34f82a70386) (w 0x6414480d7097a 0x1400e802b0192 0x28c406b40198e1a 0xae03080fa803b)) (q (w 0x1a8200ac70d0029 0x7c018c4670082 0x5c00c84bf002a 0x1d7400a4019800a) (w 0x61400e8004803f 0x119c01d401d803e 0x194c3318651002a 0x35a00ac0050cb6))) (q (q (w 0x1400b80150062 0x129c07d401f803a 0x18455f83470063 0x1aa4153834106fe) (w 0x19c00286790d6e 0x11d4333403b802a 0x2e4121403f8cd2 0xd1c2ce8145011e)) (q (w 0x22e427883a106ea 0xa6c1dd824f0206 0x143c01d803f0d36 0x6400b8015003e) (w 0x342178005009e 0x245200cc01d0002 0xce40f184a70056 0x1382015c42f1016)))))))) (q (q (q (q (q (q (q (w 0x641a3829501d6 0xec01f802b1172 0x7c2878067032a 0x1400e842f002a) (w 0x178a00ac00d0002 0x54002870d020a 0x17542eb85df0316 0x56000800d002a)) (q (w 0x74286824f0551 0x400a800d002e 0x17a00bc033002b 0x13c00a8017005e) (w 0x600680050002 0x2002c9550149 0xa3c000400d8422 0x5e0778000802b))) (q (q (w 0x200cc2750001 0x9ec000401d81da 0xae13f8000803f 0x2017c2770001) (w 0x9b40004033855a 0xfe11380008077 0x2020c19f0001 0xa44000404384e2)) (q (w 0x15e0de8000809b 0x202cc4e90001 0x2594000405f8202 0x1a64cf800080cf) (w 0x2035c1890001 0x7a40004071944a 0x2060f8800080f7 0x2043c1c50001)))) (q (q (q (w 0x8f4000408b8d96 0x24e0fb8000811f 0x204bc5290001 0x83c000409b8a02) (w 0x29655b8000813f 0x2054c90f0001 0x97c00040b18de2 0x2de0e480008167)) (q (w 0x200dc01b0001 0x28400040b9847e 0x14602880008143 0x2061c2410001) (w 0x1fc00040c984a2 0x27604e800080ff 0x832000c2bd0001 0x11bc0eb40cd83aa))) (q (q (w 0x53c0b340cf819a 0x1c6c27a40d388e2 0x12ec2ee40d781b6 0x39e002805e81cb) (w 0x326064820b0999 0x11c2075c71b0105 0x180c58840ed8726 0x3ae0758b0501da)) (q (w 0xf0438b80230095 0x2cdc2be8b11160a 0x39c075805f0092 0x1d44a885d101c2) (w 0x34c5b9402381ce 0x19b401185d10036 0x5c00e815a8093 0x126024805e80eb))))) (q (q (q (q (w 0x5a4069c231005d 0x83401b806b0082 0x9412981ef0102 0x2060f7808081c3) (w 0x254206dc0db0afd 0x95c4e040e181c2 0x6940368baf07da 0x9412980370082)) (q (w 0x12440c80e101b6 0x93c16e40db8046 0x258a073c253007e 0x2c3c073809b00e2) (w 0xed42b180df01c6 0x2dcc1ad80db00ee 0x94c2f286a11032 0x8c024802512de))) (q (q (w 0x180c12a834c804b 0x13d45888b0508ca 0x8c02480e1004a 0x59c09740238c8a) (w 0x17c4b780230d5a 0x6cc4a484cc8047 0xd0c05f815700f2 0x9601f802301ae)) (q (w 0x1bb425381210fe1 0x3240ce83430112 0x17c011802501ae 0x6600c804a804b) (w 0x7fc0c883f10295 0x47a024c115011a 0x18e08a80a300c6 0xa5c08980850605)))) (q (q (q (w 0x1c61a1878f0fe2 0x2f45b981c71621 0x27ea042c96f12aa 0xb341d380850f3a) (w 0x2dc3b780710716 0x17c0028023004a 0x27c0268202800b 0x17c3228406804b)) (q (w 0x6cc24140858ba2 0x6c02080371292 0x8c1a18157000a 0x6bc298824a8037) (w 0x1ac37680bf0fe2 0x7cc044848306f2 0xd0c00281570036 0x2dec090401b8046))) (q (q (w 0x8c025834300e2 0x4cc07e403780be 0xd0c00d803700ee 0x160028023010a) (w 0x34200dc6830105 0x156406a803903b2 0x8e2e8801b00de 0x1744011803509ed)) (q (w 0x1f415280908047 0x117c1ad82af0c4e 0x1bc3c1855901aa 0x6e01180650036) (w 0x1102011c04904d1 0x3cc21082f503c2 0x30c0bd82e500f2 0x17c00284030036)))))) (q (q (q (q (q (w 0xd627180508037 0xde026801507d9 0xdc048811b00fd 0x8ac4fa811d006a) (w 0xbc00080330502 0x6e002801b0056 0xae00d80430095 0x2dcc07b85590a6d)) (q (w 0x25bc34182050067 0x1411589f502d6 0x17c201802b0036 0x19a447b84888037) (w 0x18e2015c4e30cf2 0x191c32485b50792 0xb40158768806b 0x8bc16e809d006a))) (q (q (w 0x1dbc2018281007e 0x1412680c3003e 0x60200fc01b0806 0x27b2015c1990832) (w 0x1334240802b0356 0x1c8c13e402d807e 0xeba01ac7b307be 0xd40e0812901b2)) (q (w 0xc2c16b83070e5e 0x11e407d82fb0606 0xb40d981bb00d2 0x7c08b803b05da) (w 0xfc11782dd0082 0x6c201824d0186 0x934061800d000a 0x6c002822f05ba)))) (q (q (q (w 0x8d200fc403007e 0x6c00f803580c6 0x6945c584f8803f 0xdc0458015017a) (w 0x199a00ac0a5009a 0x2f427185b905c2 0xdc05d8648806f 0x16bc1e389d6806f)) (q (w 0x175c2ee85ed0fa2 0xe401b80508073 0x8640178281002a 0x25bc00f80050036) (w 0x843a180c08087 0x864063806d00c2 0x3fc01e4021800a 0x5ac07486490c6e))) (q (q (w 0x1a0c010800d0442 0x861028279040a 0xdc4c9886b11f1 0xa3401c40378d06) (w 0xe62eb85ed0b5e 0x25bc0288021006e 0x7c00d8043040a 0x6e02f801b006a)) (q (w 0x30200fc78301c9 0x6400d40218ade 0x158c16d8554806b 0x5c4b78683043a) (w 0x1df431b4017803a 0x15bc32186410c92 0x14400b8091003e 0xd400d80df000a))))) (q (q (q (q (w 0x1840878038802f 0x25bc06f80070126 0x6c01a8005043a 0x177c3e88510800f) (w 0x1064018401f8042 0x175a010c1a501e6 0x17742f685af115e 0xd0c0108061021e)) (q (w 0xde40678075003e 0x37c10e8051000e 0x1401a80170036 0x23c0118086800f) (w 0x150c10a82a2802f 0x87400b8b510256 0x1c01a801b000a 0x5e0318950800f))) (q (q (w 0x12a003c00700bd 0x1c02a801b8002 0x15f4016401f800a 0x2a41378117002e) (w 0x2cc014823102b6 0x215c20f805d05ba 0x11c01f80410806 0x14003801f02f2)) (q (w 0x11e423b82468043 0xde400b807b083e 0x77c0cb80a1044a 0x7c0bc80470042) (w 0x1e02f8005000e 0x8cc0628095170d 0xb74006802b0696 0x14003803f03f2)))) (q (q (q (w 0x4442a640178806 0x1e7200fc4bf12de 0x5c030801f0696 0x5e0618007007e) (w 0x3ec1af80af0605 0x1cc062805b014e 0xec00680ad0696 0x8645982a0803f)) (q (w 0x1e0a011c7830155 0x3dc06a82a11166 0x12c00f802989de 0x7e416e80c30082) (w 0x6cc0038403007e 0x1200bc005002e 0x233a00fc403049a 0xae00381ad04ae))) (q (q (w 0x7e416e801f002e 0xfc00280070806 0x1dc0ac40178032 0xfac4af401983a6) (w 0x643f189630c22 0x8ac0338281002a 0x1400b80b10002 0x54114802e8033)) (q (w 0x7e05880010456 0x8dc525818306f5 0x8413e402d8502 0xdec1c582cd09ea) (w 0x264c016802f045a 0x12fc1e887b30046 0x3d44c24021895e 0x12bc12b80210006))))))) (q (q (q (q (w 0x7c101805305ae 0x56c02b8077034a 0x8ac1b1801902c6 0x1400380b10002) (w 0x2b7c2f24001802e 0x179c2f688370bbe 0x65c0b580328007 0x192412c86388033)) (q (w 0x44405e86430c82 0x4244a3813d00c2 0xc00c81e3036a 0x81404084bf12de) (w 0x100c1158015005e 0x6d40fe81968007 0x3fc18b879d0212 0x81404c80030322))) (q (q (w 0x21440088015005e 0x1c25f84030456 0x40058017000a 0x3406940038052) (w 0x600b80010006 0x406f896f0aad 0x2040f780cc8003 0xc0d689508007)) (q (w 0x5c10e8001000e 0x874000802b000a 0x602f8005002e 0xc341bc86ef00d9) (w 0x17c2018263012e 0xa2a001c0050096 0xbc03a81870686 0x133409a838b0452)))) (q (q (w 0x5ec00181630462 0x16cc034826305be 0x17c217804b0806 0x600280070002) (w 0x39c05c82210495 0x4002800702f2 0xe8c0d887028007 0xbc02680250116)) (w 0x11c00180b5048a 0x39c129806104aa 0x1c0bc824f034e 0x1c001000a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,13020610606),(1,1080970573734166574),(2,15436628014),(3,16644587566),(13,227),(14,10537361555),(19,132497191215135),(35,127005874454574),(39,16174833711),(44,124258908299378),(46,1040455772025577518),(47,114),(65,966766),(92,1040432129304059950),(101,8892344060107058061343),(110,123152751779873),(115,136901479981102),(124,13557612686),(134,4362469408),(135,17594266632206),(136,17594266599438),(147,123158389719073),(149,10470228001),(152,83572547919905),(160,136904298741793),(161,9150598484838728335512),(164,15101091951),(178,1085491218274820249),(182,64874877337622),(188,127005875298350),(198,16643940462),(199,9187564039925631549597),(201,132500815093791),(203,96768433111086),(211,98967187734574),(231,16107036719),(238,80273945772062),(247,9731956782),(256,123705527377950),(313,914297802283778139),(390,9187564043223227007144),(444,132503030833198),(459,7718395951),(465,1121520015293784209),(496,517963990832504857),(631,942190),(646,1121528813870391469),(655,67077927714871),(682,1080944184179867760),(690,68727395967006),(744,123),(787,562999986703556637),(921,132506252411040),(929,30238717501454),(973,68727597850649),(983,123152752181295),(1031,132506252296390),(1034,83571004751961),(1068,563016480385097760),(1092,123709823778976),(1127,15033630753),(1207,1007731),(1248,123155503726681),(1303,85222285762590),(1304,15435948079),(1439,1035908187906162799),(1465,8188248174)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577932 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x11c001812b0219 0x39c0cb81e304aa 0x40028179000e 0x18408781dc8007) (w 0x233c1d181308017 0x954023801d0016 0x93c0d3800301be 0x140008179000e)) (q (w 0x28bc05c80f08017 0x114005812b021e 0x18412a800301be 0x5e4003824f034e) (w 0xc32001c0050002 0x39c0cb800306f2 0x40bc8253049e 0x5b2000c005000e))) (q (q (w 0x444260851f0396 0xe00080bd12de 0x130400185650bd9 0xe5c32040038002) (w 0x2001c0010006 0xf82002c4ef039e 0xc342d2850d1382 0x1a84129824f04aa)) (q (w 0x13bc0008467000a 0x42778a310006 0x73c003c18d0007 0x20541f0400b8002) (w 0x1ebc2e281650b4a 0x1a841ad88590c4e 0x119c00586d90db6 0xe0008003000e)))) (q (q (q (w 0x400183970bc9 0x406e84ee8007 0x9cc40740018006 0x25bc1dd82ef004e) (w 0x1ccc0a088890286 0x64c1a380010196 0x1e0028003022a 0x17b42f5879b0b1d)) (q (w 0x14100818f02ca 0x1c00181150002 0xe004800180be 0x2002c2c50001) (w 0x3c00040078582 0x2e00980008013 0x18d2006c2c30001 0x426384bf00b2))) (q (q (w 0x2dcc002c01b000a 0x13c000400f8ba2 0x155423180828023 0x2c00180050022) (w 0x1c07c40118012 0x176c000400d801a 0x56030800c8027 0x36006801103dd)) (q (w 0x2cfc02e87430c69 0x540098127001e 0x6c00880070002 0x3400580030012) (w 0xc0a480008007 0x50106 0x0 0x0))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h43 h79 h92 h95 h96 h103 h107 h109 h117 h119 h123 h126 h128 h136
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2577932 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1233 u96 96),(R Z2537 u117 117),Z4000⟩,⟨Z392,Z1500,(R (R Z2909 u119 119) u128 128),Z4086⟩,⟨Z718,(R u103 Z1882 103),(R u63 Z3233 63),Z718⟩,⟨Z966,(R u43 Z2186 43),Z3912,Z966⟩⟩,⟨⟨(R u65 Z125 65),Z1285,(R Z2643 u119 119),Z4027⟩,⟨(R u65 Z449 65),(R u63 Z1563 63),(R Z2964 u123 123),(R (R Z4128 u109 109) u117 117)⟩,⟨Z783,(R u103 Z2002 103),(R u63 Z3266 63),Z783⟩,⟨Z1070,Z2265,Z3933,Z1070⟩⟩,⟨⟨(R u65 Z226 65),(R Z1367 u155 155),Z2699,(R Z4045 u117 117)⟩,⟨Z546,(R u98 (R u65 Z1689 65) 98),(R u63 Z3031 63),Z4146⟩,⟨(R (R Z826 u79 79) u96 96),(R u103 Z2044 103),Z3491,(R (R Z826 u79 79) u96 96)⟩,⟨Z1129,Z2332,Z3954,Z1129⟩⟩,⟨⟨Z300,Z1447,(R u63 Z2811 63),Z4063⟩,⟨Z621,(R u103 Z1778 103),(R u63 Z3127 63),(R Z4164 u126 126)⟩,⟨(R u82 Z909 82),(R (R Z2112 u107 107) u109 109),Z3848,(R u82 Z909 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 Z2398 63),(R Z3974 u79 79),(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1248,(R u98 (R u82 Z2577 82) 98),Z4010⟩,⟨Z401,Z1504,Z2919,(R Z4093 u117 117)⟩,⟨Z722,(R u98 Z1937 98),(R u63 Z3238 63),Z722⟩,⟨(R u82 Z999 82),(R (R u43 Z2196 43) u171 171),Z3916,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u92 (R u82 Z1316 82) 92),Z2652,Z4031⟩,⟨(R Z484 u2 2),(R u63 Z1571 63),Z2990,(R (R Z4132 u109 109) u126 126)⟩,⟨Z787,(R (R u103 Z2009 103) u119 119),(R u63 Z3270 63),Z787⟩,⟨(R u18 Z1077 18),Z2269,Z3937,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1381,Z2716,(R Z4049 u126 126)⟩,⟨(R (R Z564 u79 79) u107 107),(R u34 (R Z1729 u2 2) 34),Z3071,(R Z4152 u126 126)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2051,Z3560,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1145,Z2345,Z3958,Z1145⟩⟩,⟨⟨Z314,(R Z1473 u157 157),(R u63 Z2824 63),(R Z4070 u96 96)⟩,⟨Z633,(R u34 Z1810 34),(R u63 Z3137 63),Z633⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2145 98),Z3895,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1192,(R Z2456 u176 176),(R Z3978 u79 79),Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1267,Z2594,(R Z4016 u126 126)⟩,⟨Z405,Z1534,(R Z2935 u185 185),Z4098⟩,⟨(R Z749 u143 143),(R u98 Z1944 98),(R u63 Z3243 63),(R Z749 u143 143)⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u43 Z2228 43),Z3921,(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨Z184,(R u92 (R u82 Z1325 82) 92),Z2679,(R Z4035 u96 96)⟩,⟨Z498,(R (R Z1629 u28 28) u160 160),(R Z3016 u126 126),Z4137⟩,⟨Z794,Z2028,(R u63 Z3274 63),Z794⟩,⟨(R u82 Z1109 82),Z2286,Z3942,(R u82 Z1109 82)⟩⟩,⟨⟨Z244,(R u92 Z1428 92),(R Z2726 u181 181),(R Z4055 u109 109)⟩,⟨Z598,(R u98 Z1735 98),(R (R Z3096 u28 28) u188 188),Z4156⟩,⟨(R u82 (R u65 Z866 65) 82),Z2055,Z3635,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1155 u151 151),(R (R Z2378 u109 109) u126 126),(R Z3963 u79 79),(R Z1155 u151 151)⟩⟩,⟨⟨Z332,Z1491,(R Z2881 u184 184),(R (R Z4074 u96 96) u117 117)⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1828 98),(R u127 Z3163 127),(R (R Z666 u79 79) u109 109)⟩,⟨Z949,(R u98 Z2154 98),Z3900,Z949⟩,⟨Z1212,Z2472,Z3983,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1274,Z2630,Z4020⟩,⟨(R u65 Z440 65),(R (R Z1552 u96 96) u126 126),(R Z2959 u123 123),(R Z4102 u126 126)⟩,⟨Z779,(R u103 Z1985 103),(R (R u63 Z3247 63) u191 191),Z779⟩,⟨Z1051,(R u43 Z2233 43),(R Z3925 u96 96),Z1051⟩⟩,⟨⟨(R Z193 u66 66),(R u82 Z1332 82),Z2690,Z4041⟩,⟨(R u43 Z519 43),(R u34 (R u1 Z1663 1) 34),(R u63 (R u43 Z3024 43) 63),Z4142⟩,⟨Z816,(R u103 Z2040 103),Z3327,Z816⟩,⟨(R u82 Z1119 82),(R Z2302 u173 173),(R Z3946 u96 96),(R u82 Z1119 82)⟩⟩,⟨⟨Z288,(R u92 Z1440 92),(R (R Z2800 u117 117) u126 126),Z4059⟩,⟨(R u92 Z610 92),(R u98 Z1740 98),(R (R Z3118 u123 123) u128 128),(R Z4160 u117 117)⟩,⟨(R u82 Z902 82),Z2064,Z3665,(R u82 Z902 82)⟩,⟨Z1167,(R u63 Z2385 63),(R Z3967 u79 79),Z1167⟩⟩,⟨⟨(R u103 Z345 103),(R Z1495 u95 95),Z2904,(R (R Z4078 u96 96) u126 126)⟩,⟨Z671,Z1850,(R Z3199 u190 190),Z671⟩,⟨Z961,(R u98 Z2163 98),Z3905,Z961⟩,⟨Z1224,(R Z2486 u128 128),(R Z3987 u96 96),Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1234 u96 96),(R Z2539 u117 117),Z4006⟩,⟨Z395,Z1501,(R (R Z2910 u119 119) u128 128),Z4090⟩,⟨Z719,(R (R Z1903 u109 109) u117 117),(R u63 Z3234 63),Z719⟩,⟨Z967,(R (R u43 Z2191 43) u171 171),(R Z3913 u117 117),Z967⟩⟩,⟨⟨(R u65 Z126 65),Z1286,(R (R Z2645 u119 119) u123 123),Z4028⟩,⟨(R u65 Z450 65),(R u63 Z1566 63),Z2965,(R Z4129 u109 109)⟩,⟨Z784,(R (R u103 Z2005 103) u119 119),(R u63 Z3267 63),Z784⟩,⟨(R Z1072 u117 117),Z2266,Z3934,(R Z1072 u117 117)⟩⟩,⟨⟨(R u65 Z227 65),(R u92 Z1369 92),Z2703,Z4046⟩,⟨(R (R Z560 u79 79) u107 107),(R u98 (R u65 Z1692 65) 98),(R u63 (R u43 Z3035 43) 63),Z4148⟩,⟨(R (R Z827 u79 79) u96 96),(R u103 Z2045 103),Z3495,(R (R Z827 u79 79) u96 96)⟩,⟨Z1132,Z2333,Z3955,Z1132⟩⟩,⟨⟨Z302,Z1453,(R u63 Z2815 63),(R Z4064 u126 126)⟩,⟨Z622,(R u103 Z1779 103),(R u63 Z3128 63),Z4165⟩,⟨(R u82 Z910 82),(R (R Z2116 u107 107) u109 109),Z3854,(R u82 Z910 82)⟩,⟨Z1182,(R u63 (R u43 Z2401 43) 63),(R Z3975 u79 79),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1260,(R u98 (R u82 Z2583 82) 98),Z4012⟩,⟨Z402,Z1510,Z2922,(R Z4094 u117 117)⟩,⟨Z723,(R u98 Z1938 98),(R u63 Z3239 63),Z723⟩,⟨(R u82 Z1000 82),Z2223,(R Z3917 u126 126),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1319 82),Z2666,Z4032⟩,⟨Z486,(R u63 Z1572 63),Z2994,Z4134⟩,⟨Z789,(R (R u103 Z2010 103) u119 119),(R u63 Z3271 63),Z789⟩,⟨(R u82 Z1103 82),(R Z2270 u107 107),Z3938,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1393 u95 95) u123 123),(R Z2721 u181 181),(R Z4050 u96 96)⟩,⟨(R (R Z588 u28 28) u140 140),(R u98 Z1730 98),(R Z3092 u188 188),(R Z4153 u117 117)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2052,Z3613,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1148,Z2368,Z3959,Z1148⟩⟩,⟨⟨Z317,Z1478,Z2859,(R Z4071 u96 96)⟩,⟨Z634,(R u34 Z1815 34),(R u63 Z3138 63),Z634⟩,⟨Z917,(R u98 Z2148 98),Z3896,Z917⟩,⟨Z1199,(R Z2458 u176 176),(R Z3979 u79 79),Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1268,(R Z2616 u179 179),Z4017⟩,⟨Z406,(R (R Z1548 u96 96) u126 126),(R Z2938 u185 185),Z4099⟩,⟨(R Z750 u143 143),(R u98 Z1948 98),(R u63 Z3244 63),(R Z750 u143 143)⟩,⟨Z1023,(R u43 Z2229 43),Z3922,Z1023⟩⟩,⟨⟨Z185,(R u92 (R u82 Z1328 82) 92),Z2680,Z4036⟩,⟨(R Z510 u66 66),(R Z1630 u160 160),(R Z3017 u126 126),Z4138⟩,⟨Z796,Z2029,Z3317,Z796⟩,⟨(R u82 Z1113 82),(R Z2297 u173 173),Z3943,(R u82 Z1113 82)⟩⟩,⟨⟨Z275,(R u92 Z1429 92),Z2753,Z4056⟩,⟨(R u92 Z601 92),(R u98 Z1736 98),(R u92 Z3112 92),(R Z4157 u126 126)⟩,⟨(R u18 Z891 18),Z2056,Z3637,(R u18 Z891 18)⟩,⟨Z1156,(R (R Z2379 u109 109) u126 126),(R Z3964 u79 79),Z1156⟩⟩,⟨⟨(R u103 Z333 103),Z1492,(R Z2883 u184 184),(R Z4075 u96 96)⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1836 98),(R (R (R Z3175 u109 109) u117 117) u126 126),(R (R Z667 u79 79) u109 109)⟩,⟨Z950,(R u98 Z2157 98),Z3901,Z950⟩,⟨Z1214,(R Z2482 u128 128),Z3984,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1277,Z2636,Z4021⟩,⟨(R u65 Z443 65),(R u63 Z1557 63),(R Z2960 u123 123),(R Z4124 u109 109)⟩,⟨Z780,(R u103 Z1989 103),(R u127 Z3255 127),Z780⟩,⟨Z1052,Z2242,Z3927,Z1052⟩⟩,⟨⟨(R u1 Z212 1),Z1341,Z2691,Z4042⟩,⟨(R u43 Z522 43),(R u34 (R u1 Z1666 1) 34),(R u63 Z3025 63),(R Z4143 u117 117)⟩,⟨Z818,(R u103 Z2041 103),Z3412,Z818⟩,⟨(R u82 Z1120 82),Z2329,Z3948,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z295 u66 66),(R (R u92 Z1441 92) u96 96),(R (R Z2801 u117 117) u126 126),(R Z4060 u117 117)⟩,⟨(R u92 Z611 92),(R u98 Z1742 98),Z3124,(R (R Z4161 u117 117) u126 126)⟩,⟨(R u82 Z903 82),(R u43 Z2076 43),Z3756,(R u82 Z903 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u63 (R u43 Z2388 43) 63),(R Z3968 u79 79),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R Z347 u79 79),(R Z1496 u95 95),(R (R Z2906 u119 119) u128 128),(R Z4083 u109 109)⟩,⟨Z700,Z1852,(R Z3200 u190 190),Z700⟩,⟨Z962,Z2166,(R Z3908 u109 109),Z962⟩,⟨Z1227,(R Z2487 u128 128),(R Z3988 u96 96),Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1235,(R u34 (R u18 Z2557 18) 34),(R Z4008 u117 117)⟩,⟨Z399,Z1502,(R Z2911 u128 128),Z4091⟩,⟨Z720,(R u98 Z1932 98),(R u63 Z3236 63),Z720⟩,⟨(R u82 Z997 82),(R (R u43 Z2193 43) u171 171),Z3914,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1297 18),(R (R Z2646 u119 119) u123 123),(R Z4029 u117 117)⟩,⟨(R u65 Z452 65),(R u63 Z1568 63),Z2966,(R Z4130 u109 109)⟩,⟨Z785,(R (R u103 Z2007 103) u119 119),(R u63 Z3268 63),Z785⟩,⟨(R Z1074 u117 117),Z2267,(R Z3935 u117 117),(R Z1074 u117 117)⟩⟩,⟨⟨(R u65 Z231 65),(R u92 Z1370 92),Z2706,Z4047⟩,⟨(R (R Z561 u79 79) u107 107),(R u98 (R u65 Z1694 65) 98),(R u63 Z3036 63),Z4150⟩,⟨(R (R Z828 u79 79) u96 96),(R u103 Z2046 103),Z3521,(R (R Z828 u79 79) u96 96)⟩,⟨Z1133,Z2337,(R Z3956 u117 117),Z1133⟩⟩,⟨⟨Z305,(R Z1470 u157 157),(R u63 Z2817 63),(R Z4066 u96 96)⟩,⟨Z628,(R u103 Z1791 103),(R u63 Z3135 63),(R Z4166 u126 126)⟩,⟨(R u82 Z912 82),(R u34 Z2131 34),Z3866,(R u82 Z912 82)⟩,⟨Z1190,(R u127 (R u103 Z2416 103) 127),(R (R Z3976 u79 79) u117 117),Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1262,(R u98 (R u82 Z2586 82) 98),Z4014⟩,⟨Z403,Z1516,(R Z2933 u185 185),Z4095⟩,⟨(R Z747 u143 143),(R u98 Z1942 98),(R u63 Z3240 63),(R Z747 u143 143)⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u43 Z2224 43),Z3918,(R u92 (R u82 Z1007 82) 92)⟩⟩,⟨⟨Z139,(R u82 Z1322 82),Z2670,(R Z4033 u126 126)⟩,⟨Z491,(R u63 Z1573 63),Z2995,Z4135⟩,⟨Z791,Z2011,(R u63 Z3272 63),Z791⟩,⟨(R u82 Z1107 82),(R Z2271 u107 107),(R Z3939 u126 126),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u92 Z1423 92),(R Z2722 u181 181),Z4051⟩,⟨(R (R Z590 u28 28) u140 140),(R u98 Z1731 98),(R (R Z3093 u28 28) u188 188),Z4154⟩,⟨(R u82 (R u65 Z862 65) 82),Z2053,Z3632,(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1153 u151 151),Z2370,(R Z3960 u126 126),(R Z1153 u151 151)⟩⟩,⟨⟨Z329,Z1482,Z2869,(R Z4072 u96 96)⟩,⟨Z650,(R u98 Z1826 98),(R u63 Z3139 63),Z650⟩,⟨Z935,(R u98 Z2151 98),(R Z3897 u79 79),Z935⟩,⟨Z1202,(R Z2459 u176 176),(R (R Z3980 u79 79) u126 126),Z1202⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1271,Z2623,Z4018⟩,⟨(R u1 Z414 1),(R (R Z1549 u96 96) u126 126),Z2947,Z4100⟩,⟨Z777,(R u98 Z1949 98),(R u63 Z3245 63),Z777⟩,⟨Z1038,(R u43 Z2230 43),Z3923,Z1038⟩⟩,⟨⟨(R Z188 u66 66),(R u92 (R u82 Z1329 82) 92),Z2681,Z4037⟩,⟨Z512,(R (R Z1631 u28 28) u160 160),(R u63 Z3019 63),Z4139⟩,⟨Z797,Z2031,Z3318,Z797⟩,⟨(R u82 Z1114 82),(R Z2299 u173 173),Z3944,(R u82 Z1114 82)⟩⟩,⟨⟨Z277,(R u92 Z1430 92),Z2755,Z4057⟩,⟨(R u92 Z603 92),(R u98 Z1737 98),(R u92 Z3113 92),(R Z4158 u117 117)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2057,Z3639,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1158,(R (R Z2380 u109 109) u126 126),(R Z3965 u79 79),Z1158⟩⟩,⟨⟨(R u103 Z336 103),Z1493,(R Z2884 u184 184),(R Z4076 u96 96)⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1837 98),Z3187,(R (R Z668 u79 79) u109 109)⟩,⟨Z952,(R u98 Z2158 98),Z3902,Z952⟩,⟨Z1215,(R Z2484 u128 128),Z3985,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1280,(R (R Z2641 u119 119) u123 123),(R Z4024 u109 109)⟩,⟨(R u65 Z446 65),(R u63 Z1560 63),(R Z2961 u123 123),(R Z4126 u109 109)⟩,⟨Z781,(R u103 Z1991 103),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z781⟩,⟨Z1057,Z2261,(R Z3930 u109 109),Z1057⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1364 u28 28) u155 155),Z2696,Z4043⟩,⟨(R u43 Z531 43),(R u34 (R u1 Z1668 1) 34),(R u63 Z3029 63),(R Z4144 u117 117)⟩,⟨Z821,(R u103 Z2042 103),Z3417,Z821⟩,⟨(R u82 Z1121 82),Z2330,(R Z3951 u109 109),(R u82 Z1121 82)⟩⟩,⟨⟨(R Z296 u66 66),(R (R u92 Z1442 92) u96 96),(R (R Z2804 u117 117) u126 126),Z4061⟩,⟨Z613,(R u98 (R Z1745 u66 66) 98),(R u63 Z3125 63),Z4162⟩,⟨(R u82 Z906 82),Z2100,Z3794,(R u82 Z906 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u63 Z2392 63),(R (R Z3971 u79 79) u109 109),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z383,(R Z1497 u95 95),(R (R Z2907 u119 119) u128 128),(R Z4084 u109 109)⟩,⟨Z701,Z1860,(R Z3201 u190 190),Z701⟩,⟨Z963,(R u43 Z2173 43),Z3909,Z963⟩,⟨(R Z1229 u96 96),Z2488,Z3992,(R Z1229 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1236,(R u34 (R u18 Z2561 18) 34),Z4009⟩,⟨Z400,Z1503,Z2912,Z4092⟩,⟨Z721,(R u98 Z1936 98),(R u63 Z3237 63),Z721⟩,⟨(R u92 (R u82 Z998 82) 92),(R (R u43 Z2195 43) u171 171),Z3915,(R u92 (R u82 Z998 82) 92)⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1306 18),Z2647,Z4030⟩,⟨Z455,(R u63 Z1569 63),Z2989,(R Z4131 u109 109)⟩,⟨Z786,(R (R u103 Z2008 103) u119 119),(R u63 Z3269 63),Z786⟩,⟨(R Z1075 u117 117),Z2268,Z3936,(R Z1075 u117 117)⟩⟩,⟨⟨(R u65 Z232 65),(R u92 Z1375 92),Z2712,Z4048⟩,⟨(R (R Z563 u79 79) u107 107),(R u98 (R u65 Z1695 65) 98),(R u63 (R u43 Z3037 43) 63),(R Z4151 u126 126)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u103 Z2047 103),Z3553,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1139,Z2339,Z3957,Z1139⟩⟩,⟨⟨Z308,(R Z1471 u157 157),(R u63 Z2821 63),(R (R Z4069 u96 96) u109 109)⟩,⟨Z631,(R Z1796 u107 107),(R u63 Z3136 63),(R Z4167 u126 126)⟩,⟨(R u82 Z914 82),(R u34 Z2137 34),Z3868,(R u82 Z914 82)⟩,⟨Z1191,Z2435,(R Z3977 u79 79),Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1265,(R u98 (R u82 Z2587 82) 98),(R Z4015 u126 126)⟩,⟨Z404,Z1532,(R Z2934 u185 185),Z4096⟩,⟨(R Z748 u143 143),(R u98 Z1943 98),(R u63 Z3241 63),(R Z748 u143 143)⟩,⟨(R u82 Z1009 82),(R u43 Z2227 43),(R Z3919 u79 79),(R u82 Z1009 82)⟩⟩,⟨⟨Z172,(R u82 Z1323 82),Z2678,Z4034⟩,⟨Z497,(R (R Z1628 u28 28) u160 160),Z3007,(R Z4136 u117 117)⟩,⟨Z793,Z2025,(R u63 Z3273 63),Z793⟩,⟨(R u82 Z1108 82),(R Z2273 u107 107),(R Z3940 u79 79),(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u92 Z1424 92),(R Z2724 u181 181),Z4052⟩,⟨(R u92 Z597 92),(R u98 Z1732 98),(R (R Z3094 u28 28) u188 188),Z4155⟩,⟨(R u82 (R u65 Z864 65) 82),Z2054,Z3633,(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1154 u151 151),(R (R Z2376 u109 109) u126 126),(R Z3962 u79 79),(R Z1154 u151 151)⟩⟩,⟨⟨(R u103 Z330 103),Z1490,(R Z2880 u184 184),(R Z4073 u96 96)⟩,⟨Z652,(R u98 Z1827 98),(R u63 Z3140 63),Z652⟩,⟨Z948,(R u98 Z2152 98),Z3899,Z948⟩,⟨Z1211,(R Z2460 u176 176),Z3982,Z1211⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1273,Z2624,(R Z4019 u96 96)⟩,⟨(R u65 Z437 65),(R (R Z1550 u96 96) u126 126),Z2956,(R Z4101 u126 126)⟩,⟨Z778,(R u98 Z1950 98),(R u63 Z3246 63),Z778⟩,⟨Z1046,(R u43 Z2232 43),Z3924,Z1046⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1331 82),Z2682,(R Z4040 u109 109)⟩,⟨Z518,(R (R Z1632 u28 28) u160 160),(R u63 Z3023 63),(R Z4140 u126 126)⟩,⟨Z814,(R u103 Z2039 103),Z3325,Z814⟩,⟨(R u82 Z1115 82),(R Z2300 u173 173),Z3945,(R u82 Z1115 82)⟩⟩,⟨⟨Z287,(R u92 Z1436 92),Z2795,Z4058⟩,⟨(R u92 Z608 92),(R u98 Z1739 98),(R u92 Z3117 92),(R Z4159 u117 117)⟩,⟨(R u82 Z901 82),Z2063,Z3641,(R u82 Z901 82)⟩,⟨Z1161,Z2382,(R (R Z3966 u79 79) u96 96),Z1161⟩⟩,⟨⟨(R u103 Z342 103),(R Z1494 u95 95),Z2898,(R Z4077 u96 96)⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1839 98),(R Z3198 u190 190),(R (R Z670 u79 79) u109 109)⟩,⟨Z960,(R u98 Z2160 98),(R Z3903 u96 96),Z960⟩,⟨Z1218,(R Z2485 u128 128),Z3986,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1282,(R (R Z2642 u119 119) u123 123),Z4025⟩,⟨(R u65 Z447 65),(R u63 Z1562 63),(R Z2962 u123 123),(R Z4127 u109 109)⟩,⟨Z782,(R u103 Z1993 103),(R u63 Z3265 63),Z782⟩,⟨Z1063,Z2262,Z3931,Z1063⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1366 u28 28) u155 155),Z2697,Z4044⟩,⟨Z541,(R u34 (R u1 Z1669 1) 34),(R u63 (R u43 Z3030 43) 63),Z4145⟩,⟨(R (R Z824 u79 79) u96 96),(R u103 Z2043 103),Z3418,(R (R Z824 u79 79) u96 96)⟩,⟨Z1126,Z2331,Z3952,Z1126⟩⟩,⟨⟨(R Z298 u66 66),(R (R u92 Z1446 92) u96 96),(R u63 Z2808 63),Z4062⟩,⟨Z618,Z1746,(R u63 Z3126 63),Z4163⟩,⟨(R u82 Z907 82),(R (R Z2111 u107 107) u109 109),Z3823,(R u82 Z907 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u63 (R u43 Z2394 43) 63),(R Z3972 u79 79),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z384,(R Z1499 u95 95),(R Z2908 u119 119),Z4085⟩,⟨Z713,(R Z1875 u39 39),(R u63 Z3232 63),Z713⟩,⟨Z964,(R u43 Z2180 43),Z3911,Z964⟩,⟨(R Z1232 u96 96),Z2499,(R Z3998 u109 109),(R Z1232 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
