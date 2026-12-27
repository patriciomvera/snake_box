import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2577220 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1597526) (lf 90119) (lf 90119)) (lf 58827831861259) (lf 1663051) (lf 7986896999)) (node (node (lf 43432789811215) (lf 136355683172466) (lf 43432789811215) (lf 43432789811215)) (lf 62125695672337) (lf 63227757764691) (lf 3350935)) (node (lf 3246879176145877778452) (lf 12282282134) (lf 6375989279) (lf 133051108442136)) (node (lf 106113677893777) (lf 4228243487) (lf 131407546245347) (lf 16643981347))) (node (node (node (lf 2617368583) (lf 13825130574) (lf 2617368583) (lf 2617368583)) (lf 8633913991695749628042) (lf 5436448843) (lf 16712007896)) (node (lf 2951695242168969052168) (lf 1466419) (lf 14295916693) (lf 3293533)) (node (lf 50029859676187) (lf 33539064487979) (lf 63229100089443) (lf 128653330300956)) (node (lf 10773348927599370633250) (lf 1630403) (lf 68727060930605) (lf 11677859886))) (node (node (node (lf 92918464454791) (lf 16241279062) (lf 92918464454791) (lf 92918464454791)) (lf 15906349229) (lf 423382350740144198) (lf 1958111)) (node (lf 10403094675) (lf 133603213631667) (lf 1777753) (lf 83572547584016)) (node (lf 3394345040695296950284) (lf 35738222026781) (lf 65427989127239) (lf 827422)) (node (lf 88859811120682653817520134) (lf 47834058006599) (lf 576522881690370096) (lf 133053121708086))) (node (node (node (lf 13624369291) (lf 16242221170) (lf 13624369291) (lf 13624369291)) (lf 792729753094504590) (lf 62127843434569) (lf 3178789)) (node (lf 954848893111279762) (lf 16443220149) (lf 68725718605909) (lf 133050571571216)) (node (lf 17044242358287) (lf 103916399665309) (lf 1908841) (lf 1597475)) (node (lf 3825541159) (lf 5436416071) (lf 2007157) (lf 12483264570)))) (node (node (node (node (lf 1138823) (lf 1876163) (lf 1138823) (lf 1138823)) (lf 96218878664843) (lf 58829979607051) (lf 7986798647)) (node (lf 96216999387271) (lf 106114751783085) (lf 133604958691475) (lf 3260741)) (node (lf 119307280507017) (lf 66524816023607) (lf 14967087265) (lf 10940022812)) (node (lf 10805780625) (lf 4722659250934311747616) (lf 131407411962027) (lf 100067235512366))) (node (node (node (lf 11208302727) (lf 126457662455886) (lf 11208302727) (lf 11208302727)) (lf 7315234859) (lf 14832738507) (lf 68727329366109)) (node (lf 114908697043081) (lf 32439284424723) (lf 16443482325) (lf 3342691)) (node (lf 32437673615371) (lf 279255615845777434) (lf 8634112179769926238370) (lf 10469998620)) (node (lf 1482921) (lf 11953940565911115726914) (lf 16040943847) (lf 102266795671606))) (node (node (node (lf 900812294115631238) (lf 1876058) (lf 900812294115631238) (lf 900812294115631238)) (lf 26941189349415) (lf 114912858300615) (lf 8658067521)) (node (lf 12013723795) (lf 8929043885775664726162) (lf 16711885013) (lf 95667175669776)) (node (lf 121506572230805) (lf 33539064438813) (lf 531481937547149350) (lf 917534)) (node (lf 100616656707719) (lf 47834057990151) (lf 531488535422451762) (lf 12482797626))) (node (node (node (lf 24740957921293) (lf 128658296356966) (lf 24740957921293) (lf 24740957921293)) (lf 1071952929991475342) (lf 62127843385361) (lf 3309861)) (node (lf 30238650343447) (lf 31339772796967) (lf 68725718556701) (lf 10200793112)) (node (lf 18144022470673) (lf 864795044787683500) (lf 136904835915977) (lf 704547)) (node (lf 11879653543) (lf 7047094345) (lf 112434528969722038816768052) (lf 12885606464)))) (node (node (node (node (lf 1204363) (lf 15705071722) (lf 1204363) (lf 1204363)) (lf 129204227498123) (lf 129206509478091) (lf 4722911483303528562744)) (node (lf 113811198697607) (lf 106114751783057) (lf 7852433491) (lf 3244363)) (node (lf 972865490711134356) (lf 66524279119897) (lf 14832836769) (lf 105563585773596)) (node (lf 319523) (lf 12953551024) (lf 1071986469458493610) (lf 13087653934))) (node (node (node (lf 13355835527) (lf 136353267253326) (lf 13355835527) (lf 13355835527)) (lf 11879686315) (lf 15906513101) (lf 576529479565541436)) (node (lf 7674638247921714299016) (lf 92487031301390908245950482) (lf 65426915254355) (lf 3285391)) (node (lf 102814874558603) (lf 102816351084699) (lf 860261) (lf 12214255646)) (node (lf 1876149) (lf 1679561) (lf 16040911023) (lf 113261912113206))) (node (node (node (lf 5033517067) (lf 16643981402) (lf 5033517067) (lf 5033517067)) (lf 279249018239107086) (lf 8191291231262545068174) (lf 14167680481138641338432)) (node (lf 14161436819) (lf 4094074931) (lf 14564270233) (lf 13087408144)) (node (lf 121508719730837) (lf 68723839311925) (lf 128108608413863) (lf 11677319203)) (node (lf 127005875364007) (lf 127007486189767) (lf 134706483716275) (lf 12482986042))) (node (node (node (lf 95118293082253) (lf 15436054630) (lf 95118293082253) (lf 95118293082253)) (lf 62125695688749) (lf 14027448521) (lf 3244331)) (node (lf 100615582834835) (lf 4353710855362368126998) (lf 14832738461) (lf 105563317338136)) (node (lf 35736342749201) (lf 4362592311) (lf 9150634525732254580904) (lf 1876131)) (node (lf 15637815465) (lf 13490512009) (lf 134706483601589) (lf 126456722931776)))) (node (node (node (node (lf 1597587) (lf 16241942642) (lf 1597587) (lf 1597587)) (lf 129205167022219) (lf 927853687049044106) (lf 136905574121688)) (node (lf 1187857) (lf 797232803100295312) (lf 4280059004650550607892) (lf 3211601)) (node (lf 1269787) (lf 66524279021593) (lf 122060556337312) (lf 10469687324)) (node (lf 1368227) (lf 581699) (lf 68727060930667) (lf 11677769774))) (node (node (node (lf 13745036271623) (lf 1876054) (lf 13745036271623) (lf 13745036271623)) (lf 12685025453) (lf 15906480269) (lf 1056831)) (node (lf 1204243) (lf 133602945179827) (lf 3468384250458863616022) (lf 3187075)) (node (lf 102264984453258) (lf 103366643761306) (lf 1908965) (lf 1597470)) (node (lf 56628540153895) (lf 1876173) (lf 576522881959002192) (lf 15369420854))) (node (node (node (lf 10403045515) (lf 15705350250) (lf 10403045515) (lf 10403045515)) (lf 97318524477583) (lf 8781650092016033906830) (lf 3227907)) (node (lf 46731190542357) (lf 12685058227) (lf 423388948615282714) (lf 15369109520)) (node (lf 8117414157133615939732) (lf 95509714830349899919687724) (lf 1071984270166999206) (lf 12482723875)) (node (lf 8486285992611741450374) (lf 927851487757353094) (lf 134156727894194) (lf 128655343566906))) (node (node (node (lf 1171471) (lf 15704490090) (lf 1171471) (lf 1171471)) (lf 35737416622097) (lf 14027399313) (lf 3326259)) (node (lf 1253401) (lf 100617260679318) (lf 6376087631) (lf 10201284632)) (node (lf 35736342700049) (lf 4228341807) (lf 59380809351242) (lf 917539)) (node (lf 58827026571307) (lf 15638143177) (lf 8121147507) (lf 136352327729216))))) (node (node (node (node (node (lf 155655) (lf 737347) (lf 155655) (lf 155655)) (lf 90068884478223274941366282) (lf 50033081294923) (lf 7986896983)) (node (node (lf 43433863553039) (lf 16241361010) (lf 43433863553039) (lf 43433863553039)) (lf 62126769446953) (lf 47834460741651) (lf 3178821)) (node (lf 3246879176145877778440) (lf 100617260679318) (lf 1827023) (lf 136349643374616)) (node (lf 10805813393) (lf 1581121) (lf 130307900334283) (lf 16644333688))) (node (node (node (lf 2582715319200744800263) (lf 13825163342) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 1417261) (lf 6241755211) (lf 136905574121688)) (node (lf 79724190736521) (lf 32439284441139) (lf 14832836821) (lf 3318163)) (node (lf 50029725442067) (lf 279256166205636650) (lf 106994141352965631956762658) (lf 10469900316)) (node (lf 1417379) (lf 1663171) (lf 130307900154029) (lf 133052584837166))) (node (node (node (lf 92919001391241) (lf 16643981398) (lf 92919001391241) (lf 92919001391241)) (lf 15906218125) (lf 423382350740144142) (lf 1949918)) (node (lf 12013707411) (lf 133602945163411) (lf 48934106603545) (lf 85771570872336)) (node (lf 3394471143134332141588) (lf 68723839311931) (lf 65427989127207) (lf 1875998)) (node (lf 100617059377319) (lf 56630687899719) (lf 1990771) (lf 136351656640566))) (node (node (node (lf 13624500363) (lf 16644874360) (lf 13624500363) (lf 13624500363)) (lf 1071953480082866342) (lf 44535523123217) (lf 3195173)) (node (lf 954862087250813074) (lf 16443154581) (lf 68725718605901) (lf 136349106503696)) (node (lf 34636696870935) (lf 103916399599773) (lf 66528037642343) (lf 1597603)) (node (lf 7046766631) (lf 7047028807) (lf 68727597867123) (lf 12885450816)))) (node (node (node (node (lf 1204359) (lf 15435874371) (lf 1204359) (lf 1204359)) (lf 129204361732267) (lf 99739700883462732043010058) (lf 7986667575)) (node (lf 113809185431687) (lf 97318524526737) (lf 116562394103954) (lf 3293509)) (node (lf 119307280490633) (lf 31339772715033) (lf 14967054545) (lf 95667980976156)) (node (lf 12953329817) (lf 4722659250934311682080) (lf 1071986469458690250) (lf 102266258800686))) (node (node (node (lf 13355786375) (lf 128656685744206) (lf 13355786375) (lf 13355786375)) (lf 4094042157) (lf 15906480331) (lf 68726792364093)) (node (lf 114910844559497) (lf 63225878470707) (lf 14832803989) (lf 3211625)) (node (lf 50029859659787) (lf 103916399648939) (lf 8929260084949279064226) (lf 286750)) (node (lf 1876137) (lf 1646787) (lf 16040943823) (lf 105565330604086))) (node (node (node (lf 900812294652502150) (lf 15435874394) (lf 900812294652502150) (lf 900812294652502150)) (lf 279249568330498086) (lf 113813078204559) (lf 8658034801)) (node (lf 14161207443) (lf 8929061900174174208146) (lf 14564368537) (lf 100065222246416)) (node (lf 121506572230797) (lf 68723570860077) (lf 531481387455791142) (lf 16241279006)) (node (lf 127005875314855) (lf 56630151012359) (lf 531488535422320690) (lf 13087752250))) (node (node (node (lf 42333143965709) (lf 15435956326) (lf 42333143965709) (lf 42333143965709)) (lf 1450033) (lf 12396716465226540220488) (lf 3326245)) (node (lf 47830836387863) (lf 65424767508531) (lf 12839492372788973043788) (lf 95667712540696)) (node (lf 35736342749213) (lf 851282596235411612) (lf 136904835915945) (lf 1335382)) (node (lf 11342766217) (lf 14027399367) (lf 112434676557187076642734132) (lf 12885639232)))) (node (node (node (node (lf 1335435) (lf 917571) (lf 1335435) (lf 1335435)) (lf 102816082649227) (lf 129206375243915) (lf 4722911483303528431672)) (node (lf 783705509597364358) (lf 106114751766673) (lf 5704933397) (lf 3293515)) (node (lf 972861642219094152) (lf 35737953443865) (lf 14564335777) (lf 10469531676)) (node (lf 352291) (lf 12953551008) (lf 1062978719843958954) (lf 113261375242286))) (node (node (node (lf 11208417415) (lf 13825441870) (lf 11208417415) (lf 11208417415)) (lf 12684992683) (lf 14027432077) (lf 576529479028670524)) (node (lf 7674638256168252850316) (lf 92487031319405306755432466) (lf 65426915254343) (lf 3277173)) (node (lf 85772310036618) (lf 846779546229620890) (lf 893029) (lf 12482723870)) (node (lf 1026919682631073954) (lf 1745097) (lf 16040714415) (lf 12214517814))) (node (node (node (lf 10403029131) (lf 1015898) (lf 10403029131) (lf 10403029131)) (lf 97318524510375) (lf 8781587041621250719886) (lf 3162371)) (node (lf 1220629) (lf 7852171315) (lf 16711884953) (lf 113259361976336)) (node (lf 121508719730829) (lf 35738221912093) (lf 131407143526567) (lf 11678277678)) (node (lf 127005338427527) (lf 113812943986823) (lf 134706483585203) (lf 12483076154))) (node (node (node (lf 112710479126669) (lf 15704391786) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622121) (lf 114912858284177) (lf 3326251)) (node (lf 100615582834823) (lf 4353710855362368028694) (lf 121510263619740) (lf 13087473688)) (node (lf 18143888220177) (lf 4362592303) (lf 1117020815994978472) (lf 15435874339)) (node (lf 15637749897) (lf 14564335817) (lf 136905641074869) (lf 128655746220096)))) (node (node (node (node (lf 873787397950750854) (lf 16644595832) (lf 873787397950750854) (lf 873787397950750854)) (lf 6862972516324592599178) (lf 1053954476615417994) (lf 16712106216)) (node (lf 44531361882121) (lf 864788446912544912) (lf 14564368595) (lf 3244369)) (node (lf 17044376608787) (lf 94300641436780481776877608) (lf 122060287901856) (lf 10469720092)) (node (lf 1400995) (lf 614467) (lf 62129722712109) (lf 15369355310))) (node (node (node (lf 22541666230281) (lf 15435874390) (lf 22541666230281) (lf 22541666230281)) (lf 11879686285) (lf 8707854109071898132620) (lf 974911)) (node (lf 5570453523) (lf 133603213615283) (lf 4353854988144777773078) (lf 3219847)) (node (lf 1286173) (lf 102816283967642) (lf 1941733) (lf 13825064990)) (node (lf 30239724199943) (lf 1876181) (lf 576522881959002160) (lf 126456051843126))) (node (node (node (lf 11476787339) (lf 917605) (lf 11476787339) (lf 11476787339)) (lf 131403519221927) (lf 1712209) (lf 3285391)) (node (lf 86321931657363) (lf 12148170901) (lf 423388948615217178) (lf 126453501706256)) (node (lf 8117414157133615939724) (lf 106115557187765) (lf 1044962122311188646) (lf 12483584058)) (node (lf 8486322021408760414342) (lf 1035937878814244998) (lf 134156727763122) (lf 12483166266))) (node (node (node (lf 43431850270731) (lf 16241279088) (lf 43431850270731) (lf 43431850270731)) (lf 62126769446959) (lf 941365585509941392) (lf 3178809)) (node (lf 31337759285257) (lf 12282380454) (lf 6376087583) (lf 126454038577176)) (node (lf 88521223381137) (lf 4228341791) (lf 59380809351210) (lf 1335408)) (node (lf 58827831877675) (lf 14564270217) (lf 8121147495) (lf 12885917760))))) (node (node (node (node (node (lf 155659) (lf 1597530) (lf 155659) (lf 155659)) (lf 90068884532266470469812234) (lf 58829979639883) (lf 7986896951)) (node (node (lf 43433863667727) (lf 16644014200) (lf 43433863667727) (lf 43433863667727)) (lf 62125695639569) (lf 63228026216531) (lf 3195205)) (node (lf 119307280507029) (lf 31339772813337) (lf 14967087321) (lf 10201563160)) (node (lf 12953329821) (lf 70922862534705) (lf 130307900334251) (lf 1015843))) (node (node (node (lf 9597689991) (lf 13825253454) (lf 9597689991) (lf 9597689991)) (lf 3288703019) (lf 6241787981) (lf 70926889492573)) (node (lf 97316511015053) (lf 63225610018867) (lf 16443449557) (lf 3162467)) (node (lf 50031738724379) (lf 279256166205636634) (lf 106994141370980030466244642) (lf 133051376877596)) (node (lf 1482915) (lf 1728707) (lf 130307833233580) (lf 136351119769646))) (node (node (node (lf 110511187435657) (lf 1015894) (lf 110511187435657) (lf 110511187435657)) (lf 8707709976289488486540) (lf 423382350740111374) (lf 8658067577)) (node (lf 14161191059) (lf 133603213598867) (lf 48934106505241) (lf 9663922192)) (node (lf 3394471143134332141580) (lf 33539064504349) (lf 531481937547378758) (lf 15435874334)) (node (lf 96218610196615) (lf 47833655336967) (lf 64329148424243) (lf 12214829110))) (node (node (node (lf 1155085) (lf 1015909) (lf 1155085) (lf 1155085)) (lf 1071953480082866318) (lf 62127843434513) (lf 3227941)) (node (lf 954862087519248530) (lf 1098981675319574676) (lf 51133398229021) (lf 9664692240)) (node (lf 1318945) (lf 106115557138589) (lf 108807751456828358694338600) (lf 13825064995)) (node (lf 3825606697) (lf 4899528713) (lf 68727597867093) (lf 13087801408)))) (node (node (node (node (lf 1335431) (lf 15436636262) (lf 1335431) (lf 1335431)) (lf 102815948431499) (lf 99740291179273090748661770) (lf 2039929)) (node (lf 113811198713999) (lf 106114751783081) (lf 1744981) (lf 3342661)) (node (lf 720660063086346376) (lf 66524279136281) (lf 14967054497) (lf 100066027552796)) (node (lf 12953329809) (lf 4722659250934043246624) (lf 1071986469458690218) (lf 105564793733166))) (node (node (node (lf 10134610055) (lf 13825343566) (lf 10134610055) (lf 10134610055)) (lf 7315365933) (lf 13758980237) (lf 576529479565672540)) (node (lf 6493974569610265067656) (lf 63225610002451) (lf 16443416725) (lf 3309929)) (node (lf 50031738740763) (lf 103916399648923) (lf 8929278099347788546210) (lf 1335326)) (node (lf 1482925) (lf 1679555) (lf 16040943791) (lf 12214362166))) (node (node (node (lf 1138699) (lf 15704342618) (lf 1138699) (lf 1138699)) (lf 279249568330498062) (lf 122609439662223) (lf 8658034753)) (node (lf 12013756563) (lf 1482805) (lf 136903762026649) (lf 102264245534736)) (node (lf 103914654638221) (lf 68723570860061) (lf 128108608643239) (lf 16643981342)) (node (lf 127004935774343) (lf 56630687883271) (lf 531487984525656114) (lf 113262180548666))) (node (node (node (lf 86321394720907) (lf 133056342933606) (lf 86321394720907) (lf 86321394720907)) (lf 35737416622125) (lf 14027448525) (lf 3162407)) (node (lf 47832447000599) (lf 65424767508519) (lf 12839492372788570325020) (lf 100065759117336)) (node (lf 18144022437905) (lf 864795044384964764) (lf 136904835670185) (lf 737315)) (node (lf 15637749927) (lf 14564270279) (lf 136905641320661) (lf 12885729344)))) (node (node (node (node (lf 1597579) (lf 1597552) (lf 1597579) (lf 1597579)) (lf 129205167055019) (lf 129206509461643) (lf 4722911483302723125304)) (node (lf 927820697673220230) (lf 106114751733905) (lf 7852499029) (lf 3342667)) (node (lf 972865490711134344) (lf 66524816023593) (lf 122060556402896) (lf 13087506460)) (node (lf 417827) (lf 106115489988768) (lf 1071985919098699946) (lf 11677646894))) (node (node (node (lf 13355901063) (lf 737366) (lf 13355901063) (lf 13355901063)) (lf 11611234445) (lf 15906611405) (lf 1056887)) (node (lf 7674638256168252850312) (lf 102816619602099) (lf 65426781003847) (lf 3342709)) (node (lf 102265051635858) (lf 103366643826858) (lf 958565) (lf 12885426206)) (node (lf 1368103) (lf 1876169) (lf 1076488969238724782) (lf 12214550582))) (node (node (node (lf 11476770955) (lf 15435874405) (lf 11476770955) (lf 11476770955)) (lf 97318524510351) (lf 8781650092566125297806) (lf 3187075)) (node (lf 15944596496403) (lf 4094107701) (lf 136903761928345) (lf 9664380944)) (node (lf 6936696433977169445004) (lf 68723839311917) (lf 127008828350631) (lf 12214255651)) (node (lf 127005875298439) (lf 127007083520135) (lf 133605898215603) (lf 15369453626))) (node (node (node (lf 774704907479523466) (lf 133056611369066) (lf 774704907479523466) (lf 774704907479523466)) (lf 26941189333009) (lf 14027448465) (lf 3162419)) (node (lf 83573018345606) (lf 4353710854812276670486) (lf 1826911) (lf 113259898847256)) (node (lf 35736342732825) (lf 4362592287) (lf 1925227) (lf 15436374118)) (node (lf 1044931881915957384) (lf 15638077641) (lf 1103514964915290292) (lf 12885819456)))) (node (node (node (node (lf 1105927) (lf 1015875) (lf 1105927) (lf 1105927)) (lf 8633859947400709554314) (lf 1053955576127045770) (lf 16712106200)) (node (lf 1771031555610981269512) (lf 864788446912512144) (lf 14832804051) (lf 3293521)) (node (lf 17044376608779) (lf 94300641405253634983526424) (lf 120960776274080) (lf 15369207836)) (node (lf 1466531) (lf 680003) (lf 68726792478765) (lf 126455514972206))) (node (node (node (lf 40133852274697) (lf 15704342614) (lf 40133852274697) (lf 40133852274697)) (lf 15906250925) (lf 1695823) (lf 778303)) (node (lf 3025491222364862709779) (lf 133602810945683) (lf 4353854988144777674774) (lf 3277185)) (node (lf 33537050976269) (lf 1548349) (lf 2007269) (lf 704542)) (node (lf 56628540203047) (lf 1026937276964864194) (lf 508966138500743216) (lf 128655075131446))) (node (node (node (lf 13624270987) (lf 1876080) (lf 13624270987) (lf 13624270987)) (lf 96218744414351) (lf 62127843434573) (lf 3326211)) (node (lf 99516339658901) (lf 16443154611) (lf 423388398255423514) (lf 128652524994576)) (node (lf 8117414155484147122316) (lf 106115557187757) (lf 1071984270166769830) (lf 12885426211)) (node (lf 1384489) (lf 1035941177349128326) (lf 1099011914909499570) (lf 133053390143546))) (node (node (node (lf 43431850270727) (lf 16643981424) (lf 43431850270727) (lf 43431850270727)) (lf 62125695688721) (lf 1728595) (lf 3211577)) (node (lf 48932092846089) (lf 12282380438) (lf 6376054863) (lf 128653061865496)) (node (lf 106113677893785) (lf 4228309039) (lf 59380809154602) (lf 16241279011)) (node (lf 58827831894059) (lf 15638012041) (lf 8121147479) (lf 13826023502))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1597541) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 102816082665643) (lf 50033081278475) (lf 7986798679)) (node (lf 96216999387275) (lf 62126769446929) (lf 50033618214931) (lf 3227973)) (node (lf 119307817394327) (lf 35737953558553) (lf 14967087313) (lf 10469228572)) (node (lf 106113677861009) (lf 4722659250934311747632) (lf 130307900137643) (lf 1335420))) (node (node (node (lf 10134560903) (lf 15369617486) (lf 10134560903) (lf 10134560903)) (lf 4094009387) (lf 14027432139) (lf 70926889361469)) (node (lf 114908697059465) (lf 32439150206995) (lf 14564368533) (lf 3309923)) (node (lf 32437673615379) (lf 279256166205571098) (lf 133606435250403) (lf 136349911810076)) (node (lf 1417385) (lf 1859779) (lf 130307430383788) (lf 11677958190))) (node (node (node (lf 110512261177481) (lf 827482) (lf 110512261177481) (lf 110512261177481)) (lf 1433647) (lf 423381800648753166) (lf 8658067569)) (node (lf 10403111059) (lf 6863008549520194945170) (lf 66526426882073) (lf 10939924496)) (node (lf 86322065875085) (lf 68723570860085) (lf 531481937547378726) (lf 15704342558)) (node (lf 127005338443943) (lf 56630687948871) (lf 531488535422451794) (lf 105565599039546))) (node (node (node (lf 15944059559947) (lf 1876092) (lf 15944059559947) (lf 15944059559947)) (lf 1071953480082833550) (lf 62127843418129) (lf 3260709)) (node (lf 1237015) (lf 1499191) (lf 68725718605853) (lf 85772107743256)) (node (lf 18144022470681) (lf 106115557073053) (lf 108807751488355205353373736) (lf 13825761358)) (node (lf 7046897705) (lf 5973352521) (lf 68727597867061) (lf 113262583201856)))) (node (node (node (node (lf 1597575) (lf 15704342595) (lf 1597575) (lf 1597575)) (lf 129205167038635) (lf 99740291233316286277107722) (lf 4722911483303528562776)) (node (lf 113811198697611) (lf 97318524493969) (lf 6241820755) (lf 3293511)) (node (lf 7969714099905612644488) (lf 35737953542169) (lf 14966988961) (lf 102265050841116)) (node (lf 864779649611399312) (lf 106115557105825) (lf 8781713157805590528170) (lf 11677491246))) (node (node (node (lf 11208351879) (lf 133054732320846) (lf 11208351879) (lf 11208351879)) (lf 7315234829) (lf 14832771277) (lf 576529479565672508)) (node (lf 7674566190327676371080) (lf 63225878437907) (lf 48934106587207) (lf 3342697)) (node (lf 102814874558611) (lf 103916399583387) (lf 827491) (lf 11677319198)) (node (lf 1876141) (lf 1745091) (lf 16040911055) (lf 13087719478))) (node (node (node (lf 5033385995) (lf 917594) (lf 5033385995) (lf 5033385995)) (lf 279249568330465294) (lf 8781650092566125297862) (lf 8657969217)) (node (lf 14161240211) (lf 3825639475) (lf 16711885001) (lf 105562780467216)) (node (lf 121506572181645) (lf 35738221977629) (lf 131407277777063) (lf 1015838)) (node (lf 100617059360903) (lf 98531217785703672605851654) (lf 134706483716307) (lf 12482953274))) (node (node (node (lf 112710479093899) (lf 136354877866086) (lf 112710479093899) (lf 112710479093899)) (lf 26941189365777) (lf 114912858316945) (lf 3211559)) (node (lf 47832447049751) (lf 65424633258023) (lf 14832803997) (lf 102264782405656)) (node (lf 35736342749209) (lf 4362592315) (lf 1049465172316979368) (lf 1335386)) (node (lf 11879653513) (lf 15638012103) (lf 136905641320629) (lf 15369502784)))) (node (node (node (node (lf 1335443) (lf 16241279043) (lf 1335443) (lf 1335443)) (lf 129204361715851) (lf 1053955576194228418) (lf 136905641238745)) (node (lf 927837190347636870) (lf 864788446912544936) (lf 7852433429) (lf 3178833)) (node (lf 972865490711117960) (lf 66524816023577) (lf 122060556402848) (lf 113260167282716)) (node (lf 811043) (lf 12953452704) (lf 1941613) (lf 11677679662))) (node (node (node (lf 13356032135) (lf 827478) (lf 13356032135) (lf 13356032135)) (lf 15906218155) (lf 14832738445) (lf 1056863)) (node (lf 7674638256168252833928) (lf 100617462112403) (lf 4353854988144777773126) (lf 3252619)) (node (lf 102265051635850) (lf 103366643826842) (lf 1876195) (lf 548894)) (node (lf 30239724216359) (lf 1745101) (lf 62129722499121) (lf 12214640694))) (node (node (node (lf 13624254603) (lf 15436914790) (lf 13624254603) (lf 13624254603)) (lf 131403519221931) (lf 8781650092566125265038) (lf 3195139)) (node (lf 29139004497941) (lf 7852204085) (lf 423388948615282762) (lf 9664413712)) (node (lf 8117288054694580748428) (lf 68723839311901) (lf 1071984270166999238) (lf 12215148598)) (node (lf 6715398561535624495238) (lf 127007486173319) (lf 134156727894226) (lf 126456320278586))) (node (node (node (lf 918828892453707914) (lf 136355146301546) (lf 918828892453707914) (lf 918828892453707914)) (lf 62125695688745) (lf 14027432081) (lf 3277107)) (node (lf 100065692762246) (lf 100617327796375) (lf 6376087639) (lf 10201251864)) (node (lf 35736342732817) (lf 4228341815) (lf 59930564976683) (lf 15704809578)) (node (lf 1400875) (lf 14027399305) (lf 1117027413064843444) (lf 133053792796736)))) (node (node (node (node (lf 2617319431) (lf 1597564) (lf 2617319431) (lf 2617319431)) (lf 8633913990596238000266) (lf 1679437) (lf 136905574121688)) (node (lf 2951695242168969052172) (lf 864788446778294416) (lf 16443416787) (lf 3244381)) (node (lf 32437673631771) (lf 1531963) (lf 1859683) (lf 126454307012636)) (node (lf 1859747) (lf 811075) (lf 68727060930637) (lf 128654538260526))) (node (node (node (lf 84122371432583) (lf 917590) (lf 84122371432583) (lf 84122371432583)) (lf 12684992653) (lf 44535523139655) (lf 70376663793726)) (node (lf 10134659219) (lf 102816619585683) (lf 4353854987594686316566) (lf 3309953)) (node (lf 2213753419977885646860) (lf 35738222026805) (lf 1892455) (lf 737310)) (node (lf 88859811084653856798556166) (lf 1630279) (lf 576522881958805552) (lf 12214730806))) (node (node (node (lf 11476885643) (lf 16241279077) (lf 11476885643) (lf 11476885643)) (lf 131403384971431) (lf 44535523155985) (lf 3350935)) (node (lf 117108525703317) (lf 12685058197) (lf 1810525) (lf 9664593936)) (node (lf 8117414157133615890572) (lf 106115557187741) (lf 1071983720075411622) (lf 12886237248)) (node (lf 3288670247) (lf 1646665) (lf 133605831098546) (lf 136351925076026))) (node (node (node (lf 25840603766799) (lf 1015920) (lf 25840603766799) (lf 25840603766799)) (lf 62126769446957) (lf 50033618231379) (lf 3277117)) (node (lf 3246771085906328846344) (lf 100617260679318) (lf 6376054815) (lf 10201464856)) (node (lf 10805813401) (lf 4228309023) (lf 58830449360938) (lf 16241680498)) (node (lf 58827026554891) (lf 8560262142083443769480) (lf 8121147447) (lf 704579))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x221e13e82870f19 0x221c364827b0d9d 0x222e1f983bc9113 0x223622c83eb08a9) (w 0x932447c5fb0a89 0x46419b489180fe 0x225629385569127 0x225e2b185fb0c1d)) (q (w 0x18fa44cc2c30035 0x7b42b9489b8bf6 0x11bc23983bc913b 0x11ce10a826888df) (w 0x3cc44fc1cf0601 0x228e16083349143 0x1c8a452c27b0719 0x85439948a78682))) (q (q (w 0xdfc39a48a98e5e 0x17f441d48ab8f56 0x181c42148ad8bf6 0x1e52457c8ad10de) (w 0x1f0a458c7a50bfa 0x1eca459c5fd0c16 0x22d645988430bfe 0x22de43581cb0f7d)) (q (w 0x1ccc45cc1fd0499 0xb1400d48bb8e5e 0x1ae433a48bd833a 0x68415886610ceb) (w 0xfbc2a88570917f 0x2306014804a8ae3 0x18522a4c5630a91 0x1742c848c38ac6)))) (q (q (q (w 0xcf444948c584ca 0x231e1a183889127 0xe2a464c1d10ab1 0x134428d48cb86ea) (w 0x20043b5801a919b 0x23461b7838a919f 0x14f443184d30c45 0x13dc39f48d38a72)) (q (w 0x235e1bb873291ab 0x1dbe402876f0035 0x23663c3881f0035 0x1d7e3f2875f0035) (w 0x1d6e3e5875b0035 0xe4c1cb823906d5 0xea432f868c91b7 0x13f441a48dd8cd6))) (q (q (w 0x16cc32148df89f2 0x4dc008813491c3 0x1f9c2d9878c826b 0x238e23683bc826f) (w 0x237c39d84ff1041 0x1dc63b8801a91bf 0x239642285fd1109 0x1ec2473c2ab05e9)) (q (w 0x1cd2474c8310bfe 0x1eaa475c36f06f6 0x1cf2476c7e90c16 0x6a477c7310c16) (w 0x992478c7af0eae 0xa241ca48f38412 0x1ecc184884291eb 0x182c3e248f78fd2))))) (q (q (q (q (w 0xc0e0e8830291f3 0x198a47dc1ed0365 0x23f60d0867d0d76 0x1e241ad828d0365) (w 0x8e43d487b90eae 0x23fe14481b28eaf 0x240643387870f4e 0x199c159865b0ced)) (q (w 0x240414687a68cb7 0x20e43b581b29203 0x240e34183a88ed7 0x1e1e43387870365) (w 0x24163e785fd0fbd 0x241e39e85fd0e99 0x1d32484c4d31169 0x19aa485c7310bfe))) (q (q (w 0x9a232fc1a10cbe 0xdc4398466b80b2 0x23fe14688fe921b 0xd741c882310669) (w 0x14f42f788fa921f 0x23ee0cc861d0c42 0xcd2488c53d0bb1 0x245619b891380be)) (q (w 0x164248bc21504c5 0x17e43fb4919842a 0x180c3fb491b8ff2 0x149c2c6491d8fd2) (w 0x24862818642923f 0x1362491c5270bbd 0x7c40d94925890a 0x8e430e862105c2)))) (q (q (q (w 0x1c1432386fe924f 0x6640ce82fa9253 0x134c46989271257 0x62c1c983970c1a) (w 0x12ac0a880e491a7 0x1114416492785be 0x1cbc27f8794925b 0x24c61d083da925f)) (q (w 0x113c1d184290779 0xb6417d49338a32 0x24ac47f825b126b 0x24e62368932926f) (w 0x1e2a493c0bf124d 0x1cca49dc72f06f6 0x24f649d838106f2 0x24ac0e8893511fd))) (q (q (w 0x218c2fe883891ff 0x1e4c280872e9257 0x235646a873c927f 0x235427f84fb1069) (w 0x7442d8855c91ab 0x250e0e882689283 0x115c22a83db00c6 0x1ca24a2c08f0b66)) (q (w 0x1f724a3c3430682 0x1fda4a4c7250682 0xd5c3d3494b890a 0xdcc397494d8e16) (w 0xe043c6494f8e6a 0x157a4a7c94f06ea 0x1d224a8c3a1074e 0xe324a9c7450a92)))))) (q (q (q (q (q (w 0x23f418e495586ea 0x84c3358338863b 0x1e4400d466b8c82 0x12f43f448fd8ea6) (w 0x1ff43b3801a92af 0x1d2c29087468ecf 0x256e16d80e492b3 0x254e3a685fb12a5)) (q (w 0x257629b853d0bad 0x257e047821304c9 0x7624b0c381049d 0xa3413349638332) (w 0x180442049658386 0x47c38f49678c0e 0xcd24b4c7d70e8a 0x186a4b5c35b056a))) (q (q (w 0xbf24b6c5390a7a 0x14b24b7c0f1057e 0x25c600a80610b22 0x25ce11982410b21) (w 0x25d629d84310b4d 0x115a4bbc5e30c25 0xd5c1c4497987ae 0x25f60fe832692f7)) (q (w 0x131c309497f869a 0x260e15583249303 0x16e24c2c5990af5 0xafc19b49878ac6) (w 0x262e2cc862c9313 0x9324c6c2a10669 0xd34319498f84d6 0xcec119821c9323)))) (q (q (q (w 0x1ae43294993866e 0x6840038661132b 0x26660fc81ff132f 0x152a4cdc5e30e99) (w 0x9ac127499d836a 0x268619e862e933f 0x1d3a1fdc3fb0091 0xd34318499b9336)) (q (w 0x195432980069347 0xd7411883908ca7 0xbd232ac221043a 0x178c31849a58542) (w 0x26a62cc8632934f 0x87a4d5c5e10c5d 0xc2438149ad8462 0xdac1c84309860e))) (q (q (w 0x1f7c0fe87a4935f 0x184e18686129363 0x14aa4d9c5970c65 0x1652295c19f0a6e) (w 0x18ba4dac05f00c2 0x1742ca49b78b2e 0x9f412649b980b6 0x26f60de824e9377)) (q (w 0x26fe119823904c9 0x1e524e0c1e904c9 0xcf41c5497d92fa 0x264e0cd89929387) (w 0x9ac2df49c58676 0x1e8413c86de938f 0x272e123827b1393 0x1fe24e4c8891391))))) (q (q (q (q (w 0x13d432149cd861a 0x1cd427d87ea939f 0x274e2cc85be93a3 0x1fe24eac34d0e21) (w 0x128c1de49d78a92 0xbc01b845093b3 0x27760d6829e93b7 0x171a4efc4cf0779)) (q (w 0x69c14d49e18bc6 0x8cc130429b853a 0x278e15585ca853b 0x18824f2c5630b75) (w 0x85c13449e783e2 0x27ae2cc85b893d3 0x238a4f6c1d70ab1 0x2654341447188e2))) (q (q (w 0xe4341c3a9000e 0x40c06c80d5007a 0x14a2471c1730202 0x265a4cac5b10b5a) (w 0x145a154c2a30552 0x17024f7c51b085e 0x158430d49f18ac6 0x27d613e824e93e7)) (q (w 0xbea4fbc2c10675 0xce20ecc1a903b2 0x23740d049f986ba 0xe5c11c839291bb) (w 0x27f62f0863093f7 0x27fe28c83f30a2d 0x14a2500c4e70c65 0x11c1de45298a6e)))) (q (q (q (w 0xfb41ec40478356 0x281616082fc9407 0x1b2a503c4a90bad 0x682504c78900fe) (w 0x16a448f465b8cb6 0x282e16085de923f 0x28361bd83430649 0x283e0c684770a31)) (q (w 0x175a508c5f90c7d 0x47c1934a138a4e 0x25ee324897a942b 0x11ea326c64d0711) (w 0xecc28a85170306 0x193c31f4a17876e 0x286e2cc85789433 0xae01583f10095))) (q (q (w 0x136a50ec17d0725 0x11fc3414a1f825a 0x132c1de4683890e 0x13244ef4a2189a2) (w 0x101409084da93bf 0x2896202857e9447 0x71c00d82090365 0xb8419a4a2783a6)) (q (w 0x940254a2985ba 0x9a2515c0b70166 0x1e724e0c5b31382 0xb042ec489b9136) (w 0xb7431085f6945b 0xfbc24585d70bbe 0x149c1ec8a030766 0x28c62f68572945f))))))) (q (q (q (q (q (q (w 0x175c24d861d0ae5 0x28ce0f683bd1462 0x17da51ac7910915 0x28de2eb85df05ba) (w 0x28cc1d98569146a 0x1e443cd85570abe 0x104c51785270c82 0x1e443cd8595082a)) (q (w 0x104e00885270c82 0x177c10c85f1058d 0x1d4c29384130bae 0x13d431f4a2f8022) (w 0xdfc51ac5ff1467 0x12f251cc7890e5e 0x11943d04a3b81da 0x182427a84bc947b))) (q (q (w 0x3b43754a3f8f12 0x1e541e38a3f099a 0x1e242f6861d0982 0x192c3d04a3f8f3a) (w 0x290e07784bc9483 0x28fc3d28a411471 0x28be2818a2f0f26 0x28e644785630f41)) (q (w 0x169a51fc21913ed 0xedc3cd84130422 0x291e49e863e948b 0x1e74524c6070c7d) (w 0xe5a526c4f51497 0x24f45264a4f852a 0x1512526ca3f0f2a 0x181c30d8a518ac2)))) (q (q (q (w 0x7a44b14a53878e 0x28bc5228a4c94ab 0x1e742f68a52945f 0x147c51c4a4d948a) (w 0xf1c320805f0b2a 0x29143ce87950f26 0x140c3c98a4d0f4a 0x28bc02f85950a3e)) (q (w 0x1872517c6410f2a 0x29362f68a4593be 0x28bc529ca410f4a 0x28be1db87910f36) (w 0x1d4c16389a10671 0x295c51f8a4694af 0x1e943d38a410bf6 0x1e742f085f10bda))) (q (q (w 0x160c20985d70bbe 0x44517806300c2 0x28ca2c1c4f50b2e 0x28be3ca83770c16) (w 0x1e2a52bc3c70979 0x17b42ed88bd145e 0xcea517c7910b06 0x296645e85df0b0a)) (q (w 0x1e2c1bb8a350f49 0x28e251ac79114b2 0x29662818793078e 0x28d406685df0a3e) (w 0x160c00d879d0f2a 0x28bc3d287530f22 0x22f411b821a945f 0x28d632085df0b2a))))) (q (q (q (q (w 0x294e3c8879b14a5 0x31c17e4a5b876e 0x1e9452c879494bb 0x1e2416185db0bda) (w 0x149c3ce8a5b145e 0x160c00d8a350a3e 0x1062517c7530f22 0x160c5178a358a06)) (q (w 0x29322c1c3b70f22 0x28be1db87910f36 0x25cc0d981c905f5 0x16142ed83350be2) (w 0x1e6c3a98a0b0582 0x29360e483008b0b 0x28722c2c585148d 0x13d42c24a5986be))) (q (q (w 0x16162fd85830c82 0x1e241bf85fb1465 0xea22c2c72f0b0a 0x16143d2468d8d1a) (w 0x1e222c2c79d145e 0x1e4451a4a3386fe 0x160c0048585076e 0x28d601b85588b0b)) (q (w 0x169c0d38a310aae 0x297e1db85270bae 0x160c52f8a5b0b09 0x1e822c1c79b0c82) (w 0x174417d4585912e 0x296e2d58642912f 0x223a530c563111d 0x28e43ce4a638a3e)))) (q (q (q (w 0x2996264861c9473 0x175c2c0c5810c85 0x29a610c88bc94cf 0x145428b818908f5) (w 0x29b628f854494d7 0x29be1db84a914d5 0x29c616380110435 0x1e72539c37f0c7d)) (q (w 0xf1c22045858b0a 0xd3409283248883 0x29de22d85b894eb 0x17b43d285e10b09) (w 0x16062c085de94f3 0x1e4a506c12d1419 0x29f651c8a7b878e 0x29fe22a8031089d))) (q (q (w 0x29e62c18a7914cd 0x29ba540c5ed0c39 0x1e9426386eb14b6 0x1e5453384c10bda) (w 0x184a2c1ca790b06 0x62c1c94a6f898e 0x2a0e539872e94f3 0x2262326c94d0c99)) (q (w 0x15641ec81d7082a 0x8dc51885950aae 0x169c2d48527034e 0x16a452f83b70f22) (w 0x175c2ef87530f36 0xedc52985830a4e 0x22662f0862c8b07 0x25362278a7f07b5)))))) (q (q (q (q (q (w 0x114a518c0350601 0x16e21edc64107b6 0x16ac4a64a538ac2 0x28ec3c44a5f8f22) (w 0x291e1608a469477 0x181c1e386eb1476 0x14543ca84c109a6 0x191c3cd82dd0bee)) (q (w 0x1e8453384f90f4e 0x10c452f87930f3a 0x1e441de842b086a 0x258a51dc5830f36) (w 0x297e17d82fd0066 0x1e222c0ca3b0b01 0x28ee3978a73148e 0x1e22523c0eb0979))) (q (q (w 0x299e49e837f0582 0x181c3d086471475 0x267417d4a3b8f3a 0x29cc3c4899d8c0e) (w 0xf1c51d85df0a3e 0x1e4c39787950c0e 0x191c2c084f50a06 0x1e5c3ce87a70f42)) (q (w 0x72c5348a708b03 0x15ac2ab8559006e 0x165416e81b30bee 0x149c2d485d70bbe) (w 0xef421585a30b02 0x1e443cd87530b06 0x160e09684d88b03 0x12da51dc49f0c39)))) (q (q (q (w 0x130425b4a71878e 0x11f421a84310a2a 0x2a162d5893f0f2a 0x28ee1de89df1475) (w 0x181c2d58a7b1509 0x24fc5384a7b8f2a 0x29ec4a6879314e3 0x10d421885150982)) (q (w 0x181c23e8a3b0856 0x1e6c3c885810f2a 0x29c43ca4a7b8f3a 0x16ac28a87930982) (w 0x1e942fd858108fa 0x29ec3218431086a 0x131c25b4a718f3a 0x29ac3c986eb078e))) (q (q (w 0x1452542c5fb0b56 0x1e441de849b093a 0x29dc2c08a710f36 0x29042cb87a10ac6) (w 0x29c63ce8a7b0f4a 0x29de3ce86070f29 0x24f41bf8a050f11 0x122c065863f0e5e)) (q (w 0x13d42c08791076e 0x1b2253dca7114ee 0x116c51e851d0312 0x1bac2dc85030f26) (w 0x1e942b184b7098e 0xef451d849b093a 0x165c3c8879b14f6 0x1e8427a858108fa))))) (q (q (q (q (w 0x140c3c983c714ee 0x28f63ce8a710f2a 0x28f4538c6470f4d 0x32c17e4a3d8f42) (w 0x29ee2d4864294ef 0x15ac3104a87947a 0xef42d181b29513 0x1562545c49f0bde)) (q (w 0x1762546c56b0396 0xea2547c5ef0572 0x15ac54546878d0e 0x3441ec85d90aae) (w 0x2a2e2d485270016 0x165420c80090825 0x122c1db85a7046e 0x16a429385031516))) (q (q (w 0x1e6c3c88581147a 0xf62209ca870ea6 0x2a2e2ab8559006e 0x157a548c3d70abd) (w 0xc9a44ec557113a 0xedc2d34a93825a 0x15cc00581a70916 0x2a1c2818a8b07b2)) (q (w 0x104c44e85810f22 0x1e6c51e85270b52 0x160632387a08827 0x4b41944a3d8f4e) (w 0xbf254ac78b150f 0x181c5414a978542 0x10444a64a838f3a 0x25361de85ab08e2)))) (q (q (q (w 0x1e5254cc11909b5 0x253449f87891506 0x1e84538879b0f22 0xb0428f899c9507) (w 0x15ba4cec93d1416 0x2a763108a9b83da 0x1b2254fc99d0c7d 0x119428c8aa18306)) (q (w 0x29c431f4aa388b6 0x2a963ce86070f42 0x2a9e2f782b90bb5 0x24fc541899d1549) (w 0x1e444a68793078e 0x26763ce87950f36 0x1e52539c60714e5 0x2a8428e4a4b9496))) (q (q (w 0x1e22541c45b08ca 0xf1c3978a73153e 0x1e5430385030f26 0x13d43ce87a114e2) (w 0x1a2c1d4499d933a 0xdfc27d863e8d17 0x28e651c87a494e7 0x183a447c3c7111d)) (q (w 0x2a7e2b185fb0c96 0x15142a581e30acd 0x2a86040844283c7 0x18fa552c50d0725) (w 0x2042224aa98c92 0x2ab609284da9557 0x183a517ca2f1339 0x2abe2b1860f898e)))))))) (q (q (q (q (q (q (q (w 0x16ac53587a10dd6 0xc5c3264a6b8bf6 0x6240c686eb0f1a 0x14541db8a1708f6) (w 0x190a326c51702ca 0x1e941db879514d6 0x12942f0879d145e 0x29f2535c99d0952)) (q (w 0x175c28f879d0b56 0x28bc3d287950c86 0x62c4a74a6b94d6 0x299e533872e9563) (w 0x223a559c3770f15 0x18c20c488f8ac6 0x2ade2c6858b156b 0x1e72519ca330e5d))) (q (q (w 0x140c55b851f14fa 0x1e5432087a50f22 0x1e945208a6b076e 0x2676209899d145e) (w 0x146a517c33d0721 0x27b2535c5190946 0x86c16181a70ae6 0x2ad41eb88bd0036)) (q (w 0x175c1db85ed113a 0x1e6c3a980630bbe 0x185c54549ed8f22 0x83c54a4a7d8a2a) (w 0x1cbc533856b0366 0x10443cb8a371516 0x1e443cd89ed077a 0x175c16e82a103ee)))) (q (q (q (w 0x149c2ef85a90b16 0x1d4c209899d123e 0x26760c6894e8ea7 0x127451d8a850f49) (w 0x1e443cd83b70936 0x13e4320875308fa 0x27b63ce85ab0f26 0xbf43c48a730e5d)) (q (w 0x27b424580cb01a2 0x181c3cb87530f22 0x13624f6c79d0f2a 0xcc17d4a738242) (w 0x29c44f64a8585fa 0x28ec51c49ed8f42 0x1e741e387910f36 0x2a5604086c894e3))) (q (q (w 0x190c2818a710f25 0x27b453385d90a3e 0x1e6c3c883bd093e 0x24bc5254a718ea6) (w 0x14aa538c79514e2 0x7ac460452b874e 0x256e061895a9183 0xb2a294c19f0a51)) (q (w 0x6640eb42cb833a 0x122e1d2848a83af 0x14b22fac53d0be9 0xe841ee452d833e) (w 0xf661d083d887bb 0x86a164c19d0591 0x66c10f421b8336 0x8760cd821c843f))))) (q (q (q (q (w 0x76a20cc3a30831 0x14e42b841db8332 0xb1e0ce82c68ae3 0x8822fbc53d0bed) (w 0xe8c20d42218336 0x105e1d184168837 0x15ba20ec3a30839 0x14e42b9456f8a72)) (q (w 0x169e29d85a68ae7 0x27222d2c53b0b49 0x66c4d649c98706 0x26560cf8994935b) (w 0x80a501c3a11405 0xe6c20742038326 0x10361cd840c881f 0x812205c39b0815))) (q (q (w 0x14c42b242058326 0x159e29885668acb 0x17a22f5c5350bd5 0x65415945e98a6a) (w 0xac60ca82b08567 0x6fa0e0c1910381 0xe641e741bf8322 0x148e0cb8522879f)) (q (w 0x257a292c1970a49 0x3cc526495f8b66 0x19560cd8654949b 0x76245fc195117d) (w 0x13bc50b41d9834a 0x289e0cd8a26942f 0x251245dc93d1175 0x67c4b84945802a)))) (q (q (q (w 0x2ad61bb82f492e3 0xbc24ccc1931331 0xdec50a42f186fe 0x1a0e1ce8682942b) (w 0x2aaa521c60b1485 0x254c3a24aab8a02 0x24ce281893292a7 0x18fa49cc3b11271)) (q (w 0x27444ab4ab98c16 0x197632e800692af 0x1a32bc657000d 0x19840d040078cb2) (w 0x198633181a08cb3 0x682331c6650341 0x19a40d046658cce 0x199e34283a88343))) (q (q (w 0x19421d4c6890751 0x1afc32846698d7a 0x1a1635c86a48ca3 0x195a336c6b90cd9) (w 0x1aec33046578d76 0x199e35d86668cc3 0x198a003c6b7000d 0x1adc34346638d6e)) (q (w 0x199635886648d0f 0x1a3a1d4c6b10751 0x1a8c34946898d46 0x1a4e351869c8d1f) (w 0x1a2a34ec6a30d41 0x1a04339468b8d46 0x19e634086788ce7 0x6a32ec6810cb9)))))) (q (q (q (q (q (w 0x69400d41998332 0x67e0cf801a834b 0x6a0cdc19b0035 0x68c00d419d833a) (w 0x1a06396801a8347 0x6a350c7750035 0x1dec00d46a38efe 0x1ac6384801a8d4b)) (q (w 0x6a35bc7830035 0x1b1c00d46b98eee 0x3600681b28037 0x6ca009c0130365) (w 0x1d8c0d94017802e 0x148e1cf85228367 0x148a292c39f0a49 0x14bc29245238a5e))) (q (q (w 0x1aee40487708a4b 0x14b235ec3a70a51 0x7b42b8452d8a6e 0x1afe29b89948ae3) (w 0x6ca0cfc3a7033d 0x1ce434041b39012 0x1a8640686a08d03 0x1a92351c8190d45)) (q (w 0x1c5435846a5902a 0x1ade40d86b68d63 0x6a35cc8110d71 0xde44bf401b8da2) (w 0x1c2627d8a1e8d8f 0x25c2396c0091289 0x13fc521476380be 0x1dd61dc89388ee3)))) (q (q (q (w 0x1dde3d3858114e1 0x13042b086191471 0x176428f84b70a8a 0x1e74303875308fa) (w 0x1dee4f686428a8b 0x111a3bfc3bf089d 0x58626e84bf02c2 0x15142e7858b0802)) (q (w 0x1e5c4f6847d0826 0x344303872f09ea 0x1d4c3bb83b70916 0x1e542818793078e) (w 0xb1a2a2c79d0ef6 0x34424545cf83aa 0x1dee53d85448eef 0x157c0f682fd03ad))) (q (q (w 0x2c06580d107b2 0x2a2c20c83b70916 0x162c031877b0a06 0x1514293891f0b52) (w 0x104e3c884130ea6 0x226c2638ab10dd5 0x11022a2c6450b0a 0x24bc2a24441880a)) (q (w 0x145c3d387a50f2a 0x178425285ed0952 0x104c3c885290bae 0x16e42cc87a68a8b) (w 0x1e94209879f0ac6 0x1e443cd87a11476 0x28ec3d245858f3a 0x145422d85851482))))) (q (q (q (q (w 0xef42a2849d0936 0x1c2a2a2c7910f36 0x258a2c2c4e7030a 0x3442ec47538052) (w 0x4c006819c8ef7 0x175c3bd848a8f07 0x1c2c18b897a8ef7 0x226e20284d69013)) (q (w 0x24e63ca892f1491 0xedc3c885290ef5 0x24e24a2c4130a8a 0x1e4429485df14ce) (w 0x8724b8c4130f3a 0x33c4e2497f80be 0x122c49e89958022 0x174c2a283b70826))) (q (q (w 0x13622a2c94512e2 0x2342449c6311126 0x151449c49458686 0x4b419245458f3a) (w 0x137c511872e9273 0x13724b8c4f10e16 0x28f42a249d1880a 0x27b624e8a068a8b)) (q (w 0x281e2ec849f0bbd 0x60c3c688090dd5 0x1b240b2818d0312 0x20428e87a70f4a) (w 0x111c25285ed08b6 0x58423e85d70882 0x1cbc4f68a0714ce 0x20261e384050c0e)))) (q (q (q (w 0x13c450fca230e15 0x140c3c984f509be 0x122a51cc7970e5e 0x299c49e85df132a) (w 0x14a4404863f132b 0x1e4c30384f50f22 0x1e5c3ce87950a06 0x14a6209879f0a8a)) (q (w 0x14a22a2c0ef05e1 0x101450d4529947a 0x16bc3c987a11013 0x1e9c3cb879f0c86) (w 0x1e8251dc9ed0a3e 0x147c3d38a419436 0x104c3cf8797080a 0x2906520879e9487))) (q (q (w 0x1e4c524c5af0c85 0x290e2948a4314e3 0x16fc3168585110d 0x19343d245858f2e) (w 0x28ec2528a670bda 0x14a452185d7140e 0x104c3c8879b077a 0x1b242cc85848c9b)) (q (w 0x116c32684750f42 0x129428a85170f4e 0x1e7c52185d70bc2 0x1e443cd83bd1476) (w 0x18622c2c4130a52 0x139c26b464d94a6 0x101450b870b0f4e 0x1e5c524879f0f26))))))) (q (q (q (q (q (q (w 0xef42c2847d0936 0x104c29487910f36 0x1614524893e8b0b 0x147c50d45858a52) (w 0x28ee1a68a00910f 0x287a521c8b10c7d 0x281a50fc4df09de 0x294e2028a67110e)) (q (w 0x166452185ed0c99 0x288a326c79f0f42 0x2a0c3858abb89ce 0x1e8450f8a530c9a) (w 0x13d43c8879b077a 0x1e5c28187930e5e 0x1936209879f0b0a 0x1e9a50fca950885))) (q (q (w 0x18ac26d464d8c9a 0x1e2c09683250f4e 0x2ae43c485790582 0x176c28f82a114ce) (w 0x193424d84a50bae 0x1e4c3978797080a 0x161427a85030f2a 0x1e7c3cd8791077a)) (q (w 0x2a8439745858826 0x145422d84770d92 0x1e7c2c2840512e2 0x18ae2948a710826) (w 0x1b2423b81830a39 0x1c2c54184430102 0x1cbc2c28a391576 0x18ac2818793080a)))) (q (q (q (w 0x122a315c4130f3e 0x18ac3d0464d8196 0x147c2f085d68c57 0x11f42cc8a1b0c5a) (w 0x1e8426f840509ae 0x14a432185af0f26 0x2a824b8c4130f3e 0x283c3648a3988ca)) (q (w 0x294e202872f129e 0x294a541c1d50601 0x190c2d7879312e2 0x1e842c285290f3e) (w 0x147c40449718826 0x140c4ca879314a7 0x1e7c2c283b712e2 0x14624b8c4130f42))) (q (q (w 0x265627884770306 0x1c2c2788aa3143e 0x1e7c20287a11576 0x29c420985850e5e) (w 0xefc0b04a1f8a52 0x147c51b889d08fa 0x1e543cd88b11482 0x175a458c79f080a)) (q (w 0x2a3430b80170916 0x1e2450d851f1516 0x8e41b2863f0c16 0x1e6c3c883970726) (w 0x2aec38584050a1a 0x1e4c458879f0f42 0xedc4b886410a06 0x18ac20985290b0a))))) (q (q (q (q (w 0x290650f872f0f2a 0x147c54586170bb1 0x29c63c882c11436 0xb4c0fd81e5117d) (w 0x18bc1c583890176 0xd0c192832709ba 0x1e24538878b025a 0x1e340b7863f0c16)) (q (w 0x22c426986eb1482 0x1e543c9872f080a 0x25c450f86410a06 0x170c3cc87a10b32) (w 0x1e7c2c283b70a52 0x23f2209c62b0826 0x14a60098017001a 0x1a0a2c2c47d0bb5))) (q (q (w 0x1194221462b8782 0x8e40f885289163 0x287e286861c92e3 0xbea209c4130f4d) (w 0x29c630d8a418a9a 0xbea54ac4010885 0x264c4fb4aa183d2 0x104c3cb49938582)) (q (w 0x1112209ca3d125e 0x184251ec07d0796 0x171426c430d861a 0x4941a6863114ea) (w 0x224c15085ca8b8b 0x1364397812d0f16 0x1e8c2f184850bf2 0x3ac25d478b8826)))) (q (q (q (w 0x1bac3978893898e 0xd7c1c94aa382fe 0x284449e894f157b 0x1e2c273870b1546) (w 0x12143d285f90f4e 0x18c23c5c4130f46 0x1e2c3ca4aa386ae 0x2afe11b85a68f17)) (q (w 0xbc0cc4ac18b2a 0x25de2fc89769587 0x2a7a562c5e10b8d 0x1e2c3cb4ac78bc6) (w 0x2b262cc862e8f17 0x268a3c5c92f0f15 0x167c46e49a389ce 0x8e414c45a18b42))) (q (q (w 0x25c2565c3970726 0x18741cb83930be6 0x25c63cd894f0c42 0x2b363ca86030c7d) (w 0x25c42098acf8f46 0x1e6c1de878b0992 0x139c539478b8f22 0x253c0c2870b12e3)) (q (w 0x1e52539c7970e5e 0x104c3d18a73090a 0x296a3c5c7970f16 0x1e2c3d34a738a06) (w 0x1e2e20987a3159a 0x1712566c5e10c39 0x24bc3c545c589ce 0x24be0688a768f17)))))) (q (q (q (q (q (w 0x57c0ad80c101c5 0x2b460c2894e94ef 0x1722294c79b0a51 0x11f426c4ad38a3e) (w 0x2b5e1d88ab695ab 0x28da44ac5a91129 0x149c2c54ad98a4e 0x2ba56ec5a915b7)) (q (w 0x197c3574adf885a 0x2b8e02c80ae95c3 0x1562572c5e31315 0x75a573c55f07de) (w 0xb842fb4ae9834e 0x2b6c2148ab695d7 0x4c419c4aed8a4e 0x1064008848a95df))) (q (q (w 0xc54141838695e3 0x18c42f385e50b42 0x83c2d342838c66 0x45a18ac5950b16) (w 0x249e1c98115124e 0x2bce1ae820f0671 0x39257ac2c105f5 0x2bde08a8117017e)) (q (w 0x1ad257cc4050885 0x9ac1c84afb8cbe 0x165421a8abe95fb 0x19c41014abf8b16) (w 0x1e42224aff8cc6 0x155c01b81d69603 0x15a42ab4b038ab2 0x155c1f68a8a960b)))) (q (q (q (w 0x135426683bc960f 0x128c217888a9613 0x2c2e2b486209117 0x78a586c5f50c39) (w 0xb22356c68b0d5a 0xb2619a8339019a 0x1872587c5a90a55 0xb842fa4b118be6)) (q (w 0xecc1db878a9627 0x15bc0d485f48f17 0x2c5e01a8a02962b 0xcd258cc5ef0c39) (w 0x2c0a58dc2c1041e 0x3cc5414b1d9512 0x2c7e16083369507 0x2c862f782bb0bb5))) (q (q (w 0x2b3c20985691495 0xd741c84a4b9486 0x2c961608a5e9647 0x2b3c20984cf0c41) (w 0x1dfa521ca4b1486 0x178430d477f8802 0x2b3e24284b69497 0x86a593c4110779)) (q (w 0xfd430c4b29846e 0x2cb617083369657 0xef2311cac50c45 0x9ac2dd4ac58912) (w 0x276621489d8965f 0x175a57dcafb0bd1 0x185c3bd4b318bda 0x2cd6162833a9667))))) (q (q (q (q (w 0x157259bc2a10b99 0x227259cc1d507ae 0x2c1259dc55707f2 0x186a582c5af07a2) (w 0x148c2bf4b3d8ad6 0xf4e1e984568aff 0x18fa59fc4850975 0x22f419b4b41915e)) (q (w 0x180c0758b3e9687 0x2d1e3018ace968b 0x2d263cb84e70c61 0x290a5a5c2a105f5) (w 0x2ad22c0c7a70b02 0x11b44ef4a438556 0x2d362548b12956b 0x24f25a7c61d0726))) (q (q (w 0xd6c2944b5186be 0x2d5653387a296a7 0x186c5abc4a50be9 0x2d6e170861a96b3) (w 0xa625aec6390b7d 0x147c2a34b5f83d2 0xfe40f8857296c3 0x179c2f285a096c7)) (q (w 0x179e2b085c08b43 0x22725b2cacd0c61 0x32c0cc4b678a4e 0x84c19c4b698066) (w 0x2db618b87c296d7 0x16525b7c2150675 0x9ec1c54b718a4e 0xe2416b863096e7)))) (q (q (q (w 0x9cc32c42d786a2 0x13bc1de4b7584da 0xc3c1c44b7789e2 0x5ac1c5433f867e) (w 0x5c00988f096f3 0xd8419c4b7b8f72 0x2dee0068b7a96fb 0x2dfe252849b0bad)) (q (w 0x2dfa5c0c08904cd 0x126c2454b838a4e 0x2b3e2608ace970b 0x9a25c3c0bb117d) (w 0x19324d6c267135a 0x109c20d449b8936 0x2e2615d83348c9b 0x16542c6842b0831))) (q (q (w 0x2dee3dc8b7a9717 0xe4a5c6c4750a31 0xde431f4b8f86ca 0x2e46162833686f3) (w 0x2bc05981ef0055 0xd9c1b28b7a8057 0x56c060815e9727 0x7cc1fe8a2a972b)) (q (w 0x7b40ed4b97816e 0x2b6c2938ac09733 0xaec2f785d89583 0x2e760e382629737) (w 0x2e7e19c80cd0669 0x1ef259fc603167d 0x11943654ba194f6 0x101426d4ba38f7e))))))))) (q (q (q (q (q (q (q (q (w 0x2e9e1a68706974b 0x93a5d4c1fd0af5 0x165c21d4bab836a 0x2c5430e406580ca) (w 0xa1c2e04b158c42 0x8e416c836c975b 0x2ec6064819c975f 0x177c2eb82dd058d)) (q (w 0x193632684569767 0x25125dac2810341 0x7441804bb7850e 0x66c0cc82689773) (w 0x157c0f681d69777 0x16bc4bc4bbd8aae 0x1654594858a92f3 0x2efe13d88d09653))) (q (q (w 0x16ea5e0c27d0d99 0x218a5e1c6210ac2 0x15842a34bc592da 0xe7c2978996978f) (w 0x2f2e041824e9793 0x15f25e6c1fd0645 0x9042d34bcf8b32 0xbc018855e97a3)) (q (w 0x2f5613d824c97a7 0x23425ebc5f50c35 0x131c54f46378c6e 0xa8c1a3832297b3) (w 0x13bc23842a386ee 0xe2a5edc51b06ef 0x1a44cb4bdd84f2 0x3540a1499780ce)))) (q (q (q (w 0x14842e441238246 0x1634215859497bf 0x193c2328bac8857 0x2f862328aaa975b) (w 0x2f8e04180850d89 0x2f8c39d807f0da5 0x2f9e5bf877a97cb 0x111249fc93f0b01)) (q (w 0x11942e04be9878e 0xe041be873097d7 0x3bc30584ba97db 0x1cec08f871697df) (w 0x47c3914bf18f9a 0x20d25f9c7db0e92 0x21fa5fac7b50c16 0x2f9c30e4bf78c9e))) (q (q (w 0x2fee32385b897f3 0x10ac2c68bd10671 0x2cae1f98b2a97a3 0x2ff63f380850e69) (w 0x2d524f4c5ad13d1 0x234c3ef4b558702 0x2ffe37787a90f8e 0x300637082910fed)) (q (w 0x2184009800d0d45 0xa34144800c9807 0xa341448782980b 0x98c119821e980f) (w 0x302e3a180169813 0x1f54009800d0eb5 0x4c006876e981b 0x235e46b8730981f))))) (q (q (q (q (w 0x136a559c37d1565 0x304e2028c118c7a 0x340cd819904c5 0x4a60ac1b30026) (w 0x3260bc6810e86 0x302e6058c170e86 0x2b0a60bcb7b06fe 0x2b0e132826300b2)) (q (w 0x30661bf837b0f51 0x235a606c0171819 0xeec3bd4c199832 0x28ca60dc5370a7a) (w 0x2e7c5614a3397da 0x305600b8c1497db 0x81c5f6cbed0671 0x307639c8743182a))) (q (q (w 0x22ae45583751219 0x274a2e5c4850b95 0x18e44d4490d88ca 0x1d2c4cd8610983f) (w 0x1d3431d86390582 0x308600b875e8c23 0x1fbc1038213001a 0x340098c209847)) (q (w 0x139c3164c218fde 0x243631c890c984b 0xcda4fec4e713f9 0xf62613c33b0466) (w 0x2b4c2c64c2995ce 0x149c2af4c2b8c76 0x1fc41e387e8985b 0x30c62938558985f)))) (q (q (q (w 0x122a458c63d1161 0x82c4d64c33893a 0x1afc2ec4c3584d2 0x30e631e84d8986f) (w 0x190a61dc03b132d 0x96c3214c3d8b62 0x2ed63458bb4987f 0x2e2a620c2570c85)) (q (w 0x16a42ae4c438b5a 0x311e1068338988b 0x312627384851871 0x111261cc4e71871) (w 0x18f41e384650106 0x119401e80a09897 0x313e1ad8392989b 0x314620384030d05))) (q (q (w 0x1d5e1c98757072d 0x302a629c3971155 0xa341448c55989e 0x314e4558a3318a6) (w 0x22ac629837f0ead 0x1d5e5198247063e 0x314e478837f0d01 0x11ca621c2151885)) (q (w 0x8542ca44738b5a 0x16162f0858498af 0x31661d883b309e5 0x316e3df837f0e91) (w 0x18ba62ec51f0af5 0x176a62fc5990c72 0x1d1a5c8cb91019e 0x130428b4c618b32)))))) (q (q (q (q (q (w 0x74c1334c6389be 0x158c2a34c6597a6 0x31a60e28b8098cf 0xef2635c4e70e7d) (w 0x99a636c47708f2 0x1904637c02d0066 0xc0417d8bb118e3 0x69c0d68c1c98e7)) (q (w 0x3076120823d0b5a 0x1d3c2ed89fd0e7d 0xd8c56180cf0e0e 0xcd419d833d0472) (w 0x2a6a4fec7390582 0x2b0e30d861d07f2 0x17d425283b31539 0x17c19b4a9d9586))) (q (q (w 0x31d616e82e11452 0x98a63bc1d10cd5 0x31e63208237047a 0x31ee133805b043d) (w 0x172263ec5d10a55 0xf0c46e4c7f92b2 0x166452d87469903 0x116c2b086470b72)) (q (w 0x140c55a86210e92 0x1882641c7430e72 0x1d2c1e38601159e 0x1cd2567c73b0e8a) (w 0x11ec0c6899d1552 0x2adc32085ad0a2e 0x185c58a83b70952 0x14ac39c8acf07ea)))) (q (q (q (w 0x1d2c22087470c02 0x1cf422d873b0e8a 0xfd42b781a712ea 0x26763a788d51906) (w 0x2ca24f5c64713d5 0x72c0e382c70022 0x177c2f78a691816 0x149c2d487390bae)) (q (w 0x2b3e0688b84956f 0x1cc430588d5096d 0x17642f78c0b0396 0x130455b847d159e) (w 0x1cf429385a90856 0xef42088add0b46 0x156439c87431706 0x149c2d48be70c2e))) (q (q (w 0x12de1e883d7077e 0x17bc567ca891815 0x149c1db877a9707 0x34434084151582) (w 0x16a425b8b830bb2 0x2b1225bc3d70a4e 0x84456d86810822 0x1d0c39c84b7046e)) (q (w 0x12de1e883d70b52 0x10541de84890d01 0x1ce425b85950856 0xf5c29385a90e86) (w 0x15ac2ac44b787a2 0x168c55b8c0b158b 0xef4215841115ba 0x12dc2eb85ed0bde))))) (q (q (q (q (w 0x149c2d487430e72 0x1c1a25bc3d107ae 0x33c39f815d184a 0x1dec2f085f705c2) (w 0x1d3c51b848b018a 0x192c2cb84350872 0xedc208874915ba 0x2ade3a685270e86)) (q (w 0x5725c1c5a91581 0x192c31f4be7867a 0x29a410b893d0e92 0x235434084150b2a) (w 0x281c2d487390912 0x5743834c258a4e 0x169c51d82430482 0x2c0a641c74f0b2e))) (q (q (w 0x69c1058c858ae6 0x7c41334c878b52 0x86c0e38c898ab2 0x320c48f8c871816) (w 0x22f416180cd0e66 0x2e0c22584150d02 0x12b439f874f0c8a 0x281c61285d70be2)) (q (w 0x241c55b83bd13da 0xf5c1e884b70e9a 0x149c2d487430e72 0x2ade11c8c0a896f) (w 0x28da612c301058d 0x1d0c20c83b70eee 0x1dde29384b700c6 0x122a5d3c15d174d)))) (q (q (q (w 0x2b5c641c3d90016 0x161c3bb85df140e 0x12dc29385a90e72 0xecc5788a368eef) (w 0x1ddc21584b70e86 0xf6256bc5270b52 0x10ac56b84190012 0x12dc29385a90eee)) (q (w 0x2b5e1db8b828eef 0x2b5c2938c83146d 0x2b5e3bb84b70e86 0x92c5f2826b0161) (w 0x11943a44c8784a2 0x2c43628be3088a 0x1cbc49e8c869917 0x26e410b821900aa))) (q (q (w 0xfac3bb859503ee 0x2b9c0da84b707e2 0x1dde29385a915ae 0x131c30982fd0e61) (w 0x2da406281130dd2 0x1d3c51b864501a2 0x1ddc340877b0bc2 0xfc4573873d120e)) (q (w 0x2b5c1d983ed07aa 0x16a43a187390e9a 0x8dc56746138a4e 0xfb45788add0b2a) (w 0x12dc29385a90762 0x320c30985ef0bda 0x1dde30985ed096e 0xdc0e38a690435))))))) (q (q (q (q (q (q (w 0x1ce4605856b0ab2 0x2b5e30985270b52 0x2c0c01b82c30d01 0xd46124c878ab2) (w 0x15441ec800b184b 0x69c107820b190e 0x1ce41de842b15ae 0x17b425b85a90e86)) (q (w 0x149c2ef86130bde 0x18bc26f8ba695af 0x165c12182410c5a 0x82c3a4858d0c8e) (w 0x149c2d481a7190e 0x3340618733159e 0x15a41ea8681117a 0x1ddc2ef8ad707da))) (q (q (w 0x149c39c85e10bde 0x149c5fc874f0c26 0x15a41ec43d58c26 0x242eb8b850c32) (w 0x149c30983d50022 0xfb45854777896e 0x10ac3bb85ed077a 0xae45468c0b0422)) (q (w 0x184c1ea87430e72 0x302a3bbc5270b52 0x15a45448b1d183a 0x163421583bd07da) (w 0x17b42f782c714d2 0x149c2d487430e72 0x184c1ea80110012 0x184c2938bf90eee)))) (q (q (q (w 0x7a40f58c8a8eef 0x15460589750e5e 0x2b3e39d8237042e 0x16a42ca842b15e1) (w 0x1ddc50385df096e 0x13d453e4ad78a4e 0x2afc4ba8acf0762 0x12dc1df87391582)) (q (w 0x15640318add1372 0x2b5c1088c0b0ad6 0x1ddc2ec85ef07aa 0xf562d485270c26) (w 0x12de2b983b11581 0x302c15c85d90bde 0x18c10b8211177a 0x16a42af81ed0012))) (q (q (w 0x184e1ea88950a4e 0x86c06881d30d01 0x17bc5cd85d70bb2 0x1a040e9821a8eef) (w 0x175c2ec80d10576 0x302c3bb84b694fb 0x157c0f682370b0e 0xf5444a85270b52)) (q (w 0x242c18644b78c26 0xc363a681d50e62 0x2cec18681130dd1 0x22542b08bbd0052) (w 0x1d3c32282e30bc2 0x28dc5b482fd0e9a 0xb7439c87430be2 0x184c0d6877714fa))))) (q (q (q (q (w 0x149c2d483d50abe 0x1c1c0bf81588227 0x137426b812509be 0x1cf446a8a6f0dd2) (w 0x22a434080cf0e7e 0x242c089824703a6 0x2da432282fd0e62 0xb8c51b874f08fa)) (q (w 0x17842f882dd05c2 0x6b43bb8a7d0e9a 0x149c2af87430e72 0x2b6c200861307aa) (w 0x2ef2089c5a9096e 0x174c245800b05fa 0x44c605820b093e 0x157c5b4889503da))) (q (q (w 0x184c29385a907aa 0x173c340430d8e72 0x17622e7c0d1096f 0x83c30985cf061a) (w 0x157c0f681131816 0xf5444a85270b52 0x2c1618bbc861b 0x177a25bc55f096e)) (q (w 0x82c10784b7061a 0x7b430981131816 0x225429385a90abe 0x3074163411387aa) (w 0x27d2186c1ad03a2 0x105405886c517ca 0x6d425b893d1372 0x44c2ca83d50abe)))) (q (q (q (w 0x12de39785a90a4e 0x1b142e7c27d0b75 0xb045de8bd30162 0x1764186872f096e) (w 0xecc1fa83fd0bee 0x157c0f685610ae6 0x191c2cb83d5112a 0x8f40d6874f0e92)) (q (w 0x163421585a70486 0xc362d485270226 0x15a41de85ed17f1 0x44c21583d5112a) (w 0x1ce43a185270b52 0x17b45b3430d861a 0xef225bc5a90766 0x175c25b8a370ad2))) (q (q (w 0x22543a1873901a2 0x16a4089842b07aa 0x169a068c30d0a4e 0xef42b485f7035a) (w 0x10ac06885d9140e 0xf5444a81130b1a 0x1d0c39c85a90a4e 0x44e030813881a3)) (q (w 0xc3601e803b11b9 0x11521eac8df0c7d 0x12de2818475011a 0x1146228864108a5) (w 0x2c40c0805500ed 0x1de1d883f1016a 0x15ba229c6471591 0x131c37745f18b5e)))))) (q (q (q (q (q (w 0xf2422246138fbe 0x22a61fa85728eef 0x1cf2485c31f1831 0x29f63a68a6f898e) (w 0xe5c1c989370c85 0xe5c1708ab6926f 0x131c3a6861d0726 0xdec26086e90e7a)) (q (w 0x2afe1468396956f 0x15ba55bc8eb156e 0x1af42eb4ac187ea 0x2b5e2008c10959f) (w 0x11ea56dc5ad0c85 0x21e2578c3b3076e 0xb7417d4b3b880a 0x250e2d88942974f))) (q (q (w 0x321e0e1828d04c1 0x322e06581cf01e9 0xa761c7829d06d5 0x98a646c6bd0bbd) (w 0x307c3a44c8f80b6 0x268a648c5ad0e8e 0x17841bd87070c72 0xbec06482ca9347)) (q (w 0x268c3a74c938602 0x61439f84c10c3a 0x29f41bd8ab711d6 0xc7c49e837b0dd2) (w 0x29f61fb80489347 0xecc1fb84f30a39 0x45c07980490762 0x302c1b282df0222)))) (q (q (q (w 0xe5c14682890522 0x26ba55bc18b0726 0x130455b49af851a 0xdec39a88d71346) (w 0x235e18f893d06de 0x268e1b383651815 0x99a462c2171189 0x7b41334ab7991e)) (q (w 0x106c4464c8f83e2 0xa1c2df441b8762 0x325e1bf8746992b 0x14dc35e81c71829) (w 0xce41098bb09933 0x7dc2c84c9b866e 0xa4c14a8b7a993b 0x328608f86c6993f))) (q (q (w 0xc92651c0270091 0x45a652c34d023e 0x2143d84ca781ba 0xa842f082e49953) (w 0x50c192863101a6 0xe9c29640d3869a 0x1afe1d386be8a5b 0x2a6a5b4c3a516d1)) (q (w 0x16b448c4a9b8a72 0x32ae0be8b8e9233 0x2762656c187149d 0x16cc25b49d98746) (w 0x25163248944896f 0x1e0a4e9c64713a5 0x19144d34783802e 0x26a632389a8934f))))) (q (q (q (q (w 0x2cfa5f7c4ff17dd 0x16c45ce4caf89ee 0x1d8e29b8762973b 0x1102511c4f91445) (w 0x13ec4b8444189f2 0x32c627c8aba92e3 0x2f2219fc36f067d 0x16b44624197832e)) (q (w 0x1dd61db8774918b 0x24924aec95d146d 0x19144bb492589ee 0x28de3278bb692ef) (w 0x2b0a5dbc37317a9 0x19145084ac392da 0x2536281894c9423 0x224a51cc5011471))) (q (q (w 0x13dc26e489389fe 0x135e27b84d69793 0x168216bc64905ad 0x13ec5a245a18a66) (w 0x2d161b9824c89f7 0x291a1b7c36f0c7d 0x13f452b44ff89fe 0x22961b988a4948f)) (q (w 0x2f0a0b0c50102c1 0x18c20c4bc38c8e 0x1e0a5eac58b0b1a 0x13dc5a347838366) (w 0x2e461628b90968f 0x2b923bac5030ee9 0x13e431f4ae58c96 0x224e2fe88929967)))) (q (q (q (w 0x2d9a576c5a915d9 0x19241b74b678b52 0x291e3038a4686df 0x3032452c64f1149) (w 0x17dc2ec4c0d8faa 0x139c4d34cb5940e 0x32e6241868a996f 0x1dde31e807d0eed)) (q (w 0x22542938a3507b1 0x2e8e1488ba2946b 0x2e6601b85511731 0x1a0400c8c730c85) (w 0x32f621384189977 0x2f5265fc2d905f9 0x14dc1dcc3b90a76 0x20cc1e388709983))) (q (q (w 0x331601683009987 0x32ee1338ab71976 0x2a6a663c50d0c85 0x186c59582fb03a2) (w 0x1d1a595c2e105b2 0x1cfc46284e7183e 0x24f40c68503012a 0xdec3a488eb063e)) (q (w 0x268c38381cf0c86 0xc7c49e8cbb0386 0x242c1cb8391067a 0x26fc120837b11d6) (w 0x268c3a782e106d6 0x32ec0e881c31586 0xc7c49e88eb0722 0x2b0a4d1c90b06f6)))))))) (q (q (q (q (q (q (q (w 0x33c2ef4cbb83a2 0x332e0e58ac29993 0x1d3a666c31f1279 0x662667c5e11592) (w 0x1cf2668c0130366 0x18f431d80e714ae 0x1cec2d8874511ae 0xdec18f893d0b66)) (q (w 0x333c65d4cd39346 0x16b43a38cd30602 0xe4419e893d0e92 0x242c1bd831f0c72) (w 0x32ec18049a39346 0x268e4d188ea999f 0x334e2ac8ae70ae5 0x1a0266acbb105f5))) (q (q (w 0xc0417d802d0192 0x18ec52b4cd784ce 0x61414e4a578c7a 0x242c17d82d9063e) (w 0x1b1214ec8eb0722 0x336e2328cd9831a 0x32466ec02d01e9 0x242c18082fb053a)) (q (w 0x23ac1cb88eb0316 0x337e1cb88ea853b 0x1dea2a4c63b0a91 0x15243a64ce193da) (w 0x119c5da454986f6 0x17942d085b90b76 0xf0c2b18639153e 0xc64188874f0a92)))) (q (q (q (w 0x1cac39b81b511ae 0x268c3a687490e82 0x242c14e81d10e8a 0x634362818b0dd2) (w 0x18541bd8cdf11d6 0x158c46b863b0c72 0x7443a289a30e9a 0xdec3a4890b053a)) (q (w 0x26a214ec37b0e7a 0x18c10d43c389ce 0x24f22a4c58d0b16 0x86a14ec31f053a) (w 0x247c56e80630462 0x268e03e80a08b43 0x38a570cae10ac9 0x154c2ec4bb5895a))) (q (q (w 0x338e15b82f899bf 0x2f22672cbeb0f25 0x23c3404bc9890a 0x16cc4904ce78122) (w 0x1b14232873b19d3 0xa741bd88eb0522 0x12f439e4ceb999a 0x18f431d8457077e)) (q (w 0x39c2d988d706f6 0xadc17d48d7999a 0x302c46b825919ce 0xa74666828d0512) (w 0x235e475890b06f6 0x33b630d82dd05f9 0x6d416e8ac312a5 0x302c5dc830105fa))))) (q (q (q (q (w 0xdec14e828d0512 0xefc4858ccd11d6 0x333446b85b308ae 0x9646718ce692a7) (w 0xa2460588d712a6 0xdec14e8ccd051a 0x235e28188eb1216 0x1d324a9c9d30e9d)) (q (w 0x338e2b085630c36 0x1a042968b0113d1 0xefc01a82b9056e 0x15645dc894105f6) (w 0x302c31e85b103a2 0xa74666828d0512 0x27a6475890b06f6 0xbec1c9850d187d))) (q (q (w 0x1d3416e82e10c42 0x27a43a2856319c6 0xa341448c0b19d6 0x1cec485829d199a) (w 0x1584475837b11ae 0x27a615c82fa91af 0x9ac31c88d70b81 0x172246bc29d19d6)) (q (w 0xa8415c874b1336 0x74466982fb0a3e 0xa24605863b0b62 0x3334146890b06f6) (w 0x1d12580c8eb053a 0x9ac31c8b0113e2 0xdec3a6829d19d6 0x17bc65d82fa9603)))) (q (q (q (w 0x144c3104ce38572 0xe4c17d81d11582 0x302c58088d71656 0xa74666828d0512) (w 0x235e475890b06f6 0x235c16e85e70c35 0x33ac13586391602 0x333414682891816)) (q (w 0xa76475837b053a 0x179e2c6842b0b4d 0x4c46bc0171775 0xa2414681b3180a) (w 0x4c00b86a091d7 0x242e1468289180a 0x3400980170d6d 0x30a42af4b0190c6))) (q (q (w 0x2eee295858c9657 0xa761bd829d0e91 0x4ca1bdc4050af9 0xff40254c29818e) (w 0x333602c83388097 0x30561ae835b1829 0x1a02675c0c7066d 0x25fc19b4cef8702)) (q (w 0xd6c0d6896b12ff 0x33be67788fc99e3 0x2bd465a81cb0d79 0x2d2c2e44cf38582) (w 0x1d141c0879c9697 0x1d3c1c087a699eb 0x131c55886e899ef 0x190c2d78ce499f3)))))) (q (q (q (q (q (w 0x15841d8850d0ade 0x17d430d8a450c3a 0x1e6c3d0890f0582 0x6b431c878b0f22) (w 0x33961ae8393034e 0x33ee13582930d92 0x7a40f88af517ad 0x6341c94bd78352)) (q (w 0x2f5c294829906b6 0x33ee31c878b19f6 0x31263cb81211891 0x2d4438587a30f2a) (w 0x104c26788fa99fb 0xe445918cfd15ea 0x319c67a441399f6 0x32d40da81cb0a3e))) (q (q (w 0x24f431d82c115ea 0x2d22633c7a51466 0x131c52b4b498c72 0x33dc19e8b4894af) (w 0x16a4564879e9693 0x139c4924cfb8c72 0x2d243854cff8242 0x3d25a4c39116a2)) (q (w 0x33ec5a8c55d006a 0x7c417d8301057e 0x8e41ad852903d2 0x28cc3d0893d067a) (w 0x340e23289d29a03 0x16bc3cf8d058f26 0xc0415f8b510b52 0x24f40f481f105f6)))) (q (q (q (w 0x1e525a8ca3304d6 0x4643cb84e7124a 0x24f448789f916aa 0xe4c0c2870b0e5e) (w 0x1b245a882990462 0x3e46808393031a 0x140c50149258f42 0x45c67d86430aba)) (q (w 0x7a40f781f1149a 0xd6c1af852901ca 0x25bc1c9833d0472 0x24f449286eb1562) (w 0x18e43c587a11466 0x1e4c539879e81cb 0x18e42dd8beb0b32 0x1e8467a856304d6))) (q (q (w 0x104c3d28b4901ca 0x33dc49e8a330e5e 0x2c940f48af481cb 0x24962cc85ba8827) (w 0xa541498b530725 0x394364818d16a3 0xe5a072c93d1692 0x1e8a5a4c18d16a2)) (q (w 0x2f5c57a87a50bc6 0x2d461cb8acb03d2 0x1e945eb8ce50531 0x2d2413586c90bc6) (w 0x2da25a9c6390f16 0xbf419a833700be 0x1e8c5aa8af50bb6 0x2d442f0838f16a6))))) (q (q (q (q (w 0x1e2e31c878b1692 0x24f457a8ccb18cd 0x14a467e87a11466 0x17841c88b2306b6) (w 0x33dc39780e50f16 0x219a072c93d1466 0x1e2e43188610bc6 0x1adc46c85e31805)) (q (w 0x1e2c0068013002e 0x218e00581328d6f 0x340098017033d 0x28bc62f4b498a6e) (w 0x21842908b4b04b6 0x215c42c8a2d0d6e 0x6c429e885d10ce 0x1afc2d685b10c76))) (q (q (w 0x2d2e15a878284b7 0x6cc00980170331 0xcc12f896b16a3 0x96c5a582fd05f6) (w 0x2d4e1448b2284b7 0x32ec12f8a2916a1 0x2d2c17e82fb0066 0x96e5a9825b12da)) (q (w 0x2d563708465105d 0x2f5e43f85e310f5 0x20b43918cb110e5 0x319e3a4887f109e) (w 0xcac15f8cdd190d 0xe4417d83010316 0x96c14681c3072e 0x101445840e581ca)))) (q (q (q (w 0x98c0e18c1484b7 0x94c1c848b18722 0x332e1ad896b190f 0xa341c8832b1161) (w 0x325c3de48b18356 0x337631d8bde992f 0x3396383837f0e19 0x30643ab88ab030a)) (q (w 0x1cfc1bf87b499eb 0x128424f82e499f7 0x33f6615874a893f 0x33f41bf8c2b0f81) (w 0x33f62738cfa9857 0x30ae51985ad1855 0x1cea5d1cba30f61 0x28cc5d1837f19b6))) (q (q (w 0x22ac62d8c190eae 0x340614683909747 0x7dc10a8bcf192d 0xce40308132979f) (w 0x28cc5e78d07973e 0x33d409d833d18b6 0x1cea5e7c4011832 0x1b2a67ac7b106fe)) (q (w 0x1d5c66d846506fe 0x34264558c5b1832 0x165c2cc8919192d 0x3436514861c9a17) (w 0x342c31c89c70721 0x28cc19e8bcf18b6 0x30643ab818d1a12 0x28cc6748cf51156))))))) (q (q (q (q (q (q (w 0x1d141bf87ba938f 0x1cf40768a56979f 0x342e37487310e9a 0x1f0c62d8639130d) (w 0x74c295498786fe 0x301c04882bb04d2 0xcd45cf8bed18a6 0x14dc51988ab1832)) (q (w 0x314c54c8b349a1f 0x2e740e284e70a56 0xe3c60b8ce504c6 0x343c1ae835b06be) (w 0x1d5c31e841519f6 0x163448c83a30802 0x16b460c8597042a 0x22ac62d8599192e))) (q (q (w 0x63404a4a999466 0x99413188c5038a 0xd741ad838f182e 0x16b410a88ab0eae) (w 0x33ea0e2ca331832 0xaec61586291822 0x2fb41508119180e 0x71419a8b9f0672)) (q (w 0x10041d185371532 0x8542d689190b1a 0x28cc2cb8599192e 0x7164558c5b1832) (w 0x316c1358ba316b9 0xeb418a4629838a 0x342254cc3a70746 0x22ac60c8757031a)))) (q (q (q (w 0x2b0c4c38d0a9747 0x25402c833b18fa 0x2e8c0e2818d0316 0x98c017875719ea) (w 0x305c5ce8bcf04ca 0x2fb41ae85e706b6 0x306451985ad1532 0x1142314c6291156)) (q (w 0x14ac13489750aaa 0xaec20a808f0ec6 0x305c19a83391a1e 0xa24146838f0bce) (w 0x28cc2d68a990eae 0x33ea2aacc191156 0x2fb41af8ce51402 0x16b454c86290aaa))) (q (q (w 0x22ac60c8a330c72 0x1a320e2c1c5138e 0x271c4d445558ce6 0x33f462d81c5192e) (w 0x6143ab41c599ca 0x265a314c8ab1832 0x5140a180d501ae 0x271c4d48c5a8ce7)) (q (w 0x18a40e24987992e 0x71410a8986838b 0x339467e8a331832 0x30643ab88ab030a) (w 0x18a6261868c838b 0x33c24c3c50308a9 0xa541498c0b1696 0x31524e3c7430522))))) (q (q (q (q (w 0x28061cb82950526 0x2eea5d1c3571351 0x2eee4a78c1d03a2 0x2d2c2f381cb0a55) (w 0x1d8c2c54bcf8582 0x2c8c579823d00c2 0xb043a18bcf1776 0xa743998219038a)) (q (w 0xb043a18a9d0b52 0x71414e8733056a 0x25bc45086808ec7 0x2f3e62f87469777) (w 0x305e5a583630671 0xcea615c9430a55 0xad41994c17982e 0x2c3c2c94c5386c2))) (q (q (w 0xa545a54b0f8b22 0xcc17e4c558526 0xbf262dc2c115ea 0xcc0e48c7d9696) (w 0x33960e78680992f 0x250c016805d0d01 0x16344fe852b1772 0x85431c8c1d1232)) (q (w 0x27f62d6829d0e66 0x30763a18b4b05f5 0xa6267dc9190a59 0x129c08280e10302) (w 0xb941c9839119d6 0xa743998c0b06b6 0xccc06380f481c3 0x2c8c1c98231020e)))) (q (q (q (w 0x1ccc17e80e106ba 0x186c0f6861d053a 0x2c8a070cac303aa 0x7b40708b4b165e) (w 0xa7439986390e86 0x38630d85610e92 0x1d22172cb3f0e7d 0x1cec232874712a6)) (q (w 0x1d2413585ad0b66 0x1a02253c28b0d8a 0x2e7c02c8301005a 0x169410a84730672) (w 0x70c0d3829d0e66 0x15ea59fc94f1156 0x33f63a3859912b2 0x1cfa684c2bf05f5))) (q (q (w 0x158c3a44d0b995e 0x29be53786e89a1f 0x274a688c56117d5 0x1d142d7873b19b6) (w 0x345619e83349a27 0x1ccc31c89a11145 0x16b43a38599053a 0x139c60f4d178e92)) (q (w 0x34662638cae983f 0x1a0268dc1c50e9d 0x331268ec00f002a 0xfcc3104cc5805e) (w 0x134c07a43f387ea 0x33b41608b569a3f 0x186c26980f505fa 0x346c14e873319db)))))) (q (q (q (q (q (w 0xb0415a85f49a43 0xcec02c89be9a47 0x349e0e782689a4b 0x348c0d68c9705f5) (w 0x316c30d84a516ae 0xa7439987431a42 0x75456144a59a36 0x130431e82e49a43)) (q (w 0x39c62d873d0e96 0x346c30b8d210602 0xb96252829d0e66 0xb9468d8d1f0601) (w 0x16643b187469a43 0x134c07a80e105fa 0x1d3c68d894f0e92 0x348417286810c2e))) (q (q (w 0x4c462940e1894a 0x38430b8cba85cb 0x3866908d1b094a 0x9a2252ccc51a4d) (w 0x73c1308c1d094e 0x346c14e8733198a 0xecc68b85f4894f 0x18742b785e11452)) (q (w 0xa7439985b10c42 0xcd23b1c74f1a36 0x8e455b4c1d9a4a 0x15bc0e88c7718a7) (w 0x190c60e8d230766 0x129c340829d0e66 0x188468d80e10ec6 0x129e070861d01c2)))) (q (q (q (w 0x1ccc2538d0d1815 0x98a253c0e1053a 0x346c0e180e113ce 0x178463f4763894e) (w 0x16c42d6861d0e8a 0xbec3a582a10ec6 0x18ec25381c315ea 0x38468d829d0e66)) (q (w 0x1cfc4ce8514894f 0x2f3a3b1c6210c3a 0x2d343b186410bce 0x2bd41c8852b067a) (w 0x69c54481ed03e2 0x1d243a7829d0e66 0x253c310861d0bc2 0x1d8e0708d1b094e))) (q (q (w 0xd44cec8d301e9 0x2f3e253894f1a36 0x18ec5e78ad30abd 0x2bd43a583010bc2) (w 0x348c1d9856f0542 0xa74399861d05f6 0x1d8c0708d1b0c42 0x1cec5f2825a979f)) (q (w 0x16343a385030e7e 0x228c3628a9d0a9a 0x2c8c1ae8293047a 0x2f3c321896b1816) (w 0x1cbc14e87330e86 0x1d240708d1b0c42 0x96e3b184a7129e 0x16a439d890d0e8d))))) (q (q (q (w 0x1b141d9856f0be2 0x243c149826b1a46 0x96c4b58c0b1646 0x187431087490ec6) (w 0x1ccc07084a7129e 0x3863a78d1b053a 0xd6c54e81cb1815 0xa74399874306ba)) (q (w 0x31c19d425b9a36 0x1d8e15f82fd094f 0x346c14e873301c2 0x1ccc3b18d1a81c3) (w 0xafc19a4bcf853a 0x4c4672894e98ef 0x346c14e873306be 0x1d344d3874e99cb))) (q (q (w 0x2d8465a4d1781c2 0x1d142b18d170e96 0x1d2460584e70396 0x253c1ae835b0e9e) (w 0xcf4070874d0c76 0x1cfc6728707036a 0xcec5e78d1b05f6 0x176a5b0c29d0e66)) (q (w 0x269c3a54ad595aa 0x302c5148ad51a2f 0x18f42738c91183a 0x46419e80e10e9a) (w 0x1a0439f8ce50e0e 0xcec5e782fd0066 0x2d840e1829d0e66 0x18f63a78d1b05f6)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14647012050793696149510),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(21,62871485144761566481203340),(35,7822338328240803946633),(37,1049431082355728518),(50,8117504253868194504717),(59,4219238909606520932819894937985166),(104,133606435250206),(105,31240529334034216348986673082151444506),(112,136900606681118),(114,8818412964777866813486),(137,111612913737874),(145,27808651428791457931272211),(154,12483526811),(155,1076465869292830766),(176,292181355543848785120500170783),(203,29922832695026112912244742),(204,873790146729820294),(205,873792345753075846),(206,873796743799586950),(207,124804368777350),(208,14905419600110310195234),(209,873793445264703622),(210,873797843311214726),(217,107214464712872),(223,10847144907794660253702),(224,10847144912192706764806),(226,12214837311),(235,819750800968704134),(236,8486326532155951661190),(237,1035927981128999046),(241,7301964598591474057116801623982150),(257,10994736874783114616842),(258,10994736881380184383498),(269,837765199746654346),(270,1053937981860438154),(271,1053944578930204810),(272,1053944579064422538),(301,75264561364440984687468574),(321,1427417853996285946437898680736810225338122274),(333,105564995960976),(334,516155),(337,562982392705753130),(340,16616688732438838669006218255830958086),(344,11289920813158069854226),(345,11289920815357093109778),(355,837769598330101906),(356,8929070911221921120426),(357,1089973376486105234),(363,4612100385331395076128),(370,6899906541816393212043),(376,4353683833214512390166),(385,1040432131183337622),(388,1116976274834137143),(390,16617053857904990317674203731435069449),(394,8781708649256684437691),(398,2434136757675242939008448914014232),(415,4722659249284574347289),(439,563014830916116539),(443,8412710708042062643357),(444,576525629798178863),(445,486447589735653418),(468,14794739153262386675778),(476,1071985919300223182),(481,4612194984015260254237),(487,12027736546106405347334),(489,71939277558301698372518023),(490,113258288562238),(492,113263121064070),(493,4665506392969185958954794556178566),(494,126457663250566),(505,16711819465),(509,977373487780929670),(517,12175256455500821782538),(518,12175328513094859710474),(519,12175328519691929477130),(521,8966153550553756868782),(523,128656686547147),(524,113263389532298),(525,71939720343209862184943754),(526,128656686538890),(533,1071985919098724522),(544,3948067152569081397327),(552,936862535504150670),(553,563013732679901244),(567,8412670175645416308881),(568,1026937277300465858),(569,1058448728514674830),(581,14228807826),(589,14564352151),(591,959382731724595378),(594,1071957328373563527),(595,842270998262898835),(603,113813010899089),(619,414381199336292426),(637,4243161012903637934105),(639,4353827965996116467737),(657,194621209362531),(658,194621209395299),(660,810743601982406702),(661,16242229475),(662,16242262243),(674,4353823445353052389407),(676,71939794188743396533059756),(682,11031603362225638146114),(690,13282196222757367775272),(691,13282196226605859799080),(695,128108541313192),(696,136355079839911),(697,136355079848104),(703,13060808273374600577066),(704,95663820357678),(705,3468402267056396263455),(706,133602609111123),(720,73450951463264431780536494),(722,15906717868),(723,15906472108),(738,316950433232094832885995364381),(741,4353954082180255375410),(743,4722875449008145686545),(755,1071985919098454186),(756,13724918087124272185396),(757,13724936103172250435636),(760,1076488417939357864),(762,134706416484532),(763,136355885252788),(775,38690090871222505986252825),(776,614074783519930132753711300638),(777,9150422813659485626426),(785,75264192533103265773797458),(788,1010189298486272970121208676377),(789,16617195862012035674647215093927985158),(795,3505174140969902538784),(798,851278197516918814),(806,589330189051575192122328989834),(808,14905550244087023403072),(809,14351864145614343323654),(810,1053948427355119754),(811,14499438098204019736582),(812,14315123789751604543522),(813,2312442300355490579888528234397714),(814,15089733908562725388294),(815,15089887040847405711394),(816,14499591230488700059682),(817,14647165183078376472610),(818,14794739135668052885538),(819,14499591248083033849922),(820,14757976291497346990144),(821,8228094636420488282251),(822,3186983),(825,1115162494804906071278595680189183790239850502),(826,3186995),(828,3350835),(832,80273610948638),(833,2028466291749516060052333485178886),(834,3187043),(835,14647165200672710262850),(836,3318087),(837,14942313105852063088706),(838,15052993570294320398402),(839,3318091),(841,3318097),(846,3318109),(848,1035908187906162790),(849,1089951383434608754),(850,80273610948720),(854,163355144506873211455386449088440653365314),(856,702641815480746012),(859,9150675030637351862389),(860,1053922586415644778),(861,125903880405126),(862,15705358563),(863,16040878255),(867,4612167936026263920666),(900,414381198463688735),(918,67103057766501668680491147),(937,1035923583082487945),(939,102816552321087),(941,837749804301860922),(943,864771402066083904),(945,102816619511955),(947,927821796849270862),(949,98967590600790),(951,80273610948698),(952,396364600662482975),(954,1071970524526592160),(955,3210093800230588915719),(957,134156727894228),(959,8781650092566124257351),(961,1026919683100868776),(963,98967590600828),(965,136355684065397),(1028,4612194984015730270287),(1073,85772309971079),(1091,1022385842474016842),(1092,864786795631353905),(1093,1026942225639678146),(1094,8781650092016033931406),(1095,4464621029227030569039),(1096,2287612463763440263185),(1097,544983389170819097),(1098,1094503917638443206),(1099,1103515514603757734),(1100,1103452285839442012),(1101,3948026620722459328591),(1102,74962182506742967994745030),(1103,100617059221639),(1104,100617059246215),(1105,1094478076094898346),(1106,508942495779250208),(1107,702623118883528763),(1108,136355079921832),(1109,12886392895),(1110,15436030071),(1111,16644882551),(1112,71938207552556635428085929),(1113,136351656632407),(1114,16644489335),(1115,761200153763561526),(1116,3947882487389555646478),(1117,6862972480582209224718),(1118,8965991420966902775942),(1119,282280554095039643588122443794),(1120,109962371203209),(1121,38690090871220856651710520),(1122,1062978716488294539),(1123,38690238206454625577926688),(1124,8781695141208057634991),(1125,4722659249833994616863),(1126,999913479975731353),(1127,80273610948694),(1128,4722659249834732945440),(1129,136902151168153),(1130,95),(1131,39549157744366023161490262293113553030),(1132,80273610948732),(1133,869296994744795292),(1134,2028448957264014187371642338213922),(1135,1687647),(1136,14899863727),(1137,136127569817955574348880391086603411529738),(1138,16644014199),(1139,35667554709024130031992854),(1140,1117005969500332110),(1141,71939498851661743459262606),(1142,105565331054656),(1143,12214788126),(1144,819735405792378934),(1145,8781442908839042203787),(1146,869298093920985248),(1147,1116998272918667321),(1148,100063880601687),(1149,1121529912374952103),(1150,783706608773414958),(1151,69823878667341090608521391),(1152,869293696008290350),(1153,14315123807345938333762),(1154,136351925067834),(1155,16643973150),(1156,119309226680439),(1157,69521647212432485109850214),(1158,37783101309046415134425105),(1159,106115422896301),(1160,133606032556210),(1161,846779546229497995),(1162,103366643826827),(1163,8781708627814328426662),(1164,1062978718233223343),(1165,1117025761380720704),(1166,133053792837696),(1167,1094504467595583658),(1168,1949903),(1169,1094503917571162290),(1170,4722929494952654995504),(1171,8154433764212744593544),(1172,10201604120),(1173,16644874359),(1174,7600563013209016549390),(1175,14161469587),(1176,126457260597382),(1177,589328375293915394503161200800),(1178,103916131229862),(1179,8412715202843986223264),(1180,3357586677581344030751),(1181,102266258841646),(1182,12483674175),(1183,113261375111214),(1184,1044962120432017583),(1185,1040432130981970062),(1186,562985691509030944),(1187,85766269542459),(1188,8929061886975671803965),(1189,8929088872837496332352),(1190,71032878431570647573921986),(1191,12886327359),(1192,130857387450534),(1193,508965587134054430),(1194,4722659247634971361311),(1195,7084081197443707306006),(1196,1089999759597133854),(1197,116560246309013),(1198,1117026313418997970),(1199,932347939015483531),(1200,216198623187427342),(1201,1035923583082487942),(1202,8781519474430888452238),(1203,16241320039),(1204,1035930179346415643),(1205,869297544702107818),(1206,2040037),(1207,102816619372691),(1208,562999986703556637),(1209,1071985917487980717),(1210,15906513068),(1211,563016481593032760),(1212,8523395675534191083655),(1213,4611978786491785805853),(1214,52592221143811799785103386),(1215,70729097265498520043225259),(1216,38690090871222504845148185),(1217,4243030393119402549274),(1218,563012083009732650),(1219,1071971074416656526),(1220,846779546565034131),(1221,4722929496602325114972),(1222,103366643761203),(1223,797171222059499534),(1224,4722929492202868924445),(1225,73450877460088965743984778),(1226,122059549286545),(1227,16616688715103144019930474951534026758),(1228,2170465435547780508135207559380998),(1229,136347294523422),(1230,9187347844050887786630),(1231,797171222059466766),(1232,851250706706759788),(1233,24181431194046605044023303),(1234,6604465837232600956950),(1235,563016481593065532),(1236,563012083009683516),(1237,1103452285839441980),(1238,71939720181062681064751242),(1239,58337533795945429371003036),(1240,9150422825756194070571),(1241,1067423488820346940),(1242,1071985919098314891),(1243,1067423488820543548),(1244,1071985919098216587),(1245,4169243409676597600270),(1246,3800308532600855977998),(1247,1071960626908471438),(1248,932341341543014542),(1249,6973445756352802979872),(1250,8633918497494601515146),(1251,70729281732942006118916126),(1252,95667175825457),(1253,79169199677487),(1254,9150449786876590481433),(1255,1949791),(1256,3948026620172099510298),(1257,563012083009585200),(1258,7084252354570109820987),(1259,614076292278830683333245534246),(1260,1026942225639629000),(1261,8191291231262544814215),(1262,864790646137094288),(1263,1121521666105114818),(1264,4612231018861204095058),(1265,4353954082179651166263),(1266,4722911480554212614192),(1267,136903694622889),(1268,133602945179814),(1269,563012083009781840),(1270,133605831188693),(1271,122060287877280),(1272,4722911480553876881456),(1273,16712106089),(1274,4169243409676329164814),(1275,1094477526070542490),(1276,869297544030929050),(1277,12953428128),(1278,71031144198915494053928990),(1279,122060556279968),(1280,869297543158308894),(1281,119310837670022),(1282,133603213631638),(1283,133605831123122),(1284,6715398548333900587023),(1285,1094498968359362743),(1286,4612095881731566354463),(1287,999920077314203793),(1288,563016481593081918),(1289,1099011915513651410),(1290,270248416054075421),(1291,999917878827925661),(1292,531486884745453630),(1293,563012083009732682),(1294,106115489833113),(1295,136905574047905),(1296,1026940025743884441),(1297,3948017612972643049501),(1298,481939042305957930),(1299,571997214079711165617330774162),(1300,134702725243050),(1301,515043509127709532471063355532),(1302,1099011914909311159),(1303,12953452605),(1304,109413689245831),(1305,12215238719),(1306,73451025250241279394693320),(1307,4612194960923368357905),(1308,508950193568473105),(1309,4722929492202801815581),(1310,3800452661534907310087),(1311,8966176068551893532811),(1312,1049465722005545138),(1313,4353949547791886106646),(1314,1121530462936334530),(1315,463919145969901590),(1316,15503966415),(1317,16712007797),(1318,100616656593031),(1319,106114214789265),(1320,1049403591276380230),(1321,8375384821547146109007),(1322,1035925232752582790),(1323,36573806464478319221088278),(1324,106115422724249),(1325,15772401871),(1326,100617260589203),(1327,1035928531555958952),(1328,544997684231815238),(1329,1022383642846748742),(1330,16712106197),(1331,1094473127419174958),(1332,73450914385104509913620614),(1333,122060086575264),(1334,1022381993579307078),(1335,83571004612638),(1336,9187577554025263325362),(1337,1925327),(1338,4612095880082298912797),(1339,544757697290793403921059741836),(1340,12953551001),(1341,15772475614),(1342,941344690761965702),(1343,8781650092566125297799),(1344,136905506881749),(1345,127005875183751),(1346,12282380423),(1347,3357586677030984171551),(1348,136904701575337),(1349,71939646596776409689555138),(1350,9187550532427431993513),(1351,1121529913046130869),(1352,8781690634858375987335),(1353,3357586677581343965215),(1354,914282406772072462),(1355,12282150963),(1356,130857655886011),(1357,128108541313191),(1358,9187568546276319854759),(1359,544999334170386520),(1360,100617260769449),(1361,4722929496600915484701),(1362,122610110701756),(1363,1121529911972389045),(1364,563014830916116542),(1365,360331405596811281),(1366,3468402267055859392541),(1367,316949224417054773988259717145),(1368,95668317397055),(1369,102266258841655),(1370,9187505488733436240066),(1371,1071953480082833547),(1372,576512435188908087),(1373,37782879889577333607358493),(1374,106115422748829),(1375,106114617516192),(1376,128108541386920),(1377,136905574105255),(1378,9187550532427431878822),(1379,4612231017211802476632),(1380,4722929496602325114940),(1381,869290396869722256),(1382,16711876725),(1383,1099011915446534354),(1384,95668317429823),(1385,1022381994384711730),(1387,914281307998511130),(1388,74962366992199753001500882),(1389,15772401839),(1390,1094504467595583690),(1391,62871706699349633019265160),(1392,2434149150677748454006948261855266),(1393,62870046276201970373058696),(1394,4612231017211802509404),(1395,1071983720075436198),(1396,819750801304248454),(1397,136355885252797),(1398,73450951463264434129584322),(1399,846779545692643467),(1400,117112015798416),(1401,1058452027854921882),(1402,133603213631654),(1403,65289816489413132611166344),(1404,3948026620171965292558),(1405,2434178864865468816020628893401122),(1406,12953550897),(1407,2150183021712667094620374800023562),(1408,1116991675178483832),(1409,71939646596776408078729384),(1410,1121523315976560841),(1411,71939646596776410427801794),(1412,9187505488733100589209),(1413,136904701575369),(1414,1121529362619465908),(1415,1090000867967975594),(1416,136903694917813),(1417,134706416484541),(1418,9187568546275514810568),(1419,119310837670039),(1420,136905506881717),(1421,8966176069101918019757),(1422,616566079210716153310124359854),(1423,1094478076094898330),(1424,1121529911972421813),(1425,106115422879917),(1426,8966153550553756844200),(1427,71032804572534009650282690),(1428,71939757254709658328088714),(1429,8781690634858308878470),(1430,1103484725191131290),(1431,797207510372941928),(1432,1121529913046376658),(1433,9187573051525080752340),(1434,1094477525197996179),(1435,806209212203679826),(1436,8781695141206782566535),(1437,1053910488633172043),(1438,136905574113449),(1439,8744621485432217526302),(1440,1117019160015781950),(1441,73449401725068866288173190),(1442,292760367212609550),(1443,517963990832963654),(1444,124806650757288),(1445,8412557571359201657000),(1446,134706416558269),(1447,9187568541327712329888),(1448,8412526040113757872262),(1449,106115422871725),(1450,8929151952371149840465),(1451,134706416525492),(1452,1121529363693248692),(1453,136904768463029),(1454,508966136889991216),(1455,797232803100287120),(1457,136355079987377),(1458,9187451396604002271292),(1459,74962366992199753001402566),(1460,116009685147786),(1461,846779546028163211),(1462,9150404751430072582169),(1463,1058448728716075162),(1464,8966189605742276329642),(1465,38689795484596856615723040),(1466,117269494144196338226946082),(1467,1026942224498704541),(1468,38688024583653881299591197),(1469,819754099772031030),(1470,842272647530389658),(1471,133605831155925),(1472,8781442908838572466311),(1473,1094503917571113162),(1474,14564352146),(1475,282280555164959807612756787240),(1476,1094478076094881962),(1477,8781708649256818393226),(1478,999920077448151185),(1479,106115020095645),(1480,1099011912359174291),(1481,7121294492848293650486),(1482,8117414157133615882380),(1483,70427603630808318149271692),(1484,128106460790951),(1485,1121529913046163637),(1486,1040428282691272873),(1487,103366643761299),(1488,1040453571927949366),(1489,4612194984015327404061),(1490,3948026620722459303962),(1491,134702456807590),(1492,486447590205251631),(1493,752135225852944398),(1494,508963937799643153),(1495,864795044317896860),(1496,873796744135131270),(1497,8966135548799832473746),(1498,1103480874954039442),(1499,508942495175229454),(1500,127005875363990),(1501,6899906538516717322270),(1502,71939609680754869359984774),(1503,38689795484595757036986400),(1504,6862837375892594237487),(1505,9187451394953929654320),(1506,1876088),(1507,1049403591276380198),(1508,517963990765748250),(1509,2914864813214439620625),(1510,3947882487940049682479),(1511,93468353880094),(1512,8781708649255543324826),(1513,1071983720074961031),(1514,8781713157805590560972),(1515,133049028092016),(1516,4464634545523806363673),(1517,564567761451555789184804585629),(1518,38688024583653881232490513),(1519,4353954082181329248306),(1520,508950193300037649),(1521,79170139185167),(1522,113259361722383),(1523,8117274542246028476477),(1524,3800452665383265624078),(1525,4722875446807444717585),(1526,71938244450550581296488618),(1527,396364601467789343),(1528,927843788289327131),(1529,102265051283483),(1530,12214788186),(1531,8658059329),(1532,136905574211810),(1533,563012083076890704),(1534,927847080649941007),(1535,6862729262563502506008),(1536,8929021365024385925136),(1537,8929034874177625145458),(1538,8412584591307564245127),(1539,564559297937638673671957897362),(1540,589330187833995492820373520522),(1541,98967590600734),(1542,837768498281513018),(1543,8412526040113757700186),(1544,414381198463721498),(1545,3948017612972643311642),(1546,589328374592853540312551121064),(1547,68915671624569631903293594),(1548,12483739711),(1549,1990885),(1550,71937986151090955817926795),(1551,37783101309053012204290077),(1552,864790096045736000),(1553,58035339234529919429312576),(1554,60150922525369571753476231),(1555,102816283992218),(1556,85772310077578),(1557,8929246549407895470222),(1558,8966189605742276296870),(1559,1035933472713662528),(1560,8966189605742343676070),(1561,14832787602),(1562,71937949244090909535092874),(1563,9003105614084372316335),(1564,4612095891077683453978),(1565,136123913954110099019494177768791812939782),(1566,15503966383),(1567,122057670385831),(1568,122057670385835),(1569,8670987641421523443850),(1570,1058473471284658342),(1571,846779545893945483),(1572,430840916846318277585086439453),(1573,34155954825249060871856145),(1574,279798327856874156190974746638),(1575,106115422920864),(1576,2028466291749516073564784185065478),(1577,8781501455634198216843),(1578,68915893003520062491336849),(1579,8781708649256550097071),(1580,14832705692),(1581,133603213631623),(1582,124801818386474),(1583,4612208498113751015484),(1584,1053911039865626654),(1585,122056528863321),(1586,8781690634856295686279),(1587,128656686153840),(1588,8781442908838773792903),(1589,68725718106141),(1590,1026937277300359313),(1591,1071953480082710663),(1592,1004399485672153223),(1593,67404772604471676373352586),(1594,134702725243019),(1595,846779546565165203),(1596,1067475718978773158),(1597,589330187723269991831885406374),(1598,8412557571358731862166),(1599,599233705528525591038956814366),(1600,140212952286151590811827214222322659819554),(1601,954879133305340103),(1602,614090199095229372318837227688),(1603,869298093920968871),(1604,71939609680742224103784590),(1605,7785350254055715438743),(1606,1094503367748239538),(1607,1071984816164249742),(1609,1089973376687440038),(1610,4722875449006535221265),(1611,8412557571358731853959),(1612,589330189235921020824535269543),(1613,58639839069350577686372486),(1614,1071986469458493483),(1615,7121262966551994310710),(1616,4612167936026263937053),(1617,900812294585450633),(1618,4611965274043233591325),(1619,7969808679346547925128),(1620,7600878243190485016591),(1621,106115020071065),(1622,106114214731921),(1623,517963990832963606),(1624,4612167953620597465117),(1625,576525629597016126),(1626,1117026313418735794),(1627,4612231017210325729309),(1628,1002761658176755697778466242579),(1629,1121530459916198055),(1630,114912791191690),(1631,103916131229846),(1632,130857656164558),(1633,1035941172315086919),(1634,12282093703),(1635,15973687457),(1636,1094498966211616915),(1637,7121285486199667286183),(1638,846779545692528779),(1639,1121530459916198038),(1640,68915413320611904489668742),(1641,9150657044280012767398),(1642,7158160950600714502278),(1643,71937838568131166416748574),(1644,106113676853264),(1645,7121168354119737008158),(1646,4280162597888548397106),(1647,9003105614086855344295),(1648,134156727894237),(1649,1121529910160433327),(1651,932341339932188702),(1652,1695919),(1653,846779546229465235),(1654,75264192537644803116122246),(1655,783706608773414975),(1656,70729281732942006387622062),(1657,74962366987671961098158249),(1658,113261912113215),(1659,11677958207),(1660,52594213549812592593592350),(1661,8929287105995609694383),(1662,73148645725923643880718366),(1663,4612203982418153299997),(1664,106115489980585),(1665,4612194984014454849553),(1666,510083889070924893639913357329),(1667,914334090999971996),(1668,102816619479187),(1669,517962341497946134),(1670,1121515067021893802),(1671,66527500754974),(1672,8596759261228663439377),(1673,4847973788791789822582344399585310),(1674,102816283967549),(1675,8928787148155472281630),(1676,4464630029828476837910),(1677,12214329374),(1678,13087424542),(1679,1121515614361501830),(1681,1103498469489172659),(1683,8781474434036232470663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577220,get4 s2577220 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577220 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b1256ac5ad0b29 0x9ac1438261010e 0x11cc2d689b896c3 0x301c07282629923) (w 0x2f3c68e874306da 0xa743998d1b056a 0x2c3c3a340e5848e 0x11945ae85970b32)) (q (w 0x2d8402e80870d8a 0x2d765e78ce70e76 0x1cd45ae8cc50d01 0x69c072835f16bb) (w 0x18f43a482c10e9e 0x2f3c14e87331a36 0x2d2c1ae8b5c81cb 0x1d3c5e7874301ca))) (q (q (w 0x346c31e87490582 0x1d1a072c29d0e66 0x250c239874519ba 0x1d2c4cd82a101ca) (w 0x1ccc68d863d0582 0x31fa072c0e1053a 0x7445a5874513fa 0x1d0c4cd80e50386)) (q (w 0xa845e780e10c76 0x346c31e82c10e96 0x2faa072c29d0e66 0x31ac4d34b5d84fa) (w 0x1d3c3a580e10e9a 0x3944a7835f0e0e 0xa74399863d0582 0x1d22072c33d1a36)))) (q (q (q (w 0x18f62f1833d18be 0x1d325b0c5e318bd 0xcd262fc0e11a1e 0x31ae14e873301ca) (w 0x228c3a5863b18fd 0xa743998d1b01ca 0x1632672cc6b0542 0x1b12673c5e7047a)) (q (w 0x3941c84d0f84fa 0x16ac232873a9a43 0x315467385c10d8a 0x1cd46728d2104d6) (w 0x14fc29586390e86 0x1ccc68d80e51146 0x317c3a48c6b053a 0x2d2c59f858c98bf))) (q (q (w 0x346c3a189fd0b5a 0x39414e8733179e 0x317c1c18c7f129e 0x14fc2958c6b0542) (w 0x394451874b0c76 0x27f614e87331a36 0x156c37485610c1d 0xc0401a80f30e7a)) (q (w 0x1d3431d863903aa 0x346c4fe874501c2 0x1d3c2738ae48c1f 0x1a0409887070e7e) (w 0x3843a683390c1e 0x14b43a3874b179e 0x1ccc68d80e51146 0x1843404ae5853a))))) (q (q (q (q (w 0x16a45e785950c1e 0x1ccc3a48ae50672 0x27f43a280e5053a 0x18ec19a82a115a6) (w 0x346c07288a30e96 0x1d2c4cd829d0e66 0x346c07280e11146 0x1a02070c29d0e66)) (q (w 0xbec17e8033018e 0xa74399805f0662 0x1d32072c0e11a36 0x1d3c3a5825b0c7a) (w 0x33cc67688fa8c1f 0x1a0410c87470c1e 0x302c0f682fd0066 0x8cc12f894f06b6))) (q (q (w 0x39414e8733066e 0x183e68d82fb01c2 0x1cec12d8a570e99 0x1cf42c485ab1416) (w 0x25bc065821d0dd2 0x72c3a2860f0022 0x8cc4a7835b1816 0xbf419b825f01ce)) (q (w 0x346c14e873305f6 0x2d7a307c0e501c2 0x253c1c8823118aa 0x1cf231ec32b04be) (w 0x16ac3a2873b1896 0x301c39787490b52 0x1b1415f8d1d056a 0x384195839118aa)))) (q (q (q (w 0xa7439987430c1e 0x33f468949fd9a36 0x1d241c981f70e9e 0x384195839104d6) (w 0x183c16089fd0e8e 0x27f614e87331a36 0x294252bcb590c41 0x256439e81f5078e)) (q (w 0x2d2c3a2873b004e 0x95c2d885b31936 0x27f44a78207042a 0xcac68e863d0602) (w 0x39430782c1057e 0xa74399863b0e86 0x2d2a0fac0e11a36 0x73c66282fb191e))) (q (q (w 0x183c4c486808c1f 0x81c0fa8d1b0e86 0xa74399894f0426 0x346a307c0e501c2) (w 0x39414e87331312 0x18ec52585c88c7b 0x158c18b86109313 0xa843a489890e9a)) (q (w 0x18f434081cf05f6 0x183c464874512b2 0x7d468d8bbb0dd2 0x14b43a582130e6a) (w 0xa74399894f042a 0x2f1c30d460f81c2 0x131c4bb46118c76 0x1d3c308874d062e)))))) (q (q (q (q (q (w 0x6d40e18c0b05c2 0x346c5dd82fb0dd2 0x1d2c10982070e6a 0x8544ac860f0656) (w 0x38414e8733129e 0x18f60e882fa8c23 0xcac39e86110e8a 0x3844a78d1b0c1e)) (q (w 0x3232307c29d0e66 0x2bd417e81d116d2 0x84c10a860f0582 0x346c14e8733129e) (w 0x29bc54f460f81c2 0x143447d46118e92 0x346c57a860f072e 0x1d34321829d0e66))) (q (q (w 0x7a40e587450c22 0x8cc1ad85e11816 0x1a0419b80f10bb6 0x316c07282fd16d2) (w 0x346c14e873315ea 0x184630781f501c2 0x39419b825b0c1d 0x96e308829d0e66)) (q (w 0xa7439980e5066d 0xe5c67c8a9e81cb 0x7a40e587450e7a 0xd6c4cd8c0b0386) (w 0x96c3a680e50466 0x38468d829d0e66 0x18443a5860f0e92 0x1952072cd1b05f6)))) (q (q (q (w 0x1d0c5a5820715e6 0x39407083310c1e 0x96e14e87331a36 0x7d43a18c0719ad) (w 0x72468e82b50c1e 0x39415f868104b6 0x184614e87331a36 0x39419583910c1d)) (q (w 0x1956070829d0e66 0x1d246258a730e75 0x384308821d0e5e 0x183c62a86c5034e) (w 0x15743a2873d0e86 0x7240fa8301006a 0x346c07282bf0d02 0x19540f8829d0e66))) (q (q (w 0x261c39d40e584b6 0x18c3a481f508ca 0x116c07080e500b6 0xf6c4e3807684b7) (w 0x7d468d845508a2 0x86400a80090c1e 0x18c14e8733041a 0x116c07080e500b6)) (q (w 0x2d2a03bc25b0d8a 0x7d617e83010396 0xa743998cdb1401 0x96c362860f0e92) (w 0x28040c380f487b7 0x1cec03b81f5030f 0x1d0c12d86c507b6 0x44004860f1a36))))) (q (q (q (q (w 0x39414e8733041a 0xcac1c8407781c2 0x346c4e382fd04b7 0xa7439982190c1e) (w 0x1ccc0c380e101ca 0x44004860f053a 0x274c3a3418781ca 0x9f403b821907b7)) (q (w 0x84c39781870d8a 0x3943a4829d0e66 0x2caa03bc74f01c2 0x161431840e18396) (w 0xf1c39d40e589b2 0x16160688746830f 0x249a307c56b14ad 0x62c1cb851703de))) (q (q (w 0x19560c583968c23 0x28b2397c5af1241 0x16642e74927965a 0xa0e32282828b9f) (w 0x5c009800d0d71 0x70c180495990b2 0x18fc2a08bea92ef 0x2e7a2a0c4651556)) (q (w 0x340cd4987840e 0x343b34989802e 0x266e41380170026 0x16024e3c29d064d) (w 0x47c38d493b9276 0x294614e88b893fb 0x2582525c5611495 0x7f42be4a6f80fe)))) (q (q (q (w 0x27f609689fc95a7 0x1bda384c4050e11 0x1c1a572c0ef01d2 0x1eca092c125025a) (w 0x2bce57286ed01d6 0x6a596c29d0499 0x343504b3f8026 0x2d6642b8013002e)) (q (w 0x25825afc0171805 0x1fc3a34bbb837a 0x22e25e3c1fd0dba 0x1fc5964bcf80fe) (w 0x111a625c1fd1807 0x6409c4c5f8a02 0x3bc1794c6b802a 0x323614e832498ff))) (q (q (w 0xe221c3c27b070d 0x169a66bc30702de 0x33ac0cc4cdb8872 0xbf401982e118ea) (w 0x2582672c2dd05f6 0x9e44aa4ced810a 0x278e24289e299f3 0x1da67ec37500ed)) (q (w 0x19e435a4d138702 0x19e616982b10bd2 0x3476302860b1081 0x348629e85390c31) (w 0x110c1e3840510d1 0x22243fa4d25888a 0x200451048899396 0x34a641c871909e2))))))) (q (q (q (q (q (q (w 0xa5a695c011058d 0x34b605980af03de 0x34be37d816f0e89 0x266c5a58ccb05f5) (w 0x209c1c88b53051a 0x70c45882fa9a63 0x19041ad835d1336 0x1f9c67a829d0f9a)) (q (w 0x22c6689879319fa 0x34ce0c682910729 0x1f9c3c988b11a61 0x1f3467e8d1319ea) (w 0xebc4ae48b1853a 0x176a67ac3a7074a 0x162410e4d318582 0xa4c1ca4d358d7e))) (q (q (w 0x31e60e88c789a6f 0x34e6121823d0165 0x92c0d381b519a5 0x247c03181f70436) (w 0x18ec29385a915ba 0xa3c3b54d3b848e 0x840e04d3d8516 0x1cf2010c24b049a)) (q (w 0x84c60e4d3f810a 0x350609788ce983b 0x8632c866d0041 0x182468e85271075) (w 0x17e429388409a87 0x25e26a2c843115e 0x4b441a408b8116 0x352610b82649a8f)))) (q (q (q (w 0x1cf26a5cbd31655 0x2a4a6a6c835025a 0x2a4e41a8343053a 0x18fa6a7c1290ca5) (w 0x134c30e4d51853a 0x55c69481109aa7 0x2b126aac13b02fe 0x16b42938d57838e)) (q (w 0x356e14e83889ab3 0x1fa26aec3430c92 0x1f3c0fb873d1526 0x357e4c2883e9527) (w 0x192456d84f51aa1 0x26da6b0c83d0fd2 0x350c5fc858d0bc2 0x19243d98d61116a))) (q (q (w 0x20f42d687e90686 0xa7449c8834936f 0x210415583431273 0x146a6b0c7b30fd2) (w 0x1cf26b1c50308ea 0x26de4db8d619ac2 0x146c28b84ef18d9 0x20fa6b2c9951442)) (q (w 0x17642f0862f0b32 0x1fa41a186490d7a 0x5c451b4d678aea 0x1b546b287189ad3) (w 0x20d420285789ad7 0x26ac2cc85d90a3e 0x1cbc410883f0b32 0x1fa46b383430c92))))) (q (q (q (q (w 0x1f3c5498d61136e 0x5c40b58d6a9357 0x26de400883902ca 0x1bda175c2eb0649) (w 0x233a4dbc16f136e 0x281c2454a9380be 0x31bc5494d618bbe 0x27ca549c0c704ca)) (q (w 0x1b543b58beb0bde 0xa341488289107e 0xd9c3b549f384d6 0x1c640c283969acf) (w 0x22d44f980e509ce 0x33a4410829d0c7e 0x191c41f4d6b825a 0xe526b5cd6b1adb))) (q (q (w 0x33a40c2882113e6 0x35b414e863f116a 0x35ac19e834d0e32 0x27ce39e883511aa) (w 0x2e720bec17d072d 0x27cc3e74c7b98f6 0xb841b549ab9356 0xa34144876a93e7)) (q (w 0x18fa6b5c17d1956 0xa7446a8d6d9ada 0x35be3e787b31a3a 0xe4a6b3c3651acd) (w 0x26ac6b74d71830a 0x35be3238d509357 0x24e26b9c34d0785 0x1fa41a189ab0542)))) (q (q (q (w 0x146a6bac73d0f9e 0x11b45104d7798da 0x35ee14e8ca49af3 0x24e26bec181072d) (w 0x1f3c0c28393067a 0x1cf46ba89ab0542 0x24e465287189273 0x26ac15087cf053a)) (q (w 0xa41fd49398e7a 0xa616f8111021a 0xfee45a89090c39 0x17aa4d5c4710a29) (w 0x24e442244918922 0x24e6636851c8bd7 0x31b24c1c29d1305 0x329628b85190996))) (q (q (w 0xe226bac28711a1 0x235431f42eb85d6 0x22d46c0c29d1aff 0x1f3c421883f0c96) (w 0x361613d89449b07 0x20fa6c3c0851689 0x26dc1c44d899b0a 0x22d447b836f09ea)) (q (w 0x1fa41a18649053a 0x101456944f58e7a 0x362e41e8ad38b32 0x31b41de84f10a39) (w 0x2fe431085ed0ad2 0x134c40088391a86 0x1ecc304883b1a3a 0x20841b7883f1b16)))))) (q (q (q (q (q (w 0x1b5438c8503106a 0x5c40b589b70dee 0x1fa46c4816502de 0x1e5442284f50e7a) (w 0x13d646a85eb0f9e 0x151c2a583e30acd 0xc8e14e832287c7 0x196419481271a9d)) (q (w 0xa740dd82ef036e 0x47c4c142ef84a2 0x277a2b3c34d0a97 0x35b26a7cd63132a) (w 0xd1c1774d6d853a 0xbbe14e89c70696 0x115428c842913bd 0x16bc0c684751ac6))) (q (q (w 0x1fc41086d50a06 0x20ec1778079010a 0x20dc3ff8d6d0c12 0x1ecc40087691072) (w 0xbbe46a873d1a8e 0xd1e3e78d6d1089 0x277c1de85691639 0x2fe42d485ed0856)) (q (w 0x20e43048d431076 0xd1a1a5c7b31002 0x7f441e834b11aa 0x1e546c182ef03ee) (w 0x1f3c2f584f5108a 0xd346b8871885df 0xa746a38325067a 0x1ecc42082ab108a)))) (q (q (q (w 0x13d43e782ef0e7a 0x11c44ef851a85df 0x277a1a3c4ef09e2 0xd2e28c851b09e2) (w 0x12462e484910b99 0x2e3227acaf30e79 0x2fac36a45eb831a 0x3114296855a963b)) (q (w 0x351e03f89ba971b 0x18ba6b6c5271655 0x8f42c84a4b9496 0x36143ca4d838462) (w 0xa744b3863e9b17 0x2adc6378bb09b1b 0x363e0e88bb905f6 0x2a726c8cd8d1075))) (q (q (w 0x31ca6c9cac305ba 0x17e44204c73956e 0x365e14e8b409b2b 0x13562b484d50c41) (w 0x318e4d38c63153d 0x1fa43e7836f1089 0x9ac6c7436f915e 0x20041b78d99928a)) (q (w 0xbbc3f487cf108a 0x21121b7c795139e 0x36263f487cf1b12 0x2a542c8436f86de) (w 0x9942cb85b700f2 0x1dac2f0820b0c5e 0x338c63981c31976 0xd0c324880104d6))))) (q (q (q (q (w 0x20fc17786430f9e 0x21145398821128a 0xdbe1b787e90f9e 0x20ea2dbc6491b19) (w 0x20041b785b71b32 0xbbc3f487cf108a 0x36243ca436f939e 0xb3c5c3436f86de)) (q (w 0xa74193832503f6 0x25141c481e509ba 0xb9c14e88370b86 0x1f3c1a1864905de) (w 0x36646c841fb907a 0x1924177880103f6 0x2084202897d0f9e 0x190c2818d4d106a))) (q (q (w 0x1f3c4228343053a 0x273c1b7883d0fd2 0xc960e18c9283f7 0xc9e41f827b0c6d) (w 0xdbe3e786491b2d 0x19242d88bbf0f29 0x20fc1b787cf0686 0x1e521b7c7e903f6)) (q (w 0xdbc46f85b3064e 0x1fa43e7834303f6 0x285c6364327908a 0x60c4ca834b13be) (w 0x1c644a282870daa 0x16b441e85991476 0x190440088390b66 0x145a1b7c83f0c92)))) (q (q (q (w 0xdbc6c545b793be 0x21140fd8835107e 0x7ee19387e90f9e 0x3292193c543049d) (w 0x20c5a2436f8312 0x237e4db873c8c6f 0x96417e8109015d 0x3740af893505b2)) (q (w 0x334467497d9a7a 0x42c04382fd1aaa 0x2dc059803f0212 0x1474510807312fa) (w 0x329a4bec8011072 0x55a4e7cd3d0156 0x45c05380a91526 0x37c4e780a78222))) (q (q (w 0x20e44be850b18da 0x1c640b282ef1002 0x1bdc0b886d502d6 0x7ec321873d02de) (w 0x3741b449cf8fd2 0x1740ab815b1b06 0x285e662809700b2 0x2bc11c810b02bd)) (q (w 0x355250bca171a5a 0x424085809700b2 0x285c05b80b3007e 0x285e28e8a2100e6) (w 0x22a44578d451515 0x37c08b804307aa 0x285c285847918da 0x273c3ca8ad3107a)))))))) (q (q (q (q (q (q (q (w 0xbbc14e88011072 0x1f3c422864f02ca 0x20fc2818821106a 0x5c436a816b0e32) (w 0x190c39e816f0dee 0x2f521eac7e903f6 0x324c41e8a9b0a9a 0x17b42f985970b32)) (q (w 0x2f0c23c847718da 0x134c28e8d530c42 0xbbc400883907aa 0x20fc281884502ca) (w 0x5bc37b81710daa 0x1fa40fd86430e7a 0x31b406f80a687ab 0x9ec3ca897d0a16))) (q (q (w 0x200441c83d504d6 0x1c6441f816505de 0x1bdc0b886d502d6 0x7ec321873d02de) (w 0xa0c42140a78fd2 0xa743b488370ffe 0x360a141c8450686 0x2dc05783d580ba)) (q (w 0x3cc3b5883d119e 0x15b42cc80db029e 0x18845e18117022a 0x20fc3e788450506) (w 0x329c1ef850709be 0x13c427783bd008a 0x5c436a88011072 0x5bc37b80a70a0a)))) (q (q (q (w 0x190c39e816b0e32 0xbbc0fd81650fd2 0xf7e0a781168507 0x114141826b016e) (w 0x141c27784f1077a 0x1b5437b80a70a0a 0x5ac0b8816f0e32 0x200441c86430e7a)) (q (w 0x29e0fd81650fd2 0x237a141c16b0e79 0x7ec3f480a70c82 0x6a401482f8814f) (w 0xa546b3402985b2 0x7ee0538393072e 0x20de2fe86031101 0x22a61b0836316f5))) (q (q (w 0x237e00781cf18e5 0x305a4bec21315dd 0x8cc1b649cf8262 0xce250bc3370676) (w 0x2caa549c241046e 0xe7425f4a9583a2 0x9e44654aef8732 0x270604789c0968b)) (q (w 0x2e1e19c805502b9 0x16425dfc5270855 0x180c3e045918b46 0x33c5c24ca58c16) (w 0x174c2ea8bf899c7 0x151630585448bab 0x9a22c8c20f0b21 0x6b414c4d458122))))) (q (q (q (q (w 0xdfc3e24d4d8352 0x27e268dc1c51a36 0x4a4fccb230462 0x180c2e54c7598ea) (w 0x36262b5855c9aab 0x18726c5c4a91a45 0x181c3dd4d8d969a 0xa2c1324d918c16)) (q (w 0x32a43984d97840e 0xc245b686ec9953 0xc244e686f096db 0x2bcc07686e88613) (w 0xa3c0e18266939b 0x6cc00989889b33 0x5c00981329313 0x162c1d18b269b37))) (q (q (w 0x36760f48b02964f 0x2d7a4bfc97f0669 0x9e431b4b5f90c2 0x367e0cc82fa8c6f) (w 0x256a6d0c00d0026 0xd5c43f495b895a 0x4844274da38e46 0xcea6d3c7231b4b)) (q (w 0x269a6cdc9891b36 0xa846464da986ae 0x36b630187249b57 0x1b726d7c2cf0639) (w 0x72c57a4db1880a 0xe9c1d085569b67 0x36de0cf8d609b6b 0x36ee1608db998b6)))) (q (q (q (w 0x36ea6a0c1311a81 0x218a6dec12f0262 0x1e0c6cd48638012 0xce411a81549b37) (w 0xd8c6234dbf86c6 0x3400b8b3e988f 0x370616e8782967f 0x45a6e1c1f114ad)) (q (w 0x2c09c4dc592b6 0x1cc0ab4dc78012 0x372e02481169b93 0x312a6e6c045016d) (w 0x1e0c6d0427984f2 0x373e0ce8d9e9b43 0x21da6e8c1eb0601 0xbb467649b19362))) (q (q (w 0x20ca176c375071a 0xe6c62f4dd38686 0x2a140cd4dd58732 0x2aa26ebc335122a) (w 0x3c46b04aa986ea 0x149c0704dd985fa 0x348c30e40e18c82 0x37760da8b2a9bb7)) (q (w 0x2e2a6a5c6411a95 0x36544214b8b8c82 0x643504837906e 0x180c6594d95802a) (w 0x20ac2cc882c9bbf 0x378e170861c9bc3 0x1eca47cc8f91089 0x37966c8883b0c12)))))) (q (q (q (q (q (w 0x4c00680170d61 0x20ec301886c8d63 0x36b438c4de792ce 0x37a61b9838a9b5b) (w 0x37ae3a685fb0e89 0x133626680df0221 0x4c00680170d49 0x216c40988dc9bdb)) (q (w 0x34468b48dd8ef2 0x1d4e0f587529a2f 0x37be1b4823f02ad 0x19042c682330a91) (w 0x37c621583bc8a93 0x16326e8cdd10229 0x33c19b4df38482 0x186a6fac5df1ac2))) (q (q (w 0x269419a4df78bde 0x37ee1d88b669bf3 0x186a6feccaf0fd5 0x7f45434dff8ba2) (w 0x38061188988950f 0x380e3a586050e61 0x1efa702cbe5049d 0x1ef436584051472)) (q (w 0xcf44c783909c0f 0x101451c4e09938e 0x1e0c00b8d609c17 0x383e0fe8a149c1b) (w 0x384642885ff0f69 0x3582687cd0f0e91 0xb842ec4e138f06 0x22e44154e1585b2)))) (q (q (q (w 0x7f443948b98f9a 0x274c36f4e178fb6 0x221270cc6dd0dca 0x368270dc7c50bfe) (w 0x18fa6d0c1b3002e 0x2143994e1d906e 0x2f043ed4e1f8f9a 0x388630088689783)) (q (w 0x388e416827d0da5 0x38963d485ff0fbd 0x2d2432083b91b35 0x2e2c1dc89889c4f) (w 0xe4a1dccb490c82 0x17f44184e2986ba 0x2a1407881989c57 0x1b0a716c2fd05f6))) (q (q (w 0x2fcc13e86cd023e 0x38c60da8e049c5f 0x38ce1ad835d1c4d 0x1ccc38381250d8d) (w 0x1d3c71ac73f0e8e 0x38e61ae8d369c6f 0x38ee3df85ff10f9 0x384e00b8b491c25)) (q (w 0xbf2607c017181d 0x21746f64e3d9852 0x21264248c0e9bdb 0x2b7236cc6d9167d) (w 0x1daa59fcb71046e 0xa546be4c0f8bfa 0x7c457a8a569afb 0x208271fc1a903d2))))) (q (q (q (q (w 0x181c4254e2b9c56 0x181c4384e41906a 0x21442fe88349c87 0x1c9c2fe87189c8b) (w 0x20fc2fe887c9c8f 0x392e49a8c929c93 0x5540ad84ab01c5 0x225e44b8b3c8957)) (q (w 0x1fe43f881cb151a 0x190448e85fd0c0e 0xbf40ea80f49c9b 0x1e0a727ca5f05f6) (w 0x60469b4e51978a 0x394e689863e9a6f 0x2cd450585891325 0x3d4008892f018e))) (q (q (w 0xb0462d864305fa 0x264e27d88528b13 0x7ea72ac35d1635 0x153c31041fb8302) (w 0x34de1b38d369caf 0x6041c9836519a1 0x17ec43641819a6e 0x18044404cd18bf2)) (q (w 0x267e4cf83909cb3 0x396e3f081fd10f1 0x33466688e5910dd 0x2c32678c2b519e1) (w 0x295c2b783b307f2 0x21f2586ca5f056a 0x21aa72cc87b0bf2 0x20fa72ec87b0c02)))) (q (q (q (w 0x388443a4b1d963a 0x297c0f483909c43 0xb741654e5f85f6 0x21cc5e786de9cc3) (w 0x37b2731cd130fb6 0x1c8a732ccab06ce 0x367a733cbf30d8e 0xd9c1c94e69802e)) (q (w 0x39b617083909cd7 0x8e44f94e6f9a9a 0x297a4f9c3970726 0x2f5c5ef4e7185b2) (w 0x32d2739c87b10e6 0x2bd43218cf10aa6 0x156273aca7b0582 0x1ac273bc1cb03e2))) (q (q (w 0xd6c1c846b18e3a 0x2c8c1078ce69cf3 0x39f6301873c9cf7 0x39fe43486071079) (w 0x20fa740c5fd1079 0x1c62741c86b0c0e 0x186a742c71f0c0e 0x122743ca571cde)) (q (w 0x2142024c1151ba2 0x221439388810b8a 0x20c41848818fbe 0x7cc0254dd18dc6) (w 0x22c628188b08097 0x299a66dc24319b5 0x91c4444a679a26 0x350e3058d429113))))))) (q (q (q (q (q (q (w 0x27325b8c5a916e1 0x4c462349cd85ce 0x2cfe2d48b3e988f 0xca20fdc1fb014d) (w 0xa7453a4329853a 0x242e42b890a94eb 0x2fa2464c5b11191 0x140c2f544fd89fa)) (q (w 0x2fa629e8c748bd7 0x237a63ac5b31a89 0x16a451a48df8c82 0x33ae0648cea946b) (w 0x260263fc60b18fd 0x6a430749818bfa 0x249e15a89268c1f 0x363a1b8c37119ad))) (q (q (w 0x192c4f24cd78b62 0x31ce3208c7293cb 0x3262298c53115c1 0x5ec6b24ae18d7e) (w 0xdf61be89bc9933 0x33e24dec1711689 0x38bc6874b4582e2 0x13de27b8d2499f3)) (q (w 0xaa21a3c503068d 0x140431f42a9832a 0x18562fd86148a03 0x2a722e2c29d0b89) (w 0x6a46794a9d92da 0x34964b68d9299e7 0x34a6a2c5fb1ce5 0x5cc33940d3853a)))) (q (q (q (w 0x31fe1bf8c7e8ce7 0x2f325d2c4f91749 0x182c4f14bcd853a 0x2a1e14e8a8693c7) (w 0x15026b2c3810a01 0x14ec3c144f989f2 0x15064b5858d066a 0x25ae43e8d4510d5)) (q (w 0x21f441f8bd71301 0x8dc4c44bd78dfe 0x363e29086a09a8b 0x374404185fd0da9) (w 0x3a0443b4d939c56 0x1b542fe86e29ba3 0x303e6078b009c5f 0x20fc739c27d14a1))) (q (q (w 0x39cc43b4e89907a 0x38bc74485fd10fa 0x13fa6c9c9051b26 0x3a263a787051986) (w 0x1d12745c8371ca5 0x9f46814187830e 0x1cbc43e88311d1b 0x3a3e53d85fd10ee)) (q (w 0x1cbc41f8e8d1041 0x22bc4728a7b107a 0x22bc4728e2f1d1e 0x2f82747c18d1ca6) (w 0x20c27e4be1878e 0x3a4e1a68a149d23 0x1d2a74ac3a50bad 0x21ea74bc73d0c06))))) (q (q (q (q (w 0x220c37088750b9e 0x173c41f4e998c06 0x3a6442286d5107a 0x6341238e870ac2) (w 0x379c53d8e531d1e 0x292c2dd45cf9ca6 0x1d1c3a48d0f0b32 0x181c1a6874514f6)) (q (w 0x1cf43a787070e66 0x292e12388d30b12 0x1f5c739c07f1ce5 0x39cc3e74e878db6) (w 0x3a0c74386070daa 0x33144bc4e739cfe 0x116c23280f51172 0xbec18089d30586))) (q (q (w 0x1b3403f8961036a 0x162468987d90fc2 0x3a4c3614e87848e 0x3a660fe8a5100fe) (w 0x3a6e0da8dab05f5 0x47c1a6807f12c2 0x3a6674c87210dba 0x3a643728c4b10f1)) (q (w 0x91c2c48e631d0e 0x385c13e86dc9cc7 0xcf44e38e8783fa 0x9ac67c8bc10722) (w 0x39cc12385891cc6 0x33b2731c2470b12 0x20a41a6827d1d36 0x21c436d87d712d2)))) (q (q (q (w 0xc9c5ae49698c0e 0x1b5441d882104fa 0x3a0c7428be512d2 0x292c7318a7b14b6) (w 0x394c689818d030a 0x3a3c46985cf0b12 0x16644f24327848e 0x25a64e987d88b9f)) (q (w 0x32da525c6130f9d 0x139c3874e63869a 0xd6c5804e738fa2 0xd6c5af4e8386ba) (w 0x288428d4e8f86ba 0x340098e689d33 0xd6c71f81b31ca2 0x38fe11c896d0c1a))) (q (q (w 0x602734c1a91b85 0xdac649800d002e 0x1dd404b80ae8303 0x29146368a0f086e) (w 0x25b472780190022 0x1324469861b0096 0x153c0ea85510c3a 0xb8449a8a5f0c36)) (q (w 0x91c565818105b2 0xe4c71f823912da 0x3a2c19383971cd2 0x6061e3884a8097) (w 0x22ba507c46509f9 0xc9c1c94a458e5e 0x39d673a84129c9f 0x190a4d4c9a90fb1)))))) (q (q (q (q (q (w 0x29246c94e8b99be 0x24d26c9c8af149e 0x303c15c82e11d16 0xc9c72988af1b26) (w 0x12c7278e750472 0x2bbc3ff404b848e 0x29ec4578e5295df 0x230c3eb404b8096)) (q (w 0x12c1cb4c0f8c26 0x9042f3404b864e 0x5c0cc8b2a864f 0x2d240d9800d0026) (w 0xd42ad879c9b27 0xafc15080f519ba 0x178c17d83011562 0x160449d87a50f3e))) (q (q (w 0x24040f481f10f46 0x393e29681a9051a 0x1e943cf8b610f4d 0x394e3d187a10b02) (w 0x3241308cc501e9 0x70c17d83010656 0x19540c2836b1ca6 0xe4419e81a70352)) (q (w 0x1e72727c04b1c9e 0x2ac453d86eb17b2 0x16043d287950bc6 0xa3448087a30f42) (w 0x394e72781a90096 0x1e9c3858cb70f2d 0x16b448b4e8b8f46 0x178c5574e9b8386)))) (q (q (q (w 0x1e9c3ca879d0dd6 0x3a6c3d187a10f4a 0x12c32a818506d6 0x393c0d381a9106e) (w 0x393c53d8e530722 0x393e15f819c955f 0x1e2c4308cdd10ad 0x2d2c42c82a11696)) (q (w 0x7442d88cd28f17 0x16b410a854090b3 0x33766a887de8a83 0x16b410a8a9917d9) (w 0x178e2f18bd89ca7 0x1e9c3ca879d0dd6 0x2f663d187a10f4a 0x84c09980c705f1))) (q (q (w 0x1e2c19a833704a6 0x12c5ec839116a6 0x62c0c28aaf1c3a 0x1f6c2e787d68f17) (w 0x2f666a887d90fc2 0x1f6c3eb8613158d 0x184e3e787e10fba 0x337441b8afd17b1)) (q (w 0x1e4a3c5c8370f16 0x3ac73d85ab148e 0x1e543ce86eb0532 0x15065a985408f3b) (w 0x1e5437584c70f39 0x1e9403b83910a82 0x1f5a2a0c5410b02 0x1f843ee87db0bc6))))) (q (q (q (q (w 0x178e3ef86ef0f9e 0x178e2f188371aa1 0x12c295878b0a82 0x15060c6818b155e) (w 0x1e9c3648a491a09 0x1e841c8826b0f3e 0x150453d852d10b2 0x1506557804b031a)) (q (w 0x16b41ae82150bcd 0x1e1c5648dec8f17 0xd6c1ae89590d6e 0x3544309479d867a) (w 0x3372309c8370f3a 0x184e41b86131d06 0xd6c1ae878b0a51 0x1c8c67f884e8f3b))) (q (q (w 0x178a523c83f0e92 0x178e29586130f3a 0x24ec1ad835d0a51 0x16c44a88cd68a53) (w 0x178c294861383a2 0x2abc2a0838f0316 0x3a2442245418096 0x14dc47f83928f3b)) (q (w 0x1632557c28d10b2 0x3a2c3d24afd8b5a 0x15041c9833d0096 0x1e2c2e7895897b3) (w 0x37b4135852b1216 0x30f411c835b051a 0x24045ec828d1d06 0x1504025839306b6)))) (q (q (q (w 0x15041cb8541157a 0xe4c14685e28b9f 0x173c025893b155e 0x2b1c3ed45e38a82) (w 0x1e2e6a887e10fba 0x29f628d8a7d022d 0x13043c58d510fad 0xb7c01480f314fa)) (q (w 0xa24148828d06d6 0x318c5af40298726 0x3994480890b0d6e 0xa3441b802906ca) (w 0x173c49d8aaf0512 0x178c1c9833d0096 0x35445ff40298a82 0xb9c2f180f90052))) (q (q (w 0xe5c2e788370706 0x2ac42c440298a82 0x150473a83968a83 0x332c57a45418b02) (w 0xb042a086bf196a 0x30fc17d45418c86 0x2d0414e8c0d0572 0x150449d8289051a)) (q (w 0x24ec61e804b0052 0x162602580290a82 0x1f7c3e78c0f0fb5 0xe422e7c8af053a) (w 0x23843e645898b12 0x119c2f2868c8bc7 0x197c2dc8a9f08d2 0x1d643e487d30446))))))))) (q (q (q (q (q (q (q (q (w 0x158c56d87d90b32 0xbf464585dc8bcb 0xdac17082b9126a 0x1b3418883190bca) (w 0x292c0c2818d0b9e 0x1f843ed87d70dde 0x2b6c35e829d0fbe 0xa402585411276)) (q (w 0x11a434543118b12 0x22bc188863e8633 0x150449d8c3d0316 0x24da188c0290096) (w 0xc4449d829d0faa 0x18fc02580290a82 0xd9c47a4469915e 0xe5455b8c088b13))) (q (q (w 0x173e55781d10b62 0x24ec56d831108d2 0xa6014804b0a82 0x12e435827d0db5) (w 0x69c188c18506d5 0x15061b28d7088d3 0xc9218cc4670631 0xa241c843258352)) (q (w 0x382c429446786ce 0x1d3c41986e50bcb 0x35c231fc87f10f2 0x396c59646b786be) (w 0x1f7465088748f17 0x9ac5d548758e4a 0x19bc00181c091eb 0xe0ca8661117e)))) (q (q (q (w 0xc29785331751 0x94411582d103be 0x7f45288a87138e 0x24c22c41df825a) (w 0x3c1d080150746 0x14be45d87468457 0x77a45dcaa114bd 0x29f60428937853a)) (q (w 0x35ea543c08503bd 0x31c64d4a9f8542 0xcd2550c0f50032 0x2abe5a582fb04a6) (w 0x335c15f82b5180d 0x3522558c1d105f6 0x158c30a4abd810e 0x2d40a680b08c2b))) (q (q (w 0xcce1b18332829b 0x66a563c1c315e9 0x2cb619c8337057e 0x35825a0c32d05f9) (w 0xa841944ba98582 0x11662d9845897b3 0x2ffe10a82bf0675 0x1fcc3f589d10fcd)) (q (w 0x2af62d68abc93a3 0x1f9a596cb6b1659 0x3346644b6b985e 0x2a5e54b8c8c9813) (w 0x1ccc3a48a370d89 0x7542d78a90981f 0x30fe0b786f49523 0x113a631c5a50875))))) (q (q (q (q (w 0x11ea645c3a10746 0x29443994ca187e6 0x1c5c51d87cc9993 0x9ec1274a3b9046) (w 0x341613d85ba99bb 0x1f3251dcde11475 0x352639d87171af6 0x18ba27ac9cd09e9)) (q (w 0x22624e6c1f71a2a 0x35c18648998b32 0x1efa081c1010206 0xc363d886cb175a) (w 0x345642e88150779 0xe9c1d280191765 0x35c62ff87bc9aa3 0x1c9a184c3090f55))) (q (q (w 0x1b1e43b88850d8e 0x3876325864510fd 0x1fea20bc429082d 0x1c443f587f31ae6) (w 0x4945d24d738fea 0x1914323887c9ccb 0x5c40b586c29ceb 0x28ec323882c9cf7)) (q (w 0x1cfc659873a9477 0x160e46a85829d13 0x231a745c0810dc9 0x5ac38d48c7853a) (w 0x59c39a4e9d8e7e 0x1b9a74fc7110de2 0x235455646e782de 0x28ee51d8832955b)))) (q (q (q (w 0x21da6b7c8d51add 0x5bc3f24d719ae2 0x226e44d87469d43 0x2dda6c3c1fd1b0d) (w 0x19243fa4ea39616 0x31843a44ea58c8e 0x3a9e0c2834a98c3 0x3aa643586090f7d)) (q (w 0x2212755c9e7072d 0x5ac3734e1d9c3a 0x17ee2fd886a8dcf 0x2c0a26cc8d509b1) (w 0x3ab629b81ab0a72 0x226e46a85831135 0x356a2fdc5fb10f9 0x192c41643418682))) (q (q (w 0x192c4394d5b9062 0x192c3a44eaf90ee 0x29843a24eb18e9a 0x229e45387f494c3) (w 0x1b3a759cba51021 0x1c1a75ac8891a06 0x3a7c37386e902ea 0x3ade5d187489d3f)) (q (w 0x3ae65f288890499 0x38725b9c37316e5 0x32c439a4e1d9cea 0x21cc55d87489d77) (w 0x191c3164abb91aa 0x81c3c1462d8b32 0x25f45a14ebd8576 0xce475e83369687)))))) (q (q (q (q (q (w 0x3afe0e88af49d7b 0x27125c0c1d31701 0x4bc0cd4ec1917a 0x3b0e4518b1f00be) (w 0x2ff43f8837d0f55 0x3b1e097819e9d8b 0x45a764cd211d45 0x37842bd4ecb8086)) (q (w 0x3622766c8331056 0xcd26c4c5b1038e 0x2d0c45e812f0336 0x16c46ab4b4392fa) (w 0x3b1e0988ec69aaf 0x1d3c3a388090e91 0x3b4600889c49d9f 0x1fea769cc470025))) (q (q (w 0x1efa5fbcea517ee 0x2552752c86b037a 0x22245e54ed5850e 0x5ac3a14bcb8d9e) (w 0x5dc3624ed78e3a 0x1e0a0bbce7b0e0e 0x17c4514e7b851a 0x235426d4ed9963e)) (q (w 0x12f646a84bc89b7 0x12ea25fc8d5097d 0x235426e44bb91aa 0x12e646a84b889bb) (w 0x1112221c8d50885 0x2354223444591aa 0x24b646a892c888f 0x2ae2508c8d51421)))) (q (q (q (w 0x23542e24ab991aa 0x28f646a8a3c8b8b 0xde22c0c8d50b01 0x235449d437991aa) (w 0x39646a80e49277 0x2862554c8d51551 0x235457c4a1991aa 0x220646a888095f3)) (q (w 0x2bba294c8d50a51 0x23540144aef91aa 0x235646a89d08053 0x9a24bbc97718f9) (w 0xafc17b819d005a 0x349e0168d2693a3 0x314e3208c530cd5 0x117c03d807d0d05))) (q (q (w 0xf1c2028441088e 0x1f631a84fe80f7 0x1882220c2650b01 0xe9c74a4edb89a6) (w 0x3b7631a84ba9d2b 0x13d657984f50e61 0x2ab276fc2b91ca1 0x3b425e4aad89ce)) (q (w 0x3b8e23e84ba9dc3 0x3b963bd85ef1c19 0xffa773c3c7097d 0x1f5a774c031004a) (w 0x76a775c71f069a 0x3a4c3e641db805e 0x3a4e41987170e76 0x13de20284f71079))))) (q (q (q (q (w 0x12fa6c6cd8d0a29 0x29d43e74eed890a 0x29d642288350e32 0x20ea777c9150349) (w 0x3bc639e87b31776 0x1e1a779c6390499 0x305277acded0c8e 0x291a77bc39112da)) (q (w 0x13043114a478c8e 0x21e424284fb0a42 0x1c143a7884510e2 0x183c29585e710a6) (w 0x98c31a8ef703da 0x188e0c58185148e 0x188c0d6835d0591 0x166c1698c808c47))) (q (q (w 0x173425f84e5092a 0x148426c857b0b8e 0x4840ee860f10e2 0x21fc43c8787090a) (w 0x214c394874f108a 0xd6c3c2881d10ca 0x13d452386350722 0x188c0fb8215040e)) (q (w 0x220a169c18b030a 0x15ee43d84958c8e 0x20427e42d385a6 0x20bc4368b550b37) (w 0x1d2c370884110f6 0x283c040873e8c47 0x12fc24286d710db 0x21c40c68635078e)))) (q (q (q (w 0x188c3238833108a 0x62c27a85b30b62 0x1ab2640c2d3031a 0x13fc22f84630986) (w 0x20429083c7125a 0x1b7c41f886b105a 0x204c42d88730dfe 0x16b43118c810e92)) (q (w 0x18d416985b30b62 0xb4e0c5818d0c1a 0x118c25f807b109d 0x20b404083c7125a) (w 0x21cc36f883f10d6 0x18d43bc874910b6 0x382c436407b89ea 0x191c372874f10f2))) (q (q (w 0x191c419884510e2 0x6342d885ad00f6 0x2dc203dcce90316 0x21e42008cc3042a) (w 0x11947058a391556 0x1b94422883310a6 0x23ec13146ad90fe 0x21b6729821506ba)) (q (w 0x20b4496cabb109d 0x1d3a640c6470e46 0x14344368c810d5a 0xb4c674807b0c86) (w 0x366a03dc18d030a 0xb4e0c2850d1632 0x95c5cd8e510669 0x25b416986430d7e))))))) (q (q (q (q (q (q (w 0xa34144838f0c1a 0x5c32388d885a7 0xa246028ded0026 0x291c43d4017851a) (w 0xe3c19a46ad8c8e 0x30f42b7486d80f6 0x1874602c61b099e 0x21b2661c07b051a)) (q (w 0x5c66182dd1882 0x2b5200bc07b12da 0x18fa436c2151a0e 0x366c3568a29042a) (w 0x140c2868d21143e 0xa2414682d3002e 0x5e0c6818500f6 0x17042df822d0a61))) (q (q (w 0xb4e1df844480f7 0xbaa31fc6351545 0x1602175c63b0c6a 0x31061358aa399ae) (w 0x514319840100c9 0x18d409084e709b6 0x9ac13e8aa280cb 0x392c5d587a29547)) (q (w 0x20641c88cd71d1e 0x330e68e87c10c76 0x310277bc72f1bcd 0x1112620c38b16e6) (w 0xc4c03d80a107ca 0x18d476a89bd05aa 0x2eb203dc27b010a 0x1c0426986210ac2)))) (q (q (q (w 0x1df43708b5500f6 0x3bdc417887b0c1a 0x7407a407b8e96 0x7dc1808b9f0382) (w 0x252432c80210cda 0x78419e834f06a6 0x33b44658955036a 0x1ec0c481830e4a)) (q (w 0x18d43be885f02ca 0x20bc68e87c10c76 0x21ec13d874b1dee 0x12e423f840e8043) (w 0x1a342dd84c30aee 0x111c230845d0aca 0x70400083c9088a 0x196434a86af0cda))) (q (q (w 0xb5412682270cbe 0x33b4465895503c2 0x89e13d808501d6 0x8b40f082d50639) (w 0x16ec127838b071a 0x134c310856104f6 0x205c42f82270e02 0x347431d86350efa)) (q (w 0x20bc042887b0c1a 0x14fc420874b1dee 0x324c62386a2863b 0x13340da8b5f01e2) (w 0x1474636824f1622 0x134c5448b771506 0x5ac380872509aa 0x2064430831d02de))))) (q (q (q (q (w 0x21468e87c10c76 0x9ec3a58ef7105e 0x8629f802110f6 0x84370817100f5) (w 0x1872010c53f0e96 0x2514441407b974e 0xbec13582b50fba 0x16040e8881919ae)) (q (w 0x34743e0863b0042 0x2ee401a83d8863b 0xd3e5448d89099e 0x274402e8cfb1655) (w 0x8c411e89431a4e 0x2ee466b82fb1926 0x2d7c1a9c1d10b62 0x1f0440c831d069e))) (q (q (w 0x842c08ef71a3a 0xa2c5af431d8c76 0x134c5448cd700f6 0x5bc0b887010dc2) (w 0x842c081d1063a 0x34743e0863b1032 0x344430d40218e96 0xbec1358c0105ba)) (q (w 0x2ac40e88cd71926 0x1fdc31a881910c2 0x330a18ecd1d0f82 0x206404c8aa31a9a) (w 0x34743e0887b0c76 0x6d467643e58352 0xe4c1cb893504d6 0x2141f286e1031a)))) (q (q (q (w 0x1f043fb831d0f46 0x20bc43d80211a3a 0x2d7a18ec74b1dee 0x293c1c983970472) (w 0x158452b43e5831a 0xf943708aa317d6 0x206401087f7063a 0x34743e0863b0c6a)) (q (w 0x379c77b882f10f6 0xc7623f86788043 0x11121f2c021106d 0x4407a445d810a) (w 0xefc22e44cd8012 0x79e0f3853088bb 0x35fa298c5430b75 0x191c6bf454387ca))) (q (q (w 0x42457181568acb 0xdcc50c4105820a 0xdce0428c5e8213 0x19e60c48a210a39) (w 0xa2370c35716e5 0x344c6a3470191a6 0x1df66838b0e8e4b 0x12fc21e816311a9)) (q (w 0x15d439a81638c76 0x228c2954817878e 0x25dc2ca824118f2 0x10143f982151232) (w 0x206632087ef0802 0x67242fc47d1a61 0x129a48ccc75011e 0x250461744a7857e)))))) (q (q (q (q (q (w 0x3943fb4949877e 0x1fdc4a48eec937b 0x2dac40c84469433 0x314c60e81d105ee) (w 0x22ac4a7829d0f8e 0x1fac28188b10c82 0x139c65b89bc9033 0x354c19e87f90ff6)) (q (w 0x20645a58be91bae 0x84c4e787110242 0x1fbc4b788a10ebe 0xa743e386390fca) (w 0x1fac455894f0e6a 0x139c60987f2937b 0x1c443fd82150242 0x2a8407a8361094e))) (q (q (w 0x1f1c15a82fd150a 0x22ac4a78735053a 0x30824e7c7eb1162 0x12943af48199032) (w 0x273c61187631032 0x253c14e87c7137a 0x1fd2252c6411156 0x3d41708d5313ae)) (q (w 0x1f1c31d87e51bae 0x6d454282fd053a 0x18f45b587f105f6 0x1d8e281894f1156) (w 0x1af440b89271295 0x129c06382150fe6 0x18f417e87f10ec6 0x1b3c6cb8b4b1842)))) (q (q (q (w 0x1fbc25280790102 0x253c39a829d0f8e 0x1fa445886411156 0x39c50c44a58fd6) (w 0x31cc1808af503e2 0x1fa43f584a50386 0x1f1c31d87e51162 0x1296455894f053a)) (q (w 0xa3c3fa84650d9d 0x111420287f31d36 0x253c14e87c7088e 0x7c466b47639156) (w 0x20663f28c2f1292 0x1d8c03c847302c5 0x1fa424287351032 0x253c0e18af50fee))) (q (q (w 0x58e14e87c71156 0x1d7a326c64d08b1 0x84c32680911a12 0x1f9c6898137094a) (w 0x22ac4a781c302c6 0xbe23b1c29d0f8e 0x27043af82bf094e 0x22ac4a781c318ea)) (q (w 0x1d8c40cc29d0f8e 0x1d8e1df81630fce 0xafc17c80e7097d 0x121431d80910ebe) (w 0x84c4558af50fee 0x249e14e87c7129e 0xd42908b3705f1 0x193446489310fe2))))) (q (q (q (q (w 0x1d8c4938c8f0836 0x84c10a87f30a5a 0x58c3f381371032 0x1294689863b090a) (w 0x253c0e18af50fee 0x1fa414e87c71156 0x119422241638fd6 0x106e252864285f3)) (q (w 0x1c4419e8c1f0fe9 0x1fbc60b8b2d0ff6 0x84c00488ab0fca 0x12964a7829d0f8e) (w 0x4c43888ebb0ff5 0x1fac14e87c7094a 0xccc61044a582c6 0xa743e382e50262))) (q (q (w 0x98c1ea82688667 0x16b410982f71696 0x16461589b487ab 0x1fcc2d683d50676) (w 0x58c45587ef094a 0x253c14e87c70426 0x173424287e8894b 0x1fac56a87f30a42)) (q (w 0x14ac3f8863b00c2 0x129417e82a11772 0xa743e382130fee 0x1faa2e6c8ab129e) (w 0x90446287f31d76 0x2cb43fd8711175e 0x243f285cd182e 0x84c25282fd1696)))) (q (q (q (w 0x58c3f788ab129e 0x392252c29d0f8e 0x1fec3f585cd89ce 0xcf419981190e22) (w 0x129476c82c10676 0xa743e386390426 0x58e0b188ab129e 0x31c5058bff0d79)) (q (w 0x2bd43af81d116d2 0x121440b433398b6 0x310c3f487f3094b 0x1f1c0e887f10a56) (w 0x10f4455894f053a 0x157a326c7f702c6 0x12943f887638b62 0xd423987f30a5a))) (q (q (w 0x253c14e87c7005a 0x19343f48cd50fee 0xa743e387e50666 0x58e0b188ab129e) (w 0xcce0b182fd1155 0xccc160864d0601 0x22ac14e87c702c6 0x4dc20d41638fd6)) (q (w 0x66209bcd1302c6 0xc0417e81cf057e 0xcce65887ea82c7 0x106e0fb851f1449) (w 0x217a252c98b0fe9 0x25f4436464d8bc2 0x2da40bc5031886 0x1a0a40cc239047e)))))))) (q (q (q (q (q (q (q (w 0x13944e384dd0402 0x317c5d283c90782 0x80620281210102 0x1372272c40510ed) (w 0xefc27f485f880a 0x22ae214841890db 0x235a462c24f0b01 0x271a46bc013001a)) (q (w 0xc22116c22d0452 0x18c21d430996da 0x3144221492780aa 0x2aac1e483c10976) (w 0x110a498c0810c6a 0x2dac4ab49498102 0x5400c801a9297 0x145422d844292af))) (q (q (w 0x26f609684dc9317 0x10145d284df1315 0x273e67e81369317 0x35fa4ebc6071afd) (w 0x109c5ea4a1997ee 0x70c6394ad58b16 0x356c7158d7e95c7 0x155a59bc5031162)) (q (w 0x35fa1f5ca8b07d6 0x6341cb4b559162 0x2db60978d6096bf 0x26fc70a81c70025) (w 0x2e2c40b805d1922 0x140c320852716e2 0x352c6444817842a 0x20ca5cfc64119a6)))) (q (q (q (w 0x2fa66bf8baf8c8e 0x208430185031162 0x15ba5ffc503105a 0x187430d8c01899e) (w 0x140c5ff882e9827 0x307e5d7882c97ff 0xe5c5f2828d0f25 0x308e28181851afa)) (q (w 0x23ae32088eb04cd 0x1e4a615c29516bd 0x30ac6118be5135e 0xe5a4d7c5031336) (w 0x308e1468d010622 0x6d441485271589 0x22e46bf89610c0e 0x26bc611893f1c46))) (q (q (w 0x22c4320899b1856 0x140c39d8b371042 0x149c51d48b997fe 0x13241c9877b06ca) (w 0x17bc58c8a1f1826 0x2ffc59b85030352 0x28ee0c28e6a935f 0x3524150832101c9)) (q (w 0x139c39d87cd025a 0x20cc51d8e930e2e 0x140c41189af1172 0x140c4168baf17fe) (w 0x22e64eb88288643 0x22e24d7c6071b01 0x2fdc562c8211162 0x1ec2609c5030642))))) (q (q (q (q (w 0x1ff40b783711882 0x165c48f8de086e3 0x308e4e3862f03ee 0x308a5dfc641177d) (w 0x4b42f088330686 0x2ffc411873b0f9a 0x140c19087e717ee 0x374c1b84bff9826)) (q (w 0x304c5ff8d530dea 0x1f3459b88b1105a 0xc843f38bf70e76 0x140c56243218a06) (w 0xdc6281882d175e 0x1bd2552caa50c41 0x13042698caf01d6 0x37844e68ecc958b))) (q (q (w 0x3d40638ec0939b 0x316c31e82fd099a 0x2ae25d7ca350ba2 0x20cc3d88bff8c8e) (w 0x2c1c562882f175e 0x188430d84d3099e 0x20b43fe864106e2 0x1cec41088231162)) (q (w 0xdc61908b370a06 0x266c5aa8e2917ed 0xc84590850d0ad6 0x2b162818b3706e2) (w 0x7c45d7c39717ed 0x1434562856f16aa 0x3b8c59b8371099e 0x134c37a80eb0982)))) (q (q (q (w 0x140c39d8821166e 0x1ec42a68af4958b 0x2d56303860b1052 0x20b441986471399) (w 0x273429388b8939b 0x17842e888330c8e 0x22c44168ac50c3a 0xdc45aa851f166e)) (q (w 0x22e628188210642 0x122a4e6c4c91665 0x2ffc3d88a0b125e 0x273430e85ed1066) (w 0x2084458882d1172 0xdc41908b370a06 0x22c45f4882c86e3 0x20841b8882f0c06))) (q (q (w 0x29746dd43718a06 0x273c6bf482f8582 0x286252ecbf71173 0x355443d4ac59a26) (w 0x13dc2214b33907e 0x2d566f38d7e89ef 0x36841b58185157d 0xb8416c85da97d3)) (q (w 0x19041058df297ff 0x2fa63ea8be89827 0x1c3c739812115ad 0x2ffc5f4836712e6) (w 0x190423e84850fba 0x1f3c60c893d00ee 0x2b5e14e87e10fa2 0x25cc739840109ad)))))) (q (q (q (q (q (w 0x135e14e87d106ce 0x1c3c739812101c9 0x135c5f482d906ca 0x24f403b86390c82) (w 0x1f843e887cf1832 0x135e56b833d053a 0x2fa41b28cff0e1d 0x392c0e8852b1826)) (q (w 0x24f403b84d70fba 0x1f843e887cf1832 0x1ddc31544d7853a 0x100c2038971088a) (w 0x1c3c73981211822 0xa743e887d30eb2 0x2e3c606462b8102 0x16260c28589157e))) (q (q (w 0x26a2315c4650c55 0x39cc3ed833d09ae 0xa743f0893d0b12 0x34cc31586cc89af) (w 0x22c403b87e109ae 0x24f42c487cf0fb6 0x2abc1c844d7853a 0x2b8a2c4cb531a02)) (q (w 0xd7c1ad8d9b1202 0x219c40f8b530b12 0x1e9c26b8d131a36 0x1ddc341462b9a26) (w 0x3134201840712e2 0x139c23280811822 0x63438586c90242 0x1bac135816515a2)))) (q (q (q (w 0x1dc53c83910726 0x1e543cb862b1162 0x344c3a887990f42 0x2bd465b87a28807) (w 0xcf471f81e90f4a 0x1e961af870b0a52 0x195437587770ce5 0x139c36484650f4a)) (q (w 0x1c2c0ee8c2b0242 0x100c19e835f0a52 0x1e843cc878f0ea2 0x1dc68987970f2a) (w 0x18ac0e284d71162 0x70c55b80948807 0xa3461588df12ca 0x18ac0e285030c82))) (q (q (w 0x1adc26b46738806 0x6c41ad85888d6f 0x139c51189588dd7 0x1bac4248e270d62) (w 0x100c5a986730d6e 0x22c426b862b038a 0x32ca201c50300ee 0x32ca26bc96d1256)) (q (w 0x18ae6d08e13194a 0x37b4323876b09ae 0x18ac3b544d79092 0x18ae4248ded0c8e) (w 0x2a2c3bd8de71965 0xed429e83bb0a72 0x2d240d986470c56 0x1c621dacded1092))))) (q (q (q (q (w 0x100c6bf43bb9962 0x1ac61df8b8c8ce7 0x234c553892f01e9 0x1ade15c82fd150a) (w 0x214072833d133d 0x35fc456863d127e 0xae417d81b50242 0x19142a0871909ce)) (q (w 0x211421e86b71086 0x1f3c52380d281cb 0x13340b28c29066e 0x150438c8a790726) (w 0x32ec2c040d385fa 0x287c1cb826b19da 0xcf417089a71086 0x34e17d81b501a6))) (q (q (w 0xe4c7318a1f1085 0xad416c82dd0f9e 0x139c06985410e32 0x4840728841108a) (w 0x392a069c5410e32 0xe4c3b5835f03d2 0x3960c28a3b072e 0x188219bc18b13f5)) (q (w 0x1ade1808645962e 0x1daa141c2830fd1 0x2cc021805b16fa 0x329a3a8c06d016e) (w 0x20d23bbc0731442 0x1c041b888db01a6 0xbbc0b281670dee 0x191c38c87cf053a)))) (q (q (q (w 0x7ec39e883f108a 0x34c0b28c4e81a7 0x7ec527876a83f7 0x34e0b280d31c72) (w 0x28c08741fb8506 0x1daa051cc9b02aa 0x200405183611d96 0x1c6406980a702ca)) (q (w 0x372451040a383f6 0x28c04b42838a0a 0x1bdc46780db1b7e 0x7ec38c816502de) (w 0x34c05387e90e7a 0x1e662788dc88147 0x2ddc2838d3d1b99 0x20040aa815706c2))) (q (q (w 0x326c08741559072 0x1e965bb8153008a 0x1e9e33c80a9022d 0xa0c05381550f4a) (w 0x1e644db88011072 0x5bc37b88cf01b6 0x1c6406987e90e7a 0x1e9a0aac16503f6)) (q (w 0x36c3cc88391002 0x114675810e8f4b 0x29c3d28b7702a6 0x1bdc46780db0506) (w 0x5940fd871902de 0x1cf44db88011072 0x34b23d2c0d30fd2 0x5543d281570a0e))))))) (q (q (q (q (w 0x36c6df82830146 0x59441c8801119e 0x140c0fd8719014e 0x1cf40b786f7136e) (w 0x45a051c0d30fd2 0xa0c0ab8b77008a 0x1bdc0b288391002 0x7ec38c806d02de)) (q (w 0x34c3f4873d136e 0x1574461883a81b7 0xc0442188b511ee 0x130408284d31406) (w 0x16c19c81510a3a 0x7a40f881ef015e 0x374636876b0ea2 0x1b462380db01be))) (q (q (w 0x59441c88010146 0x1c640538bf7107e 0x1bdc281864103f6 0x1fa439e89b702de) (w 0x1574778405b81a6 0x134c051cb63198a 0x1e44db86410a3a 0x2dc135802f0062)) (q (w 0xfc05780890f2a 0x5bc37b80df18da 0x1c6406987e90e7a 0x59441c880103f6) (w 0x34a408a40db80b6 0x594057802d01b6 0x37c636805b007e 0x1fa439e816f0dee)))) (q (q (q (w 0x20040fd871901a6 0x53c33c40db9072 0x37c63680db00e6 0x7ec38c88391002) (w 0x1fa439e816f0dee 0xa0c08b40db81a6 0x1bdc02d803f01b6 0x200439e89b702de)) (q (w 0x34c3f481651072 0x45a02dc1fb0e32 0xfc4db81650a16 0x1fa439e816f0dee) (w 0x7ec38c805b1a82 0x43206dc0d3014e 0x19e403980af005a 0x59441c880101b6))) (q (q (w 0x1cf40b786f7007e 0x1c6402d8d410fd2 0x36e06980a703f6 0x52c087802d015d) (w 0x59406d8d290a0e 0x5bc37b803f136e 0x16c6a087e90e7a 0x34c05381fb0e32)) (w 0x1b7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2312447264809442618846977190068263),(3,14647012050793696149510),(6,1026919682631073927),(9,1026919682631073931),(11,75262753556496315634163841),(13,657604719695413264),(16,136905438978162),(20,1117014766332076160),(21,62871485144761566481203340),(35,7822338328240803946633),(36,534850550014494001255939178630),(37,1035907085977919535),(45,84672126828577),(50,36557989132875945481906695152788037661),(59,516126),(61,1121515066753458342),(62,4759656335617726603289),(69,8523395675534191108231),(81,2765616389490431744015961886609842673826521102),(83,12886425686),(104,133606435250206),(105,106112603570209),(109,81373591945249),(112,601709892007997351097684795526),(114,8929093427020900311126),(129,9135366580454382876364234625415968725275754283025),(132,64878769872943),(137,111612913737874),(145,27808651428791457931272211),(146,85768014356507),(154,12483526811),(155,12885426239),(166,62871116281940435107168392),(176,292181355543848785120500170783),(177,7158178974346683531402),(187,85771571175457),(190,106114684526745),(192,1035877398157582407),(195,1035941169831927838),(203,29922832695026112912244742),(204,873790146729820294),(205,873792345753075846),(206,873796743799586950),(207,124804368777350),(208,14905419600110310195234),(209,873793445264703622),(210,873797843311214726),(217,107214464712872),(223,10847144907794660253702),(224,10847144912192706764806),(226,12214837311),(235,819750800968704134),(236,8486326532155951661190),(237,1035927981128999055),(239,18943669410329915281890429065996001294),(241,7301964598591474057116801623982150),(243,297137347494716231541116469282),(250,8523422685585472848022),(253,79720364646429),(256,145657470238023673188372106724925753237521),(257,10994736874783114616842),(258,10994736881380184383498),(269,837765199746654346),(270,1053937981860438154),(271,1053944578930204810),(272,1053944579064422538),(275,6428487859461533646330255435318522753840658591763654794010649),(277,8781650092015563948176),(278,59927343505434),(301,869297544433631403),(316,3947895998188370518033),(333,105564995960976),(334,516155),(337,562982392705753130),(340,2028404386284037923462673126735878),(344,11289920813158069854226),(345,11289920815357093109778),(355,837769598330101906),(356,8929070911221921120426),(357,1089973376486105234),(361,109406776320014),(363,4612100385331395076128),(370,6899906541816393212043),(373,35967941480513217115717658),(374,2596443082875446996613553537155103),(375,12483739734),(376,4353683833214512390166),(380,508950193299922958),(385,1040432131183337622),(388,1116998272919207993),(390,7600878292672333750326),(392,7121294495048122335393),(394,8781708649256684437691),(396,122407908650548009959440401),(398,2434178864865136788155144104992786),(400,14966800462),(401,32989308665898),(402,1089973376687399081),(403,8781717661405217792170),(404,32438948806682),(409,58033051509449222906961949),(411,12953428121),(415,4722659249284574347289),(416,4722659249284775673885),(419,75264044981717607803781277),(421,75264044986221757186965661),(423,9187518993483259306153),(425,599232802081139155199455518893),(439,8412715217688131215505),(440,1826894),(441,355825057190502431),(443,8412710708042062643357),(444,70376663506991),(445,486447589735653418),(446,463901001410535438),(451,38689795484596856615796783),(468,14794739153262386675778),(474,589321725021153742293192794174),(476,71032620078056829302931594),(477,47152719132924158881161247),(481,4612194984015260254237),(487,12027736546106405347334),(489,71939277558301698372518023),(490,4766930814040091064588401508540555),(492,113263121064070),(493,8633639238577267539998),(494,126457663250566),(495,66801121247810366739685512),(497,891353100413998297987756130342),(498,16241320050),(501,71939646596776409890930882),(505,16711819465),(509,134152633655415),(513,14966857791),(517,12175256455500821782538),(518,12175328513094859710474),(519,12175328519691929477130),(521,8966153550553756868782),(523,128657693196491),(524,113263389532298),(525,1022411130838671439),(526,128656686538890),(533,1071985919098724522),(544,8781442906088182104110),(545,43985767317518),(546,43985767284750),(547,43435675926542),(552,936862535504150670),(553,563013732679901244),(556,8191286724913870004366),(558,896260311613825055),(563,106114617548957),(564,7121294495048122310817),(567,8412670175645416308881),(568,1026937277300465858),(569,1058448728514674830),(581,14228807826),(584,921064870356481043704182112306),(586,133049564938353),(589,14564352151),(591,959382731724595378),(594,58033162270998802308235328),(595,842273747041968275),(597,465519862336850895076083253388),(603,113813010899089),(604,396364601467912214),(605,531473140380483606),(606,531473140380385302),(607,531472590289027094),(614,10201784459),(618,136904701452441),(619,6641602578038712295486),(620,50583642456090),(621,50583642390554),(622,50033282596890),(626,9150638968849547518027),(634,12215058455),(635,8634112104443513790478),(636,2596428234849489828523950397972497),(637,4243161012903637934105),(638,463918595744325646),(639,4353827965996116467737),(640,576525628791570463),(657,194621209362531),(658,194621209395299),(660,869298643609649198),(661,16242229475),(662,16242262243),(663,8633913991687494156302),(664,38690017061723814897254439),(672,12953493661),(673,133049497829438),(674,391843957598208031),(676,71335294344913888814252206),(677,4243021385370123362333),(682,11031603362225638146114),(690,68727396507710),(691,4612203964823819771933),(695,128108541313192),(696,136355079839911),(697,136355079848104),(701,16241401970),(703,13060808273374600577066),(704,11677450286),(705,414381199000559647),(706,133606165790750),(708,8412584595706281910447),(712,8781708637711678005421),(717,3800421136337515831313),(720,73450951463264431780536494),(722,15906717868),(723,15906472108),(731,75264044986228354928099488),(738,4722929496051092512797),(741,4353954082180255375410),(742,601692661014597147454121156634),(743,614088990169261131205445017760),(746,136905506840755),(753,999901383602323514),(754,4575301495867035607057),(755,1071985919098454186),(756,13724918087124272185396),(757,120960172171409),(760,1076488417939357864),(762,134706416484532),(763,136355885252788),(765,136354877857904),(775,136905439895721),(776,999917877485445273),(777,127005875372207),(778,4722911480553876947000),(785,1089997567486460018),(788,1010189298486272970121208676377),(789,68915413320611901670547518),(790,563013732679901276),(795,355820107844632593),(798,127005875388591),(799,4612222010560893952029),(802,1121523864390131863),(806,1094477526070108243),(808,14905550244087023403072),(809,14351864145614343323654),(810,12953452697),(811,14499438098204019736582),(812,14315123789751604543522),(813,2312442300355490579888528234397714),(814,15089733908562725388294),(815,15089887040847405711394),(816,14499591230488700059682),(817,14647165183078376472610),(818,14794739135668052885538),(819,14499591248083033849922),(820,14757976291497346990144),(821,8228094636420488282251),(822,3186983),(825,122608499556470),(826,3186995),(828,68916889222287180860432529),(832,80273610948638),(833,2028466291749516060052333485178886),(834,3187043),(835,14647165200672710262850),(836,3318087),(837,14942313105852063088706),(838,15052993570294320398402),(839,3318091),(841,3318097),(846,3318109),(848,1035908187906162790),(849,1089951383434608754),(850,80273610948720),(854,133051377000573),(856,1089998668675989575),(859,9187523497083960484006),(860,1053922586415644778),(861,125903880405126),(862,15705358563),(863,16040878255),(867,74962034594961021429211162),(876,810742502202146832),(880,38690238422629056153649181),(883,702645109115854879),(885,869297544702107823),(896,999905232430506112),(900,3948017612972643278879),(914,508932599234945041),(918,67103057766501668680491147),(919,1892559),(937,126455515504777),(939,102816552321087),(941,837749804301860922),(943,864771402066083904),(945,1040455772025512102),(947,927821796849270862),(949,98967590600790),(951,80273610948698),(952,396364600662482975),(954,1071970524526592160),(955,4624869765077620587021455234015368),(957,134156727894228),(958,73148720008337135053914268),(959,8781650092566124257351),(961,1026919683100868776),(963,98967590600828),(965,70729023194730019282083854),(972,7563885732483294199953),(974,8486430099000838242392),(1028,4612194984015730270287),(1035,73450914551760239067619503),(1036,7674696810111240904840),(1047,1094477526070419594),(1051,16644980855),(1068,9150625516330956480680),(1071,481935193411280922),(1073,10470252679),(1078,7342335614476781608985),(1082,599233708037462934546846965791),(1088,74962329877993985443561534),(1091,1022385842474016842),(1092,105562780344367),(1093,1026942225639678146),(1094,8781650092016033931406),(1095,4464621029227030569039),(1096,2287612463763440263185),(1097,544983389170819097),(1098,1094503917638443206),(1099,75264598429086809742188710),(1100,9039481125597044629596),(1101,8633490607695070879803),(1102,74962182506742967994745030),(1103,100617059221639),(1104,100617059246215),(1105,1094478076094898346),(1106,508942495779250208),(1107,864776897878794299),(1108,6973711533059362496566),(1109,121509860958346),(1111,16644882551),(1113,136351656632407),(1114,16644489335),(1115,761200153763561526),(1116,12885950582),(1117,1035928531555983534),(1118,8965991420966902775942),(1119,282280554095039643588122443794),(1120,109962371203209),(1122,783660423244464142),(1123,4722929468561154310176),(1124,1044962122311065775),(1125,4722659249833994616863),(1126,999913479975731353),(1127,80273610948694),(1128,4722659249834732945440),(1129,136902151168153),(1130,8634004073577928196122),(1131,589328374629706489465985630350),(1132,80273610948732),(1133,869296994744795292),(1134,33853022344527157685223464),(1135,1004403334030155911),(1136,14899863727),(1137,136127569817955574348880391086603411529738),(1138,16644014199),(1139,35667554709024130031992854),(1140,1117005969500332110),(1141,68916999835184433292689550),(1142,105565331054656),(1143,12214788126),(1144,819735405792378934),(1145,8781442908839042203787),(1146,797228947426631694),(1148,12214829175),(1149,1121529912374952103),(1150,783706608773414958),(1151,69823878667341090608521391),(1153,14315123807345938333762),(1154,136351925067834),(1155,16643973150),(1156,119309226680439),(1157,8486371567602402451558),(1158,37783101309046415134425105),(1159,106115422896301),(1160,133606032556210),(1161,846779546229497995),(1162,103366643826827),(1163,8781708627814328426662),(1164,512565815771121345115649622159),(1165,1117025761380720704),(1166,133053792837696),(1167,1094504467595583658),(1168,1949903),(1169,1094503917571162290),(1170,4722929494952654995504),(1171,8707854109071897878667),(1172,10201604120),(1173,16644874359),(1174,1053911039798272029),(1175,14161469587),(1176,175602318527068736271817242003670432923665),(1177,589328375293915394503161200800),(1178,103916131229862),(1179,2312459644815663473045342135771150),(1180,68916889258320375925964945),(1181,12483674158),(1182,12483674175),(1184,1044962120432017583),(1185,1040432130981970062),(1186,562985691509030944),(1187,85766269542459),(1188,360331405865246737),(1189,69520835551155551428149270),(1190,71032878431570647573921986),(1191,12886327359),(1192,130857387450534),(1193,508965587134054430),(1194,4722659247634971361311),(1195,107212048482320),(1196,1053941280395296874),(1197,134702188167317),(1198,1117026313418997970),(1199,932347939015483531),(1200,216198623187427342),(1201,1035923583082487942),(1202,8781519474430888452238),(1203,16241320039),(1204,70729023199263307870978096),(1205,9150675060328057667634),(1206,2040037),(1207,102816619372691),(1208,562999986703556637),(1209,1071985917487980717),(1210,15906513068),(1211,8412557571358933221526),(1212,8523395675534191083655),(1213,4611978786491785805853),(1214,846779546028187787),(1215,8633923006042299809964),(1216,4722911482202070384665),(1217,517946946456313882),(1218,563012083009732650),(1219,846779546028318867),(1220,1026919682631098536),(1221,67103352463986954932011022),(1222,103366643761203),(1223,797171222059499534),(1224,4722929492202868924445),(1225,4575310492621466755097),(1226,122059549286545),(1227,16616688715103144019930474951534026758),(1228,2170465435547780508135207559380998),(1229,927840490828922958),(1230,9187347844050887786630),(1232,851250706706759788),(1233,24181431194046605044023303),(1234,6604465837232600956950),(1237,68916963063313269505253570),(1238,71939720181062681064751242),(1239,70375657103419),(1240,9150639005139001606187),(1241,1067423488820346940),(1242,1071985919098314891),(1243,999846400638591007),(1244,1071985919098216587),(1245,4169243409676597600270),(1246,409872651033993247),(1247,1071960626908471438),(1248,932341341543014539),(1249,6973445756352802979872),(1250,8633918497494601515146),(1251,32989308600346),(1252,95667175825457),(1253,79169199677487),(1254,1121529913516245209),(1255,1572927),(1256,4827693862928374670001550256169098),(1257,563012083009585200),(1258,7084252354570109820987),(1259,70375657103422),(1260,1026942225639629000),(1261,8191291231262544814215),(1262,864790646137094288),(1263,1121521666105114818),(1264,4612231018861204095058),(1265,4280162589091381600311),(1266,544997684567400496),(1267,136903694622889),(1268,133602945179814),(1269,563012083009781840),(1270,133605831188693),(1271,122060287877280),(1272,4722911480553876881456),(1273,1103488024061411484),(1274,4169243409676329164814),(1275,1094477526070542490),(1276,106115422855322),(1277,12953428128),(1278,85765866643483),(1279,122060556279968),(1280,869297543158308894),(1281,119310837670022),(1282,133603213631638),(1283,133605831123122),(1284,6715398548333900587023),(1285,1094498968359362743),(1286,4612095881731566354463),(1287,4169428079254035374094),(1288,68727597850686),(1289,1099011915513651410),(1290,270248416054075421),(1291,7084391996402779259034),(1292,12885868606),(1293,563012083009732682),(1294,106115489833113),(1295,136905574047905),(1296,1026940025743884441),(1298,481939042305957930),(1299,571997214079711165617330774162),(1300,134702725243050),(1301,515043509127709532471063355532),(1302,1099011914909311159),(1303,12953452605),(1304,109413689245831),(1305,12215238719),(1306,8966176093294126809288),(1307,4612194960923368357905),(1308,508950193568473105),(1309,12953428125),(1310,463914747386011655),(1311,8966176068551893532811),(1312,1049465722005545138),(1313,4353949547791886106646),(1314,16644694135),(1315,85770565034099),(1316,15503966415),(1317,1116994972370542650),(1318,100616656593031),(1319,106114214789265),(1320,481917598943272974),(1321,8375384821547146109007),(1322,1035925232752582790),(1323,136905439903924),(1324,106115422724249),(1325,15772401871),(1326,1572982),(1327,1035928531555958952),(1328,8486047271590289784862),(1329,1022383642846748742),(1330,16712106197),(1331,133602676686911),(1332,73450914385104509913620614),(1333,122060086575264),(1334,1022381993579307078),(1335,216198623187427345),(1336,9187577554025263325362),(1337,1925327),(1338,102265051070514),(1339,544757697290793403921059741836),(1340,12953551001),(1341,15772475614),(1342,2312459644815663563120083932143647),(1343,8781650092566125297799),(1344,136905506881749),(1345,127005875183751),(1346,12282380423),(1347,18943669410329915909093241120251830303),(1348,136904701575337),(1350,9187550532427431993513),(1351,1121529913046130869),(1352,1040455772629557383),(1353,130304678666394),(1354,71939609680759267473612934),(1355,824241199207899162),(1356,130857655886011),(1357,128108541313191),(1358,1121529363558727847),(1359,806213056735731741),(1360,6936818041062578905222),(1361,69822624243666292522229777),(1362,1121523865530933436),(1363,1121529911972389045),(1364,68727396114463),(1365,360331405596811281),(1366,562999986166915101),(1368,69823878671846889527632047),(1369,102266258841655),(1370,9187505488733436240066),(1371,1071953480082833547),(1372,70374583156791),(1373,8633639238028250177565),(1374,1058442681200550027),(1375,106114617516192),(1376,128108541386920),(1377,136905574105255),(1378,12885868591),(1379,1094477526070583465),(1380,4722929496602325114940),(1381,869290396869722256),(1382,16711876725),(1383,1099011915446534354),(1385,37783101309053013278023727),(1386,8781713157805590585550),(1388,74962366992199753001500882),(1389,15772401839),(1390,1094504467595583690),(1391,62871706699349633019265160),(1392,70730536080009972552138919),(1393,8228121655819296432297),(1394,83566574952471),(1395,1071983720075436198),(1396,819750801304248454),(1397,136355885252797),(1398,73450951463264434129584322),(1399,7919394838),(1400,117112015798416),(1401,100065758928919),(1402,133603213631654),(1403,65289816489413132611166344),(1404,481935193277063182),(1405,2434178864865468816020628893401122),(1406,1062978719843737770),(1407,2150183021712667094620374800023562),(1408,1116991675178483832),(1409,71939646596776408078729384),(1410,1121523315976560841),(1411,71939646596776410427801794),(1412,9187505488733100589209),(1413,136904701575369),(1414,75264561531073072463200424),(1415,1090000867967975594),(1416,136903694917813),(1417,134706416484541),(1418,9187568546275514810568),(1419,119310837670039),(1420,136905506881717),(1421,8966176069101918019757),(1422,5313238811161030942768),(1423,1094478076094898330),(1424,1121529911972421813),(1425,106115422879917),(1426,8966153550553756844200),(1427,589330793994194933590863241416),(1428,71939757254709658328088714),(1429,8781690634858308878470),(1430,58639839069354977142194310),(1431,797207510372941928),(1432,1121529913046376658),(1433,1089934889015009330),(1434,1094477525197996179),(1435,16644825166),(1436,8781695141206782566535),(1437,1053910488633172043),(1438,136905574113449),(1439,1094503917571096749),(1440,851283146192412822),(1441,73449401725068867697614982),(1442,4722659247634904244241),(1443,517963990832963654),(1444,124806650757288),(1445,8412557571359201657000),(1446,134706416558269),(1447,9187568541327712329888),(1448,8412526040113757872262),(1449,106115422871725),(1450,133056343048254),(1451,134706416525492),(1452,1035926881885814886),(1453,136904768463029),(1454,4722875446807444709393),(1455,12953452689),(1456,37783396492999086156800060),(1458,9187451396604002271292),(1459,74962366992199753001402566),(1460,116009685147786),(1461,1035941176878358592),(1462,8966135536154911678619),(1463,1058448728716075162),(1464,1094503917571096746),(1465,4722875425365692899360),(1466,117269494144196338226946082),(1467,1026942224498704541),(1468,38688024583653881299591197),(1469,819754099772031030),(1471,133605831155925),(1472,8781690607368437637255),(1473,1094503917571113162),(1474,14564352146),(1475,66497856896835771717288075),(1476,1094478076094881962),(1477,8670987650768647307402),(1478,1089998668676251814),(1479,106115020095645),(1480,1099011912359174291),(1481,7121294492848293650486),(1482,8117414157133615882380),(1483,70427603630808318149271692),(1484,128106460790951),(1485,1121529913046163637),(1486,1040428282691272873),(1487,74961924229805187802718374),(1488,1040453571927949366),(1489,4612194984015327404061),(1490,481935743771074586),(1491,134702456807590),(1492,1094498966815826066),(1493,752135225852944398),(1494,508963937799643153),(1495,11812470913),(1496,873796744135131270),(1497,8966135548799832473746),(1498,1103480874954039442),(1499,508942495175229454),(1500,127005875363990),(1501,3800277003555106447374),(1502,71939609680754869359984774),(1503,8966176092743834116266),(1504,837748699420827695),(1505,9187451394953929654320),(1506,1876088),(1507,8633724777281158995983),(1508,517963990765748250),(1509,58033752359614987832254502),(1510,481918149437308975),(1511,32341053336695239856087057),(1512,8781708649255543324826),(1513,1071983720074961031),(1514,8781713157805590560972),(1515,9150675015241235824696),(1516,98410250453018),(1517,564567761451555789184804585629),(1518,38688024583653881232490513),(1519,4353954082181329248306),(1520,4169428079254035488785),(1521,79170139185167),(1522,113259361722383),(1523,8117274542246028476477),(1525,4722875446807444717585),(1526,71938244450550581296488618),(1527,396364601467789343),(1528,927843788289327131),(1529,102265051283483),(1530,12214788186),(1531,1572993),(1532,136905574211810),(1533,563012083076890704),(1534,927847080649941007),(1535,133604757184693),(1536,1121524415756705960),(1537,2176931999321182953489),(1538,9187577549076789846184),(1539,564559297937638673671957897362),(1540,133605830647955),(1541,98967590600734),(1542,837768498281513018),(1543,6862837382490133626910),(1546,589328374592853540312551121064),(1547,68915671624569631903293594),(1548,12483739711),(1549,1990885),(1550,8781492450084345192587),(1551,13825482830),(1552,864790096045736000),(1554,60150922525369571753476231),(1555,102816283992218),(1556,85772310077578),(1557,12953395345),(1558,8966189605742276296870),(1559,1035933472713662528),(1560,8966189605742343676070),(1561,14832787602),(1562,71937949244090909535092874),(1563,9003105614084372316335),(1564,4612095891077683453978),(1565,136123913954110099019494177768791812939782),(1566,15503966383),(1567,7600743148397011410975),(1568,4685716994491857718273126477299744),(1570,1058473471284658342),(1572,430840916846318277585086439453),(1573,3947868970543292342289),(1575,106115422920864),(1577,8228090126223656927371),(1578,68915893003520062491336849),(1579,8781708649256550097071),(1580,14832705692),(1581,133603213631623),(1582,124801818386474),(1583,355825057190371342),(1584,128651249950750),(1585,70730277951709674915332236),(1586,8781690634856295686279),(1587,128656686153840),(1588,8781442908838773792903),(1589,13087752347),(1590,1026937277300359313),(1591,1071953480082710663),(1592,1004399485672153223),(1593,8228121655819296432294),(1595,846779546565165203),(1597,4827792911429812183138106617438374),(1598,8412557571358731862166),(1599,391843957598109727),(1600,1053955572972396669),(1601,954879133305340103),(1602,614090199095229372318837227688),(1603,869298093920968871),(1605,1071978771065200835),(1606,32989308665882),(1608,8670987630975357599883),(1609,1089973376687440038),(1610,4722875449006535221265),(1611,8412557571358731853959),(1612,8412715203391997026449),(1614,1071986469458493483),(1615,7121262966551994310710),(1616,1121511220006453392),(1617,900812294585450633),(1619,7969808679346547925128),(1620,927841582420713487),(1621,106115020071065),(1622,106114214731921),(1623,517963990832963606),(1624,4612167953620597465117),(1625,576525629597016126),(1626,1117026313418735794),(1628,1002761658176755697778466242579),(1629,1121530459916198055),(1630,114912791191690),(1631,103916131229846),(1632,130857656164558),(1634,12282093703),(1635,15973687457),(1636,6862670706971515273230),(1637,7121285486199667286183),(1638,846779545692528779),(1639,1121530459916198038),(1640,136355684073591),(1641,9150657044280012767398),(1643,1040438178832842927),(1644,106113676853264),(1645,1941645),(1646,4169256928722152636430),(1647,9003105614086855344295),(1648,134156727894237),(1649,14564352155),(1650,1103488573884522677),(1651,1071985919098495146),(1652,1695919),(1653,103366643605651),(1654,355810761995763743),(1655,783706608773414975),(1656,8633945524040772264110),(1657,9150679563924799938729),(1658,16644989123),(1659,11677958207),(1660,6862891436129948917787),(1662,532543),(1664,106115489980585),(1665,4612194984014454849553),(1666,4722875449008145834031),(1667,914334090999971996),(1669,517962341497946134),(1670,1121515067021893802),(1671,79168125919262),(1672,8596759261228663439377),(1673,516143),(1674,116561924391024),(1675,71032914861137997876133918),(1676,4464630029828476837910),(1677,1491007),(1678,16241319991),(1679,1121515614361501830),(1680,16711983320),(1681,1103498469489172659),(1682,1121529363558719655),(1683,8781474434036232544391),(1685,837769598330101899),(1687,1035911484024561697),(1688,1099011913835569335),(1690,1076485117055426698),(1691,106114483200145),(1692,8744693534779314937998),(1693,5030639291900001327364060580544559),(1695,47284301979663),(1696,842259452384034902),(1697,129207850950711),(1698,1067478468093370536),(1700,7600896313669322391602),(1702,99517682008208),(1703,616563056527124131275995324561),(1704,133603750527158),(1705,16712106137),(1706,522480784801194034),(1707,1121523315976298665),(1708,9187573052624927580329),(1709,136353267327054),(1710,562985691509096480),(1711,563008783870771242),(1712,133605830836370),(1713,118761148645521),(1714,576525628791447583),(1715,869298643206905942),(1716,4612194960923368349713),(1717,869290945887281238),(1718,73451025250240727960830086),(1719,68727396507707),(1720,1117021362663121002),(1721,1053947876390469691),(1722,38689795484595757036863505),(1723,68916963045296670764171409),(1724,8412692693643553161369),(1725,562982392370028573),(1727,8590901310),(1728,8590901307),(1729,1071985917487882413),(1730,4612194960923368480800),(1731,32341680553021391126257695),(1732,1121523314097250473),(1733,1103503417291497651),(1734,9187568541877468266685),(1735,69518621698681124309262435),(1736,126456051982423),(1737,71939609689766466527002792),(1738,126456924520550),(1739,8781492448434943303822),(1740,8781474434036165386382),(1741,8412557569709464420508),(1742,589329584920792334981152489639),(1743,7158160957197448724614),(1744,1026921332435419304),(1745,85769423691837),(1746,61574731767835),(1747,85769423413275),(1748,4612231017210392879133),(1749,98410317701146),(1750,133051376918556),(1751,2434136757675242934504849286643736),(1752,8633724794875492786192),(1753,1094501715594895529),(1754,130857454854339),(1755,1094472575784927366),(1756,8965959893570420883594),(1758,1094477526070435995),(1760,1103507265045233832),(1761,1121529360203260073),(1762,74054676251068184176828552),(1763,12483518599),(1765,534850549461091679044518412422),(1767,873798942822842502),(1768,136355146293354),(1769,927784408554381371),(1770,43435205845006),(1771,7158183480145871257746),(1772,1094498966547349657),(1773,9187451442787652133043),(1774,8781690634858308616231),(1775,4722884446860411002942),(1777,136903694721205),(1778,15436529783),(1779,16242229367),(1780,4722659249833994739744),(1781,136354877857822),(1782,98967590600816),(1783,4462605538907061055616509398958228),(1784,589330491504476598004994293930),(1786,1094498966882967730),(1787,136905507012789),(1788,465521978325794411181817249814),(1789,74962366992199753001443526),(1790,7084067686645966045206),(1791,1121529913449144499),(1792,1026919682966642856),(1793,133053121749022),(1794,7600707110802758688806),(1795,70728875710867016419557407),(1796,58332958458409217020870670),(1797,4169446095851568226321),(1798,8966144564794777501864),(1799,3947873480190233665565),(1800,136351656632410),(1801,1094500065857601704),(1802,133605830926517),(1803,1053944574902657067),(1804,1053921483010998288),(1805,136351656673399),(1806,2031745),(1807,927843781712404495),(1808,1089999768120123498),(1809,927820693310414895),(1810,1116994974384054330),(1812,106115422855328),(1813,136353267245134),(1814,873798944970449034),(1815,136349106495504),(1816,7600810738675104481327),(1817,581899223679500101791895584924),(1818,8633913981797057028126),(1819,1053944577855447070),(1820,869297544030847121),(1821,136351656632432),(1822,824256598813925514),(1823,9187347847351838892209),(1824,15436013658),(1825,126452159668311),(1826,16643973210),(1827,136349911801884),(1828,16643973232),(1829,1089975026156232870),(1830,67404698817491529485705280),(1831,7158178974346951868550),(1832,810746350761476216),(1833,1058449279075877039),(1834,8966176071850697089197),(1835,1121527714358689959),(1836,136355683164272),(1837,1053944575707963435),(1838,133056342974576),(1839,8486371572000851640494),(1840,1103514962096447634),(1842,5755866086741151178811),(1843,56220806559242787257540655),(1844,136905439453353),(1846,134703127896240),(1847,1103488023725981840),(1848,8486353554853428838568),(1850,16644055165),(1851,8781690634856765464745),(1852,106115422920880),(1853,68915892971992665942253740),(1854,7986896926),(1855,128658296463466),(1856,128650981597290),(1857,9150454359204419666040),(1858,126454307151900),(1859,70729023284802011896602667),(1860,927811899901853726),(1861,648586521364127759),(1862,4612194984014454841361),(1863,8929093430319905046642),(1864,3800421136337515962385),(1866,16376553667),(1867,16241319966),(1868,68916963009263475698696345),(1870,85767947296801),(1871,105563586494497),(1872,878307482668359705),(1873,75264155693714945510752413),(1874,1035927977369919527),(1875,75264044986221757187235997),(1876,126456051982448),(1877,1121515067424448672),(1878,1071983720276607150),(1879,136355146375274),(1880,16644055070),(1881,8633954479007049834522),(1882,475412501027287136226008105007),(1883,4612167954169413746717),(1884,7600923328665788735530),(1886,73450656103665879947215002),(1887,1094501715594895535),(1889,73449401725068868234485894),(1890,69520835551190734189494319),(1891,1022419930287661190),(1892,9187519001731811262621),(1895,1053896194982010910),(1896,8633918497494601515155),(1897,8412557569709195894923),(1899,125904550895649),(1900,1094478076094898315),(1901,16712007833),(1902,581012736281559062),(1903,8965941876972485673080),(1904,4353827965996116664345),(1905,950324398467506198),(1906,75264598415575463050444968),(1907,4353895519991332724758),(1908,8560262142083443318919),(1909,8486340029207381065789),(1911,58639839069353877831827590),(1913,580990743364321294),(1914,98967590600833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577220 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ac26980a30f29 0x1e40448031005e 0x31b405780b70a3a 0x36c06f81470292) (w 0x5bc32086f7007e 0x16c6a0873d136e 0x29c0b288391002 0x7ec38c80d30fd2)) (q (w 0x22652c82ee80b7 0x210c41f864b0052 0x29346b340a389a6 0x5c43f48089143a) (w 0x22602d86d50e7a 0x34e38c81690e79 0x22602d86d50112 0x22437b816d0e79))) (q (q (w 0x1842044c05b0daa 0x5b438c86f70146 0x16c36a873d02d2 0x28c6b380d28147) (w 0x5941c9805b0daa 0x20f4070883a8147 0x192c2328a5113e2 0x20fc6b380e51086)) (q (w 0x1f3c1778a1d11a6 0x5f43ca826b14b2 0x1c6437b8d6b1956 0x20840b4816d0102) (w 0x1b5405185030e7a 0x1cf2044c08900b6 0x1b5404487e902e2 0x22d46bf408980b6)))) (q (q (q (w 0x21c4c388ce8147 0x20f430587bc81a7 0x2c8406781a481b7 0x3962cc884481c3) (w 0xa5a082c63505d9 0x20820a3c1a9035a 0x22408281498e5e 0x41639e87b31bca)) (q (w 0x158441f80e50b75 0x1bda0a8c6350297 0xe34183862109a6 0x30f440b80db02a2) (w 0x20e404481050b02 0x22d46f2863b0c6a 0x41617787b31a3a 0x81c1ae828917d9))) (q (q (w 0x55601883d882a3 0x2a2447583ed089a 0x5443b581c71b12 0x20e44008c3d0b62) (w 0x17444d0897e82a3 0x17842ba8801160e 0x20fc39785990c82 0xbbc6fb81510c6a)) (q (w 0x23e46f28a89034e 0x22d430d87b31a3a 0x147c1df855a82fb 0x33b40da8579088e) (w 0x23e441f8599034b 0x190c2d78821010a 0x37dc0a8858102fa 0x1ecc68e81050fd2))))) (q (q (q (q (w 0x18ec1778de5116a 0x7ec202883483f7 0x5f432185af1042 0x5f66f281050fd2) (w 0x2fd441f880911f1 0x1904581851f0292 0x1fa46fb815102fa 0x22d43d98d1d020a)) (q (w 0x6920a4c2ef1bca 0x3944108085080a 0x524321883f0b5e 0x37940a8858117ea) (w 0x1fa46fb863b05de 0x22d43d98d1d020a 0xd743b540e58e7a 0x338c58c414986b6))) (q (q (w 0x20e40a88ebd1642 0x52c072417d8292 0x2efc1de40e58c6a 0x2c0c3b58569041e) (w 0x16a453d88391002 0x4143f48b9b02a2 0x149c5fc85ed05de 0x3474072883d1bca)) (q (w 0x2c1a082c8b50f66 0x4142b58a890e5e 0x39441e85270b52 0x347445a8de51002) (w 0x2d7c36a40e58f66 0x20fc13d827d0fd2 0x394135863b0b02 0x7dc6af88f8820b)))) (q (q (q (w 0x355c5ce80db0a3e 0x22d46f281051ab2 0x39413587b31a3a 0x2d6c5c88eee820b) (w 0x2fd20a5c5ef0576 0x247c47c80db0786 0xcf41b182410e32 0x1dac1038d9701a6)) (q (w 0xa1c36a8b810296 0x16c4072826b1002 0x3474082817d0fd2 0xbbc6f288b50f66) (w 0x23e41dd8bf48297 0x3af4410873d06c2 0x2adc13380e1011a 0x2e6c6a1854d01b6))) (q (q (w 0x2e040a588391002 0x1fa441f82870daa 0x1ecc68e810502fa 0x39413582ef116a) (w 0x285a070cde50b62 0x153446788bd1812 0x34c131808706c6 0x3843b582071b2e)) (q (w 0xa1c0a586d51702 0x16c40be87e9107e 0x347445a8de51002 0x39413582ef0f66) (w 0x5241c840d3820a 0x160441f827b0fd2 0x394135810501a6 0x1cf2069c2ef0c76)))))) (q (q (q (q (q (w 0xb4c2ae40e186fe 0x2e7413481f100f2 0x122a072c1c70b62 0x38546fa4105819e) (w 0x8f472941498576 0x76c131414b8482 0x1594422415184ca 0x34e3d980e101a6)) (q (w 0x1452070cd3f06e1 0x5c1c9417d86e2 0x76e50f8642834b 0x20fa0fdc49d0209) (w 0xc343d540d381a6 0xa743ab87a88507 0x9447438bc085a7 0x108420542ed849e))) (q (q (w 0x271c2cb8c9c85df 0x18ca186c34d1322 0xfb44ec438d8686 0xf0e22a84570777) (w 0xe5a205c4db109d 0x1b7c3d0844d8522 0x2fdc308c081010a 0x14641dd851a8ea3)) (q (w 0x20b41b8845508ae 0xeee03c885d0ea2 0x20422ac3710c85 0x1d241dd818d0dbe) (w 0x20b21ddcbf708b6 0x1fc04087a10b66 0x115e0c687490dbe 0x387421b84d30055)))) (q (q (q (w 0x217440a83ed077a 0x10a44ef8e1c8057 0x1fc36f802b08a2 0x217440a85b30f42) (w 0x29ac28d851900f2 0xae3208bf708ae 0x115c01586111059 0x116c1dd874917ee)) (q (w 0xeee21f84da8057 0x217440a834b1c39 0x134c03e86fe87db 0xeec3a484c11c3a) (w 0x1d246d3884f09be 0x121c1e686528777 0x21ac43986970812 0x16ac23584db09b2))) (q (q (w 0x13fc41683e10b5e 0x1bfc3a48da70776 0x13cc70e841f09a6 0x13041f6884f107e) (w 0x146428d8a6b09be 0x116c3bc88130c82 0x21b43ba43bb8c6a 0x205426989df0dfe)) (q (w 0x20fc70e84c110ba 0xf3631a85030a36 0x137c4278da709b5 0x360c4b98394886f) (w 0x13047558b191bda 0x136c200843f00fa 0x1bfc5238abb10f6 0x213c2738da717ee))))) (q (q (q (q (w 0x3aac31544578e46 0x29e4269833705c2 0x18e442e84571aa6 0x20b470e887f17ee) (w 0x273222bc45b079a 0x15e44398a350a4e 0x1a1426d85230c4a 0x11fc34189030256)) (q (w 0x10fc43d886b0976 0x13ec1e483e1078e 0x216c3bc881309fe 0x3ac427882d0c6a) (w 0x277c20f84cf0982 0x18aa095c85d102a 0x2fdc31c836506ce 0x2fdc0958eab0726))) (q (q (w 0x217443f83cd105a 0x4ae70e845708b6 0x134c19b8eab09ad 0x21fc09586ff1956) (w 0x2fdc31c8e1d08ae 0x4ae22d83cd105a 0x1d221b3c9fb17ed 0x4ae1dd883f0256)) (q (w 0x213a1ddc5271715 0x102442743cd880e 0x1014427440990e6 0x11fe6d3874888af) (w 0x123e06c848f0281 0x47420584e7109d 0x2fdc0c287230e92 0x13fa08ec12b10fe)))) (q (q (q (w 0x5f21f0c3e707c2 0x205420f845f13be 0x123a0bec45b10ba 0x130c07f84bb0136) (w 0xf840be868b01b2 0x194421b883f01d6 0xe0c31a885b1026 0x614391818d0dbe)) (q (w 0x3874306818b0dfe 0x2fdc095874902ca 0x3ac26180fe82fb 0x1c8c274840a87cf) (w 0x213a21bcbf7030a 0x3ac07f84af12e2 0x504313813e81ff 0x194c06a80ff0136))) (q (q (w 0x11ac62f883f0792 0x204c33389030d32 0x63436f885b0ef2 0x62c37f81850e46) (w 0x1d240158165023a 0x4ac0be843717ee 0x4761f0883e81ff 0x47407f84250815)) (q (w 0x62c37f87490c6a 0xf9a07fcbf70256 0x194c343803901b2 0x3fa0bec6970d36) (w 0x4ac0c287491b4e 0x61423f40ff97ee 0x3202205cbf70256 0x1a9c0f185250aea))))))) (q (q (q (q (q (q (w 0x199c34586690d56 0x204c03e84c30752 0x2fdc1c1863510b6 0x18342e1883f0e92) (w 0x14840f1442590d6 0x1214333840f0d56 0x3ac03e84bf0986 0x10fc212887b107e)) (q (w 0x216c409843d08c6 0x63436f81850c6a 0x3874306818b0dfe 0x4ac3a480ff0842) (w 0x25c20f1c86b17ee 0x1a4c0be8651090e 0xe0c31a83e108d6 0x5f6177883f17ee))) (q (q (w 0x216c3bc881303c6 0x614391818d0dbe 0x3874306818b0dfe 0x1d240b280ff0842) (w 0x5f20f1cbf70256 0x1b7c42d87791026 0x1bfc0c28723031a 0x108470e860d0316)) (q (w 0x4ac3a4816501fe 0x149c6ee417d97ee 0xe4011887b0b52 0x1a0c2428abb003a) (w 0x10f4391885b0ef2 0x213c3a4883f01d6 0x12fc26183a90cd2 0x204c41f80eb00fa)))) (q (q (q (w 0x2fdc1c1863510b6 0x4740be843f0e92 0x63436f863503c6 0x18340c586ff030a) (w 0xac07f84211c3a 0x765fb812b0e92 0x50404d83e7107d 0x47434380d909d2)) (q (w 0x1b7c31a885b1026 0x1bfc0c28723031a 0x102c07f84210316 0x1a44095874902ca) (w 0x3874306868f0ca2 0x1022011cbf70706 0x74416837114b6 0x3fc1e680ff0046))) (q (q (w 0x252200ec023003a 0x217463e4023880a 0x39746bf402b8386 0x2d044fb89cf00fb) (w 0xac1ae823317ee 0x2054596402b83a2 0x387204dc02b039e 0x74472e8d7f1a4a)) (q (w 0xcd4103802b1146 0x58a06cc02b040e 0x205406c8b4b1226 0x26c01581c310ba) (w 0x3666438c768137 0xac04d8589139d 0xcea015c30110ba 0x21c14f409b80b2))))) (q (q (q (q (w 0x37b207fcab704d2 0x17ec52e835b121e 0x47617d81d10386 0x29720a0ce1d0051) (w 0xb0432081411cb2 0x5c44654163823a 0x1b7c5fb87f50e92 0x2744043826b180e)) (q (w 0xbdc0b1826904c6 0x205419e811d056a 0x47601584a710ba 0xbdc134805913a1) (w 0x5f66038a5c82c7 0x217440a805904c2 0x25aa0f1c339066a 0xa840b185b10b5a))) (q (q (w 0x47419a88a30672 0x2f5a08ec02b102a 0x21f471686ff062e 0x84c3fa8bf70656) (w 0x282a0b1c815023a 0x2bd40e88b690d7a 0x235a177c213042a 0x20540b1835b12ca)) (q (w 0xac177820710ba 0x50452e4163823a 0x58c12e825518e6 0xac1778e59102a) (w 0x3c45504163823a 0xac109802d0d4a 0xafc15a817c84ab 0x205442e826705f6)))) (q (q (q (w 0x95401582ef1cb2 0x29720bec11d02c6 0x5f40e786a501b2 0xbbc72c821302c6) (w 0x213a0b1c11d0056 0xe4470e89cf1966 0x95c17d882d0656 0x39640b185b304be)) (q (w 0x476015811d05de 0x316c17784a70d49 0x180c52e41638056 0x58e0b1887b107e) (w 0x32ec06c82e11bd9 0x2ec435282fb0386 0x4745a9802b102a 0x3404195826081b3))) (q (q (w 0xbec15a8b4b180e 0x3640058033005a 0xac42e881516a6 0x2f7c43940d982c6) (w 0x21ac72e852b1922 0xbec150887b01b2 0x36220b1caf50bc2 0x13320beca89162e)) (q (w 0x7c452e8397020e 0x39740b1861d0c36 0x84c01589c102fa 0x41e08e8af501b2) (w 0x2fdc4e78cd700f9 0x41c5a58b530472 0xbec57a885d102a 0x4472e81e280fb)))))) (q (q (q (q (q (w 0x1f43358c3d0426 0xbec15a8af501b2 0x364109809a80fb 0x26e03e802b05ee) (w 0x213c3918cb110fd 0x20b419d88730262 0x84c132895f0b5a 0xac17b874901b2)) (q (w 0x1c8a04dc09b00fa 0x8e46f682e516f2 0x84c19e809b04d6 0x1f40e1874901b2) (w 0xcd44e787f517ee 0xac17b80d90426 0x28a46f6402b80fa 0x70c0158b531976))) (q (q (w 0x47406c821300fa 0x1f674e87ea8057 0x11d404683c31ac5 0x11d428c85030b66) (w 0x140c28c408d8a06 0x241c6bf409b88ea 0x1fe40b5872681b3 0x4762fe8a18820f)) (q (w 0x58e4e78089020e 0x358c52e84d31489 0x9562fe8d7e83c7 0xa44848a331afd) (w 0x78c6b184d31c3a 0x1f6a046c503011a 0x36020f1c84f025a 0x38fc1cb42578c0a)))) (q (q (q (w 0x131c770425f8726 0xea607784be85cb 0x2b7a1e6c37f00ed 0x12840ae43e1884e) (w 0x102e0bf89fe8813 0x16b413281e908e5 0x354c07a440f842a 0xc045ab802d0843)) (q (w 0x3d2212ca5703da 0xafc755802d0316 0x31546668092886f 0x2c8c5a9835d0462) (w 0xb415a84370f06 0x2d5c210409392da 0xb404982b5086f 0x35fa049c2c1057e))) (q (q (w 0x109221fc6a112ce 0x109616082b5057e 0x2cb458a8af11b19 0x7c42b68ae3084a) (w 0xb415a82c114ae 0x27040438059002a 0xfe46ed44258426 0xb0452b856f0766)) (q (w 0x1e0c1a983f9856a 0x25b400a82b50582 0xd4c0be842486a7 0x16b462b417d811e) (w 0x109629f843e86a7 0x25442d785b1012d 0x273c5fb84251b2a 0x67417b82c10126))))) (q (q (q (q (w 0x172c4674093857e 0x18742f086a30ede 0x1a844b382a11a3e 0x67432089510582) (w 0x1ae2212c2bf05ee 0x10fe56d85b11b1e 0x26745fb8cef1afd 0x28943b7445f857e)) (q (w 0x2d4c73d446383ee 0x10fc231826114ba 0x116435c87670c86 0xbdc15a845f08e6) (w 0xe8435d82c10d46 0x24c15f819d0746 0x180c4674093884a 0xafc16086a30126))) (q (q (w 0x349c6e18e008127 0x24c15a82c111be 0x1cf2212c96d0c82 0x2d5221fc74b1a16) (w 0x3ae222cc9cf17ee 0x25d456a445f939e 0x15ac5aa44638c82 0x2fdc15a82c114ae)) (q (w 0x180c41f446b939e 0x35fc2dd83e508ff 0x165c66d80b11112 0x348c1db8419161e) (w 0x295c2b08a1f0a1e 0x11ac006820f17ee 0xad44b68cc5004e 0x24c4e785810582)))) (q (q (q (w 0x2c72247c503084a 0x22246bf80210c06 0x864e78bf70ac2 0x2b465e8243161d) (w 0xdc4010848f016a 0x9c235800d041e 0x295c4e78581198a 0x25b428182b5084a)) (q (w 0xf82056c2c10126 0x8e420c8d070306 0xdc401080ad1b06 0x1604235800d041e) (w 0x19040138cc5139e 0x109452b850312da 0x8615a82c10126 0x10642b5852b0629))) (q (q (w 0x348c4fc83b70f06 0x97c0c28a1f0266 0x25b432082bf0042 0xad41608a570a06) (w 0x1b6c0258d028043 0x12e434887110d6 0x191c3a7859b1089 0x1b52056c46516ba)) (q (w 0x1c8a18ac6d71aaa 0x2b443f83e1925a 0x188c2f0804b062a 0x6140c68a1f0b02) (w 0x140c12f840306e2 0x14b42af8de714ba 0xa8452b85610042 0xd417b82b50582)))))))) (q (q (q (q (q (q (q (w 0x8621286410126 0xf92025c27b13a5 0xc5652e80ad8c06 0x96e603825b04c1) (w 0x12140908c3919ed 0xb043d180770f2e 0xe4c0c2870b0f2a 0x25b412d8d131c7e)) (q (w 0xbdc049800f198a 0x1c2a1f2c2bf056a 0xe4467b835f1892 0x1dc3d1879507ca) (w 0x25b412d82c11a26 0xbdc049800f198a 0x1c1212dc2bf056a 0x1ab444188451326))) (q (q (w 0x379c260843f1afe 0x10962b28b3287cb 0x109442784531099 0x21146aa8852884b) (w 0x2bc453984251106 0x187458a8d8d0bc2 0x6341af833d07ca 0x295c2b5856d1bce)) (q (w 0x2c8c1c883971ca2 0x3cc07382a10c1a 0x24c01082b504b6 0x27e4006425b8582) (w 0xe4c0c281331cd2 0xafc160825b1c7e 0x96e4b68093056a 0x2ddc4ca81830b6d)))) (q (q (q (w 0x20fc370884487cb 0x35fc48e80ad1b5a 0x160414d83e51d3e 0xfe470085691286) (w 0x3cc662800f03e2 0x273c5fb896d0042 0xb0452b809304b6 0x2b46bf4425856a)) (q (w 0x2fdc2cc883d087f 0x11ae5fb85bb139e 0x2b413d8cd70f29 0x35fc247c91d1bce) (w 0x11ae4e78bf708d6 0x2fdc160843f107d 0x2112257c25b139e 0x3c257846b087e))) (q (q (w 0x24c12d89cf17ee 0xad41608a570ac2 0x37f43f44093884a 0x29ec22c44258fee) (w 0xb04010825b0126 0x24e58480f48043 0x3d212dc0ad1589 0x234c0108009057e)) (q (w 0x9840f883f888d7 0xb0452b817d1286 0x8410982f7056a 0x11ac4e7858102fb) (w 0x24c650851c84c3 0x2ddc0ad806f00da 0x1be00a80090262 0x3a7c6a984d31b89))))) (q (q (q (q (w 0x25b42b681f300de 0x16e443d409382ca 0x91428f85970b92 0x190405580a91656) (w 0xedc08b845b08f6 0x256c28e8517015a 0x2242f08d231b16 0x1bc74f8d5309a6)) (q (w 0x1e0c1fc820d0ad2 0xa8452b85610126 0xbdc15a82bf0582 0x2fdc4b680210012) (w 0x1df2037c1650726 0x368c1c540938432 0x8362dd80a98fea 0x1c5c41986e10fcd))) (q (q (w 0x1f8c2aa44af905a 0x167c3708461040a 0x8a429985c10b32 0x8143898554897f) (w 0x14cc2cc859f097e 0x8a62e084610452 0x8a407a81890dc9 0x2fac2e0845b0a3a)) (q (w 0x12bc042824d0152 0x134004831f041a 0x9ec3fd404d9a26 0x123c41f40a990fe) (w 0x1341358ac5015a 0x10dc52b8561002a 0x24c630404d8012 0x1d3c13d8bc30b2e)))) (q (q (q (w 0x98402687490e6a 0x348c2468d8b00de 0x8400484370c3a 0x2fdc16082bf056a) (w 0x4c45c3406f88d6 0x348c6c5806f095a 0xafc16084370c3a 0x1be0108009056a)) (q (w 0x24e0048b4d0841 0x1474650825b00b5 0x984037809302ca 0x10dc30e8d23076e) (w 0xafc15a80210012 0x2dcc39a405b8582 0x1365fb804d0e92 0x13460b856b08b1))) (q (q (w 0x16c2468a5712da 0x10dc30e8d23067a 0xcac04982b50012 0xb0415f802104c2) (w 0x244ce806f065a 0x2492010c2bf0042 0x1fc4438804d84f6 0x2fdc4b38e5d1c42)) (q (w 0x295c2b08bf71afe 0x11ac4e78581056a 0x5f40108a5b0582 0x10f41b880211492) (w 0x13441e40218042 0x2f42026c845107e 0x16e3208219136a 0x1be62981d11539)))))) (q (q (q (q (q (w 0xb04037896d12ed 0xc02037c021056a 0x7d469240938042 0xb04049896d02fb) (w 0x158402641f58042 0x2fdc05687e9015a 0x273c2c08bf71afe 0x13615a82c114ae)) (q (w 0x31542018e050b01 0x16c0268b2304d6 0x6d44b18a570a9a 0x140c00482b50582) (w 0x1bc0fa81af034e 0xc02026c0210602 0x1be01082c102fa 0x36820bec21515f9))) (q (q (w 0x26120fac6eb0386 0x1004556420d83ee 0x3682114c6410b16 0x2f944b0425b92da) (w 0xcb664587fc84c3 0x35fa210cd211aed 0x38f221bcbf7129e 0x2c7c45182c100be)) (q (w 0x2dcc4a2833d0e1e 0x1d2222cc72304f6 0x118647787391882 0x1d843bc8c410ea9) (w 0x14d42f486b30cca 0xb5c319822f092e 0x4840a281430c7e 0x17f4301860b08c2)))) (q (q (q (w 0xd5c1c581e509ce 0x125c57d446192f6 0x18fc16b8633045e 0x215409081450286) (w 0x79423087730e8a 0x180c1ab897b0716 0x51627385fd0c0e 0x10045168aad0f8d)) (q (w 0x1fd2117cadd0a4e 0x8bc3f982d78b32 0x18cc31885970bc2 0x1fca117c4e717ee) (w 0x176c29385e1094a 0x3b6409980cf1812 0xd343e382c1163e 0x1eac3f8822f067a))) (q (q (w 0x2fdc09d84e7028a 0x181c056860b139e 0x1274089815c819f 0x284c3bd84a10912) (w 0x11f44de41138a4e 0x177a099c4010e6a 0x1f1c096813317b2 0x2a3c7068133841e)) (q (w 0x2b7429381f7151a 0xb5c3f985a9123e 0x17f43fc80ad0b2e 0x1cd43f7860b0f56) (w 0x4ca0a2c6070fe2 0x383459f873503ee 0x2a3c2d48a8d0fde 0x1eac2fe87f90a4e))))) (q (q (q (q (w 0x2b430387f10c16 0xefc1b985808267 0x2c1444a88c90fce 0x44c2f683bd0ad2) (w 0x10ac12182411636 0x2cfc20081330b1a 0x149c5468a8f1c1a 0x1fe405689cf0b52)) (q (w 0x1fbc30587ab0bfa 0x181c3f887350fca 0x160453e87e68267 0x8be3f885b10b5e) (w 0x1fc44683e50d9d 0x140c20081df00f2 0x29f40fe87e70afa 0x1f943f785fd0ff2))) (q (q (w 0x182c3018607045e 0x2ad4544829e83bf 0x140c25b888d0e5a 0x18c2be84050fce) (w 0x26b413381f70412 0x1fcc3f287ef1286 0x1eac0e885fd0ff2 0x90e30387f10c16)) (q (w 0x23c3af82c305f5 0x1eac0e880ad0122 0xb5e30387f10c16 0x235420284b5088d) (w 0x90c03c82d70fce 0x4b411781df0f1a 0x181c301860b063e 0x31746b041df8fe6)))) (q (q (q (w 0x2c7c451812f03ee 0x3082117c0ad0582 0x8ba121c97f06c2 0x3afc6d9824306c6) (w 0x1fcc0ef87c70582 0x1cd43f881450266 0x182c4e787110f56 0x4ce0678607015a)) (q (w 0x2c7c76c812f1b71 0x51605682c106c6 0x16c41818c1d1851 0x8be22c858083bf) (w 0x2fdc0a28a1703be 0x6b409980cf139e 0x2db20a2c0ad0582 0xd8c58d8b1f0d7a))) (q (q (w 0x51405682c11d0a 0x11c41a54145819e 0x77e3d787b106e2 0x10042028b3f01b5) (w 0x365a121cde5015a 0x2042c086cb0b62 0x1ec216bc079010a 0x79a16bc2d70e5e)) (q (w 0x12c2dd830387d2 0x70400082050b32 0x1984331866f0ce2 0x9344b0835103c2) (w 0x613d88a516e6 0x2f4c3de8243110d 0x9a461e83bb0f62 0x2d0c4be81d319d2))))))) (q (q (q (q (q (q (w 0x42c085b1040e 0x1ebc1b187bf05ae 0x1d543868de50f6e 0x2fdc11181450e62) (w 0x17f4303860b139e 0x5160568133019e 0x90e5cd8d571c19 0x205c16bc8090f79)) (q (w 0x2b46748c3d0f62 0x1efc30587b91bca 0x1f0c05682430a3e 0x182c3dc8de50bfa) (w 0x41aa88ca86a3 0x17f4398860704f6 0x1efc30587b70eaa 0xd4630583510b02))) (q (q (w 0x147c134820d0f79 0x16c412181c7081e 0x1efc03c87b9015a 0x182c2fe87c31bca) (w 0xf441b883e4841b 0x1ee42fe87c30aba 0x182c3d885af0f5e 0x60c05a42439bca)) (q (w 0x2f9a025c04b08b6 0x3141de8cdb086a 0x281c593838b025e 0x2c1410c819b0bbe) (w 0x36c29385e714d2 0x7a40e681eb0096 0x9ec3d885af0486 0x8342c08a09010a)))) (q (q (q (w 0x1f0c056856b0f7e 0x1ebc3dc8de50bfa 0x122a025c0790c16 0xaec5908b91093e) (w 0x12c5bd88a90bde 0x1cc43e1870d06a2 0x12e05685fd0c16 0x35820e6cebf0d79)) (q (w 0x8361608a0b125e 0x2dbc74281cf1d8d 0xb040e6852708e6 0x17b469841cd815a) (w 0x53451f846f16d2 0x20a40f58ec31d8e 0x2c9417e84130db6 0x1fc0428af518b6))) (q (q (w 0x149c4578e850e8a 0xe9c05682c10c0e 0x1c8a0a6c0790a6e 0xe2c4c4827b06c2) (w 0x27dc57a833d0396 0x2b4160897f0b02 0x2a9c24d861e839f 0x384c3938a29197e)) (q (w 0x7540e5854d1d8e 0x1af40e7832f15ea 0x7342c0814d12fe 0x2b416085fd00f2) (w 0x744117414d8a6e 0x2b462d8ec71d0a 0x2b457a80ad041a 0xbbc1288580839b))))) (q (q (q (q (w 0x7dc57a81b505fa 0x8340a681cd13ee 0x2fdc0a2804b0582 0x4cc06780ad139e) (w 0x15346fb8b488097 0x225c70941458396 0x5160a287d513d2 0x53630582fb0f51)) (q (w 0x16020e6cb2f19ad 0x1ea42b081cd1a0a 0x1f2c30387d70c16 0x17f43ef87db0c36) (w 0x5342e887db0b32 0x1f5c05685270fb2 0x4cc4e78bf70c0e 0xc846a7414d8096))) (q (q (w 0x1b340e6c43d0306 0x182c0e7c00100fe 0x1f7c3ac87cb0c0e 0x16043ea87d30bfa) (w 0x7ac40487cc83d7 0x149c3ec851f0e66 0x1f6c30387d7015a 0x514111814d03a2)) (q (w 0x4cc05689cf17ee 0x181c3eb860b0f52 0x17f43ef80cf0e1e 0x1f2c0e741458096) (w 0x1f543e987590e66 0x16042fe87df0fb6 0x1ea430387d71192 0x23c4a1414d8c16)))) (q (q (q (w 0x2ee417d82311762 0x157c1eb87cb19ae 0x16bc30587a903a2 0x30320e7c6070fae) (w 0x2a3405681cf151e 0x1ea42fe87df0b5e 0x73e30387d70c16 0x1f341138edb0ddd)) (q (w 0x1f243ef87590e66 0x88c60641eb8fa6 0x7ac2d7814d151a 0x1f5c3ed88c90b02) (w 0x17f43ef8a8f0c0e 0x536056860b0f52 0x44a0f5cd050fb5 0x8d411983bd0bda))) (q (q (w 0x1f6459f858d0822 0x1f543e585970b32 0x73c2c041138b5e 0x15843ed811303d6) (w 0x5342b58c0d0ad2 0x1f7c54786070fae 0x2b430587a90bfa 0x245e98c348227)) (q (w 0x73e0e885b11656 0x73c2c08e1f0001 0x15ac60682230226 0x5143ed8a8f029a) (w 0x1ccc3ac87df0fa6 0x12c3d487d70e1e 0x2b430589cf17ee 0x4cc06785fd0c0e)))))) (q (q (q (q (q (w 0x12e0c6844c8003 0x2afc485856f1bed 0x144c0324113872e 0x14440c28e851dd6) (w 0x2b426789df0226 0x22bc3038857101a 0x18c42738e8480cb 0xe441cb833d030a)) (q (w 0x2c6430e890b0bc2 0x181c056863500ca 0xc743184065915e 0x139c0918d7b12e2) (w 0xc7c31a8e851dd6 0x17f430386030c16 0xcf46d588ba8227 0x44c0c28393072e))) (q (q (w 0xc7c46986fb00ca 0x22bc303812d1bca 0x12e41e0840c80cb 0x1a3431784c50aee) (w 0x137427084e30bd2 0x1ad400284870b06 0x89432f88bf0d2a 0x231c4a2833f03ca)) (q (w 0x180c305863501d6 0x48e1a1812d0bfa 0x251411681e51b5d 0x182c31a862f118e) (w 0x181c42a87730bfa 0x1bec6a985e10686 0x1dcc45789c70246 0xd0c09688551016)))) (q (q (q (w 0x323430380650fe2 0x1943f88343025a 0x19630387450c0e 0x70c5b48aa716b1) (w 0x160417e82fb099a 0x215445f8b750446 0xa840ca88af1bca 0xac433a863b03ca)) (q (w 0x335c3df4123859e 0x9fc1368581102a 0x9ec42d414584d6 0x201c3db8cd70b02) (w 0xc6c0918145117e 0x17f415886750cf6 0x182c05686030c0e 0x79413580f90c76))) (q (q (w 0xe1467e8d7f059e 0x5161e68d7e8247 0x11c42d583d31299 0x7ae4ef8620829b) (w 0x70c5a98ccb1335 0x1dc4e783810f26 0xdc438084cc844f 0x273c1c0863911fa)) (q (w 0x33a4116c03300ee 0xbdc19d8227018e 0x8b45398ed0844f 0xcbc17b83810f26) (w 0x3a0a116c077044e 0x1e1c747895916c2 0x70c5b782ef153a 0xd6c116802b03a2))))) (q (q (q (q (w 0x273c19e832f06ba 0x375a116c22705ee 0xe44129879119d6 0xe0417b8227045a) (w 0xa2113c077139e 0x18e4010822d966e 0x89c17d4021939e 0xa742f140218042)) (q (w 0x346c1b88021127a 0x2d4c0e18b4a8043 0x33a4413830105fa 0x89e4e78d1b0042) (w 0x273c68d86390459 0x69c5248b0c845b 0xbf4533837100de 0x89c3c9879b045a))) (q (q (w 0x1dc68d80210702 0x24f467487cc8043 0x20aa010c29d0042 0x33a4416883308a6) (w 0xa241c8833d15b6 0x70c2f082dd1ca2 0x183418082fd199e 0x35ec39d42278052)) (q (w 0x1784229422d8542 0x20ac11682fb1976 0x20cc38b833d15b6 0xa414484670722) (w 0x35fa116c82d0f9a 0x17bc4b3822f8042 0x70c65d88291336 0x90e116802903a2)))) (q (q (q (w 0x301c03d82dd1809 0x3243fe896d051a 0xc42064c02905f6 0x3241cb8391126a) (w 0x326113822d0486 0x89e4228ac91079 0x181c720806510e1 0x32667480c8845b)) (q (w 0x295452f8469072d 0xcc2d781d91cbe 0x8e45a841d985ee 0x190a121ca4f072e) (w 0x8e476f41d983b2 0x293c1c983971c96 0x63413fc2fb0c1a 0x2f3c39042b18052))) (q (q (w 0xaee71a8d7b0d86 0x1fc6bf853112c1 0x1f6436687330b32 0xbbe15d87db0fae) (w 0x396c37288910e9d 0xa8452482ee863b 0xca2177c31d030a 0xbbc5e08cf91d0e)) (q (w 0xbec52d81850542 0xbbe2c081d90562 0x2ad440a85991021 0x18c431784df0a32) (w 0x21c44d788448643 0x178452483210fc2 0xcf40f88a5b0c36 0xe4c1cb8acb1d56))))))))) (q (q (q (q (q (q (q (q (w 0x25b40ec82b105de 0x3a1c19141d98052 0x2f1c17642b19782 0x29bc399424b8496) (w 0xac4125c24b0d9a 0x8e472842b1831a 0xac41cb81e905df 0xa840da860d067a)) (q (w 0x9ac0c6824a8563 0xac2125c3910726 0x6d42c0824b05b2 0x76401482fd0602) (w 0xe5c0f48aca83b3 0x76653981d88497 0x63423a8a6b1265 0x293c16c82ee8563))) (q (q (w 0xb663068393072e 0x614177cd491065 0xc8601080c903b2 0x10cc646811902ad) (w 0x38c1b58b771d4e 0xb0c26484cf13be 0xcf472582391d56 0xc841c98acb0496)) (q (w 0x234c3e687fd12da 0xa401080c903b2 0x2fc464643218542 0xe5c1c88185067a) (w 0x3534190432f8f9a 0x3240ec82a1065e 0x98439d43218042 0xc8417d81b504c3)))) (q (q (q (w 0x3242c081d91c46 0x10fc41043218042 0x266c5ad854d151e 0x293c16c82391176) (w 0x6341c9839704fe 0xa406481d90642 0x154415840c98042 0x22ec2678b5b0b5e)) (q (w 0xe4c1cb8d630486 0xcc4b6804b031a 0x32460f82fb05fa 0x37b43258b0083b3) (w 0x7640c682d88487 0x9820ecc0c91c3a 0xc441c842619c46 0x6a40e181e90496))) (q (q (w 0xaec3ed42b1834e 0xbba15dc31d0c8e 0x160432182bb0b56 0xdac1c88d0104d6) (w 0x6a40d38021030a 0x32415882fb0542 0x11c41f642bb83b2 0x11c475342d9902a)) (q (w 0x307c16c8647103e 0xaec75588db0992 0xaee0d581a90192 0x23842c089b10e49) (w 0x192c371874d14b6 0xbbe4c7839685b3 0xbbc0c28bf31c11 0x16040fe8eb100fe))))) (q (q (q (q (w 0x1b7c52d88e11d5e 0xaec6ad82d90fb6 0xaee0ec80c90042 0x399a16cca9f05f5) (w 0x21cc3ed887f030a 0x16cc2d585811596 0x764010882d0c86 0x296c72d42bb8576)) (q (w 0x9f43a7807f049a 0x307c3728ce90b02 0x3240ec82bb0c8e 0x24d41c940c98042) (w 0x1b54625883c83b3 0xdc406442bb8e7a 0x104c73483f88193 0xbea177c3911cbe))) (q (q (w 0x25b45a9806f03ea 0xdc4064814103eb 0xc861b881408623 0x2a72049c09305f5) (w 0x98452d85af19e2 0xc442c0837108aa 0x6d412f818d0042 0xcbe06483210126)) (q (w 0x13340638a5b1389 0xbf447d8d1f04c2 0xcbc1608c5b121e 0x234c0c68093036a) (w 0xc442c0832104be 0x326064802106e2 0x986253823319d5 0x1612188cc3f0e75)))) (q (q (q (w 0x2d24488432192a6 0x67c1d28a0a865f 0x228c67583518336 0x98469a8a0a870b) (w 0x281400884a70196 0x20cc2e6882284c3 0x46419e8bf70e2e 0x6b41608363142e)) (q (w 0x16bc52f43d38192 0xb040d383d30b66 0x30dc66f896287a7 0x6a417089351d2a) (w 0x9841608db687d3 0xfb4098836c87db 0x190c1f483d30192 0x1af46b043ed8582))) (q (q (w 0xfb44fb8351147e 0xfb6160864304c2 0xfb42d78db31335 0x190c1e982c107d2) (w 0x316c1c243d398b6 0xf4e50283d31db2 0x24a1f4cbf7045d 0x3b641c241c98392)) (q (w 0xfb629d8d44870b 0x26221fcc2610c85 0x5a4367432f865e 0x10360bb87110e6a) (w 0x2dca207c5a91861 0x16c45c044138c9e 0x11560c1879888a7 0x23222cc64f0dc1)))))) (q (q (q (q (q (w 0x52c0be408d8312 0x5f630583a88297 0x820c4c25f04fd 0xe04126427f921a) (w 0xea61c08250849b 0x35fa1bfc37f05e5 0xe0444844618c06 0xfae6da83ea8703)) (q (w 0x2fda233c1b311ad 0x64c57f4017802e 0x11ae32589f088d3 0x3102237c0771d11) (w 0x1ee40ef44898c9e 0x123614e84f883bf 0x2f2a247c1371afd 0x3c0a64137826e))) (q (q (w 0x40e0b98102829b 0x163a0bdc17b0eed 0x2fdc1c544978a9a 0xdd61ba849b8706) (w 0x16bc18086450ab5 0x12762b581cb0ab2 0xe3224fc64b0c29 0x2fdc247438d8c92)) (q (w 0x536281814c891f 0x362250ce7111b5 0x35fa06cceb100ee 0x282c48244a59c8a) (w 0x20dc4578527061a 0x136c23e84011ba2 0x139c0908cb112e2 0x12946bf88e51c8e)))) (q (q (q (w 0x190406c81850192 0xc3670e80290806 0x13dc22281811069 0x129e50787ce8303) (w 0x1372257c8370ce5 0x302a25bcc5f096a 0x19ca25cc6d90102 0x12e40ec81d1115e)) (q (w 0x10f45f28581157e 0x387401484030192 0x26fc1ca44b9861a 0x2f942c084b90512) (w 0x1e418680c9087a 0x387401484030c82 0x345a025c04b0973 0x12843a7833d09ce))) (q (q (w 0xe4c50087071c6e 0xc3425c8a4f0a82 0x1604042873f0e9a 0xa406484030096) (w 0xde470f44a19c3a 0x10f42508c0b1c72 0x241c18684b9149e 0x100c0258581010a)) (q (w 0x12e70e80290192 0x4a1bcc8f503b1 0xed21dcc3b91982 0x1e1c01486410806) (w 0x90e064843d0486 0x38a2014c4af0051 0x387401444a1861a 0x293c55f824b15ea))))) (q (q (q (q (w 0xc3462784a10486 0x90e73a84ae8053 0x21dc2df85971a75 0x17f4232827d15a6) (w 0x22bc7248e2f120a 0x128673a8d7f094a 0x7dc41d840116e1 0xaec601848d1472)) (q (w 0x1b5441f87cf04fa 0x22bc6bf42bb906a 0x100c25082ba891b 0x90c06480291cea) (w 0x11ac19087448943 0x1d343a48d0f08ca 0x32412184a10d8a 0x1ccc4838d808487))) (q (q (w 0x149c42c446b9cea 0xc3455f80290b9e 0x90c2c08e75091a 0x20dc6bf42438806) (w 0x90e73a84030486 0x25a226c30d089a 0x2064059802500ba 0x25cc200844308b6)) (q (w 0x10f41498395047e 0x150469b83b4804b 0x100c32080c9087a 0x8fe1868243149e) (w 0x12c1868379072d 0x39d433943798806 0x12be74086c68943 0x12bc29389b30451)))) (q (q (q (w 0x27f41a684e71cca 0x22bc72289051c8e 0x39d4064846b0942 0x8fc014844d1276) (w 0x38dc50888748453 0x22041bc83b5004a 0x113449d823f0452 0x10f473a8243149e)) (q (w 0xa4025830d0192 0xee2012c4030c82 0x23946bf40298c82 0x9601288e48097) (w 0x5040128e1d0ce5 0x1d3c5f086e4804b 0x50632380c9031a 0x236c1708ac303b1))) (q (q (w 0x14fc0a0825f0726 0x16020a0c13b004a 0x23fc0ec82299756 0xe4c1cb88db04d6) (w 0x943068bc504be 0x40211fc13b0c72 0x19f4345831b0986 0x265c33081a101aa)) (q (w 0x1602034c06900d6 0x72c6d9840f063a 0x1e1c307834f0ad6 0x27c01d8069059a) (w 0x2aac1e483c10142 0x1b9407584651546 0x8fc0b2818d0e9e 0x207c43888d30e0a))))))) (q (q (q (q (q (q (w 0xb9c40e878510ca 0x1834064843d0706 0x5043238639004a 0x90e12d8024847f) (w 0xb3c32e86290201 0x47c1a28c8d054e 0x8a206bc0d701d6 0x35c3f080931562)) (q (w 0xec035806700d2 0xf241e080a1013e 0x3ac2328aa31556 0x634382874f0dca) (w 0x219440f887111a6 0xd9c0b2881d0f0a 0xe0c1738141047e 0x943068bc50192))) (q (q (w 0x211201dc6470c72 0x1d3a01dc03b0c8e 0x324033c18d1d16 0x1604042874e80d3) (w 0x236c0ec82e11976 0x9406480690726 0x97a034c6470c72 0x191c01d806900ce)) (q (w 0xee09d80250192 0x1d22033c4fd107d 0x22da034c03b1b4a 0xe441ad8ded00ce) (w 0x1604127826b1646 0xb9c049802b036a 0xae31c80250192 0x130441f8931109d)))) (q (q (q (w 0x1d243bc885b0192 0x35e073818d0dbe 0x28404f8a3d1875 0x744157826b10d6) (w 0xb84737857b0722 0x204c12182cd11f6 0x234c37f877910b6 0xb6406b861d0562)) (q (w 0x35ec15082fd02ca 0x20443f802b0fb6 0x3243a4818d0dbe 0x39e012803b003a) (w 0x18e413582891189 0x744033886a8283 0x125a033c01d0192 0x160452f8e170a9e))) (q (q (w 0x5041c8824100ce 0xbf406b862101ce 0x6d415882a103ee 0xd3416c8d7b138e) (w 0x1004034802b0fb6 0x1d2436f80810886 0x32443f818d003a 0xae01d8639004a)) (q (w 0x1d22033c639049d 0x32ec2c08067010a 0x236c0ec82e1036a 0x97c1c9839704d6) (w 0x32409d803b0056 0x1c8a015c639004a 0x150401dc7290c8e 0xe5c1b381e90486))))) (q (q (q (q (w 0x61439440698056 0x35e32380690056 0x1a406b81850e45 0x20c50740698056) (w 0x1b94422887101af 0x3a4443540e78c8e 0x39c36f812b107e 0x16042e8849d01cf)) (q (w 0x3240f88abf0c36 0x6241cb82fb0c72 0xec2a08c93030a 0x9403480930056) (w 0x1a41b3824280d3 0xac01d81850a82 0x21421f873c8057 0x32ec29480c90056))) (q (q (w 0x764561854d151e 0x8e412182e116b6 0x93c0128393072e 0x6d41708cbb0a52) (w 0xe4c11c824303b2 0x1a6012839704d6 0x1a4012825f1279 0x90c0ec82e11976)) (q (w 0x941c983970472 0x20fc4d7886a80d3 0x5b4032413b8fb6 0x1bec4258d7f0e8a) (w 0x234c4eb88710db6 0xaec39e4141804a 0x2afc49d8a4f0282 0x7c430d85d1093a)))) (q (q (q (w 0xe5c0f48e6905f6 0xac012825f00d2 0x35c3e741418192 0x50206bc6cd0fae) (w 0x127409d80d7053a 0x24ec17d861b0ba2 0x2afc0f48e6903e2 0x97c1cb8069149e)) (q (w 0x1a601580250192 0x1c7c43882d90e89 0xbec1508a7513ae 0x6140c6802b0562) (w 0x35ec3a240d780d2 0x275c0a0c71f10e2 0x35c52f82a114ea 0x1a40c2802b048e))) (q (q (w 0x21146bd873c81af 0x5060a089d70e32 0x21141a68adb044d 0x44c42541898e32) (w 0x21c437d87450a02 0x17840c4411393ae 0xa8417d81131586 0xac06b85810282)) (q (w 0x3240c2816511a6 0x35e034850d004a 0x1d1442580650a01 0x59401589d710e2) (w 0x1a032c0c900d2 0x80c2348671054e 0x271c646819300a2 0x14cc2cc8391067a)))))) (q (q (q (q (q (w 0x16e413582850502 0x375455583cb17d6 0x2d7404084651472 0x6144fe40078192) (w 0x44c00388448227 0x1b5401286210ac2 0x63406b80651076 0x19439e802b00d2)) (q (w 0x1ccc04084a6800f 0x32400386cd0fae 0x1f5a003c069031a 0xa743668081141e) (w 0x1c03b80c9031a 0x1c14e87cf00d2 0x248a003c02b0276 0x20fc07a80ad125e))) (q (q (w 0xa8470b8d7f05fa 0x74449d8d7b138e 0xd3416c829d03aa 0x1f6c43f874917e6) (w 0x94469802b0e46 0x1960038069030a 0x1cf401580d1087d 0x1d3c39c8aa307b6)) (q (w 0x3240328465000e 0x7444fa893a81a3 0x32404082d9036a 0x274c135861281af) (w 0x35c3908e8d0b02 0x35e0648465030a 0x32406b85e510f1 0x36b416c884481af)))) (q (q (q (w 0xa246bf8edf015a 0x74431e834f0c26 0x9430680c9087a 0x103c35b8b8c8227) (w 0x2fac4b08561036a 0x35c089893b04fa 0xac21e80d10102 0x1c0348185004a)) (q (w 0x25a2068c0c900ca 0x1584310850d14f6 0x1f84232802b17d6 0x9403287cb1546) (w 0x3440648069000e 0x24f42018c3c80cb 0x13341dd80ac81a3 0x7dc17e8a7b0daa))) (q (q (w 0x35ec4e382ed0542 0x6d40e8893b17ca 0x47c1a682d91afe 0x1b0c36686e519b2) (w 0x10f400380d100ca 0x94469802b0192 0x1e0348185031a 0x90c6bf8e550159)) (q (w 0x287c54c86d519ca 0x72c0158a7b0b52 0x24c0e886c91a26 0x1a40c68025000e) (w 0x1b7465886d68057 0x336401586e50192 0x1a40c2818d0d86 0x16c1078b8a8057))))) (q (q (q (q (w 0x1884672854d0486 0x16a42868a1f1532 0x1a4064843d14f6 0x9400380930396) (w 0x744718858080cb 0x63401280070126 0x326064843d00d2 0x2c8c1c8835b0485)) (q (w 0x1e8413f879e81a3 0x9ac0648d1319ee 0x744015806501a2 0x9400380930396) (w 0x940fa82ee8057 0x347a032c02b000e 0x188417e850d07f2 0x325c0378a9d03da))) (q (q (w 0xe3c1ae835b01a2 0x1c049802b00ca 0x943068bc500d2 0x1d14303873c800f) (w 0x181c11687d6804b 0x273c0038d1a8057 0x1a60e8876280cb 0x52c1dd8d2b1969)) (q (w 0x149c01488590416 0x3262d38bd480df 0x3464dc8ce704c9 0x35e0b281591d3d) (w 0x19045c589b50671 0x4d4029815e8227 0x37bc0ac40538272 0x214c54387e0826b)))) (q (q (q (w 0x4ee419874f10f2 0xeea0a0c12d10bd 0x10b42c5414b8416 0x4e20c4c6410872) (w 0x3445c541d9936a 0x14c06b40d18c82 0x16409c41f582ca 0x26b410482688407)) (q (w 0x1f840a08878844f 0x8a6419874f10a6 0x1072113c641044d 0x3a41bf423f80ba) (w 0x4404a4243837a 0x2cec42940958016 0x97e13d8d8684b7 0x9fe4e780071831))) (q (q (w 0x1b12140c28b1579 0x31a2142c749050e 0x37fa14ec28f0c82 0xe9c57182fb03e2) (w 0x21441641c38386 0x2b8463d42a78e92 0xabe0d386410d7a 0x18f2158ce8d0d89)) (q (w 0xd5c3f042bb8572 0x56216cc9470e1e 0x2464134405380a6 0x162c1f6859485db) (w 0x162c2148bd485df 0xc3628d86410a3a 0x121426e877f168d 0x29c00380d28637)))))))) (q (q (q (q (q (w 0xc762f78bf8814f 0x85c07f434585de 0x1ba418b874c81ff 0x11c46878e04842f) (w 0x1ce43a1807718da 0xde65d18706869b 0xf921bfc0771afd 0x18b21dac34b08f2)) (q (w 0x185c2ee43b98bc2 0x186444c874e8777 0x161431a84df0ad2 0x2ddc1bc874e8783) (w 0x1cd426f87390e86 0x133c1e04379800e 0x23bc483858506f2 0x3ada1bcc749004a))) (q (q (w 0x2ddc383874f09be 0x161439a87430e72 0x134c74f84888783 0x1c39a835700ee) (w 0x1d243a78b770e0e 0x2d921e5c7430e72 0x1c39a835717ee 0x2ddc26f83cb0e0e)) (q (w 0xf2e3a187390e9e 0x1c1c0038da90e69 0x1d2a1edc74d0e9e 0x2ddc1e583db0782) (w 0x1c26f87430e72 0x191c397846e8783 0xf2e3a7874906f2 0xf041e58e0306fd)))) (q (q (q (w 0xdfe3a787490c8e 0x3a7c1e0c4d31ac5 0x1d221e5c16502ee 0x1de3a780770aca) (w 0xdfe1bf874512ce 0x1da1edc56114d9 0x20f203bc37f06f2 0x135436d437f974a)) (q (w 0xf9636a86071c5e 0x49609081250e1d 0x1f421f6cc1b10c1 0x29a092c9fd024a) (w 0x7f441543f9887e 0x1e404284408807 0x31b433c44398c82 0x113651789828883))) (q (q (w 0x1572234c0071431 0x283c3a2415582aa 0x35fa235c7490d8a 0x5c46ba446f9c92) (w 0x1eac0b886ca892f 0x182c7038bf48943 0x110437f44a791de 0x12be0c38a608883)) (q (w 0x110640a84410dbd 0x44e19a85d10225 0x297225cc4651929 0x2bc14d44bf800e) (w 0x131c37444cd8476 0x24c05344d78e9a 0x1f9a26dc0ad106e 0x3ad43fa43118622))))) (q (q (q (w 0xc6e096831a89bb 0x1c36783430dc9 0x1b040b7800089c3 0x1b5c54186c50daa) (w 0x1b941ab86c31d86 0x1b3c36884e10d9a 0x2f72270c33d000e 0x138e31d863502e2)) (q (w 0x30b2279cc2f088d 0x101427944f78b52 0x2e2227cc7eb0fe6 0x5c43a444fb86b6) (w 0x1cc2291c7f50dbe 0xb7c0ad44a18942 0xb7e008806d01c6 0x1fc2294c5af1671))) (q (q (w 0x1fa400386070e5e 0x10f41174531800e 0x8be298800717ee 0x14c63e38bf71b01) (w 0x1602299c007053d 0x276c1804535958a 0x14ee22880350a6f 0x14da1f4c00707d1)) (q (w 0x1d2229bc53b005a 0x379a29dc6df00fe 0x2c35e84691752 0x153c0ea80928a9f) (w 0x14b22a7c43d0042 0x842468a9118b6 0x153c0038bf7087a 0x91b)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,58033051563499017048899616),(1,2312447264809442618846977190068263),(3,1581239),(6,1026919682631073927),(9,1026919682631073931),(11,9187320821904978485377),(13,657604719695413264),(14,8657961041),(16,639039),(17,3948013103325701726225),(18,15436013598),(20,8670974130622171545768),(21,1035930176863264800),(29,10470039580),(35,7822338328240803946633),(36,534850550014494001255939178630),(37,136348032794686),(38,9187482954240879911051),(41,66497856892333821558685842),(45,1058470172212813963),(50,63),(51,580990743364288526),(52,1040455772025577647),(55,5030639291597622262490015802450088),(59,14832697374),(61,1121515066753458342),(62,105563585986593),(68,704545),(69,8523395675534191108231),(70,125358218354833),(73,136901748514982),(74,113259563843727),(77,120960171901073),(81,136351656706110),(83,1523798),(84,105561438167087),(86,16241320023),(100,8781708649256818671788),(103,58033051563499017048686621),(104,8670987650768647348394),(105,1491030),(107,66498004475290311619412001),(108,2031646),(109,128655075237994),(112,122601318244367),(114,8523183985458433097807),(115,8486222929020267913263),(127,589330490176081319124530413707),(129,1115157053278122909712430984547846095248736273),(130,14228807835),(131,9150449837458353037343),(132,64878769872943),(137,606664070164352054045642809514),(142,105561237151806),(145,26296534910080986386735122),(146,102265050619931),(149,87969588183121),(153,58033051563499017048948768),(154,544751652587908354480348020884),(155,7084198286085813821478),(157,4746593934770302373953888607191087),(160,3948013104425213583391),(162,8590901303),(163,105565264421038),(164,133605830910133),(165,601709892007997351097147957386),(166,71032878431570647573446791),(168,71939572589096243238879400),(170,71939646596765414170345615),(176,292181355543848785120500170783),(177,1116998271173402655),(187,85771571175457),(189,564559297494813218815700213896),(190,391858252256043039),(192,1053968762011246606),(195,1035941169831927838),(196,1058470172212961421),(203,29922832695026112912244742),(204,873790146729820294),(205,873792345753075846),(206,873796743799586950),(207,124804368777350),(208,14905419600110310195234),(209,873793445264703622),(210,75262753561002664510480513),(217,107214464712872),(223,10847144907794660253702),(224,10847144912192706764806),(225,75264598411070212209500329),(226,12214837311),(228,1121499123834757255),(230,75264044918660065658118289),(231,69823804938909941658673325),(235,819750800968704134),(236,8781708649255476093074),(237,136905574170785),(239,75263454510241022623727670),(241,102262097829915),(243,297137347494716231541116469282),(245,1121523865866567874),(250,544751652661722347974299893793),(253,14832787611),(256,145657470238023673188372106724925753237521),(257,102264984453263),(258,10994736881380184383498),(262,133605830910135),(267,1116976274834137118),(269,837765199746654346),(270,1053937981860438154),(271,1053944578930204810),(272,1053944579064422538),(275,70730388533078430749868174),(276,1053955574985621586),(277,8781650092015563948176),(278,1035893341076021280),(279,13893034048),(287,128656686538895),(289,35667111960142563678347289),(293,869290396802613392),(294,216198623455862798),(298,70376865062974),(299,70376462180407),(301,128651182596171),(303,34156102363165156679475231),(304,1094506113641406611),(316,3947895998188370518033),(319,1523775),(320,1058442131310518411),(321,7600923349562013057078),(322,79169199677470),(333,105564995960976),(334,1004398935513636999),(337,562982392705753130),(339,113257214238735),(340,2028404386284037923462673126735878),(343,579424553153906724231464738985),(344,43525941701110664744263710),(345,11289920815357093109778),(349,1094501715326443695),(355,837769598330101906),(356,8929070911221921120426),(357,1089973376486105234),(361,100066296062006),(363,579410949122545413347697352758),(364,102265050898493),(367,4462655047742850250367179798225035),(370,4464643538427195088921),(373,35967941480513217115717658),(374,589322027769149009063056818322),(375,8781708649256550039720),(376,4353683833214512390166),(380,508950193299922958),(385,297137347494756763937762803746),(388,1116998272919207993),(390,71335294344910041798787232),(392,927847086555775009),(394,16241918039),(396,122407908650548009959440401),(397,39549036084578880386766640654590631967),(398,136905506963637),(400,8966158013464540741662),(401,32989308665898),(402,1089973376687399081),(403,8781717661405217792170),(404,32438948806682),(406,1071978771065102414),(407,8965928365623847772328),(409,58033051509449222906961949),(411,12953428121),(415,4722659249284574347289),(416,4722659249284775673885),(418,75264598460616408066244776),(419,75264044981717607803781277),(421,75264044986221757186965661),(422,954878023122075678),(423,9187518993483259306153),(424,73449143448125039587704966),(425,1058470170803527855),(435,11611144321),(439,8412715217688131215505),(440,1826894),(441,355825057190502431),(442,292766964349403167),(443,8412710708042062643357),(444,133605494808606),(445,486447589735653418),(446,463901001410535438),(447,8633490607695339315226),(448,216198623455862801),(450,8965964399369407094918),(451,38689795484596856615796783),(454,563009333223759931),(468,211692274780987406),(474,75264044986214058323845265),(476,1103450635766685788),(477,75264598438093461523153074),(480,1121510117407400081),(481,589328375662908828270603133070),(485,9187410899393808179233),(486,516151),(487,12027736546106405347334),(489,1094496767792570446),(490,4766930814040091064588401508540555),(492,113263121064070),(493,1049463515666767942),(494,126457663250566),(495,66801121247810366739685512),(496,1053928083101188175),(497,891353100413998297987756130342),(498,905307647405645840),(499,26297272667242947357605896),(500,12281888846),(501,8781695141208057848014),(502,1876082),(505,16711819465),(508,133053390258238),(509,134152633655415),(513,8634004010904221769771),(516,66498779342142890883367052),(517,999920077045473433),(518,105563586428961),(519,1094503917638443174),(521,508942496047685664),(523,128657693196491),(524,113263389532298),(525,1022411130838671439),(526,128656686538890),(528,75263823598273473931378833),(530,1089976668846030870),(533,1071985919098724522),(539,12886327414),(540,67404108463084893775323151),(543,133049497608254),(544,68916889240301573865930768),(545,43985767317518),(546,43985767284750),(547,43435675926542),(550,7121235909212182601754),(552,936862535504150670),(553,1040428282691068039),(554,923324245609709713),(555,61579832451147),(556,4612194960922563051549),(558,896260311613825055),(559,927847086018650154),(560,70376462409790),(561,8670987650768848928940),(563,71939498793112199188775054),(564,12281888830),(565,8486150840086792749070),(567,136348032696382),(568,1026937277300465858),(569,1058448728514674830),(575,7986897008),(580,571986937804114269992246542368),(581,14228807826),(582,1053956124809027719),(583,12885868608),(584,921064870356481043704182112306),(586,133049564938353),(587,38689795484595757036855313),(589,292768064666468384),(590,1121523315976364201),(591,544997684231733304),(592,864791193677381665),(594,136348032516158),(595,8633895960801075454031),(597,465519862336850895076083253388),(599,69520835231397229777051678),(603,294657235622406032119751196686),(604,4722875449006468112401),(605,531473140380483606),(606,531473140380385302),(607,1499254),(614,515041091312990820105259696264),(618,136904701452441),(619,1116976276444995614),(620,50583642456090),(621,133053189242999),(622,58033752566804211332284463),(624,73450766761588680808701968),(625,4390617856507155570705),(626,9150638968849547518027),(633,8486367008470524755982),(634,12215058455),(635,1094503917571063974),(636,8634112159968783761422),(637,1094480824873951402),(638,463918595744325646),(639,4353827965996116467737),(640,576525628791570463),(657,105562780860449),(658,194621209395299),(660,1044962121035997319),(661,16242229475),(662,16242262243),(663,8633913991687494156302),(664,105565599481920),(665,824256050131959952),(666,105564794175550),(667,8191291231262544945287),(669,79172353777679),(672,12953493661),(673,133049497829438),(674,391843957598208031),(676,71335294344913888814252206),(677,4243021385370123362333),(690,68727396507710),(691,4612203964823819771933),(695,128108541313192),(696,136355079839911),(697,136355079848104),(703,13060808273374600577066),(704,11677450286),(705,414381199000559647),(712,8781708637711678005421),(717,3800421136337515831313),(720,73450951463264431780536494),(722,15906717868),(723,15906472108),(738,4722929496051092512797),(746,136905506840755),(757,120960172171409),(760,1076488417939357864),(762,134706416484532),(763,136355885252788),(775,136905439895721),(777,127005875372207),(795,355820107844632593),(798,127005875388591),(806,1094477526070108243),(810,12953452697),(811,14499438098204019736582),(812,14315123789751604543522),(813,2312442300355490579888528234397714),(815,15089887040847405711394),(817,14647165183078376472610),(818,14794739135668052885538),(822,3186983),(828,68916889222287180860432529),(832,80273610948638),(834,3187043),(835,14647165200672710262850),(836,3318087),(837,14942313105852063088706),(838,15052993570294320398402),(846,3318109),(848,1035908187906162790),(850,80273610948720),(856,1089998668675989575),(859,9187523497083960484006),(860,1053922586415644778),(862,15705358563),(863,16040878255),(883,702645109115854879),(900,3948017612972643278879),(919,1892559),(937,126455515504777),(939,102816552321087),(941,837749804301860922),(943,864771402066083904),(947,927821796849270862),(949,98967590600790),(951,80273610948698),(952,396364600662482975),(954,1071970524526592160),(957,134156727894228),(963,98967590600828),(965,70729023194730019282083854),(974,8486430099000838242392),(1028,4612194984015730270287),(1035,73450914551760239067619503),(1036,7674696810111240904840),(1047,1094477526070419594),(1051,16644980855),(1068,9150625516330956480680),(1073,10470252679),(1092,105562780344367),(1093,1026942225639678146),(1095,4464621029227030569039),(1096,2287612463763440263185),(1097,544983389170819097),(1098,1094503917638443206),(1101,8633490607695070879803),(1102,74962182506742967994745030),(1103,100617059221639),(1104,100617059246215),(1106,508942495779250208),(1107,864776897878794299),(1109,121509860958346),(1111,16644882551),(1113,136351656632407),(1114,16644489335),(1116,12885950582),(1118,8965991420966902775942),(1120,109962371203209),(1126,999913479975731353),(1127,80273610948694),(1128,4722659249834732945440),(1132,80273610948732),(1133,869296994744795292),(1134,33853022344527157685223464),(1136,14899863727),(1137,136127569817955574348880391086603411529738),(1138,16644014199),(1139,35667554709024130031992854),(1140,1117005969500332110),(1142,105565331054656),(1143,12214788126),(1144,819735405792378934),(1145,8781442908839042203787),(1148,12214829175),(1149,1121529912374952103),(1154,136351925067834),(1155,16643973150),(1156,119309226680439),(1159,106115422896301),(1162,103366643826827),(1163,8781708627814328426662),(1165,1117025761380720704),(1166,133053792837696),(1167,1094504467595583658),(1168,1949903),(1171,8707854109071897878667),(1172,10201604120),(1173,16644874359),(1175,14161469587),(1178,103916131229862),(1179,2312459644815663473045342135771150),(1180,68916889258320375925964945),(1184,1044962120432017583),(1185,1040432130981970062),(1186,562985691509030944),(1189,69520835551155551428149270),(1190,71032878431570647573921986),(1192,130857387450534),(1194,4722659247634971361311),(1195,107212048482320),(1198,1117026313418997970),(1200,216198623187427342),(1201,1035923583082487942),(1207,102816619372691),(1209,1071985917487980717),(1212,8523395675534191083655),(1216,4722911482202070384665),(1217,517946946456313882),(1218,563012083009732650),(1220,1026919682631098536),(1221,67103352463986954932011022),(1222,103366643761203),(1228,2170465435547780508135207559380998),(1233,24181431194046605044023303),(1234,6604465837232600956950),(1237,68916963063313269505253570),(1238,71939720181062681064751242),(1242,1071985919098314891),(1244,1071985919098216587),(1245,4169243409676597600270),(1246,409872651033993247),(1247,1071960626908471438),(1249,6973445756352802979872),(1251,32989308600346),(1252,95667175825457),(1253,79169199677487),(1255,1572927),(1257,563012083009585200),(1258,7084252354570109820987),(1259,70375657103422),(1260,1026942225639629000),(1262,864790646137094288),(1263,1121521666105114818),(1264,4612231018861204095058),(1265,4280162589091381600311),(1266,544997684567400496),(1267,136903694622889),(1268,133602945179814),(1269,563012083009781840),(1270,133605831188693),(1271,122060287877280),(1273,1103488024061411484),(1275,1094477526070542490),(1276,106115422855322),(1281,119310837670022),(1282,133603213631638),(1283,133605831123122),(1284,6715398548333900587023),(1285,1094498968359362743),(1286,4612095881731566354463),(1287,4169428079254035374094),(1288,68727597850686),(1290,270248416054075421),(1291,7084391996402779259034),(1292,12885868606),(1293,563012083009732682),(1295,136905574047905),(1296,1026940025743884441),(1299,571997214079711165617330774162),(1300,134702725243050),(1301,515043509127709532471063355532),(1304,109413689245831),(1306,8966176093294126809288),(1307,4612194960923368357905),(1309,12953428125),(1312,1049465722005545138),(1313,4353949547791886106646),(1316,15503966415),(1317,1116994972370542650),(1319,106114214789265),(1320,481917598943272974),(1321,8375384821547146109007),(1326,1572982),(1327,1035928531555958952),(1329,1022383642846748742),(1330,16712106197),(1335,216198623187427345),(1336,9187577554025263325362),(1337,1925327),(1339,544757697290793403921059741836),(1340,12953551001),(1341,15772475614),(1342,2312459644815663563120083932143647),(1343,8781650092566125297799),(1344,136905506881749),(1345,127005875183751),(1346,12282380423),(1348,136904701575337),(1351,1121529913046130869),(1352,1040455772629557383),(1353,130304678666394),(1354,71939609680759267473612934),(1355,824241199207899162),(1357,128108541313191),(1358,1121529363558727847),(1362,1121523865530933436),(1363,1121529911972389045),(1364,68727396114463),(1365,360331405596811281),(1369,102266258841655),(1370,9187505488733436240066),(1371,1071953480082833547),(1372,70374583156791),(1375,106114617516192),(1376,128108541386920),(1378,12885868591),(1379,1094477526070583465),(1382,16711876725),(1383,1099011915446534354),(1385,37783101309053013278023727),(1386,8781713157805590585550),(1388,74962366992199753001500882),(1389,15772401839),(1390,1094504467595583690),(1393,8228121655819296432297),(1394,83566574952471),(1395,1071983720075436198),(1396,819750801304248454),(1397,136355885252797),(1398,73450951463264434129584322),(1399,7919394838),(1400,117112015798416),(1401,100065758928919),(1402,133603213631654),(1403,65289816489413132611166344),(1404,481935193277063182),(1406,1062978719843737770),(1409,71939646596776408078729384),(1413,136904701575369),(1416,136903694917813),(1417,134706416484541),(1420,136905506881717),(1423,1094478076094898330),(1424,1121529911972421813),(1426,8966153550553756844200),(1428,71939757254709658328088714),(1429,8781690634858308878470),(1432,1121529913046376658),(1434,1094477525197996179),(1438,136905574113449),(1439,1094503917571096749),(1441,73449401725068867697614982),(1442,4722659247634904244241),(1444,124806650757288),(1447,9187568541327712329888),(1450,133056343048254),(1453,136904768463029),(1455,12953452689),(1459,74962366992199753001402566),(1461,1035941176878358592),(1464,1094503917571096746),(1467,1026942224498704541),(1469,819754099772031030),(1471,133605831155925),(1473,1094503917571113162),(1474,14564352146),(1477,8670987650768647307402),(1479,106115020095645),(1481,7121294492848293650486),(1482,8117414157133615882380),(1483,70427603630808318149271692),(1484,128106460790951),(1486,1040428282691272873),(1487,74961924229805187802718374),(1488,1040453571927949366),(1490,481935743771074586),(1491,134702456807590),(1494,508963937799643153),(1495,11812470913),(1496,873796744135131270),(1497,8966135548799832473746),(1498,1103480874954039442),(1499,508942495175229454),(1500,127005875363990),(1501,3800277003555106447374),(1502,71939609680754869359984774),(1503,8966176092743834116266),(1504,837748699420827695),(1506,1876088),(1508,517963990765748250),(1510,481918149437308975),(1513,1071983720074961031),(1514,8781713157805590560972),(1517,564567761451555789184804585629),(1521,79170139185167),(1522,113259361722383),(1525,4722875446807444717585),(1527,396364601467789343),(1530,12214788186),(1531,1572993),(1532,136905574211810),(1533,563012083076890704),(1534,927847080649941007),(1535,133604757184693),(1536,1121524415756705960),(1540,133605830647955),(1541,98967590600734),(1543,6862837382490133626910),(1546,589328374592853540312551121064),(1549,1990885),(1551,13825482830),(1552,864790096045736000),(1554,60150922525369571753476231),(1555,102816283992218),(1557,12953395345),(1561,14832787602),(1562,71937949244090909535092874),(1566,15503966383),(1570,1058473471284658342),(1575,106115422920864),(1580,14832705692),(1581,133603213631623),(1583,355825057190371342),(1584,128651249950750),(1585,70730277951709674915332236),(1586,8781690634856295686279),(1587,128656686153840),(1589,13087752347),(1590,1026937277300359313),(1591,1071953480082710663),(1592,1004399485672153223),(1593,8228121655819296432294),(1599,391843957598109727),(1601,954879133305340103),(1602,614090199095229372318837227688),(1606,32989308665882),(1609,1089973376687440038),(1611,8412557571358731853959),(1612,8412715203391997026449),(1615,7121262966551994310710),(1617,900812294585450633),(1619,7969808679346547925128),(1620,927841582420713487),(1621,106115020071065),(1622,106114214731921),(1623,517963990832963606),(1624,4612167953620597465117),(1625,576525629597016126),(1628,1002761658176755697778466242579),(1630,114912791191690),(1632,130857656164558),(1634,12282093703),(1635,15973687457),(1636,6862670706971515273230),(1639,1121530459916198038),(1640,136355684073591),(1641,9150657044280012767398),(1646,4169256928722152636430),(1648,134156727894237),(1650,1103488573884522677),(1651,1071985919098495146),(1652,1695919),(1654,355810761995763743),(1657,9150679563924799938729),(1658,16644989123),(1664,106115489980585),(1665,4612194984014454849553),(1670,1121515067021893802),(1672,8596759261228663439377),(1674,116561924391024),(1676,4464630029828476837910),(1677,1491007),(1679,1121515614361501830),(1680,16711983320),(1687,1035911484024561697),(1688,1099011913835569335),(1692,8744693534779314937998),(1696,842259452384034902),(1704,133603750527158),(1705,16712106137),(1706,522480784801194034),(1707,1121523315976298665),(1708,9187573052624927580329),(1710,562985691509096480),(1712,133605830836370),(1713,118761148645521),(1714,576525628791447583),(1716,4612194960923368349713),(1718,73451025250240727960830086),(1719,68727396507707),(1720,1117021362663121002),(1721,1053947876390469691),(1724,8412692693643553161369),(1725,562982392370028573),(1727,8590901310),(1728,8590901307),(1729,1071985917487882413),(1730,4612194960923368480800),(1732,1121523314097250473),(1736,126456051982423),(1737,71939609689766466527002792),(1740,8781474434036165386382),(1741,8412557569709464420508),(1742,589329584920792334981152489639),(1743,7158160957197448724614),(1744,1026921332435419304),(1750,133051376918556),(1752,8633724794875492786192),(1754,130857454854339),(1758,1094477526070435995),(1760,1103507265045233832),(1763,12483518599),(1765,534850549461091679044518412422),(1767,873798942822842502),(1769,927784408554381371),(1772,1094498966547349657),(1775,4722884446860411002942),(1777,136903694721205),(1778,15436529783),(1779,16242229367),(1780,4722659249833994739744),(1781,136354877857822),(1784,589330491504476598004994293930),(1787,136905507012789),(1788,465521978325794411181817249814),(1789,74962366992199753001443526),(1792,1026919682966642856),(1797,4169446095851568226321),(1799,3947873480190233665565),(1800,136351656632410),(1801,1094500065857601704),(1803,1053944574902657067),(1804,1053921483010998288),(1805,136351656673399),(1806,2031745),(1810,1116994974384054330),(1812,106115422855328),(1813,136353267245134),(1814,873798944970449034),(1815,136349106495504),(1817,581899223679500101791895584924),(1820,869297544030847121),(1821,136351656632432),(1824,15436013658),(1825,126452159668311),(1826,16643973210),(1827,136349911801884),(1828,16643973232),(1830,67404698817491529485705280),(1831,7158178974346951868550),(1833,1058449279075877039),(1835,1121527714358689959),(1837,1053944575707963435),(1840,1103514962096447634),(1846,134703127896240),(1851,8781690634856765464745),(1852,106115422920880),(1854,7986896926),(1855,128658296463466),(1858,126454307151900),(1862,4612194984014454841361),(1867,16241319966),(1868,68916963009263475698696345),(1871,105563586494497),(1872,878307482668359705),(1873,75264155693714945510752413),(1874,1035927977369919527),(1875,75264044986221757187235997),(1876,126456051982448),(1877,1121515067424448672),(1878,1071983720276607150),(1881,8633954479007049834522),(1886,73450656103665879947215002),(1889,73449401725068868234485894),(1890,69520835551190734189494319),(1891,1022419930287661190),(1892,9187519001731811262621),(1895,1053896194982010910),(1897,8412557569709195894923),(1899,125904550895649),(1901,16712007833),(1902,581012736281559062),(1905,950324398467506198),(1906,75264598415575463050444968),(1907,4353895519991332724758),(1908,8560262142083443318919),(1913,580990743364321294),(1914,98967590600833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577220 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13dc21e883707d1 0x24c24681d507ae 0xad454e43e983aa 0xad60498c5b150a) (w 0xfa415a88af08d1 0x1d3215ac43d0042 0x29fa1f4c70302de 0x8b46c044698852)) (q (w 0x275c3eb448d814e 0x10bc234448d891a 0x187425683bc88d3 0x1c562454f87e6) (w 0x5722aac5810aa3 0xae407189c91386 0x10f40108ccf05fe 0xad46e3822f17ee))) (q (q (w 0x63c0b284690992 0x354c00580070eea 0x29fc216808b0c2e 0x7544ef85af156a) (w 0x3c294853907ae 0x3c55a8979005a 0x22e28185290a72 0x75417d85d10c39)) (q (w 0x14b2045c08b1522 0x22e0458a9114e6 0x146c0b2802b0a69 0x29c281843d0042) (w 0x12320c7c00f08e2 0x594053800717ee 0x63c26789d90a32 0x1c21e802119d2)))) (q (q (q (w 0x11c428185370116 0x63e2f6800f0a7a 0x2b3a117c02b0aa9 0x122c0c7808b029a) (w 0x2534567414d8016 0x122c0c7808b099e 0x8ba17fc00f0016 0x24417f851b02ca)) (q (w 0x10f40108471029a 0x29c281808b001e 0x53660d818f14ca 0x16040458de70aa1) (w 0x10f4010814d19d2 0xac0534021856a 0x22e66487468057 0x2340a6ced70fdd))) (q (q (w 0x236003840d1d3e 0x5946b184d302c5 0x1c1c1c186e702ee 0x6a44ee41638e2e) (w 0x63e193858c82ef 0x8be28c8d790a2d 0x37c215ac4851db9 0xbfe0da81f715ce)) (q (w 0x34a175c34305d5 0x155a193c2e70c16 0xae46b043bb8776 0x1d5c55982d287af) (w 0x11a61c78c14885b 0x1e412c86b10889 0xe601c89a284b3 0x40608184930201))))) (q (q (q (q (w 0x274c57c826b0871 0x194659410380ca 0x63c6738e528873 0x1f02222c2150b5a) (w 0x150c4e78007079a 0x8ba246c87b092a 0x146a249c5030316 0x31121e1c5030786)) (q (w 0x3a6224ac1f103d2 0x184c45745298316 0x1b3c23280e48a6b 0x33146e7808707aa) (w 0xafc17687e71772 0x11cc2d887ef0fca 0x1c10a87f503a2 0x158412c40e58c7a))) (q (q (w 0x966135846517d6 0x1fa439a80eb0849 0x33a43f342bf800e 0x1fd4367825905db) (w 0x82c61a82630516 0x2a241658c210022 0x130426387f900f6 0x16c40e88bf7057e)) (q (w 0x1c07287e90c7a 0x74415b8c9284b3 0x1c3c680e50c7a 0x6740d680fe856f) (w 0x1f9419282b70596 0x228431e85b103a2 0x1e3407282590de2 0x8f448f40e5800e)))) (q (q (q (w 0x184c0f88e011842 0x1c3f7840f0572 0x1e34072863d03a2 0x1c24740e5800e) (w 0x18f207fc007123a 0x244047875f0586 0x23e003878d01fe 0x319428f89850ff5)) (q (w 0x98c55b81f70ebe 0x1fcc3c685b103a2 0x24600387f501ca 0x1b3c3fa8bf71a21) (w 0xade1df82f884b3 0x1e3413582591282 0x1b3c04787e70fea 0x23c04a8091000e))) (q (q (w 0x250415b82ec811f 0x1b3c3fa829f03e2 0x23c13389430462 0x1c3c685b103a2) (w 0x1e457a89ac811f 0x24410985308123 0x250c0e885b101fe 0x3943c6808f00f2)) (q (w 0x1c3f485fd000e 0x39dc0e186428123 0x3fc04887f90a66 0x1e413389430462) (w 0x1e342d881d1011e 0xaec610408f800e 0x1c3c6828b051e 0x1e34309808f01fe)))))) (q (q (q (q (q (w 0x24dc3f5408f800e 0x16a46b640918fe6 0xb4413b800281cb 0x271c1948a5104a2) (w 0x49c32b40ff83fa 0x70407f866f0252 0x9341d4827704e2 0x298c4ae40ff83fa)) (q (w 0x4a6150863c824f 0x706376837d0df5 0x35fa0e1c4f70919 0x2043d842139bca) (w 0xe8c1a942318d96 0x7dc6fc4259874e 0x1efa138c1bd0752 0x1ea213bc6ff01da))) (q (q (w 0x34c30580db03fa 0x31fc0f2824e856f 0x191c43c41e5836e 0x313c5fb42bb90e6) (w 0x170c589861a857f 0x11f44d285de8597 0x3a94165848d1dba 0x34c31c86350d7a)) (q (w 0x191c5fb80070f7e 0x191c13b8c670e5e 0x128c00380d30982 0xe4c1af8e1d09a6) (w 0x6f403342cb97ee 0x19c03f874e80cf 0x1c3e286e510e2 0x382c3a7406797ee)))) (q (q (q (w 0x214c033872f183e 0xa54165887f0dca 0xd9c1358ef503e2 0x313c5fb82bb072e) (w 0x191c40f406797ee 0x14642368ab51a2a 0x13242678c1f06e2 0xb462bb84428597)) (q (w 0xf418281e70b7a 0x5cc20f80a111c6 0x7ac076808308ca 0x207c3e287050dca) (w 0x1c3238865103a 0x7fc0fc819317ee 0x120c24c41e78c1a 0x3ec01e88dd09d2))) (q (q (w 0x7e401c80a11332 0x5cc041881310b6 0x107c47183050073 0x1bfc09586df04ee) (w 0x345442d88130f7e 0x186c2f081e710fe 0xa5416580e70a7e 0xec0d581dd03e2)) (q (w 0x13040ff81931dea 0x9ac5fb800701a6 0xaec26484cf09a6 0xe5c1b38067057e) (w 0x38745fb839306be 0x3ee5a78bf680cf 0xb24755835d1de9 0x38745fb8007057e))))) (q (q (q (q (w 0x1b9432386de8257 0x1f1432387be82e7 0x4aa0ffcbf7000e 0xd9c77a412b83ee) (w 0x38740958b191d56 0x1f6a033cbf700ce 0x7f40338e5b0c8e 0x191c40a40678576)) (q (w 0x26342a2412b903e 0xe41e742bf83ee 0xf407e806b097a 0x28404f81bb037a) (w 0x9ac2f0868912c2 0xc141c8861d0342 0x3a406981e5057e 0x1bfc00e87490a76))) (q (q (w 0x18e431a864710b6 0x2fdc0fc8193000e 0x50c03584ea8073 0xd6409f84870906) (w 0x19fc06a811b017a 0x68433289990d3a 0xe0c15f830505d2 0x7e40fe819317ee)) (q (w 0x1ae07481bb036e 0x9f403f896101a6 0x207443f874f0e0a 0x2fdc003803910ca) (w 0x219201cc17303fe 0x32e204fc85b0c8e 0x2840d08999007a 0x64c37f801d060a)))) (q (q (q (w 0x1ac382403d83f2 0x107c0dd803d0c8e 0x2f1413589df12c2 0x2bbc25d82bf0722) (w 0x18e431a807f03ca 0x27c09581ff0c1a 0x2fdc00380d30982 0x1d3c323874880d7)) (q (w 0xe427a806a817b 0x2f40b98bf7000e 0x21c413e8bba8073 0x26aa035c07f10fe) (w 0xcec2ef8a0703f6 0x1abc1f18521091a 0xdc418282a10cbe 0x166c17982f5183e))) (q (q (w 0x1bfc00e8ea510d6 0x2a2435e806b0c8e 0x18340fc81930c6a 0x7740d5809f0256) (w 0x13d406981730c72 0xd7477a81ff017a 0x63401d803906b6 0xaec0b2818b030a)) (q (w 0x2fdc00381f700ce 0xf1424088dc81ab 0x7f405d89990566 0x64c0fc86650cee) (w 0x6ec124803c8177 0x40418280bb05ea 0x64c31c86350dfe 0x79c60f403d83f2))))))) (q (q (q (q (q (q (w 0x1ac29f856b0e5e 0x107c01e864704fa 0x13044ef84bd17de 0x13d40698aef01aa) (w 0xd6c77a81ab03ba 0x2f403f803906ba 0xec0b9812b013e 0xaec003863503fe)) (q (w 0x6340c2818b02ca 0xe670e806717ee 0xe470b86471cb5 0xf61358ef28073) (w 0x1c12033c53d1b81 0xe4c5fb40bb8c8e 0x3f61c0817281ab 0x2fda080c11f0651))) (q (q (w 0x35ec43f411b8722 0x5cc126827d1782 0x21c4323886a827f 0xe5c2868a888287) (w 0x79e2ef848c83bb 0x46c01ec0390079 0xe422b857c8237 0x319a0fccc1f0576)) (q (w 0x50c3978bf706be 0x15fa0fdc1ff037a 0xaa41558685009e 0xa8c4e383230cb2) (w 0x7e42ce81fb0fb6 0xcf401c881310fe 0x64415d809f0236 0x50c39781bb036e)))) (q (q (q (w 0x18e44dd81ff037a 0x3bd2027c1730072 0x6341ae835b149e 0x191c427411b97ee) (w 0x63401e8396836f 0x2ea01ecbf7009e 0x2fdc003827701da 0xf4128404f83fe)) (q (w 0x5ca01ec0390c72 0xa5405dc0bd00fe 0x2ea076cbf7007a 0x3b41cb81bb831a) (w 0x2fda076c03d17ee 0x17c20ddc03d0376 0x2d6c60f861d099e 0x3bd41c9808505c2))) (q (q (w 0x387401e8bf7017a 0xe5a076c1bb01da 0x2ec0c681f98526 0xf601e80ed17ee) (w 0x17aa076cd9d0ab1 0x2eba0fdc4750786 0x7ec60f41fd8376 0x5cc5288079010a)) (q (w 0xe45fb86391122 0x9ac0dd82bb007a 0x46c1c9403d83fa 0x1f8407ec0fd17ee) (w 0x6ec01c8867007a 0x1f6a0fdc1fd04d6 0x191c42e803d01fa 0x9ac0dd803903f6))))) (q (q (q (q (w 0x3bd201cc0bd03fa 0xf60d881ab035e 0x3f63ed86470fc1 0x278a0dbc1b710a5) (w 0x7fc15a84c1159a 0x149c2b741bb809e 0x37dc58c831d099e 0x103c07341fb8352)) (q (w 0x7a414a80e783e2 0xd9c1cb81fb1dea 0x6ec2468a73183e 0x6ee0db803917ee) (w 0x18d45398ee7183d 0x2fdc003803901a6 0x1234242804f0286 0x13e5fb800701a6))) (q (q (w 0x183c06a835f1c65 0x2fdc0278a7b0e5e 0x39a027c1b70072 0xd7477a83970496) (w 0xe41238bf70236 0x7ec5398c1f0726 0x34c0dd80fd009e 0x13e01c8bf7000e)) (q (w 0xbd206aca7b0071 0x18e431a813f05fe 0x91c01c85a91d5a 0x39e0958bf7000e) (w 0x63c22185ab183d 0x3f4102827100a2 0xf8c28f85250556 0x197c33886a90d5e)))) (q (q (q (w 0xbd417982cf0cc6 0x7413a826f03ee 0x191c4b083a90ef2 0x50c074806b037a) (w 0x27c0b980bb017a 0xe42ba86390c6a 0x63449480d5003b 0x7fc306804f17ee)) (q (w 0xab41e4819680a3 0x5f42e38407054a 0x88c2428bc91aaa 0x2c442f68029091a) (w 0x18842f08569077a 0x4ac2818635143e 0x1434544803d03fe 0x61401d81b70242))) (q (q (w 0x1c0698371017a 0x15241c8406b97ee 0x243c2fa85a10a4e 0x91c5fb81ad0b46) (w 0x39b206ac3b70072 0x3a65fb8ef50532 0x174448f820f01cd 0x168c06a85f50542)) (q (w 0x1ac1db80e9035a 0x7454481e5143e 0x7fc05d803b017a 0x14428680d309ea) (w 0x13c0c681851252 0x2fdc00386390c1a 0x7670e8039048e 0x123201cce7917ed)))))) (q (q (q (q (q (w 0xb8477a404f95da 0x29e42698d531d56 0x740c58e1d06ce 0x47c226401d97ee) (w 0x1ae2ec848c80a3 0x6da05dca070919 0xa842ef847d0282 0x47c2268c8d091a)) (q (w 0xe4419e81850076 0x307c2d682bb0d7e 0x2f400e85810b66 0x18e45fb8baf03fe) (w 0x39e00b80fc81ab 0x2ebc70e800701aa 0x2fdc31c801d0b02 0x3a600b836a81ab))) (q (q (w 0x3540a881a9034e 0x742c080070722 0x2ebc0c28e1d0c72 0x10a44d540d597ee) (w 0x307c1b8846d089e 0xef448f82bb0402 0x187447d85ed0482 0x61401d809f0256)) (q (w 0xcf40ca818d02e6 0xaac24680d3036e 0x2e7401e846901fa 0x2b940da839105ea) (w 0x18d40ff80bd0316 0x2e6470e8569175e 0x3542d88263000e 0x2fdc31c801d0b02)))) (q (q (q (w 0x130477183ba8237 0xa845cc854d0236 0x3f4155848d01a6 0xbd45ce803d08d2) (w 0x62c57281b50722 0x98c31a81ff017a 0x160406a85b11c3a 0x1c5d78639003a)) (q (w 0x331c310411b97ee 0x2ebc06a85b10236 0x387431c801d0b02 0x5c47380fc81ab) (w 0xe4c2468ae50237 0x18d45ad8df714f2 0x7fc05e8e1d000e 0x35414682891dea))) (q (q (w 0x18e400e858117ee 0x160431a811a827f 0x2bcc0ff8639003a 0x134c5fb8007017a) (w 0x290c07e411b9c3a 0x18d408d839306b6 0xa341448ef503fe 0x18e400e858101aa)) (q (w 0x2f470e84d315e6 0x123208dcbf7000e 0x132408d81519dca 0x16041468289007a) (w 0x2fdc06a8639003a 0x38740da813f0a9a 0x18e431a88e68237 0x28a407e413f83fe))))) (q (q (q (q (w 0x2c4c53c8ae5027e 0x2c6430e8b11091a 0x7fc05e81b50236 0x35414682891dea) (w 0x18e400e858117ee 0xd6c0d2411b9c3a 0xa2477a800702fb 0x16045fb80d5051a)) (q (w 0x65670e8639003a 0xc6409e83e701a5 0x6fc00f80a1013a 0xd2432c81a10cda) (w 0x159c4c1887f103a 0x9ac04f8007023e 0xa341448ef5059a 0x46c13480790a7e))) (q (q (w 0x12340ca80fd0b62 0x5cc494816d03fe 0x16045fb80d50522 0x64405e8639003a) (w 0xa242a08ef4803f 0x16045fb80d5051a 0x7a04ec639003a 0x18d417882f503c2)) (q (w 0x260c19e8a790556 0x27401d811f03fe 0x123405e819501fa 0x29e45728bf70c72) (w 0x3f408f8983067a 0xec0ff848d032a 0x7e5fb80bd013a 0x17bc2d881db0725)))) (q (q (q (w 0xa341448ef51c3a 0x742c08bf701aa 0x307a050c01f0c72 0x28543ba81930402) (w 0x3f4050833d071e 0x13dc23e82bb1642 0x34c27f83bf0976 0x13044ef892915ca)) (q (w 0x17bc58c81b71aa6 0x18d42d8811b003e 0x7fc0958e1d000e 0xa2477a803d013e) (w 0x5cc04e803b051a 0x16045fb80d50522 0x7e05e8639003a 0x38746fb8c011631))) (q (q (w 0x35414682891dea 0x18e400e858117ee 0x152c07e40a1803e 0x3bd40ff833d06b6) (w 0x2f404e803b0512 0x35414680a1091a 0x18e400e858117ee 0x16cc18d81b68237)) (q (w 0x144c07e85670f3a 0x46c1c98aa5002e 0x133c26980d30ade 0x387400386350982) (w 0x27401d828d03fe 0x742c08bf701aa 0x123400f80bd0c72 0x188470e411b8142)))))))) (q (q (q (q (q (q (q (w 0x2bf443c413d8236 0x197c35a84910a42 0x6440dc89830692 0xaac08f813f0ace) (w 0x27c70e860d0c6a 0x27401d8ef5059a 0x284295848d0286 0x4f42b783b10b4e)) (q (w 0x354144801f051a 0x2fdc31c801d0b02 0x2760ff80bd15ca 0x29e404e8d0d01f9) (w 0x46c1448ef51c3a 0x16045fb80d5051a 0x147204ec639003a 0x2b0404e838f01f6))) (q (q (w 0x7c050811b027a 0x742c080d5051a 0x7e70e8bf70c72 0xe5c1468de31c01) (w 0x2fdc31c801d0b02 0x27600f803d1c3a 0x2c6407e80510919 0x7fc70e8bf70072)) (q (w 0x61401d80bd01d2 0x3874003809d071e 0x742c0801f0466 0x40201ccbf70c72) (w 0x14600f81f70556 0x380458c848d01ce 0xec68080070722 0xf41c980bd030a)))) (q (q (q (w 0x160470e8039003e 0x7fc5fb8639003a 0xec50a80fc8073 0xe5c19e8185002e) (w 0x18e400e85810722 0x2fdc003801f03ee 0x2f204ec0bd1c3a 0xd6c01d80fd142a)) (q (w 0x7c0fb833d06ca 0x1694493409f97ee 0x144c00b8a7b043e 0x27c1c9850d0a22) (w 0x277c2678df70ade 0xa24095803d1312 0x742c08007051a 0x7c70e8bf70c72))) (q (q (w 0x2f200bc09d0072 0x12340c2803b00a2 0x5e5fb81ff002e 0x3f400b809f0725) (w 0xa2400f828d1312 0x742c0809d007a 0x26240be8bf70c72 0x2741468289007a)) (q (w 0x742c08e1d003e 0x5e31c8bf7000e 0x5c6bf401d8146 0xe600b8438803f) (w 0x247201dcb350919 0x168c186403d8b86 0x308463683bd0a4e 0x2c6454485ed1ae6))))) (q (q (q (q (w 0x134c6a984d51ac6 0x181c2fe87f1020e 0x1cd40b2831f014e 0x3a7c206814d0fca) (w 0x3602028c03d091a 0x146028809d802e 0x134c28e8a8118d9 0x5941bc89070e72)) (q (w 0x4941608a16813f 0x2bb43908ba50232 0x358c38a816300fa 0x137c0b2840d02d6) (w 0x31b41de851d086a 0x13546a98b190bda 0x3a14269860b0e1a 0x5ac38a8e470112))) (q (q (w 0x10340a68165013e 0x17f4083407d9d3e 0x24a04fc9070112 0x3b6c10687f10a9a) (w 0x27c04488ed0c0e 0x3a7c03e80510f8e 0x338203ec0171172 0x116c28e84df0772)) (q (w 0xdec28f81f70206 0x7a04fc5991012 0x273c3f587fb019e 0x28603e87110fd2) (w 0x20f44228cb11069 0x1c5c0678820817b 0xdfa06ac8331046 0x39e09080cf09ce)))) (q (q (q (w 0x250c13389e91c01 0x2142c0834f03a2 0x3a6281864100f2 0x21143038871096e) (w 0x219c47c88e504b6 0x39e4e7812101ce 0x214c1ab848907c1 0x39c5fa88051c82)) (q (w 0x297406a80a1139e 0x317a073c07d0a06 0x1c3407489bd096a 0x1c843058001080a) (w 0x391c38c871b0e52 0x354073871d1d0a 0x140c03e89cf14ba 0x1d3c0678d7e81ab))) (q (q (w 0x354383873d0e7e 0x35600b807d139e 0x85450b81a91649 0x22e2073c9f70582) (w 0x23ea07dc0171bca 0xe1468f806112e6 0x2bd417e882f018e 0x39c43182c10c82)) (q (w 0x3ec52e88af0056 0x1c8a030c0d500fa 0x104c054884f019e 0xe2c13586130b02) (w 0xb64053807d139e 0x184293820d0142 0x273c00f801701aa 0x1dec1d9889c80c3)))))) (q (q (q (q (q (w 0x1904660806f05ba 0x3945cc81c70a4e 0x28610580d080df 0x19046608dfb0191) (w 0x33c38640c78a4e 0x7c30588f917ea 0x1f44e7806101a6 0x3260328d7e80c3)) (q (w 0xe9c1a281a708c5 0x190430e85ed18da 0x1efa068cd210a06 0x36c47c82b7130a) (w 0xfe2072c0d30c16 0x1b406f81570262 0x5c287850700ca 0x3ee00b80c881cf))) (q (q (w 0x2b474b80bd1b59 0x31b4073837101f6 0x2f600a850b1a42 0x1fc2073c0170425) (w 0x2bc207ec6db02e2 0x142c31041018a06 0x2ecc2a682268207 0x2f4c13441078406)) (q (w 0xcd45a185d103a6 0x2e540ad848b020e 0x17d411c8d8300c2 0xa6c0bb829f1c02) (w 0x15bc28785070c82 0x10cc21383ad03e2 0x41e28183f508f6 0xcdc58982e11c25)))) (q (q (q (w 0x34846a9810714f2 0x40c0f881010a16 0x17d42e88068820f 0xa6c0bb83d90c7a) (w 0x41c0038d531506 0x40c0f883f50ade 0x2902081c1010a06 0xbdc2af41078ba2)) (q (w 0x3c424581070bbe 0x190454183d90092 0xfd4287850b0a06 0x2f9456a81808093) (w 0x2b8c17d85810ba2 0x17d4024856f1536 0x40422d80650c82 0xeb41b88d530206))) (q (q (w 0x3b6c1fa847b0862 0x2a146e540498a06 0x1240d482dd05c6 0x143c76d8d5307ea) (w 0x19407340498a16 0x35fc30582828203 0x143c081839700ca 0x34c28586210ac2)) (q (w 0x12600b85030092 0x2d52081c0171571 0x1f1a08dc01700ca 0x24c069405180a2) (w 0x47e2a68315014e 0x32f402d8315014d 0x140c320811f05de 0xe5c310811b1512))))) (q (q (q (q (w 0x17d425681170156 0x143c024850b1aa6 0x38b421f80d280b7 0xfc02d80bd1762) (w 0xebc2568111022e 0x12428780650bea 0x16e00b850b1aa6 0x31b44008ddf1009)) (q (w 0x12346a9805b0be6 0xdc42858d2100ca 0x204202dc0170092 0x201440f80d1013e) (w 0x31b422083a30e72 0x143c2838d530bda 0x11dc04c80f91a42 0x142c02d804906e2))) (q (q (w 0x16e00b83868093 0x9140ad82110271 0xe540304099972a 0x16446c189730132) (w 0x190421884270866 0x18204cc50f0a0e 0x44c055c36306ba 0x275a05ec503041e)) (q (w 0xd0c24b40d1802e 0x140c3208d9281f3 0x46e00b85c08227 0xb0c1b480e300a5) (w 0xbec57a80610bda 0x37940d481a71d56 0x141c2b78a9b1bce 0x187431080490a1e)))) (q (q (q (w 0x160208fc3f30a16 0x147c2a6822701ca 0x177c61380950132 0x314636854f05fa) (w 0x6405f80c30182 0x124032850301c6 0x15ac2f78d211c26 0x18742f68621023e)) (q (w 0x3e436540998a16 0x1ebc0b78c6d0002 0x23b430586ed0f7e 0x34c47788f917ea) (w 0x138c1a640c1802e 0x6d419e8e19026e 0x2cac02981d91112 0x31ac6e38c0918da))) (q (q (w 0x8340e781350b02 0x190451d80c1020e 0x141c22d80650a06 0x384c1b880490a1e) (w 0x47c2b585ef1a42 0x142c30e85ed0c42 0x38a446d40498132 0x17bc709804900c2)) (q (w 0x15ac30e8d210a1e 0x1262858621023e 0x24742c080e119b9 0x24c00381b503a2) (w 0x2b405380d3107e 0x3ec032811f0092 0x8ec11c8a768093 0x21fc55487f48133))))))) (q (q (q (q (q (q (w 0x3932056c7491c92 0x38bc472890501f2 0x30600b80a7120e 0x2972061c321095d) (w 0x2b602480ad0182 0x3063a682850185 0x2d2403280ad0145 0x5c02485f70ef6)) (q (w 0x5c032846e8147 0x35fc29a8580815b 0x30e00b828714de 0x30c3668e2f1b01) (w 0x19415c82fb036a 0x30e032801d002e 0x30e0618c0f0e9d 0x1fec3f581331431))) (q (q (w 0x2b405380650186 0x19408e87f88187 0x38e053804901c3 0x3741fb8ca30221) (w 0x1b02072c1a9194e 0x1ba207cc6c502de 0x3e607c817902e2 0xa7c06180e301ca)) (q (w 0x143c28580a30352 0x1f42051c0610092 0x214c36b884f1ad2 0x1402061c7eb0e7e) (w 0x28dc48240e5802e 0x2b40b880e511ca 0x2b61b8804900ca 0x1b6a060c0c10e91)))) (q (q (q (w 0x27c36e8527111e 0x2b437186df0dca 0x147c06180e30182 0x6b42fb877b06e2) (w 0x142c22d85030146 0x28e05380490a1e 0x124056c83701f5 0x22d406440a38146)) (q (w 0x12405180070183 0x11742c040a3802e 0x28a061c28d092a 0x302051c50315e2) (w 0x512060c0170092 0x19344c040e3802e 0xc5c68c848d1126 0x34c2072c01701d6))) (q (q (w 0x2c7c0788aeb0916 0x1845788dbd140a 0x1c05180490a06 0x2b602480ad0182) (w 0x3ac4a58d65011d 0x1fe437885fd098e 0x44600b80070fd2 0x359208ecbb90181)) (q (w 0x394360411f802e 0x20f2072c6d50dc6 0x83400085270046 0xc7c457883711ca) (w 0x28c07280fb000e 0x3041b8811101f2 0x2b4281845b0092 0x31bc04a876e8147))))) (q (q (q (q (w 0x74408e8ab704ce 0xf1c2c0826b1096 0xc5c27f8b4512aa 0x214436b86f9098e) (w 0x3e405188351c8a 0x140c32080ad0222 0xdc4060804900ca 0x12406c4095802e)) (q (w 0x34a04ac0950147 0xf62056c0a7041a 0xfac44e85711462 0x190445788b51256) (w 0x25423c80490a06 0x278204ac0170192 0x149c41b40c9890a 0x12404a8d7f115e))) (q (q (w 0x20f2072c01700ca 0x147c41a883f1012 0x44604a80e506e2 0x27c00b825510ed) (w 0xdc4051850f0a16 0x39429680650092 0x1242528111012a 0x124237801700ca)) (q (w 0x124025801700ca 0x1b6a024c01700ca 0x5c12b404b82e2 0x27e48f848c812b) (w 0x1232051c5270639 0xaf424640e58572 0x4762f7848c8223 0x1232090c5d70919)))) (q (q (q (w 0x149c24641258bb6 0x4ce45e848c8257 0x123209ac5d10919 0x5c2df41378ba6) (w 0x4f600b85ba8273 0x123209fc0170c61 0x17b424641438582 0x536162848c828b)) (q (w 0xe220b1c2c30919 0x5c4684173802e 0x5e647d848c82ef 0x12320bec5c31235) (w 0x257424641819416 0x64e553848c8323 0x12320cacad90919 0x27b42464197912a))) (q (q (w 0x6de00b85c4834b 0x12320dccadd0919 0x2c6424641bb8ef6 0x73e592848c837f) (w 0x12320e9cb670919 0x5c19f41d996fe 0x7865fc848c83b7 0x2a720f2cb830919)) (q (w 0x28d424641fb8b86 0x7fe62d848c83fb 0x1232100caf50919 0x33d4246420399e6) (w 0x846590848c8417 0x1232109cbb30919 0x35842464227951e 0x9065b8848c8477)))))) (q (q (q (q (q (w 0x20da122cd590919 0x5c6f442498b86 0x9562e18de68497 0x123212bcdd90919) (w 0x170c6684263967e 0x9be2e1832484cf 0x1232138ca050919 0x2d0c24642759812)) (q (w 0xa0e761848c84ef 0x1232142cebd0919 0x175424642879aa2 0xa4600b84608513) (w 0x123214cc9f70919 0x524246429b9c26 0xa7e40b848c8293 0x1232151c0170681))) (q (q (w 0x2ffc24642a5977e 0xaae1e9848c8553 0x1232156cce10919 0xd4424642b3865e) (w 0xae61c2848c856b 0x1232130c2610919 0x170c26d42bb9662 0xafe1bc848c857b)) (q (w 0x12320a5c14b0919 0x138424642c1863a 0x5e00b84b88587 0x1232162cac70919) (w 0x13ec24642c9868a 0xb361eb848c8597 0x1232167c5c31cc1 0x49c246420d841a)))) (q (q (q (w 0x1f603e848c824f 0x1232074c0e90919 0x1bc24640d581aa 0x31e063848c80df) (w 0x1232030c0610919 0x2ac2464107820e 0x2f605e848c8157 0x1232056c0ad0919)) (q (w 0x30428e40a38146 0x229c3ed40c18a2e 0xba6302801e85c7 0x4e147828b0025) (w 0x1602176c59906f5 0xc0c09e42f180ca 0xb4c00f41398272 0x34c68d8290827b))) (q (q (w 0x71414880d285ff 0x242400f41c58f8a 0x38e46278d9a8607 0x242404e87a9062b) (w 0x1b2c23b851d195a 0x1cc40b381690dda 0xc6638681650f72 0xdba18dc1650279)) (q (w 0x1bb436586790092 0xc64398816702d2 0xc6638687af0f72 0x31b425483fb003d) (w 0x59416987af0f72 0x59c37681690d96 0xc566568314863b 0xe5c0df82930225))))) (q (q (q (q (w 0xa4404e88b51bca 0xc543d48cad01a6 0xc6418e82d30a36 0x1bb40b486cb0f72) (w 0x1cc4386816502ce 0x1cc40b386ed0606 0x59e0b282d30e1a 0x59c3d5816b0e61)) (q (w 0xf7c28e41678e1a 0x32ac64f41699442 0xa4e22a8a2082d7 0x15742cb89e50f75) (w 0x1f0c24581268607 0x3360668124824f 0xc5606f814f1271 0x1ee40b387af1931))) (q (q (w 0x37c08589388633 0x7f2085c04516ee 0x46c3dd87bd0ac2 0x9f406984fd1d1a) (w 0x1efc0e287b108b6 0x282424985190816 0x2e4c55f87890e62 0x5943d787b90726)) (q (w 0xc6436581670f8a 0x128208dc3190942 0xfdc08b427d8632 0x222c18c816508f6) (w 0x46c21787b90f5e 0x59c3d787b906ee 0x13c4294431d8236 0x1ee408d827d063a)))) (q (q (q (w 0x1eea13ec1670f5e 0x9ac5078d031742 0x1f140b280d3072e 0x1cc43df84a10462) (w 0xc663d883190d96 0x11c408d88cd16ed 0x37c0b287af0f72 0x46e18c816704fa)) (q (w 0x1cc0b4427d8a06 0xc6602180af02d3 0x280c21d83030f85 0x4542828a2109a6) (w 0x25c008805d01ee 0x7c414781e90f7e 0x1ebc3dc826b014a 0x17602180490c82))) (q (q (w 0x9f402e8169016d 0x46c02483190086 0x1ee43d7816502ce 0x288418a810e80bb) (w 0x158c09340a580e6 0x134c3dd87c3078e 0x1efc2ae80df038a 0x2dc0f8810d022a)) (q (w 0xc4017800b014a 0x10c18c805d005a 0x59c0b287af0f72 0x12413e87b10c82) (w 0x1eea016c11b01a6 0x119450787bd0186 0x19543c487bf1d1a 0x1b2c2508231157e))))))))) (q (q (q (q (q (q (q (q (w 0x1ec40b282d3005a 0x1f14069873104fa 0x12845c98a78805b 0x25a017c02d02ce) (w 0x3ba409a87a9122a 0x1334581861914a2 0x2ddc3de80450ad2 0x3794301851d013e)) (q (w 0xc6c7008909116a 0x51c14b8239047a 0x19040b287af0f72 0x9ac01680d30092) (w 0x32a40b3802f02d6 0x10e08d827d0f12 0x242445a8603037d 0x134c0df405d81a6))) (q (q (w 0x4140e282a8814b 0x132c149807302be 0x1ebc3dc85051442 0x374017811b02ca) (w 0x11465340c382ce 0x2dec061851d16ee 0x1ebc3dc80430516 0x46c024816702ca)) (q (w 0x2da021c02f005a 0x14745bb804502f6 0x5943d787b90186 0xbc08d804902ce) (w 0x41406640c38086 0x132c2698aeb11e2 0x14740af8059038a 0xfc0858b7702ae)))) (q (q (q (w 0x1c405b80b3008a 0xbc02180c316f6 0x1ee408d8049005a 0xb60b381650f5e) (w 0x1cc40b78b5f0f55 0x1cc2017c02d0dda 0xbc64f87ab02de 0x1cc2017c02d0dda)) (q (w 0x1bb401786cb02da 0x2e3c3d5402f805a 0x1bb4017873102de 0xb60b28167005a) (w 0xbe45a81830279 0x15a4073403f8c42 0x2ddc01782d3007e 0x1ebc02481830a3a))) (q (q (w 0x147c16b403f8f72 0x2dec0a887bf0146 0x1ed43dc828f0516 0x114c5018d888087) (w 0x3443dd80431456 0x133c4ef84c900e6 0x1ebc3dc803f09a6 0x1ec4024818305a6)) (q (w 0xbc3e280d30a06 0x7f411f8c62807f 0x2e5c0598de5034e 0x1414039811f1456) (w 0x60c26984cf13be 0x1472021c0490a06 0xfc3c480431d46 0x60c39885030f62))))) (q (q (q (q (w 0xbc3dc87af0092 0x10c6f285648087 0x1f140c182d30f7e 0x1ef453e80008087) (w 0x3b408e812b193e 0x14745bb85690c32 0x190401687af0f72 0x37943d887310092)) (q (w 0x140c021801f0c0e 0x1f14017803f0f12 0x34c0c182d30f6a 0x41658c9e808b) (w 0xa943de82b714fa 0x1144ef824d03ee 0x9ac00f8de50c0e 0xfc3c48ca90086))) (q (q (w 0xb43d787b9005e 0x1ec4398818305a6 0x1f143da80d30a06 0x60c16980d30522) (w 0xed445a813c805f 0x1ee43d7802f0306 0xb4c0c289ce805f 0x22d4021c01f007f)) (q (w 0x30e5ed80c0808b 0x10e021860301a5 0x1b2c066cd690e61 0x30a06ec7bf005e) (w 0x140c0c28ea7156a 0x1eac06e87c48187 0x1ea43d787b90186 0x1b2c06687c48187)))) (q (q (q (w 0x3fc3de40cd805e 0x15ac6c481fd0f12 0x1eec3d687550f6e 0x3745c9839281bb) (w 0x283c17c83bf0792 0xfc06084cf01a6 0x1eac0c286cb0086 0x1cc40178231019a)) (q (w 0x12d455540cd8f62 0x7c09680d309b2 0x119406684df0f6a 0x1cc43df80c30f62) (w 0xbc36587a9007e 0xfc459801e8187 0x2c0a061c0d30186 0x15a40958a89088a))) (q (q (w 0x8c3dd87bd0b52 0x8c423280d3141e 0x13bc1a384cf03be 0x1cc43d787b916ee) (w 0x10c3df86cb0186 0x4ac2b582c8819b 0x1eec20081970b52 0xbe45078443077e)) (q (w 0x20423280230f7a 0x30426480d303be 0x1cc43df8045019a 0x10c3da802f0d96) (w 0x1f1400087b48047 0xc7c01f802d003e 0x8c06981850186 0xbe1e682e88047)))))) (q (q (q (q (q (w 0x1f3201fc0c503cd 0x27543fd4045813a 0x180c1f6408185b2 0x6c40d781ab0ed6) (w 0x36143a740c181f6 0x3360608470818b 0x20604082d90f8d 0x3763da89bd0f51)) (q (w 0x34a06fc60901c5 0x9fc00f40ed8206 0x3fe06083bc81ef 0x277a085c0c1144d) (w 0x3040ca410d8182 0x36060800c821f 0x31b208dc0c103a5 0x30464b41278182))) (q (q (w 0x51e0608346827b 0xd2a0a8c0c106dd 0x30464c41578182 0x59e0608da082bf) (w 0x3b4a0b4c0c10509 0x3045bb416b8182 0x656060846682f7 0xa7a0d5c0c10535)) (q (w 0x30470041af8182 0x71606081cc8363 0xed20e6c0c103d5 0x30411741d38182) (w 0x44e060811283bf 0x4a074c0c101d1 0xf3407640138182 0x3b630587fe8183)))) (q (q (q (w 0x26f20f5c3730e6d 0x8be39b839d0736 0x1cda118ca1b101d 0xe741cd839902c2) (w 0x38e07680e282c3 0x802076c12b0461 0x1eb410686bd0aa6 0x7ac3c7423181c6)) (q (w 0x190415582310b5a 0x38c3d6839b0732 0x3b440541eb8c86 0xe7c1cd81610c0e) (w 0x1ffc40e88131006 0xdc407187ad041a 0xdc415540ed83d6 0x3b411787c882c3))) (q (q (w 0x180c3ff40ed9006 0x12fc3d640ed81da 0x2ef2071c0ed01c6 0x2f416340ed8b52) (w 0x46a033c2dd00ce 0x8ec03381bb0766 0x7b409585a90c86 0x2c0e181d5032e)) (q (w 0x1454033823a8237 0x185c07f84270852 0x7842b482c9028a 0x7b409585a90236) (w 0x754007800b032e 0x30f45de40678386 0x46e03385a90256 0x84c11d828900dd))))) (q (q (q (q (w 0x28c063406f8256 0x1bc008814b0052 0x2ef408d8503035e 0x65c0f6812b0b52) (w 0x572014c0670386 0x15240b18275007e 0x22ac2c3819b0312 0x2ca45c583a30832)) (q (w 0x30cc204403f841a 0x5fc5da406f8916 0x17da051c15b02ba 0x28c0d2817b0ad2) (w 0x18c0c7806f0242 0x26d416682ef00ae 0x18401f80150022 0x7b409585a90a06))) (q (q (w 0x7440038067032e 0xa653d81c30052 0x16a421581cd021d 0x1064008848b0256) (w 0x90407f83d107de 0xe8409585a90856 0xa2415d40578052 0x18e09580570176)) (q (w 0xdc0cc841503f9 0x169c0d38cd30ae6 0x27c1d0812b0b52 0xa42d4842b0482) (w 0x18c09580570766 0x9940d38c8480cf 0x106422585a719ce 0x27c033801102c6)))) (q (q (q (w 0xa42d4842b0482 0x4ac02b80bb0766 0x126c3e3405780c6 0x33456a40638646) (w 0xf4420880fe80cf 0x8cc1b4406f8742 0x185c0fe409f85c2 0x4ac6418121021e)) (q (w 0xdc61240c78052 0xf6405e81e70016 0x14540d581bb1906 0xa409582c11512) (w 0x320c08740bd818e 0x13c1d880bd817a 0x16a4033806f17aa 0x6e401483a10256))) (q (q (w 0x140c2248514809f 0xedc0ec81a517aa 0x4ac2d481b9009e 0xedc0f2404f8052) (w 0x19e02b804f0b0e 0x3fc21a84310179 0x19c02780290742 0x161c1d881e48053)) (q (w 0xa2027c057009e 0xa62d4804f1242 0x88410e820d15d1 0x75c5018a88809f) (w 0x13542554057977a 0x184051850902f6 0x15c003820d013e 0xb740c8810b0c86))))))) (q (q (q (q (q (q (w 0x17c02a823b0916 0x6ec00480150022 0x74411040119242 0x5ec0304055841a) (w 0x15a407f89f90876 0x8dc11a800f1606 0x12410e804f034e 0x5a202bc02900aa)) (q (w 0xcc41958057038e 0x8ec24581910426 0x1543218921083a 0xaca02bc0290022) (w 0x9d40a4814d184e 0x5ec1c8806080bf 0x19e02480ff0876 0xfc405884a7003d))) (q (q (w 0xdc403385690aae 0x8dc11a89bf0bee 0x97402f821f035a 0x6402781c704a6) (w 0x19402a80570016 0x4420e86430092 0x6ec05680291242 0x6458580fe8023)) (q (w 0x1ae4384875a809f 0x84c0ea876f0d02 0x14244f9806080ab 0x40c0614057855a) (w 0xec02b82fd00ca 0x4140058b2b0022 0x69424581370196 0xab405685030c82)))) (q (q (q (w 0x15c278804e8077 0xec0c881e7029a 0x19a027c505034a 0x6c411a895115ce) (w 0x190419c8a930022 0x218a008c1130156 0x15e5738b2b02f6 0x14240bd839300c1)) (q (w 0x155c01b813280bf 0x17c62c856902d6 0x44c055850300ae 0x190454482ad05ba) (w 0x3acc40240378a0a 0x84c0088119006e 0xb74281841709be 0x141454482ad03ce))) (q (q (w 0x69401d819106e2 0x2542008c04f0052 0x1840bd801500aa 0x44003820d1616) (w 0xec0c88371009e 0x137c32085050052 0x7240064011834a 0x79c1d28d9e806f)) (q (w 0x50c098812f1d8e 0x4f40cd403b83fe 0xbea027c219041e 0x12740e58b3d026a) (w 0x245a02acbf51c82 0x15407d40578c82 0x1be40b7873e80ab 0x15b40bd405f8fd6))))) (q (q (q (q (w 0x18426986210a3a 0x1242698eab00cf 0xb4216810280df 0x2240b28007157e) (w 0x1b3c0b68734813f 0x1fc2051c0f90de2 0x1cc06880af02aa 0x59432087e5021a)) (q (w 0x19428180490112 0x23bc00f40ab899e 0x1cc53b83690126 0x2ac0b78739021a) (w 0x7a40518065034e 0x132428281f103de 0x7e0b281a913ce 0xdf41df855d1a5d))) (q (q (w 0xda4049802d0ee2 0x434042807314ee 0x7c37986e90de2 0x7c426085050992) (w 0x190413581e913ce 0x2240b281a70352 0x7e05185030622 0x24c2ae827b0381)) (q (w 0x1041b48a030dfe 0x2dc5cb8a771182 0x1324267810d00e6 0x69c0d486410a0a) (w 0x1bc437985030092 0xc403680968157 0x15b41ff80b5016e 0x514278817b008e)))) (q (q (q (w 0x2ac018c61d0a3a 0x12437986e9010a 0xc2036c0610a06 0x1572018c5030092) (w 0x2e5c46080411406 0x34403987f1016e 0x1f9401884cf021a 0x2240b2864102de)) (q (w 0x140c03280610092 0xb7c22a40ab8146 0x2cc020809700b2 0x13240868073016e) (w 0x2ac39c80310a0a 0xc44051801f00da 0x124281806105e2 0x1bca00fc09f02ca))) (q (q (w 0x34ba018c7391d42 0xda402b84f901a2 0x2cc53b88c100f2 0xc40868073016e) (w 0xa3c14e8a031b12 0x133c03280a30622 0x140c03085050992 0x5940d381a90092)) (q (w 0x10600f809f0112 0x9146ab8277055d 0xffc05b83dd02a6 0x5ec14e80470ada) (w 0x279c051803109e2 0x12428180610a3a 0x18740a281a902ca 0x7e04f801f0082)))))) (q (q (q (q (q (w 0x1f9405b81710035 0x1dc0a7800f002a 0x2fc024851d00ce 0x7c408b8af7022a) (w 0x18840a2856d03e6 0x5940d4861d1d56 0x6e00f84d3003e 0x3ec015820d1bc9)) (q (w 0x157200fc01b0d7a 0x15ac32081cb0d6e 0x11e30580fa8083 0x140c02080c10045) (w 0x39a02cc01f00c2 0x19402c800703ba 0x2f943b8852e80b3 0x1d4178835f0046))) (q (q (w 0x69c14a8393157e 0x1434260826b0a06 0x3b3a033c1f10c42 0x19c03080230ee2) (w 0x280c004841d0876 0x734069851f077e 0x36d402085590aba 0x69c1b885a5003e)) (q (w 0x1904281804900aa 0x188428284c103d2 0x390a00fc05903e2 0x10607d822d0002) (w 0x15400d801f0052 0xcf413d837480ab 0xbc417e82b9107e 0x1fa41628143006e)))) (q (q (q (w 0x15405380d30e7a 0x6e00d81a70352 0xde5f1811f08d5 0x14341b5817900ad) (w 0xa3455f8d01030a 0xdc202ac1a70352 0x379402a82f1006e 0x6c0038c2b01a6)) (q (w 0x7200dc01f0052 0x5d4151401d80ca 0xde03280d0803f 0x6aa02ac41f01fd) (w 0x15e141836106c6 0x24a02cc6070a8d 0xa42033c62103da 0x13440bd406d80ca))) (q (q (w 0x13bc066407383be 0x190a03ac51b0a2e 0x1cc03a407784c2 0x1d675480fa80e7) (w 0x11ea039c17f00e5 0xfcc0a28127019a 0x134c6a9851b13de 0x19412740978316)) (q (w 0x2ae0328250813f 0xbca057c0650935 0x1940b940b180ca 0x2d603282f48167) (w 0x1a1a05bc0651421 0x38c34540bd81c6 0x30e071868c817f 0x1592063c0650911))))) (q (q (q (q (w 0x19409d40cb80ca 0x34603280e8819b 0x18a02dc06500b5 0xec14c406380ca) (w 0x19619e80b28077 0xb92059cd41014d 0x6a415740e38bfa 0x2660d6809881cf)) (q (w 0x1c42064c5fd0191 0x1fcc39a87c71c1e 0x3e601b87f081d3 0x3ea081c02501f5) (w 0x1b4053410582fa 0x43612a80fa8217 0x3ea087c26701f5 0x180407d41179166))) (q (q (w 0x46e12d8c5e8233 0x6fc0c9892f1709 0x80c03781d2824f 0x13c1b183610f0e) (w 0x8040ff896f0506 0x1c14372803b103e 0x5940b7807d02e2 0x2ba037c0070ff6)) (q (w 0xbc400387fb0152 0xae417e40a9867a 0x2a4057c14303fe 0x211431e80408153) (w 0x2a40a1800710a6 0x104037874e8083 0x1be45780fa8083 0x3ea054c0010fc1)))) (q (q (q (w 0x2064255412b8056 0x3ea097c0710306 0x1c07041318bfa 0x97c1784133814e) (w 0x392401489ad10ee 0x29c32082490bfa 0x331400480fb06e2 0x4de099806f03aa)) (q (w 0x26b428f80c90051 0x29c2818641173e 0x4dc48280fa8193 0x16c5418216826f) (w 0x1d241a180c905e2 0x1d3c399874d0e7e 0x1bc0ea8133026e 0x45202dccc50012))) (q (q (w 0xb3c3a9806102fe 0x134c54283011142 0x1c5418d5301e6 0x10da064c05b0016) (w 0x4de44f8133800e 0x14c06b808100c5 0x2a1428282a105b6 0x24d45d3807b143e)) (q (w 0x16c6e3800b000e 0x9bc00d40538192 0x7dc1358053001a 0x241348c3518e2) (w 0xcc02d8cc50c82 0x141416d8158801b 0x2e9c03d8a1f150a 0x14e02d8dc7126a)))))))) (q (q (q (q (q (w 0x3609b800d0265 0x9341618bad1c2d 0xdc44e4808b06ea 0xac2ae80290ac2) (w 0xd40978be50146 0x140c024800b004e 0x180c03080c91b8e 0x6b400380a7001a)) (q (w 0x33140048c3505e2 0xaa004c3010c82 0x2e05386071a5e 0x75400480530225) (w 0x180c030801b0016 0x16c0538007001a 0xa43f940098192 0x1fd407d8ad30c06))) (q (q (w 0x1f9c3f580f9011e 0x29c00487fb0f8e 0x3ea004c503000e 0x75410081d5057a) (w 0x434100400b8012 0x3600580090066 0x43400682710011 0x85407640098016)) (q (w 0x36143819a8017 0x2ca2013c0950eb5 0x1ebc03482210b52 0xe8c1d0819f004e) (w 0x98c10d40278336 0x9c00680690442 0x66c1d183a1033e 0xad403688ce801b)))) (q (q (q (w 0x11443fe4027801a 0x16644f5837b08b6 0x1ae41d183a1102a 0x36d42af856104ba) (w 0x67c0fb800b177a 0x9c006819b0742 0x1dba005c8d90ede 0x1ae4352859906f6)) (q (w 0x2c2d785a90ece 0x1a02005c1f711b2 0x6f405a88cf01de 0xbb4352400d8c12) (w 0x9642d986b90ece 0x207c3b7800d05e2 0xad447881e70542 0xe940fb800b0d42))) (q (q (w 0x1a8408c819b033e 0x181c053400d8016 0x3400586a101f6 0x9e5948220801b) (w 0xce00581190d41 0x9c15a80df11e1 0x66c1d1819f0066 0x9e006800b0d42)) (q (w 0x81c0d9801b0415 0xcc04e875a8067 0x48446782dd0c0e 0x1a841d2819f03ce) (w 0x190c013819b0016 0x2c3508119001a 0x6f4058400b8032 0x44408e8124801b))))) (q (q (q (q (w 0x9e61e82f08033 0x1fe2019c32701f5 0x36c4223403587d2 0x339430e405385f2) (w 0x16e06980a71002 0x393a031c06d0ded 0x407d404d809a 0x11c376407b800e)) (q (w 0x2c60368088812b 0x15a40a28055017d 0xc3c310861d0342 0xb202acd5d0626) (w 0x7c27640bf808e 0x197c34f83131aba 0x108c06180bd03b6 0x3ea00fc9bd0b06))) (q (q (w 0x31c41f40bd8492 0x1fa438c83571002 0x309c059810d000e 0x2114033804d0ed6) (w 0x1304053880100b6 0xbfc0368009017a 0xc5c032405b8162 0x2403087e90506)) (q (w 0x34c42180a7000e 0x26f2032c05b0416 0x22bc258802909ca 0x135c02d8a4b01f6) (w 0x19e42885031062 0x131c428807b1109 0x131c0338117063e 0x15c030406580ca)))) (q (q (q (w 0x200400380678012 0x2036c0d3014e 0x12cc258811b0b06 0x1b4068802901f6) (w 0x137c09580070036 0x14c439407b80b6 0x12c408d80010282 0x34401480fb0966)) (q (w 0x4ac003801b00da 0x130403d851d0306 0x16c00380610092 0x3ec258801e80a7) (w 0x20943b287cd0fce 0x130c262850300a6 0x6ac111800700da 0x19400d84c1037e))) (q (q (w 0x390407d401f80b6 0x214c3e887eb00aa 0x7c3b68847100a 0x1c0df81ab0446) (w 0x1b426184c50982 0x7e02d80650036 0x37203dc0470f51 0x182c25880db080a)) (w 0x1b4014807b013a 0x3dc12b0036 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,58033051563499017048899616),(1,2312447264809442618846977190068263),(3,1581239),(4,14966775943),(5,107213860454534),(6,4353895502947090292758),(8,1040455773703610482),(9,810745251450986635),(11,508966136822898705),(12,1121511768084078706),(13,136904164319346),(14,2031798),(15,552177479324084609913104621593),(16,136903090692231),(17,12215099446),(18,15436013598),(19,15503966254),(20,15772475506),(21,126456320417824),(22,12214255649),(23,942135),(24,107215269855265),(25,55),(26,1116998270905679905),(27,843863),(28,7919591503),(29,842273747042017394),(30,105561103163456),(31,323987863965486353070129973219159153098866),(32,102816619135090),(33,100066095161398),(34,113262180876366),(35,712759),(36,1827025),(37,8486150848332190457887),(38,75263860392668684914942086),(39,71031550081333810429223058),(40,864793393506025505),(41,5050872168788589745453204559364127),(42,1526538433156511149886429279306840011158097345447981219865),(43,58639802157844183668277362),(44,468430992672743462),(45,14966218841),(46,100067706085495),(47,105563317551137),(48,122608432676978),(49,10201489432),(50,9150589446845697884185),(51,67404772645010120870527090),(52,1040455772025577647),(53,134155586650226),(54,122606821720150),(55,2031846),(57,999912929750130841),(58,15436529776),(59,999901933895573618),(61,41376744806715825811856988183623630879),(62,105563586183201),(64,105565599793213),(68,704545),(69,8633913922418194497550),(70,113811735674913),(71,127005874454574),(72,38883813381633849330073613609208111118),(73,136901748514982),(74,100065759387672),(75,9187478454490214113394),(76,66498742295524109997809816),(77,120960171901073),(78,966715),(79,26391433494542),(80,8670987650768647348397),(81,105563317993505),(82,136901345615986),(83,1523798),(84,58035302066276009614196768),(85,25841342136334),(86,15167537238),(87,103366643867762),(88,942113),(90,531454995955236886),(91,8389599347),(93,124259109585010),(94,2031731),(95,12214525985),(96,1490999),(98,4169256927072885145630),(99,69822624243666292723646496),(101,8389574769),(102,579418204928015426508042977327),(103,58033051563499017048686621),(104,616563963258274200018336604175),(105,1491030),(106,1053964921237373042),(108,2031646),(109,128655075237994),(112,136352327458880),(113,544983388365709337),(114,100617462112370),(115,70730536273670254154342569),(116,70729244834935408081469487),(123,1523830),(124,126456722808896),(125,118),(126,8486367044206531452959),(127,116561924391106),(128,1884342),(129,1884190),(130,136352327688256),(131,9039954061839685836914),(132,64878769872943),(133,1523827),(134,1884275),(135,16644882547),(137,1040454121550086312),(139,16644489303),(141,8633634716285271269390),(142,136905640812658),(143,64876488024095),(145,26296534910080986386735122),(146,134154512908402),(147,136901480063090),(148,127005875363891),(149,15436562464),(152,991319),(154,134705409581170),(156,2434168959531839468935591106019362),(159,68727262117948),(161,102816619585650),(163,9187473958037479489693),(168,999920076575678609),(171,9187478462186862674077),(175,999905780441489553),(176,102816619053134),(177,100617327632498),(179,100617394946216),(187,292766965087731744),(192,1017928977057505394),(195,1035941169831927838),(202,8781460923237484789902),(206,873796743799586950),(209,873793445264703622),(213,98967590600818),(219,563013181447299101),(221,134155586928754),(223,136903694655602),(226,9187410900495333826705),(231,8486344547653704286322),(233,9187478454487999553681),(237,292766414929133593),(241,102262097829915),(250,544751652661722347974299893793),(252,106114483224721),(253,1121522763133411443),(255,102816619225202),(256,102816619479154),(257,9150639005689361801330),(258,10994736881380184383498),(261,16644595826),(262,124257364795506),(264,1121511768487010418),(267,1116976274834137118),(275,1121520564311597170),(276,1053955574985621586),(277,8781650092015563948176),(289,35667111960142563678347289),(292,16643973235),(293,292766964349526048),(294,216198623455862798),(298,15436013683),(299,1017914133046304882),(312,102816619348082),(316,3947895998188370518033),(320,1058442131310518411),(339,113257214238735),(340,115461405974642),(344,43525941701110664744263710),(346,56524034345510701504708722),(348,6936818045460558168178),(351,121504021757982),(356,75264413979659922675400818),(360,4021872137214577958926),(369,864793393506418749),(373,37783322480813119646203930),(376,1425454),(383,1491059),(388,1116998272919207993),(390,71335294344910041798787232),(392,927847086555775009),(406,1071978771065102414),(409,58033051509449222906961949),(440,1826894),(448,216198623455862801),(454,563009333223759931),(468,211692274780987406),(480,1121510117407400081),(485,9187410899393808179233),(493,1049463515666767942),(498,905307647405645840),(505,16711819465),(513,8634004010904221769771),(518,105563586428961),(521,508942496047685664),(525,1022411130838671439),(528,75263823598273473931378833),(556,4612194960922563051549),(559,927847086018650154),(575,7986897008),(591,544997684231733304),(595,8633895960801075454031),(605,531473140380483606),(618,136904701452441),(619,1116976276444995614),(622,58033752566804211332284463),(633,8486367008470524755982),(634,12215058455),(636,8634112159968783761422),(657,105562780860449),(695,128108541313192),(795,355820107844632593),(798,127005875388591),(813,2312442300355490579888528234397714),(817,14647165183078376472610),(862,15705358563),(900,3948017612972643278879),(919,1892559),(965,70729023194730019282083854),(1028,4612194984015730270287),(1068,9150625516330956480680),(1092,105562780344367),(1101,8633490607695070879803),(1104,100617059246215),(1106,508942495779250208),(1113,136351656632407),(1114,16644489335),(1133,869296994744795292),(1136,14899863727),(1138,16644014199),(1140,1117005969500332110),(1142,105565331054656),(1143,12214788126),(1145,8781442908839042203787),(1148,12214829175),(1154,136351925067834),(1155,16643973150),(1156,119309226680439),(1179,2312459644815663473045342135771150),(1186,562985691509030944),(1192,130857387450534),(1195,107212048482320),(1201,1035923583082487942),(1221,67103352463986954932011022),(1244,1071985919098216587),(1253,79169199677487),(1271,122060287877280),(1286,4612095881731566354463),(1301,515043509127709532471063355532),(1316,15503966415),(1319,106114214789265),(1321,8375384821547146109007),(1327,1035928531555958952),(1336,9187577554025263325362),(1337,1925327),(1341,15772475614),(1342,2312459644815663563120083932143647),(1354,71939609680759267473612934),(1355,824241199207899162),(1357,128108541313191),(1378,12885868591),(1385,37783101309053013278023727),(1389,15772401839),(1397,136355885252797),(1400,117112015798416),(1444,124806650757288),(1461,1035941176878358592),(1490,481935743771074586),(1499,508942495175229454),(1510,481918149437308975),(1522,113259361722383),(1530,12214788186),(1533,563012083076890704),(1534,927847080649941007),(1541,98967590600734),(1555,102816283992218),(1566,15503966383),(1575,106115422920864),(1584,128651249950750),(1593,8228121655819296432294),(1623,517963990832963606),(1624,4612167953620597465117),(1654,355810761995763743),(1679,1121515614361501830),(1687,1035911484024561697),(1692,8744693534779314937998),(1705,16712106137),(1710,562985691509096480),(1719,68727396507707),(1720,1117021362663121002),(1730,4612194960923368480800),(1736,126456051982423),(1740,8781474434036165386382),(1769,927784408554381371),(1778,15436529783),(1781,136354877857822),(1800,136351656632410),(1803,1053944574902657067),(1805,136351656673399),(1810,1116994974384054330),(1813,136353267245134),(1814,873798944970449034),(1815,136349106495504),(1820,869297544030847121),(1821,136351656632432),(1824,15436013658),(1826,16643973210),(1828,16643973232),(1835,1121527714358689959),(1854,7986896926),(1855,128658296463466),(1871,105563586494497),(1890,69520835551190734189494319),(1891,1022419930287661190),(1892,9187519001731811262621),(1901,16712007833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577220 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1ec059cbf501f5 0x19402d801f06e2 0x1d0439c8054803f 0x1d3c00387350e56) (w 0x6c0df81ab0446 0x3ea02ac7330256 0x7c02a807b91de 0x1b426184c50982)) (q (w 0x7e02d80650036 0x1840d58ec7184d 0x240df8143041a 0x38e202ac01b000e) (w 0x6fc25381ab031a 0x23e400087b10052 0x1b4281860b1b22 0x30e02a831f0036))) (q (q (w 0x15405980c981f6 0x16c2608065003e 0x1960988702803f 0x1bb2059c01f0dee) (w 0x1be437b860b00a6 0x140c00f86f50dd2 0x7c377809d0166 0x7c37c80b30192)) (q (w 0x45a00fc05b0982 0x131c01a8053800e 0x226a059c01f0112 0x12c430387f10052) (w 0x17c3e380fb000e 0x22428180070622 0x1240b2851d09be 0x7c0b7805b0982)))) (q (q (q (w 0x32600f8089017e 0x32402d82bf01f5 0x12400f81650a3a 0x15405f40c98982) (w 0x130402d80b30192 0x194059c01f0112 0x1bba032c01f0112 0x1bec02a80291136)) (q (w 0x182c2588607005a 0x147426f808900b6 0x1304024801f02ca 0x140c05986f50df2) (w 0x211200fc0fb00ca 0xa40374055816e 0x19601b886e80b7 0x34ba02dc0bd00b5))) (q (q (w 0xea059c0f9006e 0x15405680d50836 0x20d4410883d000e 0x140c0698843014e) (w 0x9ac0e88c7280ab 0xd0c53e817705e2 0x1f7c1018056815b 0x21dc428820b015a)) (q (w 0x2405bc7c3110a 0x1d3428188310f86 0xd402380d50ff2 0x15401b8065017a) (w 0x16c02a805300b6 0x14e02d80550262 0x33b202ac0370df5 0x18f40da82f104f6))))) (q (q (q (q (w 0x24026883f0126 0x13640080a701a6 0x14c02685031041 0x3ec01e860304aa) (w 0x14c00d806c80b7 0x49c089406580b6 0x12d408d406d8036 0x2e407a40c98452)) (q (w 0x25141a18123152e 0x46ae812d141a 0x3561a180c68173 0x2e440287d1109e) (w 0x1f1c56987f48173 0x2e43f587f3011e 0xa41b880d10192 0x14c28180090056))) (q (q (w 0x19a015c06500b6 0x6c015820d074e 0x29c2015c05b00a6 0x59c08e822701ca) (w 0x2e6011806080cf 0x19402d860b0056 0x39f407d402b81f6 0x23bc06a800080b7)) (q (w 0x1d3c39a87390e7a 0xac39f80fb0e92 0x194015810280cb 0x32bc075805a8057) (w 0xac02f8089003e 0xb6c28281f480b7 0xaa400c81250c3a 0x182c25d847d0422)))) (q (q (q (w 0x19c08e802d09ea 0x6c044801f0226 0x264515401980a6 0x1c428e84cf0992) (w 0x7c2828ec8803f 0x28c01880490032 0x6c01581651d3e 0x22202dc05300b6)) (q (w 0xae02d802b0166 0xac02dc00705fd 0x1ec4658870c80bf 0x182c47c80db0046) (w 0x3ec06988ef17ea 0xac00385030052 0xac003810100be 0x1bb202fc0630057))) (q (q (w 0x1bcc3058001015a 0x1ba438286f90dee 0x1bf429f85030dea 0xac378805f0052) (w 0x294c37f406381f6 0x28c00c801f0022 0xa437e806302ca 0x1bd438286f90092)) (q (w 0x17c00d80610a06 0x1bdc02a80530056 0x1c04a40198056 0x6601586f70032) (w 0x180c73e804d0079 0x4341b880fb0492 0x19040048a94803f 0x16c00f402b8a06)))))) (q (q (q (q (q (w 0x74407282fa803f 0x744100403d803e 0xa2c639404d803e 0x7444a888591692) (w 0x58c71640538c82 0x228400f82810346 0x23cc0ca40558032 0x190404380131b32)) (q (w 0xdc409880b68027 0x7c014853f014e 0x91c047800905ce 0x16e06c801f00c2) (w 0x14e029828f01cd 0x21da02dc05b0039 0x38ac722890514fa 0x14fc05385030bfa))) (q (q (w 0xb9c562801f0052 0x17e06c805b05e2 0xbc402f88b31589 0x2e202dc0a700b6) (w 0x135407f405f808e 0x4427784f1074e 0x12402d84d30a3a 0x6400f806102fe)) (q (w 0x4c0ce405b8256 0x2400f80e502c6 0x17401188da8027 0x62c00380a70c16) (w 0x16e02d80fb0032 0x16c026805f01a5 0x1b4101404d803e 0xe9c7638c2700ae)))) (q (q (q (w 0xa4004820d0286 0x182c5624057803e 0xbc402b80d30172 0x7c030805b009a) (w 0x1af410c8e2c809b 0x8340a1803b074e 0x40402ec01f0032 0x7c026805b00c2)) (q (w 0x2fd448480c2809b 0x16c00f8019116a 0x136026800701f6 0x14a02bc05700b9) (w 0xf4015801f0052 0x1b34717809c807b 0x91c0478171007a 0x41c76d403d809a))) (q (q (w 0x64015803d1aa6 0x7c02f402b803e 0x21da01ec04d0112 0x17f47228905126e) (w 0x2140268089003e 0xb9c29f80fb05e2 0xf4015801f0052 0xac71580448057)) (q (w 0x41c008402b8a06 0x134c6a98edb0a3a 0x7c00c803d0056 0x4602681650092) (w 0x16407e402b80de 0x4d402a82fb036a 0x7c05083a70a3e 0xf602680890a06))))) (q (q (q (q (w 0x34e427980370095 0xb2418689b90802 0x297c0428135007e 0x124320803d05e2) (w 0x13404481650a06 0x6c0d584d300c2 0x354c004801f014a 0xde00c8edb0ac2)) (q (w 0x1b9436683e51add 0x9a403c84f902e2 0x454104852305ee 0xeac1fe81a30026) (w 0x6c0d586410ade 0x1340b284d3014a 0x95c0b18edb0012 0x6400880370d7a))) (q (q (w 0x1f5a004c01f0056 0x39043038e7f126e 0x3ec0268089003e 0xdc00482f1010a) (w 0xdc401582e70022 0x17a004c0110202 0x7c030800900ae 0x222004c04d0112)) (q (w 0x2406c4011808e 0xa4630838c8027 0x2439a874f003e 0x4c269851d09be) (w 0x1340b280490032 0x6ec1ed86188037 0x61c012813f0bc2 0x2241a1801b0e8a)))) (q (q (q (w 0x2439a874f0a06 0x134c28e84ef09be 0x59402480190026 0x4e00f8061009a) (w 0x23bc39d80390e7d 0x184009873300ae 0x26281801f0012 0x2240048007017d)) (q (w 0x4e56d8009809a 0x21fc00cc1291419 0x38ec2ff8a7d05e2 0x21cc07d887d0a7e) (w 0x20b43ed884f0052 0x2461e401b817a 0x2453d401f85e2 0x241400c88e4804b))) (q (q (w 0x2144a2878a8033 0x6c00c82f104f6 0x6648280bd0052 0x1ff43e68dd3018d) (w 0x6607d801b0032 0x6600c8e4501f5 0x4b43e182eb1c35 0x1c242738e1a8037)) (q (w 0x6c2ff80230e1a 0x35c470888e91c4a 0x2f4014801901f6 0x17f405340198e5e) (w 0x6600c87f901f6 0x38bc40d815f0069 0x5c403e80890bfa 0x6405e80fb0012))))))) (q (q (q (q (q (q (w 0xae07186f08037 0x64044801b01c1 0x4e00982f08033 0xbc200dc0090c85) (w 0x26c051403580d2 0xde004816500e6 0x9a00cc01900dd 0x1ec43d487bd14fa)) (q (w 0x6dc3e240278f6a 0x10c3da87a90e1a 0x29a017c007005e 0xa401380fb0c16) (w 0x2429f8007005e 0xb2013c0091492 0x1c08040118022 0x2012013c027005f))) (q (q (w 0x23841784039825a 0x2428d403d8012 0x10e0048516807f 0x542022c00913dd) (w 0x240ab40478012 0x12e004898a8093 0xcb2026c0090841 0x240e940538012)) (q (w 0x15e004822a80ab 0x25a02cc00900ed 0x91c2da40098012 0x176123896280b7) (w 0x297a02fc247039d 0x91c02b4061848e 0x3c00a800a80af 0x1c013807a8017)))) (q (q (q (w 0x565b5802a801f 0x152013c0c50e91 0x51c01b402b8306 0x2c2c9403782ca) (w 0x142005c3a70746 0x14600787e5006e 0x18e2cc83550271 0x5c041846505a1)) (q (w 0x37ac08440178c6e 0x3c00c87490e6a 0x1f12032c72f007a 0x1ea43d58d850066) (w 0xcc3df800f005a 0x7143884067807a 0x14a034c07f0d9e 0x1cd2029c05708ea))) (q (q (w 0x18a013c733004e 0x2a43e8405785aa 0x18e053800f01f6 0x1fac49b80cf00d1) (w 0x1f943f987fb01f6 0x29cc01e8033001e 0x4ac03280a70a7e 0x1b92034c0630216)) (q (w 0x5dc13c8081038a 0x19401e800f10f2 0x9ec0318a73128a 0x14a036c03d00d2) (w 0x7143914053887a 0x21fc4a280cf1396 0x14c03680fb109e 0x16bc053806300d2))))) (q (q (q (q (w 0xf4032800f0256 0x9e01e800f004e 0x5c401883c112ad 0x3c0468051006e) (w 0x59403280670042 0xdc1e5403d804e 0x9c01e87350e72 0x1f32013c065001e)) (q (w 0x6a01bc0270806 0x135c24f403d80b6 0x3ea028c74d042e 0x7c09540539bd6) (w 0x1b3400b87d880c7 0x6448380f6802f 0x3c0744065801e 0xa400780810826))) (q (q (w 0x19e09580630216 0x9c01b83810da5 0x2ff40484017802e 0xcc00787c70e6a) (w 0xac0334037804e 0x251400b406780ca 0xcc066808b04f6 0x42c014803704f6)) (q (w 0x19c5f2812b0a7e 0x2f3200bc02700c6 0x9cc015800305c6 0xea422f81db04da) (w 0xa470b8873049a 0x134c05386ff0c06 0x19407b812b0a7e 0x3c3fa885b0066)))) (q (q (q (w 0x18c15387490fb6 0x21fa001c027002e 0x1f6c0158723036e 0x78c02588730052) (w 0x9c03182a7105a 0x5c0328749109e 0x21fa001c0030256 0x18c0018889128a)) (q (w 0x3c00b87f50fb6 0x104c1a1881e8007 0x1f943e58815006a 0xc1d383a10f5e) (w 0xe019800f0256 0x354c02384a90099 0x5e02a8e9f09a6 0x2bc41f9804501fd))) (q (q (w 0x1034051804909a6 0x1940b28027001e 0x59400780170006 0x2a00bc00300ca) (w 0x2e945fd88110b2e 0x207c402845b09be 0x3b6c01f80430ac2 0xc400c803909a6)) (q (w 0xc0b2800f0e72 0x9c3fe88150f96 0x2e18f8003802e 0xa007c2190005) (w 0x2c1024017866a 0x9e0a180028033 0xa018c1810005 0x804001403380be)))))) (q (q (q (q (q (w 0xde1388002806b 0xa000c00b0001 0x24c001403982c2 0x10e15a8002807f) (w 0x196a022c2b90005 0x834001400b8016 0x1266278002808f 0xa025c1ff0005)) (q (w 0x13c001403b8076 0x13e02c8002809b 0xa020c0410005 0x2bac0354003815e) (w 0xac0514017802e 0x543fc40599d3e 0x5e05d8016802b 0x4c35e810d008d))) (q (q (w 0x424009c01f0202 0x11e1588748803f 0x1ed465880230e19 0x17e3de87b10f8a) (w 0x188401f856d1535 0x196012810c80c7 0x9ec12580571149 0xac199871080af)) (q (w 0x4c3fd84dd0fe6 0x194015c0070fe6 0x1da402b406785fe 0x3ec301883d108a) (w 0x19429f860d00ce 0x180c41040678026 0x1c03387e70212 0x4c01e82ff0026)))) (q (q (q (w 0x1c082403d80ca 0x2212033c03d05fe 0x17e443b878100ae 0x4c29f806701f6) (w 0xf4087803d00ca 0xf423f80fa807b 0x1cd473e8108807b 0x4c01e8749000e)) (q (w 0x15e397803d85fe 0xfc0fd81a900b9 0xf417f80210026 0x15c087402180ae) (w 0xa4010c0b10042 0x1eac12187f08053 0x4a01ec6f10e6a 0xc1c3d84057914a))) (q (q (w 0x182401e405d8dea 0x1cc201ec7ab0fe2 0x4a032c6e9060e 0x1400c4067823e) (w 0x198c05a86710016 0x6f476283a9044a 0xc2c27a83050c12 0x1bc45fe87f1007a)) (q (w 0x1cd43ae87ed0f56 0x1d2002c0130042 0xa40028013114a 0x3794033400b8aea) (w 0xa4002800b00ba 0x1400580650aea 0x34ba002c0290aea 0x1541848015001a))))) (q (q (q (q (w 0xb405184f51bca 0x140b2808900fa 0x1601080130052 0xdb405581f70075) (w 0xc0d481a7036a 0x4c0108033006a 0x4c0108039010a 0x1d22005c0250007)) (q (w 0x32c020400d80ae 0x5600280210fea 0x1fc400a86070fd1 0x13c68f4015804a) (w 0xcc01b804b00c6 0x54001800d042e 0x8400280250026 0x5bc5db86fe8007))) (q (q (w 0x7dc0098039010a 0x1d22006c0210076 0x54697800d00a2 0x22403e80a300aa) (w 0x14012800302ca 0x11643df40038042 0x182c011870d11f2 0x4c06980fb11da)) (q (w 0xd2006c011000b 0x4c13d809f036a 0xac01c40158042 0x7dc00b40198042) (w 0x1664404857d0a3e 0x643f587f5080a 0xe401387f30082 0x1cd4001800d0042)))) (q (q (q (w 0x4c04280148007 0x213a00ac0210072 0x8441f80410002 0xc02c80fb002a) (w 0x547244017801a 0x3400b80fb002b 0x439f40178006 0x4c3a480410212)) (q (w 0xc00680590042 0x5c06c80170e7a 0x10f401c80048003 0x72001c0210002) (w 0x84000843d0072 0xba000c00300b2 0x302001c001004a 0x302a00bc001000e))) (q (q (w 0x634527804903f2 0x1cec3a3874f008e 0x6600080030026 0x1c00c801700bd) (w 0xe39780010006 0x6001802f0001 0x6a40d3803b06d9 0x3cc0228061009a)) (q (w 0x4c17e803f01e2 0x9401080270002 0xc00580528007 0x10a001c005004a) (w 0x401080f101e6 0x9c01d800f05fa 0x8403e80110042 0x17f43f440038006)))))))) (q (q (w 0x395c02d40058ff2 0x4c269803f0036 0x8401c843d0002 0x2c00a80048017) (w 0x4c0068003158a 0x1d24483801e800b 0x1cd4001800d0016 0x2400e4003800a)) (q (w 0xc00080070042 0x2001c3a70003 0xc43d74005874a 0x14000860b0c06) (w 0x200400040038006 0x400180fa8003 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h55 h61 h79 h92 h95 h107 h109 h112 h120 h123 h125 h126 h128 h143
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u131 := (R Z3343 u209 209)
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2577220 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4082 u107 107),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1043,Z1852,(R u63 Z3029 63)⟩,⟨⟨Z309,Z4165,Z309,Z309⟩,Z1198,Z2067,Z3613⟩,⟨(R Z588 u140 140),(R (R (R Z1392 u92 92) u95 95) u123 123),(R u63 Z2402 63),Z3937⟩,⟨Z817,(R u63 Z1573 63),Z2727,Z4013⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4103 u107 107),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1075,(R u34 Z1906 34),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨(R Z378 u136 136),Z1235,(R u98 Z2152 98),Z3747⟩,⟨Z622,Z1452,Z2499,Z3956⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R u65 Z1689 65) 98),Z2768,(R Z4030 u120 120)⟩⟩,⟨⟨⟨Z173,(R Z4121 u107 107),Z173,Z173⟩,(R u82 Z1120 82),(R (R Z1979 u55 55) u167 167),(R u127 Z3260 127)⟩,⟨(R u65 Z437 65),Z1274,Z2223,Z3895⟩,⟨(R Z693 u142 142),Z1503,Z2602,(R Z3973 u79 79)⟩,⟨Z941,Z1751,(R (R Z2884 u55 55) u184 184),Z4047⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4148,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1176 u95 95),Z2017,Z3488⟩,⟨(R Z507 u66 66),(R u82 Z1332 82),Z2335,Z3915⟩,⟨Z735,Z1532,Z2647,Z3990⟩,⟨(R u18 Z972 18),(R u34 Z1800 34),Z2965,(R Z4064 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4090,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1052,Z1872,(R u63 Z3036 63)⟩,⟨Z332,Z1210,Z2100,Z3637⟩,⟨Z600,Z1401,(R u112 Z2465 112),Z3942⟩,⟨(R u112 Z821 112),(R Z1629 u160 160),Z2739,Z4017⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4108,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1083 18),(R u98 Z1936 98),Z3194⟩,⟨Z392,Z1247,(R u98 Z2160 98),Z3774⟩,⟨Z632,(R (R Z1473 u61 61) u157 157),Z2537,(R Z3960 u126 126)⟩,⟨(R u82 Z907 82),(R u34 (R Z1729 u2 2) 34),(R u127 Z2843 127),Z4034⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4126 u109 109),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1130,Z1985,(R u63 Z3268 63)⟩,⟨(R u65 Z446 65),Z1285,(R u112 Z2261 112),Z3900⟩,⟨Z704,Z1508,(R (R Z2619 u55 55) u179 179),(R (R Z3977 u79 79) u120 120)⟩,⟨Z951,Z1764,(R (R Z2934 u61 61) u185 185),Z4051⟩⟩,⟨⟨⟨Z261,Z4153,Z261,Z261⟩,(R Z1181 u95 95),Z2030,Z3495⟩,⟨Z518,Z1343,Z2348,(R Z3919 u79 79)⟩,⟨Z779,(R Z1548 u126 126),Z2681,(R Z3995 u107 107)⟩,⟨(R u82 Z997 82),(R u34 Z1811 34),Z2989,(R Z4068 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4094,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1059,Z1881,(R Z3093 u188 188)⟩,⟨Z345,Z1216,(R u34 Z2125 34),Z3665⟩,⟨(R Z614 u92 92),Z1410,(R u112 Z2474 112),Z3946⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z1654 u92 92) u95 95) u128 128),(R Z2750 u125 125),Z4021⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4112,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1103 82),(R u98 Z1943 98),(R (R Z3200 u61 61) u190 190)⟩,⟨Z402,Z1259,Z2173,Z3823⟩,⟨Z652,Z1490,(R u34 (R u18 Z2557 18) 34),(R Z3964 u79 79)⟩,⟨(R u82 Z914 82),(R u98 Z1735 98),(R u127 Z2850 127),Z4038⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4131 u109 109),(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1155 u55 55) u151 151),Z2006,(R Z3290 u48 48)⟩,⟨(R u65 Z452 65),(R u18 Z1293 18),(R u112 Z2267 112),Z3905⟩,⟨Z716,Z1513,Z2630,Z3981⟩,⟨Z961,Z1778,Z2947,(R Z4055 u109 109)⟩⟩,⟨⟨⟨Z287,(R Z4157 u126 126),Z287,Z287⟩,Z1186,(R u112 Z2042 112),Z3521⟩,⟨Z541,(R Z1364 u155 155),(R u112 Z2370 112),Z3925⟩,⟨Z785,(R u63 Z1560 63),Z2697,Z4004⟩,⟨(R u82 Z1009 82),(R u98 Z1829 98),Z3001,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4098,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1069,(R Z1900 u109 109),(R (R Z3118 u123 123) u128 128)⟩,⟨Z353,(R Z1231 u120 120),(R Z2140 u170 170),Z3690⟩,⟨Z618,Z1414,(R (R u112 Z2485 112) u128 128),(R Z3950 u107 107)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1663 1) 34),Z2755,Z4026⟩⟩,⟨⟨⟨Z146,(R Z4117 u107 107),Z146,Z146⟩,(R u82 Z1113 82),(R u98 Z1950 98),(R u63 Z3236 63)⟩,⟨Z406,Z1265,(R Z2192 u171 171),Z3866⟩,⟨(R (R Z670 u79 79) u109 109),(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),(R Z3968 u79 79)⟩,⟨Z926,(R u98 Z1740 98),(R (R Z2880 u55 55) u184 184),Z4043⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4144,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1161,Z2010,Z3321⟩,⟨Z472,(R u82 Z1319 82),(R (R Z2299 u61 61) u173 173),Z3911⟩,⟨Z720,Z1522,(R Z2642 u123 123),Z3985⟩,⟨Z966,(R Z1794 u107 107),(R (R Z2960 u123 123) u125 125),Z4060⟩⟩,⟨⟨⟨Z300,(R Z4161 u126 126),Z300,Z300⟩,Z1190,(R u112 Z2055 112),Z3561⟩,⟨Z565,(R (R Z1388 u92 92) u95 95),(R u63 Z2396 63),(R Z3930 u109 109)⟩,⟨Z794,(R u63 Z1568 63),(R (R (R Z2721 u55 55) u61 61) u181 181),(R Z4009 u120 120)⟩,⟨Z1027,(R u98 Z1839 98),(R u63 Z3019 63),Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4083 u109 109),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1046,Z1854,(R u63 Z3030 63)⟩,⟨⟨Z310,(R Z4166 u126 126),Z310,Z310⟩,Z1200,Z2068,Z3632⟩,⟨(R Z590 u140 140),(R (R Z1393 u95 95) u123 123),(R u127 (R u112 Z2416 112) 127),Z3938⟩,⟨(R u112 Z818 112),Z1606,Z2732,Z4014⟩⟩,⟨⟨⟨(R Z113 u131 131),(R Z4104 u109 109),(R Z113 u131 131),(R Z113 u131 131)⟩,Z1076,(R u34 Z1910 34),(R (R Z3123 u92 92) u128 128)⟩,⟨Z380,Z1236,(R u98 Z2154 98),Z3756⟩,⟨Z625,(R (R Z1469 u61 61) u157 157),Z2512,(R Z3957 u120 120)⟩,⟨(R u82 Z902 82),(R u98 (R u65 Z1692 65) 98),Z2789,Z4031⟩⟩,⟨⟨⟨Z184,(R Z4122 u107 107),Z184,Z184⟩,(R u82 Z1121 82),(R (R Z1982 u55 55) u167 167),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u65 Z440 65),Z1277,Z2227,Z3896⟩,⟨(R Z694 u142 142),Z1504,Z2603,(R Z3974 u79 79)⟩,⟨Z948,Z1754,Z2912,Z4048⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4150,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1177 u95 95),Z2018,Z3489⟩,⟨(R Z509 u66 66),(R u82 Z1334 82),Z2337,Z3916⟩,⟨Z736,Z1534,Z2652,Z3992⟩,⟨(R u18 Z974 18),(R u34 Z1802 34),Z2966,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4091,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1053,Z1874,(R u63 Z3037 63)⟩,⟨Z333,Z1211,(R (R Z2112 u107 107) u109 109),Z3639⟩,⟨Z606,Z1402,(R u112 Z2466 112),Z3943⟩,⟨(R u112 Z822 112),(R Z1630 u160 160),(R Z2747 u125 125),Z4018⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4109,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1087 18),(R u98 Z1937 98),Z3197⟩,⟨Z398,Z1248,(R u98 Z2161 98),Z3794⟩,⟨Z633,Z1478,Z2538,(R Z3961 u79 79)⟩,⟨(R u82 Z909 82),(R u98 Z1730 98),(R u127 Z2846 127),Z4035⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4127 u109 109),(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1151 u55 55) u151 151),Z1997,(R u63 Z3269 63)⟩,⟨(R u65 Z447 65),Z1286,(R u112 Z2262 112),Z3901⟩,⟨Z706,Z1509,(R (R Z2620 u55 55) u179 179),(R Z3978 u79 79)⟩,⟨Z952,Z1765,(R (R Z2935 u61 61) u185 185),Z4052⟩⟩,⟨⟨⟨Z262,(R Z4154 u120 120),Z262,Z262⟩,Z1182,(R Z2032 u48 48),Z3496⟩,⟨Z519,Z1345,(R Z2350 u48 48),Z3922⟩,⟨Z780,(R Z1551 u126 126),Z2682,(R Z3996 u107 107)⟩,⟨(R u82 Z999 82),(R u98 Z1826 98),Z2991,(R Z4069 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4095 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1063,Z1888,(R Z3094 u188 188)⟩,⟨(R Z347 u79 79),Z1222,(R u34 Z2126 34),Z3668⟩,⟨(R Z615 u92 92),Z1411,(R u112 Z2479 112),Z3947⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z1655 u92 92) u95 95) u128 128),(R Z2751 u125 125),Z4022⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4113 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1107 82),(R u98 Z1944 98),(R (R Z3201 u61 61) u190 190)⟩,⟨Z403,Z1260,Z2178,Z3847⟩,⟨(R (R Z666 u79 79) u109 109),(R Z1494 u95 95),(R u34 (R u18 Z2560 18) 34),(R Z3965 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1736 98),(R u127 Z2852 127),(R Z4039 u107 107)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4132 u109 109) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1156,Z2007,Z3317⟩,⟨Z459,(R u18 Z1297 18),(R u112 Z2268 112),Z3906⟩,⟨Z717,Z1514,Z2633,Z3982⟩,⟨Z962,Z1779,Z2948,Z4057⟩⟩,⟨⟨⟨Z288,(R Z4158 u120 120),Z288,Z288⟩,Z1187,Z2044,Z3525⟩,⟨Z546,(R Z1366 u155 155),(R (R Z2380 u109 109) u126 126),Z3927⟩,⟨Z788,(R u63 Z1562 63),(R Z2699 u120 120),Z4005⟩,⟨(R u82 Z1012 82),(R u98 Z1836 98),Z3007,Z4074⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4100,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1070,(R Z1903 u109 109),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨Z366,(R Z1232 u120 120),(R u98 Z2145 98),Z3691⟩,⟨Z619,Z1416,(R (R u112 Z2486 112) u128 128),(R Z3951 u109 109)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1666 1) 34),Z2757,Z4027⟩⟩,⟨⟨⟨Z158,(R Z4118 u107 107),Z158,Z158⟩,(R u82 Z1114 82),Z1955,(R u63 Z3243 63)⟩,⟨(R u1 Z426 1),Z1268,(R Z2193 u171 171),Z3868⟩,⟨Z671,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),(R Z3969 u79 79)⟩,⟨Z934,(R u98 Z1742 98),(R (R Z2881 u55 55) u184 184),Z4044⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4145 u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1162,Z2011,Z3324⟩,⟨Z486,(R u82 Z1322 82),(R (R Z2300 u61 61) u173 173),Z3912⟩,⟨Z721,Z1527,(R Z2644 u123 123),Z3986⟩,⟨Z967,(R Z1796 u107 107),(R (R Z2961 u123 123) u125 125),(R Z4061 u120 120)⟩⟩,⟨⟨⟨Z304,(R Z4162 u120 120),Z304,Z304⟩,Z1191,(R Z2060 u120 120),Z3581⟩,⟨Z579,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u63 Z2398 63),Z3934⟩,⟨Z814,(R u63 Z1569 63),(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z4010 u120 120)⟩,⟨Z1032,(R u98 Z1840 98),(R u63 Z3023 63),(R Z4078 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4084 u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1048,Z1866,(R u63 Z3031 63)⟩,⟨⟨Z320,(R Z4167 u126 126),Z320,Z320⟩,Z1201,Z2076,Z3633⟩,⟨Z595,Z1397,(R u112 Z2462 112),(R Z3939 u126 126)⟩,⟨(R u112 Z819 112),Z1624,Z2733,(R Z4015 u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4106,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1077 18),(R u34 Z1916 34),Z3191⟩,⟨Z382,Z1239,(R u98 Z2157 98),Z3765⟩,⟨Z628,(R (R Z1470 u61 61) u157 157),Z2513,Z3958⟩,⟨(R u82 Z903 82),(R u98 (R u65 Z1694 65) 98),(R (R Z2801 u120 120) u126 126),Z4032⟩⟩,⟨⟨⟨Z185,(R (R Z4123 u107 107) u126 126),Z185,Z185⟩,Z1126,(R (R Z1983 u55 55) u167 167),(R u63 Z3265 63)⟩,⟨(R u65 Z441 65),Z1280,Z2232,(R Z3897 u79 79)⟩,⟨(R Z695 u142 142),Z1506,(R (R Z2615 u55 55) u179 179),(R Z3975 u79 79)⟩,⟨Z949,Z1755,Z2922,(R Z4049 u126 126)⟩⟩,⟨⟨⟨Z247,(R Z4151 u126 126),Z247,Z247⟩,(R Z1179 u95 95),Z2021,Z3491⟩,⟨(R Z510 u66 66),(R Z1337 u92 92),Z2338,(R Z3917 u126 126)⟩,⟨Z777,Z1538,Z2671,Z3993⟩,⟨(R u18 Z981 18),(R u34 Z1803 34),Z2977,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4092,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1057,Z1875,Z3071⟩,⟨Z336,Z1213,Z2117,Z3641⟩,⟨(R Z612 u92 92),Z1404,(R u112 Z2468 112),Z3944⟩,⟨(R u112 Z823 112),(R Z1631 u160 160),(R Z2748 u125 125),Z4019⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4110 u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1094 18),(R u98 Z1938 98),(R (R Z3198 u61 61) u190 190)⟩,⟨Z400,Z1251,(R u98 Z2163 98),Z3799⟩,⟨Z634,Z1479,Z2539,(R Z3962 u79 79)⟩,⟨(R u82 Z910 82),(R u98 Z1731 98),(R u127 Z2847 127),Z4036⟩⟩,⟨⟨⟨Z194,(R Z4128 u109 109),Z194,Z194⟩,(R (R Z1153 u55 55) u151 151),Z2002,(R u63 Z3271 63)⟩,⟨(R u65 Z449 65),Z1288,Z2265,Z3902⟩,⟨Z711,Z1510,Z2624,(R Z3979 u79 79)⟩,⟨Z953,Z1766,(R (R Z2938 u61 61) u185 185),Z4053⟩⟩,⟨⟨⟨Z275,Z4155,Z275,Z275⟩,Z1184,(R u112 Z2039 112),Z3498⟩,⟨Z522,Z1350,(R Z2355 u48 48),Z3923⟩,⟨Z782,(R Z1552 u126 126),Z2693,(R Z3997 u109 109)⟩,⟨(R u82 Z1000 82),(R u98 Z1827 98),Z2994,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4096 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1064,Z1894,(R Z3096 u188 188)⟩,⟨(R Z348 u79 79),Z1225,(R u34 Z2134 34),Z3670⟩,⟨(R Z616 u92 92),Z1412,(R (R u112 Z2482 112) u128 128),Z3948⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1656 u95 95) u128 128),(R Z2752 u125 125),(R Z4023 u107 107)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4114 u107 107) u109 109),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1108 82),(R u98 Z1948 98),(R u63 Z3233 63)⟩,⟨Z404,Z1262,Z2184,Z3849⟩,⟨(R (R Z667 u79 79) u109 109),(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),(R Z3966 u79 79)⟩,⟨Z917,(R u98 Z1737 98),(R Z2855 u120 120),(R Z4040 u109 109)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4141,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1158,Z2008,Z3318⟩,⟨Z460,(R u18 Z1299 18),Z2269,(R Z3907 u107 107)⟩,⟨Z718,Z1515,Z2636,Z3983⟩,⟨Z963,Z1782,Z2958,Z4058⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4159,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1188,(R u112 Z2046 112),Z3553⟩,⟨(R (R Z560 u79 79) u107 107),(R Z1367 u155 155),Z2382,Z3928⟩,⟨Z789,(R u63 Z1563 63),Z2700,Z4006⟩,⟨(R Z1021 u92 92),(R u98 Z1837 98),(R Z3016 u126 126),(R Z4075 u120 120)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4101 u126 126),Z88,Z88⟩,Z1072,(R Z1904 u109 109),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨(R Z374 u136 136),(R Z1233 u120 120),(R u98 Z2148 98),Z3694⟩,⟨Z620,Z1418,(R (R u112 Z2487 112) u128 128),Z3954⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1668 1) 34),Z2762,Z4028⟩⟩,⟨⟨⟨Z159,(R Z4119 u107 107),Z159,Z159⟩,(R u82 Z1115 82),Z1958,(R u63 Z3246 63)⟩,⟨(R Z429 u137 137),Z1271,(R Z2195 u171 171),Z3890⟩,⟨Z688,Z1500,(R u98 (R u82 Z2587 82) 98),(R (R Z3970 u79 79) u107 107)⟩,⟨Z935,(R u98 (R Z1745 u66 66) 98),(R (R Z2882 u55 55) u184 184),Z4045⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4146 u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1167,Z2014,Z3327⟩,⟨Z497,(R u82 Z1323 82),(R (R Z2302 u61 61) u173 173),Z3913⟩,⟨Z722,Z1528,(R Z2645 u123 123),Z3987⟩,⟨Z970,(R Z1798 u107 107),(R Z2962 u123 123),Z4062⟩⟩,⟨⟨⟨Z307,(R Z4163 u120 120),Z307,Z307⟩,Z1192,Z2064,Z3582⟩,⟨Z585,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u63 Z2399 63),Z3935⟩,⟨Z815,(R u63 Z1571 63),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4011⟩,⟨Z1038,(R u98 Z1841 98),(R u63 Z3024 63),Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4089,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1051,Z1867,(R u63 Z3035 63)⟩,⟨Z329,Z1202,Z2077,Z3635⟩,⟨Z598,Z1400,(R u112 Z2463 112),(R Z3940 u79 79)⟩,⟨Z820,(R Z1628 u160 160),Z2736,(R Z4016 u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4107,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1081 18),(R u98 Z1932 98),Z3193⟩,⟨Z386,Z1241,(R u98 Z2158 98),Z3773⟩,⟨Z630,(R (R Z1471 u61 61) u157 157),Z2525,Z3959⟩,⟨(R u82 Z906 82),(R u98 (R u65 Z1695 65) 98),(R (R Z2805 u120 120) u126 126),(R Z4033 u126 126)⟩⟩,⟨⟨⟨Z186,(R Z4125 u109 109),Z186,Z186⟩,Z1129,(R (R Z1984 u55 55) u167 167),(R u63 Z3266 63)⟩,⟨(R u65 Z443 65),Z1282,Z2233,Z3899⟩,⟨Z702,Z1507,(R (R Z2616 u55 55) u179 179),(R Z3976 u79 79)⟩,⟨Z950,Z1763,(R (R Z2933 u61 61) u185 185),Z4050⟩⟩,⟨⟨⟨Z249,(R Z4152 u126 126),Z249,Z249⟩,(R Z1180 u95 95),Z2027,Z3493⟩,⟨Z512,Z1341,Z2339,Z3918⟩,⟨Z778,Z1540,Z2673,Z3994⟩,⟨(R u18 Z985 18),(R u34 Z1810 34),Z2978,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4093,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1058,Z1877,(R Z3092 u188 188)⟩,⟨Z342,Z1214,(R u34 Z2122 34),Z3649⟩,⟨Z613,Z1406,(R u112 Z2470 112),Z3945⟩,⟨(R Z824 u79 79),Z1646,Z2749,Z4020⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4111,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1095 18),(R u98 Z1942 98),(R (R Z3199 u61 61) u190 190)⟩,⟨Z401,Z1254,Z2172,Z3800⟩,⟨Z650,Z1481,(R u34 (R u18 Z2551 18) 34),(R Z3963 u79 79)⟩,⟨(R u82 Z912 82),(R u98 Z1732 98),(R u127 Z2849 127),Z4037⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4129 u109 109) u120 120),(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1154 u55 55) u151 151),Z2005,(R u63 Z3273 63)⟩,⟨(R u65 Z450 65),(R u18 Z1290 18),(R u112 Z2266 112),Z3903⟩,⟨Z715,Z1512,Z2627,(R (R Z3980 u79 79) u126 126)⟩,⟨Z960,Z1769,Z2946,(R Z4054 u107 107)⟩⟩,⟨⟨⟨Z282,Z4156,Z282,Z282⟩,Z1185,Z2041,Z3500⟩,⟨Z531,Z1356,(R u112 Z2368 112),Z3924⟩,⟨Z783,(R u63 Z1557 63),(R Z2696 u120 120),(R Z3998 u109 109)⟩,⟨(R u82 Z1008 82),(R u98 Z1828 98),Z2995,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4097,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1065,(R Z1899 u109 109),Z3111⟩,⟨(R Z352 u79 79),(R Z1230 u120 120),(R u34 Z2137 34),Z3689⟩,⟨(R Z617 u92 92),Z1413,(R (R u112 Z2484 112) u128 128),Z3949⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2753,(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4116 u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1109 82),(R u98 Z1949 98),(R u63 Z3235 63)⟩,⟨Z405,Z1264,(R Z2191 u171 171),Z3854⟩,⟨(R (R Z668 u79 79) u109 109),(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),(R Z3967 u79 79)⟩,⟨Z922,(R u98 Z1739 98),Z2875,Z4042⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4142,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1159,Z2009,Z3319⟩,⟨Z471,(R u18 Z1303 18),(R (R Z2297 u61 61) u173 173),(R Z3908 u109 109)⟩,⟨Z719,Z1516,(R Z2641 u123 123),Z3984⟩,⟨Z964,Z1791,(R (R Z2959 u123 123) u125 125),Z4059⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4160,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1189,(R u112 Z2052 112),Z3559⟩,⟨(R (R Z564 u79 79) u107 107),Z1381,(R u63 Z2394 63),(R Z3929 u107 107)⟩,⟨Z791,(R u63 Z1566 63),Z2710,Z4008⟩,⟨Z1023,(R u98 Z1838 98),(R Z3017 u126 126),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4102 u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1074,Z1905,(R (R Z3121 u92 92) u123 123)⟩,⟨(R Z377 u136 136),(R Z1234 u120 120),(R u98 Z2151 98),Z3745⟩,⟨Z621,Z1447,Z2488,Z3955⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1669 1) 34),Z2767,Z4029⟩⟩,⟨⟨⟨Z172,(R (R Z4120 u107 107) u120 120),Z172,Z172⟩,(R u82 Z1119 82),Z1959,(R (R u63 (R (R Z3247 u55 55) u61 61) 63) u191 191)⟩,⟨(R u65 Z434 65),Z1273,(R Z2196 u171 171),Z3891⟩,⟨(R Z692 u142 142),Z1501,Z2594,(R (R Z3971 u79 79) u109 109)⟩,⟨Z940,Z1746,(R (R Z2883 u55 55) u184 184),(R Z4046 u120 120)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4147,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1168,Z2015,Z3328⟩,⟨Z498,(R u82 Z1331 82),Z2329,(R Z3914 u120 120)⟩,⟨Z723,Z1529,(R Z2646 u123 123),Z3988⟩,⟨(R u18 Z971 18),Z1799,(R (R Z2964 u123 123) u125 125),Z4063⟩⟩,⟨⟨⟨Z308,(R (R Z4164 u120 120) u126 126),Z308,Z308⟩,Z1197,Z2065,Z3602⟩,⟨(R Z587 u140 140),(R (R Z1391 u92 92) u123 123),(R u63 Z2401 63),(R Z3936 u120 120)⟩,⟨(R u112 Z816 112),(R u63 Z1572 63),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4012⟩,⟨Z1039,Z1850,(R u63 Z3025 63),(R Z4081 u107 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
