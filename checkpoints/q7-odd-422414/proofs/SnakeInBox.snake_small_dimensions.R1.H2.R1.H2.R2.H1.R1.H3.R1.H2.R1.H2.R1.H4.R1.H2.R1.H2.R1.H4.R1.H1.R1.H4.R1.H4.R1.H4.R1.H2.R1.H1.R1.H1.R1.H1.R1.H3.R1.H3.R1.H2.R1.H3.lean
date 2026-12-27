import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 16241279077) (lf 548871) (lf 548871)) (lf 4094124085) (lf 6376087639) (lf 3547567)) (node (lf 972878684850667656) (lf 7047028807) (lf 1925227) (lf 3359091)) (node (lf 88859811084653856798556166) (lf 63228026216531) (lf 68727329415253) (lf 131951596797976)) (node (lf 7583703085) (lf 119311441666201) (lf 8658034785) (lf 119859250413626))) (node (node (node (lf 1269903) (lf 136355548954736) (lf 1269903) (lf 1269903)) (lf 139100905971869) (lf 1859683) (lf 3359063)) (node (lf 14698373275) (lf 12175256455500821782594) (lf 68727060930667) (lf 3539321)) (node (lf 1400875) (lf 7852466261) (lf 2040051) (lf 128653330300956)) (node (lf 63225475784723) (lf 51133398278219) (lf 3514795) (lf 16107044931))) (node (node (lf 13892722831) (lf 1441222253529661472) (lf 2007269) (lf 3408225)) (node (lf 1261710) (lf 14832738507) (lf 8855504637150434525356) (lf 3539327)) (node (lf 4094009387) (lf 12617996333166656897046) (lf 1693423836756508760) (lf 100067235512366)) (node (lf 12416622771) (lf 53332555817037) (lf 3309863) (lf 123159664394326))) (node (node (lf 116560313385109) (lf 56630151028807) (lf 66528037642343) (lf 3309929)) (node (lf 368681) (lf 7583948873) (lf 64329148555347) (lf 133050571571216)) (node (lf 11142112670088899641358) (lf 53332287348761) (lf 139104127525053) (lf 12214362166)) (node (lf 136901614182553) (lf 139103053766869) (lf 3424567) (lf 136354072559706)))) (node (node (node (node (lf 2617368583) (lf 16912449637) (lf 2617368583) (lf 2617368583)) (lf 68723570860085) (lf 6510321753) (lf 3260741)) (node (lf 50031738707987) (lf 14564270279) (lf 1630362445917470794) (lf 3539315)) (node (lf 126456052383911) (lf 102157552558725185994768402) (lf 66528305913909) (lf 10469269532)) (node (lf 91882494582086001678942224) (lf 136903762026649) (lf 1056865) (lf 126456320278586))) (node (node (node (lf 1663131) (lf 138555109113976) (lf 1663131) (lf 1663131)) (lf 516155) (lf 106994141370980030466244642) (lf 3490135)) (node (lf 51129505521691) (lf 129207314784459) (lf 68726792478765) (lf 3391869)) (node (lf 58827831894059) (lf 16443416787) (lf 1990887) (lf 138548935098396)) (node (lf 63225878437907) (lf 12765570287955624935450) (lf 3162391) (lf 117661569302606))) (node (node (lf 13892968591) (lf 811075) (lf 1612345848116297798) (lf 3539297)) (node (lf 53328528777241) (lf 1062970472097464460) (lf 7584194665) (lf 100065222246416)) (node (lf 7315365933) (lf 14564384967) (lf 136905641238713) (lf 117659421818926)) (node (lf 12685058197) (lf 68725718605853) (lf 3359023) (lf 128657222615126))) (node (node (lf 47832447000599) (lf 56630151012359) (lf 57731273269289) (lf 3441003)) (node (lf 1876137) (lf 7583948817) (lf 1666395641519816786) (lf 95667712540696)) (node (lf 96768768688294) (lf 66526963769429) (lf 139104060407996) (lf 123157516910646)) (node (lf 32439015923739) (lf 139103053766813) (lf 3359035) (lf 126458870415456)))) (node (node (node (node (lf 4765048839) (lf 133056342933606) (lf 4765048839) (lf 4765048839)) (lf 4094009373) (lf 8657838169) (lf 3211591)) (node (lf 12550643867) (lf 14564270217) (lf 130307900334283) (lf 3309941)) (node (lf 7046832169) (lf 133605361377491) (lf 139104933028083) (lf 10469531676)) (node (lf 132503030833297) (lf 136903761928345) (lf 3219847) (lf 136351925076026))) (node (node (lf 112710479126669) (lf 4228341807) (lf 133056612303075) (lf 3391835)) (node (lf 121508719730843) (lf 15772377291) (lf 110016382146554406048989228) (lf 3506557)) (node (lf 102816082665643) (lf 16443482325) (lf 1892535) (lf 14362001443)) (node (lf 133603213615283) (lf 120410684874907) (lf 3375389) (lf 15369617486))) (node (node (lf 96766755192972) (lf 1745097) (lf 15638257891) (lf 3359079)) (node (lf 2214797329) (lf 12322848423038629232654) (lf 13577380161132188991536) (lf 117657408552976)) (node (lf 12685025453) (lf 14430036119) (lf 68727329366077) (lf 15369355310)) (node (lf 1396149973036711974) (lf 53332555702301) (lf 3522863) (lf 138552827412566))) (node (node (lf 10256777027746147745798) (lf 118211393167559) (lf 108807751488355205353373736) (lf 3178861)) (node (lf 125356406571176) (lf 6510157841) (lf 16443662547) (lf 113259898847256)) (node (lf 96218677297294) (lf 103972048137830297449857048) (lf 1056831) (lf 128655075131446)) (node (lf 11584834533905444192282) (lf 123709890863261) (lf 3277117) (lf 136354475212896)))) (node (node (node (node (lf 1171597) (lf 133056611369066) (lf 1171597) (lf 1171597)) (lf 103916399665309) (lf 15101296856) (lf 3457359)) (node (lf 120409073885339) (lf 50033081294923) (lf 129758144512170) (lf 3408249)) (node (lf 12416589993) (lf 5973385299) (lf 139104933028021) (lf 123155772080156)) (node (lf 32439284441139) (lf 9150562459341049888920) (lf 3326211) (lf 14630469699))) (node (node (lf 1216014781417381894) (lf 1441222253663977520) (lf 958565) (lf 3539291)) (node (lf 8117414155484147122316) (lf 7315497035) (lf 132507057873069) (lf 3408255)) (node (lf 129205167055019) (lf 48934106587159) (lf 66528306077785) (lf 16107044899)) (node (lf 4094074931) (lf 120960977551514) (lf 3309861) (lf 133054732320846))) (node (node (lf 3422740499) (lf 1876181) (lf 15504007335) (lf 3506535)) (node (lf 319523) (lf 113813011087502) (lf 16175169712) (lf 15369109520)) (node (lf 26941189349415) (lf 66526426882133) (lf 14020102025498824769596) (lf 133052584837166)) (node (lf 100617327796375) (lf 123709890978005) (lf 3391797) (lf 126458467762266))) (node (node (lf 117659959230615) (lf 126458200178887) (lf 136905372803273) (lf 3285391)) (node (lf 30239724199943) (lf 50033618231379) (lf 2007157) (lf 10201374744)) (node (lf 62125695688745) (lf 123709622509769) (lf 8658067569) (lf 138550679928886)) (node (lf 103366643826842) (lf 9298154428528259072156) (lf 3440961) (lf 15704342629))))) (node (node (node (node (node (lf 548883) (lf 16242221170) (lf 548883) (lf 548883)) (lf 4094124077) (lf 6376087631) (lf 3178821)) (node (lf 1269787) (lf 729161) (lf 59930565173323) (lf 3391859)) (node (lf 100617059377319) (lf 50033618214931) (lf 68727329415221) (lf 133051108442136)) (node (lf 3288670225) (lf 136903762043033) (lf 1056889) (lf 123157785346106))) (node (node (node (lf 1400975) (lf 138554572243056) (lf 1400975) (lf 1400975)) (lf 139100905906333) (lf 63229100089443) (lf 3408215)) (node (lf 1286173) (lf 12175328513094859710530) (lf 62129722712141) (lf 3187075)) (node (lf 32438747504683) (lf 7852499029) (lf 2040039) (lf 131951865233436)) (node (lf 32439284424723) (lf 51133398278171) (lf 3547567) (lf 16241279043))) (node (node (lf 1433743) (lf 581699) (lf 1892455) (lf 3440993)) (node (lf 1228942) (lf 15906480331) (lf 9298226494919463764140) (lf 83572547584016)) (node (lf 7315234859) (lf 12617996333166656798742) (lf 16712114409) (lf 102266258800686)) (node (lf 12685058227) (lf 68725987057755) (lf 3162411) (lf 14362124374))) (node (node (lf 1237015) (lf 56630687899719) (lf 62129454243881) (lf 3342697)) (node (lf 10773348927599370633250) (lf 5302198289) (lf 64329148555315) (lf 136349106503696)) (node (lf 11142112669538808283150) (lf 66526426882121) (lf 139104597410012) (lf 113261912113206)) (node (lf 1531963) (lf 121510733455517) (lf 3473719) (lf 138553095848026)))) (node (node (node (node (lf 4764852231) (lf 16913309820) (lf 4764852231) (lf 4764852231)) (lf 68723570860061) (lf 53332555800609) (lf 3293509)) (node (lf 1270046982634954770) (lf 15638012103) (lf 1630362445917470762) (lf 3195253)) (node (lf 1384489) (lf 102158438020455122562727954) (lf 112434528969722038816768052) (lf 95667980976156)) (node (lf 132503030849709) (lf 136904298930377) (lf 3162371) (lf 128655343566906))) (node (node (lf 1663147) (lf 516151) (lf 133606435250403) (lf 3539287)) (node (lf 51129505521685) (lf 129207314800843) (lf 59930564993069) (lf 3416479)) (node (lf 10994520702001000833058) (lf 14295916693) (lf 1990871) (lf 11677319203)) (node (lf 92484965266054652776169490) (lf 12765570287405265141786) (lf 3293463) (lf 119860592590926))) (node (node (lf 2214731791) (lf 696393) (lf 1612345848116297766) (lf 3162467)) (node (lf 2214830097) (lf 1695823) (lf 62129722695729) (lf 102264245534736)) (node (lf 11879686315) (lf 119311441649815) (lf 1121530463204868280) (lf 119858445107246)) (node (lf 16443220149) (lf 68725987057749) (lf 3408175) (lf 131955757547606))) (node (node (lf 47832446984211) (lf 56630687883271) (lf 66528037642313) (lf 3457387)) (node (lf 1482925) (lf 7584096333) (lf 1666395641519816754) (lf 100065759117336)) (node (lf 792729753094504590) (lf 53332287332377) (lf 1139544861982818492) (lf 12214640694)) (node (lf 11584834534455804051498) (lf 139103322218709) (lf 3391803) (lf 128657893703776)))) (node (node (node (node (lf 110511187435657) (lf 136354877866086) (lf 110511187435657) (lf 110511187435657)) (lf 8389107757) (lf 6510288929) (lf 3342663)) (node (lf 14698127515) (lf 15638012041) (lf 130307900334251) (lf 3342709)) (node (lf 11879653543) (lf 119861130461395) (lf 139104664576213) (lf 113260167282716)) (node (lf 132503030800529) (lf 9150593986187843240136) (lf 3227907) (lf 138550948364346))) (node (node (lf 1171471) (lf 4228309039) (lf 827491) (lf 3440987)) (node (lf 990878240020267148) (lf 1679437) (lf 110016824881924623227781164) (lf 3539325)) (node (lf 12550774955) (lf 16443416725) (lf 1761463) (lf 15033172003)) (node (lf 133603213631667) (lf 120960977617098) (lf 3178789) (lf 126457662455886))) (node (node (lf 96766755192968) (lf 1876169) (lf 128108608643239) (lf 3408231)) (node (lf 53328528744465) (lf 13893189830) (lf 132507057856689) (lf 119856431841296)) (node (lf 15906250925) (lf 972895731106496662) (lf 68727329235005) (lf 126455514972206)) (node (lf 1396149973036711958) (lf 68725987057693) (lf 3211569) (lf 123159932829786))) (node (node (lf 12282175639) (lf 127007486189767) (lf 136905372803303) (lf 3244397)) (node (lf 1368103) (lf 7583899665) (lf 16309313747) (lf 117657945423896)) (node (lf 1450033) (lf 123709622509781) (lf 778303) (lf 131953610063926)) (node (lf 103916399648939) (lf 139103322218653) (lf 3350935) (lf 138553498501216)))) (node (node (node (node (lf 1269901) (lf 136355146301546) (lf 1269901) (lf 1269901)) (lf 139100906021045) (lf 1843420) (lf 3490127)) (node (lf 1532059) (lf 58829174317131) (lf 129758144315562) (lf 3424633)) (node (lf 11879653513) (lf 6241820755) (lf 139104664330421) (lf 10469810204)) (node (lf 63225610018867) (lf 9150593986187843141784) (lf 3350935) (lf 15033172035))) (node (node (lf 1187983) (lf 1441222253663977504) (lf 1876195) (lf 3244381)) (node (lf 10335993998) (lf 761933) (lf 139104127639757) (lf 3441023)) (node (lf 15772016811) (lf 48934106488855) (lf 13872528070710125199448) (lf 16241279011)) (node (lf 7852171315) (lf 120410617757850) (lf 3326245) (lf 136353267253326))) (node (node (lf 5570224147) (lf 125358554317000) (lf 15503777959) (lf 3211625)) (node (lf 352291) (lf 6510207053) (lf 16175136944) (lf 126453501706256)) (node (lf 25841409253391) (lf 48934106603545) (lf 14020102025498287898684) (lf 136351119769646)) (node (lf 12282388631) (lf 123709890977997) (lf 3424565) (lf 128657491050586))) (node (node (lf 1253401) (lf 1646665) (lf 136905372803241) (lf 3375473)) (node (lf 56628540203047) (lf 63227757764691) (lf 68727597867123) (lf 15369175064)) (node (lf 3288719377) (lf 136904298930391) (lf 8658067553) (lf 12482797626)) (node (lf 103366643761306) (lf 6510338139) (lf 3473729) (lf 15705350250))))) (node (node (node (node (node (lf 1161964990027153414) (lf 16643981413) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 4094124061) (lf 6376054863) (lf 3195205)) (node (lf 50029725442067) (lf 860233) (lf 59930564976683) (lf 3424627)) (node (lf 127005338443943) (lf 63227757748243) (lf 68727597867093) (lf 136349643374616)) (node (lf 7583703081) (lf 136904298930389) (lf 8657969249) (lf 12483076154))) (node (node (node (lf 1663119) (lf 136355683172466) (lf 1663119) (lf 1663119)) (lf 851282596235411612) (lf 106993846205060452603936802) (lf 3424599)) (node (lf 18143888236565) (lf 120410416455883) (lf 62129722712109) (lf 3219847)) (node (lf 58827026571307) (lf 14564368595) (lf 2040023) (lf 133051376877596)) (node (lf 63225878470707) (lf 12765570287955625001034) (lf 3383707) (lf 16643981379))) (node (node (lf 1695887) (lf 614467) (lf 57731273482279) (lf 3490145)) (node (lf 10335993998) (lf 15906611405) (lf 9298240007367613317292) (lf 85771570872336)) (node (lf 4094042157) (lf 12617996332616565440534) (lf 16712016089) (lf 11677491246)) (node (lf 16443154611) (lf 53332555816989) (lf 3244331) (lf 15369683030))) (node (node (lf 30238247673875) (lf 56630687948871) (lf 66527500755017) (lf 3359083)) (node (lf 1417385) (lf 7584096335) (lf 64329148424243) (lf 138548129792016)) (node (lf 96218744414351) (lf 48934106505241) (lf 139104597409980) (lf 117659958689846)) (node (lf 33539064487979) (lf 139103053766861) (lf 3506487) (lf 15033213024)))) (node (node (node (node (lf 2617434119) (lf 128658296356966) (lf 2617434119) (lf 2617434119)) (lf 4094074909) (lf 8657838173) (lf 3342661)) (node (lf 1270064574820999186) (lf 13490512009) (lf 1630362445917274154) (lf 3228021)) (node (lf 3288670247) (lf 120410953392339) (lf 112434676543674628493180980) (lf 100066027552796)) (node (lf 132503030849705) (lf 123709622395033) (lf 3187075) (lf 131953878499386))) (node (node (lf 10537279629) (lf 516143) (lf 128658297356515) (lf 3178841)) (node (lf 85837127663781805736280076) (lf 14698537163) (lf 68727060930637) (lf 3441021)) (node (lf 10994736874783114616866) (lf 14832836821) (lf 1990839) (lf 12214255651)) (node (lf 92487031319405306755432466) (lf 121510733439179) (lf 3162395) (lf 123159127523406))) (node (node (lf 3288473613) (lf 11953940565911115726914) (lf 1612345848116068390) (lf 3309923)) (node (lf 53328528777233) (lf 5302214727) (lf 7584194609) (lf 9664225296)) (node (lf 12684992683) (lf 14430134471) (lf 2072701) (lf 123156980039726)) (node (lf 1499191) (lf 53332555767837) (lf 3440943) (lf 133055269191766))) (node (node (lf 47832446984199) (lf 98530627489893313900199942) (lf 66528037642281) (lf 3506539)) (node (lf 1876141) (lf 6510190609) (lf 1666395641519685682) (lf 102264782405656)) (node (lf 96768768688270) (lf 66526963769417) (lf 1139544861982818492) (lf 15369420854)) (node (lf 11584834534455804051482) (lf 123709890928797) (lf 3506491) (lf 131956428636256)))) (node (node (node (node (lf 92369178460297) (lf 138553901154406) (lf 92369178460297) (lf 92369178460297)) (lf 8389107741) (lf 106390194929471084095537184) (lf 3162443)) (node (lf 12550643867) (lf 1044953874296258696) (lf 129207851638955) (lf 3252619)) (node (lf 12416524455) (lf 133055269994707) (lf 139104664576181) (lf 117658213859356)) (node (lf 797232803100295312) (lf 8265118743802991411352) (lf 3285391) (lf 13825065027))) (node (node (lf 43433863553039) (lf 4094042145) (lf 860261) (lf 3473755)) (node (lf 990895282651873428) (lf 630859) (lf 139104396091627) (lf 3359103)) (node (lf 129205167038635) (lf 1761367) (lf 1117025763931635894) (lf 15435874339)) (node (lf 133053122248883) (lf 990912328639266970) (lf 3195173) (lf 128656685744206))) (node (node (lf 96766755176584) (lf 1745101) (lf 15638257831) (lf 3424615)) (node (lf 6509830169) (lf 13893189774) (lf 16175169768) (lf 123154966773776)) (node (lf 15906349229) (lf 1777753) (lf 14020102025498824900700) (lf 128654538260526)) (node (lf 1396149973036613654) (lf 68725718491165) (lf 3195187) (lf 14630559834))) (node (node (lf 14429659287) (lf 127008023109831) (lf 132506789404873) (lf 3309933)) (node (lf 30239724216359) (lf 7584096273) (lf 16309313715) (lf 119856968712216)) (node (lf 3288719405) (lf 136903762043093) (lf 210015311609918) (lf 133053121708086)) (node (lf 846779546229620890) (lf 139103053717661) (lf 3375425) (lf 15435874405)))) (node (node (node (node (lf 1400973) (lf 138554169589866) (lf 1400973) (lf 1400973)) (lf 139100906021037) (lf 1843416) (lf 3162451)) (node (lf 1794203) (lf 58829979623499) (lf 129207784521898) (lf 3449251)) (node (lf 15637815465) (lf 7852433491) (lf 9298276040563618513076) (lf 15369207836)) (node (lf 32439150206995) (lf 1794139) (lf 3449251) (lf 15435874371))) (node (node (lf 13892722831) (lf 11806492702015303843872) (lf 1908965) (lf 3318163)) (node (lf 10335993998) (lf 893005) (lf 139104396091597) (lf 3473791)) (node (lf 15772115115) (lf 47834326425623) (lf 1693423836756607080) (lf 16643981347)) (node (lf 7852236853) (lf 1810525) (lf 3162407) (lf 138552290541646))) (node (node (lf 5570453523) (lf 1630279) (lf 1044962122311188646) (lf 3228009)) (node (lf 417827) (lf 7583948877) (lf 132506990739632) (lf 128652524994576)) (node (lf 11142112670088899674150) (lf 53332287348809) (lf 139104664527069) (lf 138550143057966)) (node (lf 12282290327) (lf 139103322218715) (lf 3359031) (lf 131956025983066))) (node (node (lf 48930482233367) (lf 598087) (lf 132506789159081) (lf 3457393)) (node (lf 56628540137479) (lf 63228026200147) (lf 66528306159701) (lf 126454038577176)) (node (lf 7583703087) (lf 123709622509721) (lf 1056893) (lf 113262180548666)) (node (lf 102816283967642) (lf 6510338135) (lf 3506497) (lf 16107044965))))) (node (node (node (node (node (lf 1543626759) (lf 16644874360) (lf 1543626759) (lf 1543626759)) (lf 8389107771) (lf 1843297) (lf 3227973)) (node (lf 50031738724379) (lf 7047159881) (lf 58830516477995) (lf 3506547)) (node (lf 127005875364007) (lf 63228026183699) (lf 68727597867061) (lf 138548666662936)) (node (lf 7583703057) (lf 123709622493337) (lf 1056881) (lf 15369453626))) (node (node (node (lf 1400987) (lf 138554706460786) (lf 1400987) (lf 1400987)) (lf 1135011022027194524) (lf 106994141352965631956762658) (lf 3473751)) (node (lf 33537319477275) (lf 129206509478091) (lf 68726792478797) (lf 3375485)) (node (lf 58827831877675) (lf 14832804051) (lf 2039991) (lf 136349911810076)) (node (lf 63225610002451) (lf 12765570287955625000986) (lf 3211535) (lf 16912449603))) (node (node (lf 13892968591) (lf 680003) (lf 57731273252903) (lf 3514795)) (node (lf 2214830105) (lf 14832738445) (lf 1974385) (lf 95667175669776)) (node (lf 7315267629) (lf 119311441748119) (lf 136905641238745) (lf 113261375242286)) (node (lf 12685090997) (lf 68725718605901) (lf 3309867) (lf 126458199326806))) (node (node (lf 47830433718279) (lf 47834057990151) (lf 66527500754985) (lf 3391851)) (node (lf 1482921) (lf 6510206993) (lf 63228563054643) (lf 85772107743256)) (node (lf 792729753094504590) (lf 66526426882073) (lf 139104597278908) (lf 119858981978166)) (node (lf 33539064487963) (lf 121510733389981) (lf 3522871) (lf 15369764960)))) (node (node (node (node (lf 4764917767) (lf 131956831289446) (lf 4764917767) (lf 4764917767)) (lf 8389107765) (lf 6510321697) (lf 3162439)) (node (lf 1286299) (lf 15638143177) (lf 1630361895557480490) (lf 3277173)) (node (lf 7046766631) (lf 133605361361107) (lf 112434676557187076642734132) (lf 102265050841116)) (node (lf 132503030849681) (lf 136904298930329) (lf 3195139) (lf 133053390143546))) (node (node (lf 13758505101) (lf 4228341815) (lf 133056343867619) (lf 3359067)) (node (lf 121506572230797) (lf 15772278987) (lf 68727060930605) (lf 3473789)) (node (lf 10994736881380184383522) (lf 16443449557) (lf 1892567) (lf 12482723875)) (node (lf 102816619602099) (lf 121510733439131) (lf 3244315) (lf 13825253454))) (node (node (lf 79724123619464) (lf 1679561) (lf 1612345298024710182) (lf 3342691)) (node (lf 6509830173) (lf 52232104501263) (lf 7584161841) (lf 113259361976336)) (node (lf 15906218155) (lf 14430134423) (lf 68727329366109) (lf 11677769774)) (node (lf 30239992635415) (lf 68725987057741) (lf 3457327) (lf 136353804124246))) (node (node (lf 10256632912558071889926) (lf 98531217785703672605851654) (lf 108807456308923179341512744) (lf 3539307)) (node (lf 1876149) (lf 7584096329) (lf 1666395090623021106) (lf 10201096216)) (node (lf 96768768655502) (lf 66526963769369) (lf 1056863) (lf 126456051843126)) (node (lf 11584834534455803985946) (lf 139103322218701) (lf 3522875) (lf 133055940280416)))) (node (node (node (node (lf 109962438312073) (lf 131957099724906) (lf 109962438312073) (lf 109962438312073)) (lf 95509714816837451367415836) (lf 15101296856) (lf 3440975)) (node (lf 14698127515) (lf 1663051) (lf 129758144512202) (lf 3375481)) (node (lf 15637749927) (lf 1744981) (lf 139104933028053) (lf 119857237147676)) (node (lf 1466419) (lf 9150593986187843240088) (lf 3293443) (lf 14362001475))) (node (node (lf 43433863536647) (lf 1441185969645944864) (lf 893029) (lf 3490139)) (node (lf 990895282651873420) (lf 6241755211) (lf 132507057873101) (lf 3383707)) (node (lf 12550791339) (lf 48934106587207) (lf 2039929) (lf 15704342563)) (node (lf 1482805) (lf 120960977617050) (lf 3260709) (lf 131955220676686))) (node (node (lf 1812127763) (lf 1876173) (lf 128108608413863) (lf 3457383)) (node (lf 6509830161) (lf 13893157006) (lf 132506990739632) (lf 9664503824)) (node (lf 1433647) (lf 53332287348821) (lf 14020102025498824900668) (lf 131953073193006)) (node (lf 11437260579116744491030) (lf 105181121517887267174711324) (lf 3277107) (lf 15369715802))) (node (node (lf 14429905047) (lf 126458200129735) (lf 132506789404841) (lf 3342701)) (node (lf 56628540153895) (lf 1728595) (lf 1099011914909499570) (lf 123155503644696)) (node (lf 3288719401) (lf 119311441764505) (lf 8658067577) (lf 136351656640566)) (node (lf 103366643826858) (lf 139103053652125) (lf 3408193) (lf 15436914790)))) (node (node (node (node (lf 1663117) (lf 133057014022256) (lf 1663117) (lf 1663117)) (lf 139100906021021) (lf 15101296856) (lf 3277139)) (node (lf 14698373275) (lf 58829979639883) (lf 1941613) (lf 3506553)) (node (lf 15637749897) (lf 6241853525) (lf 9150688575524852891828) (lf 126454307012636)) (node (lf 63225878454323) (lf 52233044189267) (lf 3482023) (lf 15704342595))) (node (node (lf 11745239183) (lf 1441222253663879200) (lf 1941733) (lf 3375457)) (node (lf 1261718) (lf 7315628109) (lf 139104396091565) (lf 3506559)) (node (lf 1053944579064430763) (lf 12617996333166656897094) (lf 1693423836756607064) (lf 16912449571)) (node (lf 11363716799950764785684) (lf 53332555817045) (lf 3211559) (lf 119861129461846))) (node (node (lf 46732801122323) (lf 47834058006599) (lf 1908841) (lf 3260777)) (node (lf 811043) (lf 6510207049) (lf 1990771) (lf 131951059927056)) (node (lf 11142112670088899674126) (lf 66526963769431) (lf 139104664527037) (lf 102266795671606)) (node (lf 136901614280857) (lf 123709890977949) (lf 3408183) (lf 133055537627226))) (node (node (lf 119307280507017) (lf 5973286983) (lf 9150634525732254580904) (lf 3482023)) (node (lf 88858040197222780681601030) (lf 63227623530515) (lf 66528306159669) (lf 128653061865496)) (node (lf 3288702993) (lf 136903762043081) (lf 8658034801) (lf 117660227125306)) (node (lf 1548349) (lf 6510338127) (lf 3522881) (lf 16108003440))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20ae0c3817d0d8d 0x1fc4416c2e50f75 0x924224482f9042 0x37c22548318486) (w 0x1adc328483381b2 0x20d601182d48ca3 0x20de3f484610fe1 0x17d241cc36f0df9)) (q (w 0xdbc380483b8d6e 0x17fa41ec8210fda 0x20e43f445ff8b46 0x20c0fc48399026) (w 0x210634e869a907f 0x8fc29e88438bf2 0x211e0c3823e908b 0x17221c0c38104b5))) (q (q (w 0x8ac3a048498d6e 0x1a74321484b845a 0x14ea427c69b109b 0x1ad42ba485188c2) (w 0x1adc35a48538b4a 0x215e2ba863f10ab 0x17a242cc6510d2d 0xbd436d485b8d6e)) (q (w 0x18f42dc485d901e 0x217e12680e30c16 0x113c430c59f0cad 0x215642a869690c7) (w 0x219e42888658aea 0x1722434c6970a79 0xaac1d945c99076 0x21b612e82d290d7)))) (q (q (q (w 0xb52437c27505a5 0x21ce1dc88718042 0x4e40b84875855a 0x21e607d815c90ef) (w 0x1c8a43dc17d047d 0x15d243ec7dd078a 0x168c360487f8d7e 0x81439148818aea)) (q (w 0x221612e82d69107 0x1d7a443c04902dd 0x1efa444c2290456 0x1f4a445c3fb07fa) (w 0x222e44587c10802 0x1d0a446c12902bd 0x2246116888f8452 0x8e2449c0770189))) (q (q (w 0x5742e48895840e 0x134244bc23102fa 0x20fa0bcc17908da 0x216c2fa483f83fe) (w 0x226e25a84d49133 0x107244ec3dd0835 0x1aac320489f871a 0xe3c20e48a18d52)) (q (w 0x229603a80c29147 0x1d24453c075017d 0x1cc03a87649153 0x12406048ab817e) (w 0x22be0218740915b 0x1912458c2290479 0x17f62fe86458c8e 0x186a30cc67f0c31))))) (q (q (q (q (w 0x16742f0461b8c8e 0x1aa435585f68bc3 0x18be35b862e9167 0x17aa2f6c5a10bd9) (w 0x17b431b45eb8d56 0x22d62c487828bdb 0x1f4a45bc57d0fe5 0x18bc35348b98b12)) (q (w 0x22f635d85749177 0x96c45fc3ef0835 0x230620e838d070e 0x96a440c8810bcd) (w 0xe02461c3ef07d6 0x1f5c460437786ee 0x100c20287be8703 0x231e3e288c0918b))) (q (q (w 0x173a464c0450f55 0x17ec0b088cb8b3e 0x233e02287ac919b 0x233c1fe80450f51) (w 0xffc20287c091a3 0x1f5a468c8d111a7 0x177246ac7c50802 0x210c29f45dd8d6e)) (q (w 0x23662ee85f491af 0x158a2d0c5a10bc9 0x18922f2c43f0882 0x1adc31048db8d3a) (w 0x1af246fc69711bb 0x15d42e788e18cfe 0x1742471c1610b9f 0x236c30b45d18b46)))) (q (q (q (w 0x23961f2825a8c2f 0x1aa2473c8dd0c7d 0x12406248e98d56 0x23b602280c091d7) (w 0xf741c048ef8136 0x23c6024816c8703 0x175a477c8ef0ec5 0x6b62db81ad0b2a)) (q (w 0x9322cac7c501e1 0x202c07845d78c06 0x23d60ee817091e7 0x166e071859b0b75) (w 0x3122ddc0430181 0x10c06248f7813e 0x177a47dc09b11f3 0x23fe0f688fd8bd6))) (q (q (w 0x18c2480c42b0931 0x240e31186318d56 0xb5a482c8c3082d 0x9c416b490784ea) (w 0x242e32a844c9213 0x106a486c5830f9d 0x1674485490f9186 0x1f2c23987c69217)) (q (w 0x15fc2c287f09223 0x16242c187f09227 0x245e4308626922b 0x230a48cc2c10835) (w 0xb0412d491b88ea 0x5c248ec41b05a6 0x8143944107820e 0x20ec35a491f840e)))))) (q (q (q (q (q (w 0x85441dc575047a 0x1e24102871e9243 0x1c94102878e9247 0x1c2c10a875c924b) (w 0x24a6230844c924f 0x1afa495c4230fd5 0x160441046bf8c8e 0x136a489c9130fda)) (q (w 0x167c33e492d851e 0x1d241af875a925f 0x1fcc1e487d29263 0x55424d49338e32) (w 0x1adc3324935829a 0x30249bc6970ccb 0x117c26d4939813a 0x16942f481ee9277))) (q (q (w 0x82c09481ee8b4b 0x24f60bd823e8bd3 0x15bc0bd88cd047d 0x1a74342493f8ae6) (w 0x1a0635b86809283 0x135a4a1c49f09b1 0x8c0604945893e 0x1564459823a928f)) (q (w 0x252634b85409167 0x1a6c2ac859d0d59 0x1a6e21f84c28b3b 0x252e297852b1021) (w 0x252c3e385290f99 0x7040e381f89297 0x253e4748698929b 0x30a4a8c09b0181)))) (q (q (q (w 0x22640f6495380c6 0x100c3e949558476 0x1a8c2c549578f5a 0x38c00285b312b3) (w 0x14f24aec12512b7 0x13f429f495f88be 0x16442c7800492c3 0x164604d81fc8b1f)) (q (w 0x6d24b1c36f0a7d 0x7f44b2c1fb0386 0x25a6355868292cf 0x13624b5c6810d2d) (w 0x127c26a496d82e6 0x1a0c355865292df 0x204c29787ce8d07 0x148c29287c692e3))) (q (q (w 0x136a4b8c97112e7 0x14943e6497588f6 0x14ac3e749778a42 0x1f324bcc977104a) (w 0x25f63b2897b8a5a 0x25f4299852b0ee9 0x57c2e4823c92fb 0x16342c5800492ff)) (q (w 0x16360d2894a8b17 0x3024c0c2ad05a9 0x13ec27649838126 0x1e44094875a930b) (w 0xfec1ff87aa930f 0x3ec0b143ff92ae 0x168e2d185ee92af 0x1eea2f7c4fb0ab1))))) (q (q (q (q (w 0x2fa4c4c7a90a4a 0xc9c18a498b80c6 0x263e1dd898d8772 0x12416a4991813e) (w 0x265607d844e9327 0x10ba4cbc09d0775 0xa424e49998876 0x9424e499b804e)) (q (w 0xff43d4499d8046 0xbd43db499f8f5a 0x268e23089489343 0x12624d2c4610a81) (w 0x167c2fd49a7896a 0x17ee27c85628b3f 0x26a6079812102e1 0x15cc2b7820512a9))) (q (q (w 0x8fc2cf867c92ab 0x13e40ff85668b3f 0x26ae25a85628cfb 0x1fc24aac1a512a9) (w 0x1d924d6c7690a4e 0x13ba4d7c5270a4a 0xbd436849b1834a 0x148c290842e9367)) (q (w 0x14b4298842e936b 0x26e601388ec936f 0x265a472c3e111c9 0x234c4cf434d869a) (w 0x255e2b9895691a7 0x74a4cfc32f0a3d 0x17ea4ddc23b11b2 0x7aa2fdc4e9093e)))) (q (q (q (w 0x19fc33548fd91fa 0x15a40e58562937b 0x2706089816c937f 0x5b40b881130211) (w 0x270e01381708227 0xa416a834d07fd 0x7b21a6c351018a 0xa40604351834a)) (q (w 0x199e3558666938b 0xd3c1dd49c78bbe 0xb641ff809d018a 0x234a1a6c34d138a) (w 0x234a4e4c34d05aa 0x27241a6888b055a 0x25c42118978869b 0x1a1434e86689117))) (q (q (w 0x7aa342c4e90912 0x11d426a48d38b46 0x2346468834c9393 0xb2c46783fb1191) (w 0xbd440f43ff87fe 0x233e0b984da9193 0x2fa4e5c3310ad1 0xd3c05f49cd8106)) (q (w 0xd3401080250776 0xd36468834d07fe 0x180c1a7c6a30c39 0x1876126830907ff) (w 0x1852468c45f0891 0x13ec3de46158d46 0x27461ee8416939f 0x274e2b9856f108d))))))) (q (q (q (q (q (q (w 0x27563ab817b0dbd 0x27524ebc15702fa 0x15bc4d2482b9056 0x2766250855a93ab) (w 0x105a4edc325082d 0x277612d8325064e 0x96a32ac69d0ca9 0xcb412d49df87b6)) (q (w 0x136408e847e93c3 0xde412d49e389aa 0x54411249e586e6 0x27a61c5825a93cf) (w 0x14fa4f5c28904b5 0x279420e496b92d6 0x27be24f896c93db 0x277a4f8c8590895))) (q (q (w 0xd9c29f49f387b2 0x17ee2fd848893eb 0xd324fbc13b02e1 0x26f424649f9883a) (w 0x27f602482d893f7 0x1f5a4ffc37b0839 0x180a500c7b10806 0x2566126800512b2)) (q (w 0x280e0cc81a312b5 0x28163dd84030fc1 0x1bd2503c03b0181 0x1f72504c6f10806) (w 0x1ea2505c6d305d2 0x231646287ab0802 0x28363e284050f61 0x158a507c38b0839)))) (q (q (q (w 0x10143a44a11865e 0x10143db4a138e8e 0x3ec3e34a158f96 0x1efc0438714942f) (w 0x1d24200874a9433 0x1bcc20086f49437 0x287e07d86fc943b 0xb4a216c43b0859)) (q (w 0xf742b34a218556 0x74c46c823e9447 0x6b60d680e2944b 0x289e1dd82c1076d) (w 0x21562ba88550a7d 0x215c20a4a2989f6 0x28b631886b89457 0xf0c517c575074a))) (q (q (w 0x10ba518c3fb0af6 0x2562217c52b0a5e 0xa41d94a338532 0x85411d4a35876e) (w 0x235c11d4a378afa 0xb1426148d78b06 0x28e604f81f88987 0x28ee42585870ae9)) (q (w 0x28f624781e909dd 0x28fe22f84f90a75 0x5a520c4a10911 0x11cc26d4a43851a) (w 0xc0c17c8958948b 0xe341c3825a948f 0x15040b9893a9493 0xe144f44a4b847e))))) (q (q (q (q (w 0x13540a984c293d3 0x19fc31a4a4d89b6 0xa7c24783a50cd6 0x19fe00b80548cd7) (w 0x5c2527c3c30751 0xa443849c19382 0x294627d853e90e3 0x191c3434a5386be)) (q (w 0x2ea52ac63709d2 0x16843144a578076 0x296617386c68b43 0x15dc3ab84b50eb9) (w 0x213420a4a5b8afe 0xb943ab484d8c4a 0x297e3ae84b514bb 0x297a530c36f0829))) (q (q (w 0xb40274a5f8786 0xef45154a638076 0x15d435f862894cb 0x1ae635c85748d7f) (w 0x1c2a533c3d31455 0xf0c1e2875d043e 0x1aa435586b894d3 0x28aa536c55514d7)) (q (w 0x18341264a6f8786 0x1aac34c853e8c1b 0xf0c2aa86a98d52 0x29c627c85130eba) (w 0x1d3252fca5f0829 0x238432b4a73882e 0x1d5c23084490aea 0x112442c85408caf)))) (q (q (q (w 0x23863a9875708c2 0xb5253ac0450189 0x8c24e4a77807a 0x9dc1694a7989ea) (w 0x18a253ec52b14f7 0x18c1a14a7f8c8e 0x1aec34e80c30c4a 0x1d0a35dc4030aea)) (q (w 0x29e435d822f027a 0x14b43a084f7093a 0xb7c0368a468d77 0x18a41a1833f05b6) (w 0x1cac3a2887f0c8e 0x100c540c2650e9e 0x8bc2c887429507 0x13d42498a83150b))) (q (q (w 0x29c429687410d76 0x1d24132849f1262 0xcc420b46bb8eb6 0xe1c20e432f865e) (w 0x266c06043318dd2 0xcc2538c4f714f2 0x191c314834300d2 0x2a14201826510fe)) (q (w 0xcbc53884f50926 0x1d2429086bb0e9a 0x1d2c53e87470a56 0xcbe29687410ea6) (w 0x7c4198c5a30d81 0xd5420e41f18aea 0x1aec3a6832f0927 0x29f43a3852b0a42)))))) (q (q (q (q (q (w 0xcbe4cb87530e96 0x30235dc93114e5 0x1246248899b004a 0x28ea538c2e50e8d) (w 0xcba35ac6b70d6a 0x18042f3432f8922 0x15d40e986c10923 0x1c2a300c0690bcf)) (q (w 0x10743a64a3b8416 0x1aee1aa86ba94f3 0x7b253ec0d51455 0xd5420b4a838416) (w 0xcbe294832e950b 0xcbc52d85210eb5 0x2a1e02086c6865f 0xb94544c41b0e99))) (q (q (w 0xb0c2958a7b0e8e 0x96c25b8757058a 0xcbe2948751065e 0x20c05380b50e15) (w 0x297c2ad83a703fe 0x1a7431f86a70c66 0xcfc31086250d6e 0x180a05ac74704ca)) (q (w 0x10a4126864b0d46 0x214422482e10a0a 0x1adc32386970cb2 0x118419f86210c52) (w 0x1d444ee460384ca 0x11842c289488c43 0x189623084488b0b 0xd02301c2dd0c05)))) (q (q (q (w 0x93235bc64311b6 0x1aec30146078c0e 0x29ec3ae87471426 0x1d1416184bb058a) (w 0x1d4c240874f0e56 0x1d5c3ad8a5b0e92 0x24c435a85848c07 0x29cc3a9875b0eae)) (q (w 0xc3c19283271436 0x137c3a8860304b6 0x14b4294832f05ee 0xb622c2c5210a56) (w 0x9dc157849d0046 0x127c49883c3016a 0x1d6c52d87490ea6 0xc9c3a58a1b14e6))) (q (q (w 0x96c187832b064a 0x161425a84b70eba 0x14a4295852109e6 0x2d63a8832f05ee) (w 0x126a16cc5110ac5 0x29ea195c121052e 0x1616538832f854e 0x1d5a197c32f04b5)) (q (w 0x182c12645858b0a 0x182e063823a8c07 0x11c235ac6bd0ae9 0x1aee224844f021e) (w 0x1c2a35ec0d7150d 0xcd406788a9011e 0xffe1ff824c93bb 0x112452dc45f09a9))))) (q (q (q (q (w 0x18de323863694bf 0x15d2539c0a10775 0x196446843318662 0x18a6314864709aa) (w 0x1d4a323c8670ead 0x191c3a946578cae 0x23464f187568c8f 0x97417a8a8705ad)) (q (w 0x125a543c7570cae 0x2a3624c8a8b8056 0x1d32198c33103d9 0x286c1fe886b07b2) (w 0xfac2b14a8f8e92 0x2a4e2b1875c9523 0xe9a54ac083074d 0x1072516c575145a))) (q (q (w 0x164254bc41b065a 0x2a3427a8a7b092a 0x14b43a0822f0e86 0x2d4295875714e2) (w 0x2a3224aca970e9a 0x29c424a8a870842 0x1d6c54b874d0eae 0x1d444f180b50a42)) (q (w 0x125a24ac521016a 0x13d647084211232 0x13d2470c8c30ac5 0x1d4c3a382650926) (w 0x1d2405a832f13c6 0x96c290875b0a56 0x161248cc751092a 0x96c48c874d13c6)))) (q (q (q (w 0x14ac05a8751092a 0x2a3c19744958a42 0x14ac24a87511426 0x12542bf88d0892b) (w 0x2d43a885210eb6 0x11cc26a44958a52 0x234601080c28b0b 0x1afc19f4919817e)) (q (w 0x188631084949427 0x147228fc4410a3d 0x10fc260451d8882 0x131621f84c48983) (w 0x267a23fc43d08fd 0x36c096499f8882 0x21462bf8850825b 0x1432237c43508dd))) (q (q (w 0x914151450d8872 0xa8612282a08547 0x11c2097c0db025d 0x10e42874471886a) (w 0x142e21c850a8a1f 0x3fa0d5c0dd0355 0x10dc25940ff81b2 0x12c621b84b08967)) (q (w 0xc22185c2470615 0x36c0954309848e 0x40606c81008257 0x9b2137c24304dd) (w 0x37c213426d8486 0x109606f8424884f 0x258a214c0df0851 0x10c4fb49638b02)))))))) (q (q (q (q (q (q (q (w 0x293e1fd8a4e93ef 0x22520bcc57f02f1 0x8ac0e848958452 0x2606022898094e3) (w 0x257244bc587112d 0x914519495d81b6 0x29be1fd8a6e9467 0x2472523c247148d)) (q (w 0x15f44904a87849e 0x165e2cb80049243 0x122ccc5990009 0x16cc07140058b26) (w 0x16ce2da80e28b27 0x38a2dac5b701c5 0x17640df40e38b72 0x6fe2ed81be8b6f))) (q (q (w 0x9322dcc6050499 0x1b042ba424d8c12 0x16de35585b68aeb 0x192a0dfc69d037d) (w 0x1a8c30745d98d46 0x16a635185a88bb7 0x16f22d6c6a30b59 0x1a8c2e145bd8d46)) (q (w 0x175635285d48b87 0x16ca302c6a50d15 0x1a942dc45b38d4a 0x182634a865c8b73) (w 0x12307c6950d19 0x1a5430340058d2a 0x192e33c865e8c0f 0x9322dac6790b69)))) (q (q (q (w 0x18f42d5424d8cf2 0x165e31e85968b57 0x1662301c63d0c05 0x92421345998be6) (w 0x10961248424884f 0x109a214c2490851 0x10cc21244278866 0x10a62198428884b)) (q (w 0x2252218c43b0861 0x8c42f445f38afa 0x17a62bd8a6e8463 0x112231ec257150d) (w 0xd64301465d922e 0x2a1427a465f86c6 0x15dc160826513c6 0x1d6c24b875d0e8e))) (q (q (w 0x13cc4708749065e 0x954278852b0a42 0x2d43a887530c42 0x136a197c529092a) (w 0x1a6c0a980e508fe 0x13c60438a8288ff 0x106a279c85310d1 0xef420d44f587e2)) (q (w 0x19e645f875c8c43 0x1ae2345c2050475 0xa7c517468d8c62 0x1194233885e8d2b) (w 0x1a8e03c80be8d3b 0x17d2352ca3b0ab1 0x20fc1d346ab90a6 0x1ae435386310ab2))))) (q (q (q (q (w 0x11416b46c190a6 0x14fc46f8340907f 0x237e1528a7a912b 0x23863a88a9704b5) (w 0x212a30bc61705a1 0xb8452349178a5a 0x18dc22683a501fa 0x245c45e887f0caa)) (q (w 0x1d1c230829f04ca 0xb044f18a7b0eae 0x1d3c3a883bd058a 0x14b43a087530e56) (w 0xacc290875b0e92 0x1d2c2958a1b11c2 0xcbe20d832f0eaa 0x1d5c48bc4bd13c5))) (q (q (w 0x1d442bb857f0eba 0x286e47085210eb6 0xcbc517c3db0835 0xeaa197c8e11436) (w 0x20c0604a1b9206 0x136c0a9869a9477 0x26f435a469b89aa 0x29be3aa87571482)) (q (w 0x2a1e2b381550981 0x2440fc4a8f9522 0x2a66109859a9523 0x2cc05b81c900c1) (w 0x2ce2cc864e80c3 0x8fa05bc1110b35 0x210c2a041c98d56 0x5cc22f8843847e)))) (q (q (q (w 0x135254dc4d909aa 0x12843ab4a3f947e 0x11dc0a88194953b 0x12f426a84d90ad2) (w 0x2a86049870a953f 0xcba551c2f7076d 0x17fc11d432f8a52 0x2a9e45d83a6954b)) (q (w 0x2252554c0630689 0x18dc32c489580d2 0xa7c1328449074a 0x5cc4a1855a9557) (w 0x249c35c892111d2 0x21c55385589243 0x120c2aa4aad8416 0x1a0447483a509d2))) (q (q (w 0x13ec34b86990c5e 0x9413b82d68907 0xe9a557ca7b0d33 0x13c62ac84f109ca) (w 0x1b044b4819709d9 0xca42b346c18d72 0x12740a784c48653 0x1a41a044c5892e)) (q (w 0x8542ce853e9563 0x19822cec4fb0792 0x16643314ab38c06 0x12c43018674956b) (w 0x11ba55cc149156f 0x109255dc5b30cb6 0x26f43134abd8166 0x994211833f0912)))))) (q (q (q (q (q (w 0x290255fc301053e 0x13ec2118851126e 0x24de298874090a3 0x217a556c3c91559) (w 0x262a560c4af095a 0x2a1c2b14ac38106 0x2b1628b8562950f 0x135a262c2ab0989)) (q (w 0x21c2784ac78972 0x13ec54944f18792 0x72c2b44a9389f2 0x72e0e5851e9593) (w 0x2b2e041819703f1 0xe92566c9410c65 0x4f424d4a5594aa 0x293454e8554959f))) (q (q (w 0x14ec31b845f0d62 0x1d5414f8483074a 0xc045568743159e 0x13ec2a687510e92) (w 0xef43ad832f0eb2 0xfc438582c1058a 0xa7c428448391c2 0x278c24b87570eaa)) (q (w 0x120c297842f0ea6 0x1d643a882c50582 0x106c3ad88e1065e 0x1d1c470867906aa) (w 0x15a2241c41d0e96 0x12ca0e5c5630396 0x19e624784890286 0x15a2358c75101e1)))) (q (q (q (w 0x1d22428c3bd14d2 0x14ac3a087531502 0x1d1c3ac852d0a52 0x15c2cc4a698e96) (w 0x1834540c29f0756 0xe9412f82670782 0x236c318833f0682 0xc5c14f88bd0d72)) (q (w 0x12f425a825b0eaa 0x1cac3a2874f0ea2 0x2a4e5498854953b 0x1d6c1808a9d077a) (w 0xe9254ec74d0e8e 0x236c318833f059a 0x1d6a567c8bd0d72 0x2152549c3bd1526))) (q (q (w 0x181c339867909c2 0x199c14f869505fa 0x108c2444ad18d72 0x127c25a8755053e) (w 0x14bc549875315a7 0xb943ab8a9d0e92 0x1d1c3a686b90cce 0x135422f85409527)) (q (w 0xb6c5688755096a 0x1d3c45e884105be 0xb943ab875d0e8a 0xc045674a9d8eb6) (w 0x29a45498a9c95ab 0x1d743a587470e9a 0xfd41fb825a94d3 0x2f254ec5691527))))) (q (q (q (q (w 0x8fa56bc0830066 0x2b6e26c8ad982e6 0xb943ab8ad30826 0x17fc333852f0ea6) (w 0x2b763a385750d72 0x1d2a56fc42109dd 0x24c256ec93115ba 0x2b74570c7590a56)) (q (w 0x5442b44add8eba 0x2b745344ae389b2 0x166c33b4a698e9a 0x1c2c110856495bb) (w 0x1ac429d80cf09f2 0x13540c9819108be 0x210417386c709b2 0x2b963ae88bd1456))) (q (q (w 0x1d4a508c32d1421 0x72a569cad30a5e 0x28f41d54ae79422 0xb7c16d8ad0947b) (w 0x2ba606a823a95a3 0x1ba2575c4a10aa9 0x4340714aed93ba 0x1ba44ee893095df)) (q (w 0x2b6a578c75b06de 0x5242584adb896a 0x13ec258c5550ab2 0x181c3398adb0eba) (w 0x1d143a78af105b6 0x23a42ba85ff0eae 0x1d6c1b4836d0d72 0xb6c55c4adb8eaa)))) (q (q (q (w 0x19e255cc5550ab2 0x199c29787530846 0x257c26a46798d72 0x19e427d8555093e) (w 0x23a445e88410eae 0x19cc3ad829f0d72 0xda456d82db0c0e 0x1d143a7893106da)) (q (w 0x2b9233cc75b05ca 0x25ba56dc75d096a 0x14ec2aa896f88be 0x22f44208adb09f6) (w 0x2b4256dc6b911d2 0x19e456d87551452 0x1d5c3ad87450e9e 0x354576467985ca))) (q (q (w 0x2b6e204867895a3 0x72a569cad30eb9 0xb2c534ca6904a2 0xe74569875d080e) (w 0x2a043aa4ad389be 0x29a43958745096a 0xcfc133825f0c1a 0x2b4c3a483010682)) (q (w 0x1ae453f86370cce 0xb2c3a2874f10fe 0xef426f839d080e 0xf0c3ae83bf0782) (w 0x2b6c17287570cf2 0x29a629587588cf3 0x2b82540c28b09a9 0x19e45344ad38cf2))))))) (q (q (q (q (q (q (w 0x113c006858a94d3 0x175c32684290686 0x236c32a82db0c06 0x2b3c17c8303117a) (w 0x14a43a98adb84ca 0x1d3c24080b504f6 0x19e43ac872b0e8a 0x2d65698a690e92)) (q (w 0x99c1a1800705a1 0xb7c16d8a4715c3 0x22f443f88db0c36 0x1d3c05a8755053e) (w 0x29a43a48acf0e56 0x10ac3a940b595a6 0x125413d8a8d15b6 0x1cac3a2874f0902))) (q (q (w 0x125656782f70eb2 0xb6c2eb8ae10b15 0x21fc46d861b05be 0x12543aa829f117a) (w 0x2b3c18182f9016a 0x1d143a78a690e92 0x2d656986790e56 0x1d6217cc42b092d)) (q (w 0x19e4181c7530a52 0x2b8416f8a468857 0x236c30d833f0742 0x10ac13288bd10fe) (w 0x1cac3a78a690e92 0x2d656980b50782 0x10ae1de8a350e95 0x12563ad8a3f0ac5)))) (q (q (q (w 0x21042ba85ff1495 0x16c1854679917a 0x19e2185c33f0686 0x28fe498875b081e) (w 0x2f249bc06b126d 0x29a603180330126 0xeda185c3ff0615 0x941dc4acf8126)) (q (w 0x18ec1eb4ad38182 0x28fc52e43d78c0e 0x13a402e83088c77 0x1934212430989d6) (w 0x12dc1548496947f 0xef41888ace95b7 0x1d62570c3d30e16 0x1d2c3ad8ae11452))) (q (q (w 0xee2570c63b016a 0x108c2448297013a 0x12d43aa852f0ea6 0x18ec1de8495093e) (w 0x1ae433388bd1082 0x2d43a58ae10eba 0xc44215449594ba 0x18ec24a874b0eb2)) (q (w 0xadc2444311816a 0x102418842b7857e 0xc463048672857f 0x1cac3a2874f12b1) (w 0x99c3a9893712c2 0xbdc19f834104ca 0x210416f82db146a 0x1d2c3ad88bd11b6))))) (q (q (q (q (w 0x1c2a215c749016a 0x1d7424ac3e9019e 0x22f4515884114a6 0x2d43a5875b0856) (w 0x198a215c2bf0e92 0x10ac18146098b36 0x2154282830a8c77 0x1d143a7863b04ca)) (q (w 0x10ac3a480b50eb6 0xb6c16f88bd11b6 0xb4414b83b28617 0xbdc067870b14d2) (w 0xc0c132833f0686 0x186c45e88db1456 0xc2c3ae849510fe 0x1d2c3a4842b1456))) (q (q (w 0x28aa181c2bf016a 0xc0c15f830b95a2 0x156445084148607 0x8ec2fe84148857) (w 0x180c33a84b0892b 0x1d3c2408ab88963 0x131c1b4836d0e8a 0xffc18445fd89f6)) (q (w 0x17f43aa8423094e 0x1ae44a088e90aaa 0x13ec2978753117a 0xdb43a2874f0eb2) (w 0xafc295836906be 0x1d6c18180b51262 0xffe1588496857f 0x17f625a852f1332)))) (q (q (q (w 0x164c14d84ab0911 0x187c16d824c8c77 0x22863a2874f0612 0x162a31dc63b0bad) (w 0x18c2f38937834e 0x13ba4b0c72b0e8a 0x25841a982f7126e 0x97413480f70c76)) (q (w 0x14e427f84490896 0x108c29987411142 0x2504333852f0ea6 0x1d5445e86b90caa) (w 0x1d143a787590bfa 0xd7c1b683550e56 0x1d6c181893106d2 0xafc3ae80b50e96))) (q (q (w 0x2d618189310a56 0x297215fc4fb15d5 0xac41dc40b5816a 0xd4e35b84148607) (w 0x74a2fec28f1135 0x7ea31dc491032e 0x8fa35bc13d012a 0x2d454448a18bea)) (q (w 0xe9c0f38558926f 0x250431888e909da 0x25861de88bd0d72 0x24dc1de83df0d49) (w 0x2d43a686b911d2 0x1d6c3ae875909f6 0xc044b0841a8d4b 0x1d6427d86a50e96)))))) (q (q (q (q (q (w 0x1d7405a874d0eb6 0x17ca352c7430e92 0x1aac4584961830a 0x14b43a04a53840e) (w 0xe341a186e900d2 0x22f446d841d06aa 0x1d24294875304ca 0x29a605a874d065e)) (q (w 0x249c2ac46a58d4a 0xef41ef86b911d2 0x13ec05a874d126e 0x2a263ae875b0eb2) (w 0xc0449b83bd0d81 0x13ec3a48a890e96 0x1d74352875b0eb2 0x1b06132833e8d4b))) (q (q (w 0x28a2352ca690d49 0x29a63ae841d06aa 0x182e38589270c15 0x8e2544c2650685) (w 0x141c2828ac1030a 0x107255cc55b0ab2 0x120e2418ac186f2 0x1a6a4a2c45f1289)) (q (w 0x13b2568c24f08ea 0xf6c2414ae185ee 0x1a9416588e1126e 0x1a9456080b50e9a) (w 0x1072352c0b50e9a 0x99c51949378bfa 0xd041a2835904cf 0x20c04280bf00c6)))) (q (q (q (w 0x236c31883a7074a 0x1d3c18088bd0d72 0x2b9613d875b0e56 0x1d2c5728ac10e91) (w 0x230c1f983dd0e16 0x1a943a8841b077a 0x2b963ac80b50e9a 0x2662575c3151469)) (q (w 0x12d444d8a8d08ea 0x2a260318a8895db 0x20c29480bf0ea6 0x1ae446d86310752) (w 0x1d243aa829f117a 0x1074241893706aa 0xf743a583bd0596 0x1d34572832f0836))) (q (q (w 0x29e2241c6a5016a 0x26943a940b5816a 0x2104572875b0a52 0x2d41aa8757117a) (w 0x19f411d40b58906 0xbdc567448390aa 0xf4c19f870b0cfb 0x99445e8a2b11b6)) (q (w 0x29e629187528d4b 0xedc05f82f71551 0x1c2c0d28a829553 0x20c04f80930e86) (w 0x17ac29387411552 0x99445e86b911b6 0x1d6405a8a79016a 0x27405f4aa98eba))))) (q (q (q (q (w 0x1aec270834500c6 0xb6c30184b10cc2 0x1954474835706ba 0x22f435c8a2b11b6) (w 0x131c291875304ca 0x2d429b87450e9e 0x96a567ca5d0902 0xd0a1f1c3e707c6)) (q (w 0x24c05f80630826 0x22f446d80cf0e16 0x2d4291875304ca 0x1d643ae83bd159e) (w 0x2d21f3c74d1552 0xf9c554c7490a4a 0xec06986c687cf 0x22a645480c10dd2))) (q (q (w 0x2d452e84b50b09 0x297425a83fe959f 0xffe3a58acf1332 0xf9a52ec4791135) (w 0xf9e3a5874d07fe 0x12221ffc5230169 0xc2414b8ae58a9e 0x1a94049834f0772)) (q (w 0xf2c204870b0bae 0x1d2c3a2874f07a6 0x199c45e89410846 0xd3e16d82df0d72) (w 0x1d72352c09315a5 0xd3c352870b1242 0xb943ab875d0e96 0xd3e3aa83ff0ea6)))) (q (q (q (w 0x24861738a070d8d 0xf9c3a6834f0eb1 0x33c352870a869f 0x2bc601980c095a7) (w 0x1d343a58ad3069d 0x2b4e25e8562869f 0x13bc579c2f71469 0xbdc14b85fa95eb)) (q (w 0x1d022fdc3b70772 0x1d0c57bc1a50a4e 0x199c57a85fb013e 0x108c45e86b91282) (w 0x2d43aa85230ea6 0xf9c1a7874b0eb2 0x1c2c57b8a82869f 0x20c04f80930e86))) (q (q (w 0x17ac3ae80b51242 0x2a2405f43e78d72 0x33c38580931152 0x2b6426d49218826) (w 0xb943ab84791507 0x24842ba85ff016a 0xffc3a988bd11b6 0x1d441a783e711ca)) (q (w 0xd3e3a5874d0eb2 0xdd61bf837504b5 0xf9e1c8838904b5 0x8ea490c3150765) (w 0x81c4584a89840e 0xb34572830895eb 0x159a184c6bb04ca 0x7da572c5190436))))))))) (q (q (q (q (q (q (q (q (w 0x14943a44af7836a 0x2bee20e834e95f3 0x2bf62c985c30255 0x2bfe45e894109d1) (w 0x1d44580ca2f13d1 0xd3c05a8afb0e96 0x9944c58344869f 0xe9c04185230ea6)) (q (w 0x2d443f8a7f0c6e 0x1d641a783c30602 0x2aa6554874d0eba 0x1ac457dc11909b5) (w 0x1132581c4d50972 0x2b3c3a64b0588be 0x102419f4acf9552 0x1d3457c830104ca))) (q (q (w 0xd3c43f8a7f016a 0x2c1e56787530eb2 0x1d5c584c45f1135 0x28cc00682e5089a) (w 0xd141ae835700ae 0x99456a83a7074a 0x29fc395874f0602 0x22f432a887f0c6e)) (q (w 0x2c1c57c8759069e 0x1d345548acf0ea6 0xef420b4aa9816a 0x94412a88e0959f) (w 0x2fc1de8a94960f 0x18dc1a28063082e 0x1d4c132887f14fe 0x1d641a783010a46)))) (q (q (q (w 0x2d457c80b51552 0x2c2e1808af8952b 0x1d6405a8b0d8d2a 0x1d741a783c30eaa) (w 0x1ac2587ca950e9a 0x1662588c2210446 0x18343a18a3d060e 0x1d3c1e083bf10a2)) (q (w 0x122424f872b0e8a 0x2be61328af89627 0x21443a18b0b1479 0x1d4c2118489093e) (w 0x18dc4a086670a46 0x1d6443f88bd0d72 0xd3c54a8755053e 0x2c3405a8b0f0e9a))) (q (q (w 0x2a543aa8759016a 0x2be452f4851869e 0x19543338489093e 0x108c45e86b914de) (w 0x1d643ae83ff0ea6 0xd3c54a8755053e 0x2b3c34a4a3d816a 0xd3c42887590602)) (q (w 0x1d22428ca950eaa 0x21464288a5f8a5e 0x50c35d83110965 0x123c14282bd0992) (w 0x195433384490912 0x108c57c88bd0d72 0x28f42a688510ea6 0x1d3c54a8755053e))))) (q (q (q (q (w 0x1d641a780b50a6e 0xe0c06a86e88623 0xf0c2f48ad50e92 0x1d341888355016a) (w 0x1052428c759069e 0xc043604a3d81aa 0x18fc51e874c8d83 0x28f61c186e910a6)) (q (w 0x21fc53f86c10e92 0xd3c1aa83ff0ea6 0x2a5605a83110eb2 0xa7c13482611625) (w 0x245894acf8846 0x2b3c168844f05be 0x108c428875d152a 0x199c5548755053e))) (q (q (w 0x186c31b86551282 0x1d4c43f88bd0d72 0x1d641a7874d07fe 0x214635f86c087ff) (w 0xffc1bd874914f2 0x1d641a7831106aa 0x64426e4311816a 0x159c588870a869f)) (q (w 0xeca1ffc3bd078a 0x7e21d9c2c50586 0x12fc2b24a798366 0x96c25e82d8952b) (w 0xc42187c30f11ca 0x164a05ac0b50a42 0x21b2188c4290bb2 0x28c419f886d852e)))) (q (q (q (w 0x82c2784aa98602 0x2b3e02080c089e3 0x18bc19f886d0749 0xc94490486d91ba) (w 0x2b0c1d34ad590d6 0x2be653f86370682 0x28ac0648aa11151 0xd5419a83830dd2)) (q (w 0x21fc53f8aa89153 0x2aa625b825a9543 0x1c2c3638093159d 0x1d1a069c0c901a6) (w 0x1d241aa80b51542 0xe2446f825a9543 0x28ac06986e90722 0xd5405a87470ea2))) (q (q (w 0xb4c1448a7a91bf 0x2c36192886a9617 0x149455088df0e95 0x1d643a6875d0a46) (w 0x28f61aa8a3c91bf 0x2a861808af910fd 0xd543ac8a3d0e92 0x2be61528920947b)) (q (w 0xe441c488e504b6 0x1d1c0698a2a8713 0xe243748355016a 0x1d4451e874b1152) (w 0x237c3a680b50e8e 0x6242d985d281a7 0x175c30a82a28313 0x143a1c4c2b50547)))))) (q (q (q (q (q (w 0xe4627484ef0376 0xe941ae83570711 0x2ac21c4c62f10da 0x95457c45d386c2) (w 0x2394562825a90db 0x133e267823e9153 0xa8a46fc8530bea 0xd741ab83a505d6)) (q (w 0x1d5c35c8aa10c62 0xc0405a87450e9e 0x5cc1c488a08547 0x1d3c53d847909b6) (w 0x1d2405a87470e8a 0x154411e43898902 0xaf426c84b102e6 0x2aba2a8c4c7093e))) (q (q (w 0x14942918a3d88f2 0x152c0ef8b029563 0x15442aa8ab109f2 0x1054374835d06ae) (w 0x236c32086a70ba6 0x18cc318862f0bfe 0xe2414b83a50c72 0x2d43a387450e9e)) (q (w 0xa8c18085270e82 0x148c29287490902 0xabc16a43898eba 0x125a2e9c6bd0aa3) (w 0xe24157c4b5055e 0x2d43a382a30ba6 0x14943a48751136a 0x1b41a242a38902)))) (q (q (q (w 0xa742eb858b04d6 0xd5c27783a5034e 0x236c4a0863106ba 0x108c45e86b91542) (w 0x1d3c18082a30eaa 0x148c3a9872b0e8a 0x14943a485270e82 0xaac41a849c853b)) (q (w 0xe261f183b88547 0x26d405a82a30e8d 0x34c14e874b0ea2 0xe422e9c74d0eb2) (w 0x112412683370d1e 0xcde20a84c906ae 0x97435e88df0891 0x2d43a382d305aa))) (q (q (w 0x18e645e86550ea6 0x33c38583e90d49 0x128c454827b066e 0x29bc244875d093e) (w 0x1d5c31c8297054a 0x1d1c3a2874f0ea2 0x108c3a48537016a 0x199c45e89410caa)) (q (w 0x1d4c429863f0d72 0x8fa19bc7590eaa 0xfa40b9870b019e 0x11e449084db0d36) (w 0x18e653d824f04a2 0x38c281819b09d5 0xc5c3ae84a70c06 0x96c45480f704c6))))) (q (q (q (q (w 0x117c23c844b0892 0x123c24f814309aa 0x18e414b82a50912 0x1d143a78751066e) (w 0x1d2405a87470e56 0x22f44a086550846 0x15d42ff86b90cce 0x174c3ac87550ea6)) (q (w 0x14943a0829d0e96 0x1d3406985230a4e 0x3c13740d38eb2 0x72a0a1c341067e) (w 0x12c2137c25b0976 0xe4a14ec555057a 0xcde25a85fd1422 0xb4a253c32d1619))) (q (q (w 0xaac43944b184e6 0x174e46e833e8977 0x16e231cc84f0829 0x1d5a320c61105d6) (w 0x1d4c4298697134a 0x20d62dc86108d4b 0x112c008864104d9 0x1d3c3ab865708c2)) (q (w 0x1d32320c0b50e8a 0x6142cd46578616 0x183411f884f8302 0x1cac3a2874f05d6) (w 0x1a5c209853d09fe 0xda41b688530bea 0x14bc3a9875708c2 0x1d3c353829c90e7)))) (q (q (q (w 0x13ec42984c70e8a 0xabc3ad875d0902 0x195c439836906da 0x1d343ac80d30eb6) (w 0x2d43a38751085e 0x108c19a8640853b 0xda41b688bd0caa 0x10be29787530616)) (q (w 0x190623380f70895 0x14f422f89dd1505 0xdbc37486970bea 0x10be429830b085e) (w 0x16cc25582b50911 0x4413686110b72 0x13fc29c84490896 0xdb41b48641085e))) (q (q (w 0x1ae432a86670616 0xa743aa8423117a 0x14cc29787410ea6 0x1cac3a2874f066a) (w 0x34c3ad874d016a 0x271416a429d8eb2 0x215c20a86bd0617 0xa7449880b50e8e)) (q (w 0x226a069c74d01a6 0x974224429d88a2 0xb044f0442f8992 0x12ae12e8a1288a3) (w 0x135232bc03d0aa1 0x11e434d48738586 0x284412d48df84b6 0xb5a4d2c4b50bfa))))))) (q (q (q (q (q (q (w 0x21be13a886f004a 0xe4e12782550725 0x1a6a23fc2c308fd 0x11fc4f149dd90e6) (w 0x278625a84d888ff 0x284e05a883f0e8d 0x28aa432c8650a81 0x29be290852b1262)) (q (w 0x1af4027801f05a9 0x35c3638aaf0026 0x14ac53780d50dd2 0x2d43a380d30a52) (w 0x117c34d401f8e9a 0x1a6e142844881a7 0x1d1c00f83bd0975 0x1a5c29f44bb816a))) (q (q (w 0x29be17a87568d7b 0x96c484c0451211 0xa941db8751061a 0xf4c38580930772) (w 0x1d2c05a8747077a 0x1d3400f875d0786 0x2a0e12e883e854b 0x21fc53f867d067e)) (q (w 0x2d43a382a50e92 0xf0c3a583d30e16 0x7c1de874d0eba 0xa9600f874d0812) (w 0x1d1a550c04105ad 0xbd436380b50cae 0x112232bc74d0eae 0x2c4c264844b0022)))) (q (q (q (w 0x1a941c883a10912 0x18dc3a9854d0846 0x1ae44b4866710fe 0x180c34888bd0caa) (w 0x1d143a7875705de 0x7c3a683c1077e 0xe8432b87548743 0x11416a43a1854a)) (q (w 0x127c24482970caf 0x974224845f09aa 0x22f43338655107e 0xabc3aa84230d72) (w 0x297c3a989990742 0x1d1c152874b0eb2 0x10243a643a1816a 0xe861d086a5803e))) (q (q (w 0x297e2eb85db0285 0x297a558c1ff0479 0x1d3c3ab82ef0d7e 0xf0452fc0b50e8a) (w 0xc043a6801f077e 0x110c3a587590742 0x17fc0b98ab0958b 0x13a423b868909ae)) (q (w 0x10842b484f91622 0x2b1415784b51356 0x7c1e2870b077a 0x1d641d083010e9a) (w 0xa9405a87470e96 0x2c0e12e8aa0958b 0x29fc17a833f0d8e 0x2664157875710fe))))) (q (q (q (q (w 0xa9405a8747158a 0x1d641d083010e9a 0x12f40e542af8e96 0x11dc46741cb84aa) (w 0x13e42b383ff1562 0x18ac46e85ff0d7a 0xef441f825d067e 0x110c52f85230eb6)) (q (w 0xc0400f83c1077e 0xa941d087590e96 0xffe05a87470e9a 0x3c131805912b1) (w 0x25a41a0833f09de 0x108c43f86b914fe 0xabc3aa83ff0ea6 0xf0439587450e9e))) (q (q (w 0xc043a6801f077e 0x10243a587590742 0x12ec157c01f0e9a 0x7c1de8af28743) (w 0x12ac50943ff855e 0xffe1ff852f0e92 0x14bc1ff85231261 0x21c42fd43ff8e9a)) (q (w 0x108c35c866712d2 0x7c1de83a10eaa 0x2d43a382af054a 0xa963ac83ff0ea6) (w 0x291a157c52b155d 0x97419f834300da 0x29fc157827b107e 0x14ac3a0874910fe)))) (q (q (q (w 0x1cac3a7852d0a52 0xf0415280b50e8e 0x1a943a6801f0e96 0x17d42678540854b) (w 0xabe45e88531082 0xef405a88750e8d 0x7c20782a5003e 0xc041a0401f8e9a)) (q (w 0xe86180833e854b 0xffe224896f0911 0x235a204c4fb0c8d 0x106c00f44ab89f6) (w 0x133e42989a28977 0x1074323c289107d 0x12ec1f888e10d4b 0x12ee05a8747003e))) (q (q (w 0x1af61d289030689 0x1022395c6bf0741 0xdec13a875b13c6 0x1d4405a8747003e) (w 0x1cac3a4440986aa 0x18f4162825d0812 0x106c1aa83f9049e 0x1d1c00f8b07083a)) (q (w 0x12ec3ae874b016a 0x17b62f681ee8813 0xf6c4f48a690eb5 0x106c2048751003e) (w 0xf6c57c4409803e 0x7c204841c8c7b 0x1cae03481d48813 0x1ba42ba85ff0c15)))))) (q (q (q (q (q (w 0x1d6419784bb071a 0x7c20e801f0812 0xcbe00f8751121e 0xcba137c8c304dd) (w 0x2d605a87470c8e 0x1072197c38b121d 0x1d3200fc01f016a 0x15f400f40b58b12)) (q (w 0xcbc20e44098eba 0x2d605a8751065f 0x2d400f85830eb5 0x7ba00fc409003e) (w 0xc9451a40b58b46 0x151c26a440984b6 0x159225dc4bd0ac6 0xf4c215415382a6))) (q (q (w 0x182e03980c28857 0x29423a7c0410185 0x21d632188410ae2 0x166c470c2eb0c19) (w 0x268e2e1812e92df 0xf143bc821f0e19 0x4dc0fd4a138786 0x29a6172876294bf)) (q (w 0x1da2558c12102bd 0xb943b44ac585ce 0x4e40fe4af38ee6 0x2c3635585f295f3) (w 0x1dca587c20b0ab5 0x4f40fe4b1194d2 0x12561b784949627 0x164a58ac20f0475)))) (q (q (q (w 0x96a58bc17502ee 0x12ca1f6c3f107da 0x80411d4b19857a 0x5d40bb80e29637) (w 0x2c7e3b680f0963b 0x159a590c4fb09d1 0x106c3b44b238386 0x2b561558ad4964b)) (q (w 0x3024efc32d13bd 0x12416b4b278122 0x2b1656286c89653 0x2cae21684f70a69) (w 0x1dca4a4c8dd1291 0x185c3604b2d89ae 0x286c360461784ca 0x1240894a1b8602))) (q (q (w 0xe5c128839a965f 0xb5c16089ea872f 0x46c521439b85aa 0x210a4f5c04f00a2) (w 0x422421c17d08c2 0x21642264a4388b6 0x19fa42cc4610a82 0x15602a811f0526)) (q (w 0x5a208bc1170211 0x54426c4105820a 0xa4e0798170823f 0x13aa33fc8e5076d) (w 0x62c26c4b31834a 0x112c0ac848a9667 0x24bc43089bd09a2 0x29043f94b358ade))))) (q (q (q (q (w 0x2cd659a86ae966f 0x2ce612d832d076d 0x26ee2b9856f1375 0x54459dc1c3044d) (w 0x26ee10289ba967b 0x2cfe0b881d903f9 0x1b525a0c0270225 0x5044ad4b4385d2)) (q (w 0x2d1e09b8966968b 0x28962b9856f1449 0x44a513ca271671 0xb5c16a82750056) (w 0x81406588b084eb 0x274e06889d29673 0x13a25a4c25d089d 0x6942764b4b8846))) (q (q (w 0x2d3e24f849a969b 0x20d6121883504d9 0x5725a8c96909d9 0x6940e84b538ba2) (w 0x17262e4815c96ab 0x2d5e2fa85dd03a1 0x8f25acc4fb0a79 0xee25adc17b040e)) (q (w 0x7f25aec09307d2 0x17d40cb88491562 0x15cc2b7887b144a 0x26345394a2582fa) (w 0x29ce07d87e8931b 0x9441f083290cfd 0x66410481ea8653 0x13d4524422f845e)))) (q (q (q (w 0x19fe01980c287c3 0x2be05789eb05ad 0xe6a4f5c4230915 0x1f8a1cdc41d152e) (w 0xd32558c7df09f6 0x24b45544b5f8836 0x6944dd4aa989b2 0x2d8614582769377)) (q (w 0x3025b1c28904ed 0x108c2754b65811e 0x2da623c84d496cf 0x2dae24c82c30939) (w 0x2db63be82e90d95 0x238a2e7c5cf02c5 0x29cc3b448e381f6 0x2b16562876294e7))) (q (q (w 0x2fa5b7c2150e31 0x2bcc3b14b718122 0x2dce172880e95e7 0x208a25cc4b90931) (w 0x5f42684b758b0e 0x234e469857496ef 0x14b43ac4b79840e 0x4ac2cb85c696f7)) (q (w 0x2dfe021816c96fb 0x840b64b81826e 0x2e1617386ca9707 0xa7c3c54b878efa) (w 0x2e2e04d81fa9713 0x2fa5c6cb8303f5 0x18e429f4b8f80e6 0x2e460e381f68c73)))))))) (q (q (q (q (q (q (q (w 0x2e4e08c811502d1 0xc4a5cac21d15ed 0x272c28f4313864e 0x2e5e17387b89397) (w 0x2cca2e9c2650ba5 0x29643a34b33897e 0x7060e08b9094b3 0x268228ec9cb0a39)) (q (w 0xf1439449a185ce 0xbd43c149cb8786 0x2e1a5c8c78d0d96 0xbd43654b998136) (w 0x1f725cec78d1737 0x1bd25cfc7ab05ca 0x1e325d0c7e106de 0x29bc3a64ba396da))) (q (q (w 0xf1438746c78d8e 0x12d426b4a6f8f06 0x10741bc890e974b 0x10641aa8540974f) (w 0x2eae17286de9753 0x22be0ab822b115d 0x7ea358c22d0d61 0xb9c3714bad813e)) (q (w 0xf4c3f14baf8f76 0x1eaa4e5c9cb0e2e 0x273c3dc4bb185ce 0x1cfc34e8814939f) (w 0x2ece21a84fb09fe 0x2ed637284fb0dc1 0x2ede2b985710c71 0x26c060802303f5)))) (q (q (q (w 0x6d60da81fc9773 0x2eee3b282330e91 0xa925dec5110ac9 0x108c3b7484d909a) (w 0x15cc2b88352977f 0x2f0620e876886a7 0x291a5e1c0350d91 0xb1426042998532)) (q (w 0x2f1610d81f6948f 0x22be42588af0181 0x22ba5e3c22b163d 0x14a459548af8136) (w 0x1eb45a187ec9657 0x2f2617386d09687 0x26864d08bab0d9d 0x8ac3ba4b439686))) (q (q (w 0x93c12883f89757 0x24ce4e589329797 0x159a4e5cbcb0835 0x2a12523c565148e) (w 0xebc1894bcb877a 0xebe5ab82388627 0x5ba5abc11909ad 0x46408a8b930046)) (q (w 0x2e4e23084d0822b 0x2b244d54bcd82fa 0x11e426e4ac9896a 0x2f4623984d6979f) (w 0x2f4e28c821b0ac9 0x25360e080271299 0xea25eac4b50ac9 0x2641db4bd7853e))))) (q (q (q (q (w 0x2f6e094848a97b3 0x143244ac3671129 0x162445b4bdd8d26 0x3542c481c8916f) (w 0x108c43186b497bf 0x2f8618086bc90c7 0x1bb2498c9310e99 0x1d225f1c79106ce)) (q (w 0x149c299875b06ce 0x1bca5f2c7410dd2 0x1baa5f3c6eb0a66 0x1bda5f4c77706ce) (w 0x1fc25f5c35f06ce 0x2fb65f5870506c2 0x2fbe3e0836f0de5 0x1a0e224868309dd))) (q (q (w 0x2fc65f68bef0f9d 0x2fce37883610f51 0x2fd6015802502e1 0x9d25fbc02302d1) (w 0x2fdc0b74275808e 0x2fe6524841c97ef 0x1d925fdc09b1125 0xf7c20d4bfd8456)) (q (w 0x30061f88bf897ff 0x96a040c0630101 0x10ec4da4c038a36 0x26de21d89b6936b) (w 0x2fba261c43f0985 0x15f457a4beb97d6 0x17be2bb85ee95eb 0xa924ecc57913b1)))) (q (q (q (w 0x100c36042a58802 0x2c562bb8b148d83 0x2f3258dc2291635 0x16245744bcd8afe) (w 0x16762bb859c95d3 0x2d6a428c40310a1 0x36c5be4b5b845a 0x26ee06389ba96fb)) (q (w 0x219a194c2590651 0x15dc51448678afe 0x19ae201866a9453 0x286a459c57d1165) (w 0x160424a4a1b8806 0x1af620086bc892b 0x294a4bfc22d12fd 0x8a45bc4a538452))) (q (q (w 0x1a7621a869c96f3 0x2f7a42cc58310b1 0x13f45d94bdf8456 0x210e11688429767) (w 0x2aaa53ec58914f9 0x15dc2794aab880a 0x2a6e2c18a9a89e7 0xe82525c5831495)) (q (w 0x15fc15f43a18802 0x2d6e2be8b5a857f 0x125234ac4030d29 0x101430b449581aa) (w 0x294e2be8a528c2f 0x2f825bcc57d16f1 0x101455f44018802 0x210e2c38842957f)))))) (q (q (q (q (q (w 0x22ca5f0c2051075 0xef41db4bef842a 0x301e211844a980b 0x1b9222bc457022d) (w 0x1c4a604c7bd05ce 0xed2605c6c505ce 0x9942264c0d85ee 0x30463278428981f)) (q (w 0x304e21e843f09ad 0x30563de82651029 0x10ae2b985710855 0x1b8a60bc0271705) (w 0x1eea60cc7bb05d2 0x25241a14c1b85ce 0x15cc2b8826508c2 0x3076228841a9293))) (q (q (w 0x307e40a84611051 0xbe2610c03f0185 0x23aa17cc9010056 0x124438802b11ea) (w 0x118441248f59326 0x118440d4c239022 0x201c0784c25901a 0x1f4c15287c0984f)) (q (w 0x1f3427d87d09853 0x30b614f848e9857 0x15a2617c4bf09b1 0xc042744c31897e) (w 0x30d623e84da9867 0x147625f851d1529 0x202a61bc3f113c9 0x30e6403880309f6)))) (q (q (q (w 0x10ec0784c3b81e2 0x30fe0d780f0987b 0x310641184fb103d 0x310e06d814115f9) (w 0x1dda2f8c5b50be1 0x2fa43b24c4589f6 0x31262118624988f 0x5b2625c4610a79)) (q (w 0x6bc0fa4c4d831e 0x21d420a41f58432 0x6ce0d981f68433 0x21d62b9857114c1) (w 0xa92530c2dd0c19 0x2540fa4c4f86ce 0xf2455385ee812b 0x21da0fac3010ae6))) (q (q (w 0xc045554aa7933a 0x301617b8c049557 0x29ae2bb8a6b0bdd 0x155a628c47709b5) (w 0x15e427d8461166a 0x6940e94b358942 0x315610d81f898a7 0x15dc2948a510e05)) (q (w 0x29343804a518e0a 0x288452886fd08c2 0xa2437984050de2 0x1bec1ed89df13ca) (w 0x117c2a6853706aa 0x195e2288656949b 0x1bec5048a1d06f2 0x315e1568b0a94a3))))) (q (q (q (q (w 0x316637984050de2 0x316e15f85290e05 0xd3420e8a4d14a1 0x5f4526c57709a2) (w 0x1abc356892f1082 0x317625083bd18b6 0x48424682971325 0x124526817302da)) (q (w 0x1ba4332892f1082 0x317435386af0d5a 0x1bfc25083bd18b6 0x12342918704891b) (w 0x9cc5108ad10e02 0xf6c1ee825b0e0e 0x1bec2978a1d07b2 0x31644fc4273869a))) (q (q (w 0xab4169427384e6 0x96c1398271091b 0xd341ed86fb07b2 0xd3452889f884e3) (w 0x27944fc427184e2 0x282420283db0de6 0x1bec1a682710de2 0x9ce466823884e3)) (q (w 0x3c2026c04d0159 0x223c00f40ad8f62 0x223e2118aaa8d5f 0x233621e843f09a9) (w 0x108c3ec4a0981e2 0x1eb414f87d2943b 0x2f6c4e381d0949b 0x694119842301f6)))) (q (q (q (w 0xae418e8ab2938f 0x13ac140811108e2 0x112c227848f09de 0x108c09489c702ba) (w 0x178c4de88611196 0x6940e885df12d2 0x5a22efc23301f6 0x1dc22f1c0f30242)) (q (w 0x2d52528c75f0252 0x1f9c0784aab8452 0x2d563fb80f09567 0x204a5a9cb530ae9) (w 0x256262cc77701f6 0xfcc20b4c5b8576 0x8a42bc86b498bb 0x2d165a2815c98bf))) (q (q (w 0x2f32198c2290661 0x8e22cfc17d0b3e 0x68c0eb4c618b92 0x3196114805718c7) (w 0x319e114812d03d5 0x31a645b85191229 0x20725a6c3011699 0x15f45864c6b8be6)) (q (w 0x161c2c18820961b 0x1c541f88a4898db 0x2b2637c37d0f8a 0x1df20efc1df03c2) (w 0x31320f0c229115e 0x17b41d44c4d807e 0x31c602480c28bdb 0x51c27d85070621))))))) (q (q (q (q (q (q (w 0x8ea188c5590ab6 0x17fc47483110816 0x180a188c5750d72 0x83c54c440b8796) (w 0xf3c1e5860c9533 0xf3e1e7840a98e7 0x402205c03f164d 0xbdc2744101801a)) (q (w 0x1f346158b3098eb 0xe7c18d861c9663 0x187601f80c0873f 0x122a470c84f11c1) (w 0x23c5034c77937a 0x10ae064842a98f3 0x317a63dc22910a5 0x122a63ec4a118ee))) (q (q (w 0x31fe4de89439286 0x165205ac0b50ae9 0xb5a640c18d0316 0x107a540c9e31502) (w 0x13d45fc4c83871e 0x18c04188ea97f3 0x177442d8c5303da 0x44a642c1a50452)) (q (w 0x321e51d81ef0242 0x1245a0cb410181 0x10c09d81129913 0x14a40218b409917) (w 0x20c47f8c529683 0x10c06180c100c6 0x1f340d282070452 0x23fe3bf87651682)))) (q (q (q (w 0x214c4628049190d 0x5b25a0c22910b6 0x23144294c87804e 0x156c24283a8991b) (w 0x323e0478714890b 0x21fa648c41b0f81 0x95431e4c938452 0x325617387a88c7b)) (q (w 0x1a8a64bc47509b5 0x11dc5d24c998106 0x1f3c27c895e9937 0xb6616c856309ae) (w 0x8a455282290ae9 0x257e3e08589069a 0x30d625e8c3504b5 0x27a264ec3f30835))) (q (q (w 0x8a441d4c9f897a 0x328e18e850e9943 0x5b22dec5bd0b25 0x13e45704ca58066) (w 0x16ea570ca23076e 0x10c5b24ca78106 0x32ae04780be9953 0x321c0604cad80c6)) (q (w 0x2aaa657c043190f 0x3282440c7cd1102 0x32a438a8ca1840a 0x2d7c0b9877f1963) (w 0xd4611483509967 0x160c3e08c830f9d 0x3242641ccb30b12 0x1c546418c91819e))))) (q (q (q (q (w 0x17ec50c4c839952 0x1f341a884230106 0x216c29185210f8e 0x2b243e486810cca) (w 0x327e64f8416996b 0x62c0c68cb50b29 0x160c2c387cf0f96 0x1f446598715040a)) (q (w 0x1d9411b85f511fe 0x320c37980c70452 0x1dfc6548715040a 0x39c084423782e6) (w 0xb640aa8bf7044a 0x8dc65488ff0fa2 0x8a41a6857485b3 0x32ce0248c869907))) (q (q (w 0x8a416c8aa50d41 0x1dfc6548715040a 0x2ea464142d98a52 0x8ec2fc85ff1082) (w 0x1f2c29087cf08c2 0x8a429487c705b2 0x1dfc6548715040a 0xcc4460834c85b3)) (q (w 0x2ea63e285bb0106 0x2ea464c89550661 0x1d9416c87cd034a 0x1c5410288ff0fa2) (w 0x257a16cc77f1952 0x1f3c46b8355082e 0x8a42b384f90a22 0x1c5410288ff0fa2)))) (q (q (q (w 0x255616c877f1952 0xd34462808315c1 0x1a044298c8506a2 0x8a411d85f510b6) (w 0xb644aa87cd034a 0x81447f87d10eca 0xb663bf8ca90e2a 0x1f3c3e58c9f09b1)) (q (w 0x16242c185870f82 0x8dc47f87d10f8a 0x8dc64882d8846f 0xcc211bcca90e2a) (w 0x227c03c42d9834a 0x1f443e288c31842 0x1ea24aac23711fe 0x5c24afc2e51966))) (q (q (w 0x1245218ae18056 0xb543e082e70f52 0xb9c3d480491652 0x1f040c7818d0da2) (w 0x1ea401f830a9753 0x1f2c17a82e50da2 0x2d025d4c7c11752 0x216c1a887cd0a52)) (q (w 0x28643688b390bea 0x5cc5d483dd12aa 0x8dc47f87d10eca 0x1dfc6548715040a) (w 0x136c22a81169673 0x1f044af87cb17ee 0x23c464641179672 0x17d442d81ef0242)))))) (q (q (q (q (q (w 0x286436880cb0476 0x8a408b83dd12aa 0x81411b88ff0fa2 0x2ce43bf8ca90e2a) (w 0x17d442d8350822f 0x1f3c50788c292ab 0x45c2c485830f82 0x8dc47f87d10f8a)) (q (w 0x8de2bf8c4a822f 0x58c22781290851 0x16a40388007001e 0x6640d18b170bb2) (w 0x3ec0e881d51556 0xc4451448ff8452 0x120429487cd1662 0x1f0410387310f86))) (q (q (w 0x2c342be88bd1282 0x1f1c1a687d10452 0x4a42c68b788623 0x23fc0bb83110f92) (w 0x81c3e085ff15d2 0x174424888bd0caa 0x1f0c398857d0aea 0xd343e88229161a)) (q (w 0x1d9408b87490f9e 0x17fc54443118efe 0x8a42be895f8aea 0x23fc1148b0c941f) (w 0x174439887c301aa 0x22f432a85750922 0x1f1c50782290afa 0x113c14084709673)))) (q (q (q (w 0x31941984b418896 0x8a42ba84910346 0x31960be85f29753 0xc443e885231671) (w 0x1d943bf834d0f82 0x1902188c1170e92 0x165c2c9864d0852 0x75409180070b16)) (q (w 0x21242ee865102ba 0x17d40d281990346 0x8a42f983af04e6 0x2ce607d82070afa) (w 0x1f2c54b8aa90839 0x2aa63e2817302fa 0x109407c80570165 0x2cc45558c5306a2))) (q (q (w 0x8a439887970f9a 0x2cc629487c68167 0x177442d86810166 0x2aa459c85f30bea) (w 0x1e5c3e187310622 0x1f4410387cf0902 0x1dfc3b281170e92 0x8a42e485f28167)) (q (w 0x2ce6162825a8b93 0x1074641c4d9125a 0x5cc642ca970836 0x225c3e585c9191b) (w 0x4a43e887c501f6 0x109c5ed48978f92 0x165c2c9864d0952 0x8bc0d281a30b16))))) (q (q (q (q (w 0x3d442d866503d6 0x17cc2e485f501f2 0x324609482070452 0x136454b8b390835) (w 0x5cc0be87cb15a2 0x1f2444b87c71922 0x1f143e187970166 0xc443a487650e62)) (q (w 0x2ce3bf81170fa2 0x113c23482cf04d9 0x193430984290896 0x162c2cb85990b26) (w 0x177432881d5000e 0x48c0d281990346 0x17241d782730bea 0x15f41148b0d0be6))) (q (q (w 0x25da136c0fb040e 0x172c2f581eb034a 0x9b2139c22902ba 0x1f4439887c30f2e) (w 0x1d944b98aa90902 0x9ce103827284db 0xb14163805509b9 0x107420d89e9071e)) (q (w 0x5f40bd87cb0da2 0x324202ac7c502e6 0x4a402a827301f6 0xc44059826d0f92) (w 0x1d9439887c30f2e 0x1dfc3e881170e92 0x8a447e81d080ab 0x9b607a81d08167)))) (q (q (q (w 0x234a139c1290f91 0x1902167c2290252 0x68c50185991822 0x11a64f4841c8623) (w 0x11a226ec41b07b6 0x17ba234c41b07e2 0x23fc11c45c98c42 0x1744248865515d2)) (q (w 0x8a42ba88bd0bfe 0x27843e546138b12 0x184a44bc17302fa 0x1f041a687310f86) (w 0x2e943e546138eca 0x1d24309877e91a7 0x12d44804613822e 0x58c09081290f92))) (q (q (w 0x38c2d58071000e 0x5dc0ba81990f96 0x8e453881d502fa 0x17fc2e8849115d2) (w 0x1cc43e185751752 0x1d243b2877f0452 0x16241a68055022e 0x1dfc11488810f82)) (q (w 0x1f042c4834d0eca 0x56450181ea80e3 0x17ac2ff823902ea 0x1f0c3cb86b90aea) (w 0xd343bf82290e62 0x3d407c87c10b12 0x1c408b87490eca 0x13ba038c6130f8e)))))))))) (q (q (w 0x10942d5c4eb1946 0x164c2cd85d90d26 0x29f4191850c8c27 0x1a4c47f836f12c6) (w 0x7940ae81770b36 0x210432a8a711556 0x15d445e85d10922 0x80c2c4822901f6)) (w 0x1f3c59888818402 0x15341a687c100e2 0x1d9408b874900aa 0x23f63e187310efe)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1787965338231652358),(15,95663820357678),(38,703177749821777115434740563985),(42,1135024766325276758),(48,8117522241875204046988),(56,8265105217608932311100),(64,972878684850552855),(74,842273747780321437),(86,927840490828922958),(87,66800789192905141506941070),(89,2213875031463086604326),(90,38689094494810157191872538),(91,123616539322239865447612450),(105,1135039612953657449),(113,14905419600110310195234),(127,10846928735012546469894),(128,10847144907794660253719),(130,1040428282691272873),(131,1040432130981970062),(137,1035927981598785678),(138,12416573609),(139,963872587053916246),(143,132506990387373),(149,1342104577880981547),(150,1342130966160048171),(151,1342130966965354539),(161,6937391252185562137352696987500616),(169,1139544858761240749),(188,13577348635934796931113),(196,2271877479334687806636249575604240),(213,11289668611578937106450),(214,2312442300355490579888528234397714),(217,1094478076094898346),(218,8929066404873380380826),(223,15532680960609123450900),(224,102816753819818),(228,576512433511071776),(229,9335169527061703000269),(239,9187406391946964574286),(240,113261912113215),(248,38689094494809606832078874),(250,2535600816705940878209742134288410),(268,21270183533375360128731592733323943968),(279,11585118260682304167978),(280,94905289007684416478355482),(283,1693419988130340967),(294,14794739153262386675778),(307,16617195862012337906097615703833329682),(310,11437260579116744564777),(311,626472622208501129055070486728),(312,121506236194840),(313,8634040044099287244843),(314,118211393011887),(329,96218677100583),(332,2028466291749516073564784185065478),(334,1139543212648358115),(336,1486237360290627659),(337,129207784661199),(338,12618090910408166268950),(343,38690090848692412147548192),(347,1630361895557636173),(351,114852565094406983399596124),(359,38689574254271261716135983),(364,38689869402176441069002778),(380,133606502392039),(385,129207382007962),(388,1247046469598402444111371694857565554346160134192789567782743683227720),(389,1695886),(391,626472924476876542457144828104),(392,32702448485549837573735397651029241112753443454982),(393,121510397894811),(404,1139531116543705242),(405,129758143275051),(407,139104932888801),(408,4722789854223926706202),(411,76473708761182573084483798),(422,1835103),(423,1085497268139040913),(424,11585073225236054728730),(425,240188176162233725026115518486),(442,1121521666105204940),(443,1026940026482163865),(448,1139534415615172698),(452,8412701696994047139994),(456,921139219441970303187357958226),(457,1117015867454570701),(459,1117015867454570648),(461,1026944424931352718),(463,2028476197083329784508317662986258),(464,12618090910408166268998),(471,38687913894179491142828070),(473,130306826453197),(487,122408351372412926619615298),(491,2515266406971510306941989988876316),(496,1026944424662507673),(497,1026942225773822109),(499,1121521666105114777),(502,1026944424931295389),(511,896376796195283413657660768326),(512,34760011924705551143452694),(516,8412706209940664582344),(517,102816082534545),(530,194620672491619),(531,194621209362531),(532,194621209395299),(533,309520072249178594676352196633),(534,15705358563),(535,13208765035231608365154),(536,16242262243),(552,1026942225639629000),(555,128106460790951),(564,136904500322461),(567,13282160193960348811304),(568,13282196226605859799080),(575,623996742093032377857938645192),(577,6490997537324055928356931486859296),(578,517286689427102108695301729244003095109658),(582,14698537158),(584,3547447),(585,1843289),(586,36573585135081778856820761),(595,1058466323519676623),(597,37783396492985339241529376),(600,127007486197961),(601,13429788193594314162220),(604,1085496717980573866),(605,9335174030110165246157),(608,1080994218401956012),(609,1135037413930541228),(610,76171182131347190535807180),(615,38690090848697360352739390),(622,136904500322523),(632,517286693199637728055689100903967705489437),(633,4612231017760954236990),(634,15101173917),(645,13724918087124272185396),(646,13724936101522781667380),(647,13724936103172250435636),(654,76473708765689468830515373),(655,1117027414004367540),(680,15772278926),(698,237503102304318),(706,136905372827879),(709,1751936541212688390),(710,459414444951658547),(711,1769950939722170374),(712,12550815914),(713,14315123789751604543522),(714,963869287847886934),(715,1823994135250616326),(716,1842008533760098310),(717,15089887040847405711394),(718,4612231017210325958685),(719,316949224232551298953835307040),(720,2810167),(721,3547451),(722,15237289861050295205914),(724,3186967),(725,921139219441970303187357696050),(726,3186971),(729,14499591230488700059682),(730,14794739135668052885538),(731,15385107008019447037972),(732,14499591248083033849922),(733,1433754),(734,10884029392041627942946),(737,3186987),(740,14020538874663015440444),(743,38689094494803009225408526),(744,3547439),(745,124825391327876395779637327),(746,3219763),(747,14315123807345938333762),(748,3187043),(749,3187015),(750,3383607),(751,19940752691209069401735408180678549551),(752,3449143),(753,96768767647783),(754,16980418780),(755,4722789855323169898518),(756,4612122917624927993888),(757,3416379),(758,1906774311216278323433512003518490),(759,14020088512500852293692),(760,11695686131284848214050),(761,175930249535536),(765,7505387898412236316570225952514146),(766,1139543212648243401),(767,3547457),(768,38689094607401247119392793),(769,14942313105852063088706),(770,3219829),(771,14647165200672710262850),(772,13318999609771288756258),(773,12282175630),(774,15052993570294320398402),(775,3252597),(777,4125806661722910743014263376384913609589063714),(778,3187019),(779,284757342233196325944452268046),(780,3481935),(781,3514703),(782,11745312913),(784,1843293),(786,13208413754460270772294),(788,12655551931824233791558),(791,3383643),(792,3416411),(795,3514715),(796,316949224343182218854402818080),(797,1950157049103310870),(798,8929237562002467578061),(800,13208413748962376736809),(802,3514721),(803,14564319433),(805,3285353),(808,3383655),(810,3449191),(811,1026942225639661768),(814,1544791853705740358),(815,122408203798455938494070850),(818,3383659),(819,3416427),(821,32342381650910976496230442),(828,72842503543251515285684256),(830,120960977182803),(831,1228815),(832,3383667),(833,34760454700612563551961138),(834,35063092006408789468790858),(837,11806492702015236603933),(838,190773858123838),(842,38689574245281106435366974),(844,1035945575932584136),(845,1612345298024734790),(846,2454431560583041301546289728946210),(849,117659959247000),(850,15101190345),(852,1715941834893459544),(853,176480206962750),(855,102266259095598),(856,810743601982406719),(858,233105055793214),(859,129205234262173),(860,228707009282110),(861,7302553858654636807934968194465862),(862,27808651550416138681237526),(863,188574834868286),(864,103367400792108542938767439),(867,1080987067549351982),(917,11437373172956054994969),(935,13892763793),(1045,131953073455153),(1046,1117005965339533409),(1047,1117024664017289336),(1048,196819561537603),(1049,196819561537571),(1050,247614002861602096447494873094),(1051,9150621011627119288416),(1052,9150621011629736509529),(1053,4722789855323505426464),(1054,9150666047626010296409),(1055,1695942),(1056,3449209),(1057,4464621029226359152672),(1058,38690090862208706842853408),(1059,11806492730052984438801),(1060,3383599),(1061,12215238719),(1062,21269980649851854681295169527417667606),(1063,15089945614031377539106),(1064,316947410474810426097557692478),(1065,227057741840446),(1066,4722911482202540408894),(1067,194072393007166),(1068,4464621029226359341094),(1069,3383611),(1070,1080990364070625377),(1071,2028448957264014187371642338213922),(1072,3481959),(1073,316947410622438425180156444710),(1074,4722911475605470642238),(1075,36574286196931022201487422),(1076,1855553423341944936),(1077,1058466873409683663),(1078,8929215044004330725581),(1079,15503909071),(1080,1695899),(1081,132506722083019),(1082,106389936675052950703570969),(1083,1058448728514674830),(1084,91277699689437103546294314),(1085,11806492730052984561696),(1086,8855419025868775497821),(1087,235304079048766),(1088,1382810916090327295871468388132555826055733282),(1089,1080949679992578107),(1090,13892698183),(1091,113811266068646),(1092,12483739711),(1093,65977879126102),(1094,91277847263391892245962766),(1095,284758551638698843234070356047),(1096,12483674175),(1097,118209782169742),(1098,316949224343168704206558650393),(1099,9335110964862981120047),(1100,2629947),(1101,139104396075240),(1102,16980386011),(1103,15101141145),(1104,1855553419381964832),(1105,16711950489),(1106,14429659278),(1107,14429667481),(1108,76473745632148873740386504),(1109,84672663699510),(1110,13892968602),(1111,12550848575),(1112,11806492700915725107232),(1113,4612208486565859000352),(1114,123157785616442),(1115,16913268865),(1116,123159933100122),(1117,3121499),(1118,230906032537662),(1119,16980385997),(1120,139103523578009),(1121,1139536065151606984),(1122,119861130412127),(1123,1139534415145410646),(1124,1090003058870198289),(1125,3481903),(1126,1974501),(1127,16175136817),(1128,1269910),(1129,76473229105292711895629910),(1130,125908712865887),(1131,4464634531777159331872),(1132,2629943),(1133,3449175),(1134,3383639),(1135,76171514199766513722491084),(1136,2292159902540046336915620455915554),(1137,316943783365179566349508534286),(1138,1139536064883155144),(1139,2892119),(1140,3416445),(1141,113811198787734),(1142,1695898),(1143,102816551649334),(1144,113811266068650),(1145,1135006073687965820),(1146,13893034159),(1147,120409073827982),(1148,11745312918),(1149,12550791318),(1150,74962366942650808432771158),(1153,2842967),(1154,1139536065151566024),(1155,127008023109774),(1156,14430101705),(1157,1896072624640409638),(1158,136353804197974),(1159,139103523578056),(1160,9187528005075795230806),(1161,136355549806721),(1162,16644833409),(1163,76473708761179824573751496),(1164,150),(1165,76473450470734545377042653),(1166,8412728724089839616198),(1167,138548934582331),(1168,8929215044004330766538),(1169,1035930179346415677),(1170,1089973374874959933),(1171,1135002774078464046),(1172,13208413754460270542886),(1173,8634085096041432768608),(1174,132505715417264),(1175,3481969),(1176,9150593984535890436142),(1177,1135030266030686301),(1178,129206173802669),(1179,1139543212648308937),(1180,1794190),(1181,16174678121),(1182,11806492702014431297553),(1183,3505093064080169771022),(1184,3449203),(1185,13356528173640116355114),(1186,132502963200105),(1187,1400986),(1188,299615645461891783585207672854),(1189,7651246166),(1190,12550873269),(1191,3121529),(1192,1532046),(1193,1163287),(1194,11843327642267988451354),(1195,91277699838055891182370830),(1196,247613398103517356855681761286),(1197,247607957051759260403119570950),(1198,2170465435547780508135207559380998),(1199,4722929484504274264096),(1200,1441220607819079721),(1202,8929066404873313271962),(1203,1089973926376063130),(1204,3416435),(1205,1670905838619754584),(1206,16175169585),(1207,18777373921608059592012762774524723234),(1208,8053899350),(1209,16710942806),(1210,136905372336297),(1212,8053997654),(1213,117660026028118),(1214,7651115062),(1215,38687840053155602192662542),(1216,1794255),(1217,14698127502),(1218,13651153631026661179442),(1219,9150422825756194070571),(1220,113257751429198),(1221,1261591),(1222,8929210537655118815386),(1223,1089991520709853338),(1224,1089991520709853371),(1225,13893189807),(1226,13208332681418425950255),(1227,14698561738),(1228,16242229475),(1229,15772434587),(1230,15772434575),(1231,1117027414004408500),(1232,131955220938849),(1233,1751958533056069675),(1234,9335137998015148269772),(1235,1139543212648317098),(1236,96216797241383),(1237,1139544862318485724),(1238,123153356161078),(1239,16710811702),(1240,13651108582383788974135),(1241,963849492678582358),(1242,2040035),(1243,1859767),(1244,1695915),(1245,34760122461037210118594582),(1246,3481963),(1247,139104060407989),(1248,96218677321870),(1249,96218408771726),(1250,1663118),(1251,34760602292582298973298735),(1252,132506990731465),(1253,1135030815786868892),(1254,1228827),(1255,9298248997517256466510),(1256,139103322202328),(1257,1441214009541074961),(1258,13872496541113814605912),(1259,131951059410991),(1260,14020088508102268911676),(1261,123709823819987),(1262,1135039612953886923),(1263,8412728729038447386824),(1264,139104396075184),(1265,9150670557827942875336),(1266,1026944424662982860),(1267,851282596235452572),(1268,1121521666642092236),(1269,13355960682703672369194),(1270,125359426822348),(1271,16174129201),(1272,1697914241036337190),(1273,1026944424931451080),(1274,13872528070710125060121),(1275,15772016806),(1276,1769567),(1277,1914089222441615402),(1278,113813011087535),(1279,16711950551),(1280,125908712800351),(1281,2028404386284037923462673126932486),(1282,1117012568180719711),(1283,1261713),(1284,132503232151720),(1285,1080983767000760399),(1286,125908444364895),(1287,68725785452576),(1288,139104060383445),(1289,57128644878783260614418486),(1290,1080981572138434655),(1291,8486466091509342396455),(1292,8043744272225300602907),(1293,284757342233196325944452268058),(1294,8486484121854260568154),(1295,8486186851289478258712),(1296,129207314800838),(1297,1139544861244612796),(1298,3793191915570621799613904097296398),(1299,8412701705241055789210),(1300,4612231017210527285310),(1301,38689205319407381657403424),(1302,38689094629935189986885658),(1303,15101288653),(1304,4612122917624525439038),(1305,2028466290842674116885172300431366),(1306,14765744338),(1307,1441220604396306461),(1308,120409141239986),(1309,1163291),(1310,9187564044326094422223),(1311,222108463186019),(1312,13356005721448725102666),(1313,109413622153383),(1314,136905372786864),(1315,9335151511563211866284),(1316,1026944424662892697),(1317,113650834045416353091272736),(1318,8265123242997524987979),(1319,12765709902292852490266),(1320,8633913996085943459883),(1321,563001634427633696),(1322,287236849347507371761057022026),(1323,10335994001),(1324,927837190414409774),(1325,16175169641),(1326,1139547611097555145),(1327,103366643802266),(1328,123314603015258981706301506),(1329,10537279624),(1330,66797874337091978355261472),(1331,316950432568012044583183843357),(1332,927841586380546102),(1333,37783396492988639789695036),(1334,38690238436163497690366014),(1335,8264979100320718872634),(1336,170427993702438),(1337,8486511180284925698087),(1338,13892796566),(1339,13893189777),(1340,1094478076094898330),(1341,1035945575932575944),(1342,3579091739248066805785),(1343,3514711),(1344,74962293209726508034809998),(1345,1695815),(1346,15101296729),(1347,9335151511563212128460),(1348,11806492736650054426656),(1349,129758144512171),(1350,15839617250),(1351,626471413208890032881827225804),(1352,103366643826845),(1353,1139536064882999453),(1354,1139544862318100653),(1355,1843413),(1356,15089999657227509891106),(1357,8892393559566422884384),(1358,9335115476166841434269),(1359,76473450461721297264427152),(1360,13893157009),(1361,120960977158227),(1362,1950129011556843552),(1363,1058470169796796582),(1364,8670983142213163556911),(1365,1396179110363324454),(1366,316950433268988321034756644893),(1367,126458200187080),(1368,9298249004114326233178),(1369,1008905284121591904),(1370,1625835751646314502),(1371,2271899778577775247328590166507564),(1372,34714232180086052712446159812967899255549307879458),(1373,2271889873848535090615370251567138),(1374,32040297801471359153487878),(1375,284758853980834210783664201807),(1376,15101255881),(1377,221207),(1378,1008919578443644982),(1379,1085496718383251629),(1380,1139543212648267957),(1381,103366642786331),(1382,3039579),(1383,13892796561),(1384,1135039612953878729),(1385,1139544862318362829),(1386,73148683047312037668110543),(1387,10066550799),(1388,1441249196128059424),(1389,1085496717980950733),(1390,13466573562360965169186),(1391,1666456664415027250),(1392,111612175630478),(1393,1139543212715376813),(1394,1139547609687875765),(1395,9335169527061367455961),(1396,1441205211233746969),(1397,1089992070801309908),(1398,1139543762806857929),(1399,122105197364106410166902818),(1400,1261583),(1401,1080987069697146934),(1402,1441220604195110944),(1403,8929070911221921120426),(1404,1058448728716075162),(1405,132506721919145),(1406,247605539200129040543652315170),(1407,38689906390261073732845630),(1408,1121521666642108633),(1409,13892722759),(1410,1612416766616059942),(1411,123709353738286),(1412,139104396075113),(1413,1035947225669820618),(1415,114852675792881974466011165),(1416,1080977172481187894),(1417,129205167079578),(1418,11806479223652149010464),(1419,14315123789751940145186),(1420,1639378441600868396),(1421,1441222253462593568),(1422,14905419600110645796898),(1423,819754099772031030),(1424,13651153631026661310546),(1425,1139544860908757171),(1426,120958493655094),(1427,12550643854),(1428,13893157039),(1429,614092012926716688527107997874),(1430,8707908137971828523062),(1431,1035941725963935914),(1433,139104395583661),(1434,20771641890461717504352015853178814511),(1435,896344759033901351275193958474),(1437,1135011021960085660),(1438,1135011021960126620),(1439,56524034363538295227605134),(1440,891425031574052344718489354278),(1441,131956429406352),(1442,27586958531725566733702461551460960173513735553030),(1443,1089973926376104090),(1444,1612398074918617126),(1445,13651113095330943262802),(1446,111829918476942290041921591),(1447,129206173646957),(1448,1878064824006098994),(1449,38689094494803559316799526),(1450,1035926881885814886),(1451,1085497268139139241),(1452,13872528072909484089448),(1453,11806479189566281744401),(1454,139102919409821),(1455,1802335),(1456,128108541427911),(1457,126458401571015),(1458,1286286),(1459,13651113095330943262770),(1460,136905372827849),(1461,129207784546474),(1462,927843787484307514),(1463,1008892086827352125),(1464,12550643862),(1465,1080990361252012111),(1466,138554572284028),(1467,13577380161132188991535),(1468,563001634427650090),(1469,100616991817774),(1470,19949416053143706691321862),(1471,11812593834),(1472,12550799535),(1473,96768768688283),(1474,837748702038319162),(1475,927843787484176442),(1476,8633913946059842347066),(1477,12617998506),(1478,846779546095444138),(1479,12282183833),(1480,1080987068354658362),(1481,111225898316026438285582384),(1482,76473487157030168680571050),(1483,1089984367172526097),(1484,927826745053945914),(1485,837748703112208442),(1486,1080966174814773306),(1487,1080983771161567322),(1488,9150566928848098377817),(1489,1080977172750008378),(1490,1139543212648366256),(1491,139103523578071),(1493,133053121708095),(1494,120409141239978),(1495,1117005966950203489),(1496,981897974974726161),(1497,5111736709112615321188628100038700),(1498,9298248963432396005392),(1499,36574286124867380446748704),(1500,1540283),(1501,963870387493060671),(1502,1139547611231781052),(1503,8486321992267675230262),(1504,118759470399542),(1505,6715263404610951700495),(1506,1139513522210095274),(1507,819754099772031039),(1508,963849491604750415),(1509,15100256345),(1510,13577348635934797389871),(1511,1121528814205739184),(1512,1121528814205984944),(1513,1139547610761617589),(1514,1139544862318485692),(1515,104576031423286146071388186),(1516,990912328639144093),(1517,13355929156955920621615),(1518,15053101674829869383732),(1519,436900844592824345),(1520,38689094494809606697779229),(1521,9150422813659485626426),(1522,783709904019308590),(1523,83568655515672),(1524,9150404799260976144438),(1525,1008923974476701785),(1526,1117015863091470423),(1527,4612208486565858770973),(1528,1117015867252736089),(1529,7896134288640320413774),(1530,13624533158),(1531,11812593830),(1532,125359426347161),(1533,118210050842766),(1534,117659958689855),(1535,15101288605),(1536,1026944424930943129),(1537,9335156008563756302517),(1538,120406858768467),(1539,13208386729564038815782),(1540,1135020365459718241),(1541,927827294809759772),(1542,990912328102002771),(1543,13208337187767973437478),(1545,16175112368),(1546,9298194954321929101383),(1547,11812593819),(1548,1117005966950203505),(1549,1117005965339402257),(1550,1026944424662884552),(1551,9298276032309361516649),(1552,11745280145),(1553,9150675058121249792105),(1554,9150639029324163661929),(1555,1116991675178483832),(1556,846818694760842776950768074774),(1557,9298249001915302977622),(1558,13355924648408021327914),(1559,139104395591853),(1560,1139543211641372845),(1561,13651113095330339184727),(1562,76473450488747293544939689),(1563,8412728729038313152669),(1564,1135043461781430389),(1565,76171477310752275358351477),(1566,124806650757288),(1567,8412557571359201657000),(1568,9298249016208954138736),(1569,30225396254380090710122536),(1570,9150404784419448447030),(1571,9150548930945954291766),(1572,108203325485551235583762502),(1573,13872528070710125273191),(1574,132502896590993),(1575,103367622207080622914215958),(1576,132506654736553),(1577,11437499273745889943574),(1578,1139513522210095258),(1579,1035948325382832335),(1580,9150620988537844391975),(1581,247616118481759394950677676038),(1582,139103322177693),(1583,1909594969065898043),(1584,38687913894175642650755110),(1585,93694038682141518159069203),(1586,1441220607819079727),(1587,777516413555760094553181634604),(1588,134705208270977),(1589,11807051242930184871984),(1590,16644964481),(1591,8302030247994227081244),(1592,13892968598),(1593,123315045737123898500644930),(1594,1666447868389384290),(1595,1914089222441812010),(1596,1286289),(1597,227057741840443),(1598,37783101309056862575353898),(1599,15680817926927519858730),(1600,8892294512816187367510),(1601,8892357585753643581616),(1602,132506453811376),(1603,11812593806),(1604,126457730220207),(1605,129208052793519),(1606,132506453811249),(1607,117658146750492),(1609,235304079048763),(1610,963883576465211409),(1611,132506654941360),(1613,9335137998015349260457),(1614,16980385949),(1616,4722789853673432547357),(1618,96768768688143),(1619,1433627),(1620,1433757),(1621,1286294),(1622,1286167),(1623,1441967),(1624,529891232041540766200796413984)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25a4277805b0b2d 0x165a47fc2290d72 0x109409481f100ae 0x38c2c985d911fe) (w 0x1244555826d01f2 0x1f340d285750bce 0x1f0c3cb888111fa 0x1d243b282290e62)) (q (w 0xd3402a854d022e 0x80410187c10b12 0x1c63e7877f00e2 0x12442908aab0f99) (w 0xd3411480fb0aea 0x1c44b987c10b12 0x45c3a487650efe 0x117c23088d280e3))) (q (q (w 0x3c0b0844d02e6 0x13fc2754881800e 0x234e32680e3084a 0x159a47ec0071405) (w 0x23f40b148ff8a26 0x1f2c4f087c90252 0x5cc0be817702ea 0x124411c8a7103aa)) (q (w 0x1e5c2ba85ff0ba2 0x160c11487310f86 0x22040ea48fd81f6 0x21242ee86510622) (w 0x8e463085f50246 0x1f0c3cb87c9112e 0x3ec2c182290e62 0x14c14888c28623)))) (q (q (q (w 0x1f14019841d0836 0x7bc56181d49093 0x172c2e685eb0bc2 0x5ec368884912ae) (w 0xc440948c6102e6 0x23f407d85830452 0x2cc44b82728623 0xc42059c229075e)) (q (w 0x3ec2c180b3034a 0x81464e871484e7 0x1634139c2730623 0x1d2402a80710f9e) (w 0xebe3bf8765022e 0x48c2cb88d31295 0x74c0f681eb00ae 0x17d42ee885b0d02))) (q (q (w 0x1e5c3e488970472 0x9cc11487310f86 0x160c05980f501f2 0x136c48d841a8167) (w 0x8e40b9817d0f96 0x4a40f5885b0bea 0x8a43e283af0166 0x1f3c13987c70b06)) (q (w 0x45c3a4805500e2 0x1dfc188877f0eca 0x320a059c07100aa 0x1f141974117865a) (w 0x156059807100aa 0x10c30540718a5a 0x33c64788aa8167 0x17d4574823b0de6))))) (q (q (q (q (w 0xd340e6822910a6 0x1dfc10387c10b12 0x1652139c7d100aa 0x4a40f543af88f6) (w 0x172e29380548b1b 0x122a2e6c42309dd 0x269a2f5c1e51632 0x212602a89b70276)) (q (w 0x218c4c982cd0f51 0x2fdc24480f3052e 0x1ae43338423093e 0x1dfc11487c70f92) (w 0x1c545f0817309b2 0x14c44be88491952 0x1540e6877f0452 0x9cc3e08589069a))) (q (q (w 0x7fc2b642cd8f96 0x8a40e4456d877a 0x22063bf85891093 0x61c368803f190d) (w 0x1f041a6888102e6 0xb363a482cd0e92 0x225e2ca81510a39 0x269a355c6ab10f5)) (q (w 0x12d403889991516 0x47444d48d384e6 0x7bc19583a891fb 0x22c42fa885b0c5e) (w 0x1efc50c8715040a 0x8a43e288e51526 0x12d40b989c9077a 0xd343bf8ac913c2)))) (q (q (q (w 0xcae13987c10b12 0x226a17cc4b505f1 0x278417c889708ee 0x9ce13988d30656) (w 0x5f43e0834d1101 0x9ce16682730f96 0x143217cc53100a9 0xc8629e85410642)) (q (w 0x2122195cadd0965 0x108c5ed849f12da 0x199c3e380710f9a 0x1dfc114834d0d72) (w 0x1f2a1d4c7c10b12 0x214c2fa83a910f6 0x1f042c4834d0452 0x9cc17c87c90efe))) (q (q (w 0x5cc4f04273859a 0x1542938272859b 0x8a433f888c84e7 0x73446888aa85f3) (w 0x272454e43a980e6 0xbe62e882f88c5f 0x15406a83a90de5 0x199c24748498f82)) (q (w 0x9ca440c4230d72 0x198c5a042739092 0x283c3e848498b36 0x4ec24c48978efe) (w 0x127c02a852d1332 0x15f42fb88e90aae 0x8a411d877f040e 0x30ac3bf82070afa)))))) (q (q (q (q (q (w 0x1543e787d10a5a 0x112413f853a8277 0xadc254869d073e 0x155c18d805d033e) (w 0x21045a58b670bde 0x1944332868111d2 0x108c2fa85f70bf2 0x1f34615823b00bb)) (q (w 0x1cc43e187970a5a 0x1f44103857d0452 0x225c02a87cf0efe 0x1d2409d87c90f8e) (w 0x2bd209dc0550a62 0x155c35985ff1552 0x15f41398a8d093e 0x1f444cc877f040e))) (q (q (w 0x1f3c0388c2b0276 0x1f2a1cfc0550a62 0x17459a8af5191a 0x1f143e187970846) (w 0x176103857d0e62 0x174340c5310f8d 0x1f34615839f0f92 0x1f3c09d889700e2)) (q (w 0x1543bf82730fa2 0x32c202ec0550a4e 0x5cc65740718b06 0x1c63bf87cf00e2) (w 0x4ee3bf858318f5 0x160c3bf8229047d 0x5f464287ca873f 0x4ec2fa839f02e6)))) (q (q (q (w 0x1d243e782730f8a 0x230a038c5cb00e2 0x124540413b95da 0x105a1cfc7c5118a) (w 0xe7c359c3dd15ce 0x15429682730a62 0x7bc4d4844a873f 0x8ec2fa885b0ca2)) (q (w 0x7b429e84e30452 0x17d42fc885b1082 0x329c02483110476 0x9cc3bf8229118a) (w 0x118429687cd0ade 0x1f2c02a85310f8e 0x1f3c02e8071073e 0x9cc02a852d0d66))) (q (q (w 0x28ec2d2439f80ba 0x25fc45880330bea 0x1696094856f0452 0x16943e489b71519) (w 0x1d2426c81730d67 0x1c41888055073e 0x225e3bf827300ba 0x225c3e5817d0d65)) (q (w 0x9cc02a877f0622 0xe7c3a4807100ba 0x231447a80548623 0x5cc2d2439f80e2) (w 0x1c54145820509b6 0x20fc20d83f31186 0x23143e284b50f92 0x1f2c2cf86808b4b))))) (q (q (q (q (w 0x8a41cf87490b4a 0x17413980550efe 0x127c3e780710ade 0x174139889d0622) (w 0x25ea02ec0550a4e 0x1dfc103822914d6 0x172c3e7407180aa 0x9cc20d83bd00e2)) (q (w 0x227c37940718fa2 0x1c5412d8311818e 0xe7e1ef83d907b6 0xfcc46183110e29) (w 0x9cc03887c50836 0x1f141cf407180ba 0xe7e03f804e8623 0x1c5402080af159d))) (q (q (w 0x1bcc06880c70da2 0x106c18888c50752 0x174139805500e2 0x10541af8c1a80bb) (w 0x90c123834480e3 0x9ce0c1823e815f 0x270210bc5f1042d 0xb9440b4311808e)) (q (w 0x9944ca43a98f6a 0x16960c989748b3f 0x172e0aa815117a1 0x1c420a835f0dc5) (w 0x302c1e98c0880e3 0x1b82340c0710be3 0x20ea359c7b905ce 0x17d449e489782e6)))) (q (q (q (w 0xf0c5d848d190a6 0xb943de48d3882a 0x246e11686e89203 0x15a24a5c17d1075) (w 0x255e549825b097a 0x302a4b1c47b09a9 0x1d4a038c071078a 0x1d2c3a387590d82)) (q (w 0x25de14f8a4e92e7 0x25ee37283c30da5 0x25fe39182151045 0x18324d4c58b0ce1) (w 0x1f021e6c3d1079a 0x88c61843d18b12 0x1eac04387129393 0x10e421a853a941f))) (q (q (w 0xb401e804e9433 0x3c461f8c54805b 0x28ee54c8c72807b 0x206a527cc130ffd) (w 0xb7c6394987930e 0x2a2e2c186aa9503 0x252a54ec19318a1 0x16bc045494b8b0e)) (q (w 0x35c3624005800a 0xb943c6408b819e 0x2aa607d8c0e8b5f 0x2b762c4835f0a81) (w 0x1df2576c3011461 0x23c52b45af8b5e 0x2c360678be095eb 0x1c4a598c1291859))))))) (q (q (q (q (q (q (w 0xc042774b35819e 0x16245864b39834a 0x1ff43d0885e961b 0x5446174b418e72) (w 0x2d9e04485969697 0x2ea627c81ff0ac9 0x3c24acc2fb12b1 0x3ec603414b8296)) (q (w 0x1e3462587909763 0x11845544bd18f12 0x1e44094881a97b7 0x1e34094881697c3) (w 0x303e21f8a8c9817 0x3c2608c0d50e01 0x9944074c1b8ffe 0x1bc41b787ba9863))) (q (q (w 0x312e41e82e5187f 0x1e42630c7d701e1 0xdbc3614c8386de 0x105461f82e70dc6) (w 0x321636c80f0987f 0x321e383836f1051 0x3022641cc830dd9 0x1b62646c4150786)) (q (w 0xf0c6434c8f85ce 0x1052648cc8d187e 0x215e42b84071896 0x2a325b9cb730f65) (w 0xca418a4c4b896a 0x26604c83e917b2 0x25ec3f18ba111a5 0xed2469cc3f1922)))) (q (q (q (w 0x28a440f4ba1812e 0x4a440e4c3f9046 0xdac3064c918f26 0x2082175c2eb05de) (w 0x30fc410436b905a 0x1eac1e28712987f 0x54e0a98a469933 0x3c2537ca6f0f01)) (q (w 0x23c4764c9f8e3a 0x1bb41b0877e9947 0x32be02289a0994f 0x2712658c03b1271) (w 0xd43dd49c58076 0x8a40f64cb38dc6 0x7be11481ee83db 0x22320f5c22903d5))) (q (q (w 0x161c43d488d8452 0x2e4e2bf8b9290f7 0x2a3a65ac22d1279 0x3ac28e4a8f87d6) (w 0x2bf606d8afc8a3b 0x17b255bc437156d 0x8cc47145ed8452 0x2a2e1198a8a91c7)) (q (w 0x7c2195c4370655 0x8ac0e441f18452 0x280e06e8a028393 0x213205ac2290169) (w 0x87c04c43fb87f6 0x13c611484f08133 0x1a02426c2291731 0x161c55c43fd87fa))))) (q (q (q (q (w 0x2ae61148c528d03 0x9b243dc22d10f5 0x100c5eb426d8466 0x1636114858c9733) (w 0x32d2547c513151d 0x160c0e44bd78b06 0x45e60981168393 0x304609c0251319)) (q (w 0x2e4c3ee4c53813e 0x53e0a780f0996f 0x23942b381cb1805 0x2bc44464c0381de) (w 0x32e6043872095e3 0x1fa265dc4a10fd5 0x2a5c1cc4cbd8a62 0x33064e58cbf883a))) (q (q (w 0x313a5f1cbe30efd 0x21c39446bf8d7e 0x1e041e4870e9987 0xed601283b4998b) (w 0x331e4328a29183d 0x1fbc3f9893314d5 0x9943ec49338fe2 0x32fa664c343054a)) (q (w 0x1e5a665c41d0c8e 0x21c3ec4ccd815e 0xd7c3c14ccf8e3e 0x331c611477f8efe) (w 0xd9c37e4c2390ca 0x30544314cc78f8e 0x10aa668c81d102a 0x1d34374870b09f6)))) (q (q (q (w 0x10ae3ac801f0eba 0x1ba64138cd10fa1 0x1f42611cc23187d 0x20d261fc7f306be) (w 0x1b7241ac44b0022 0x11845aa4cd185d2 0x334e60d8c3b0a7a 0x1f8266ac5d11119)) (q (w 0x2fda65bc7d9196e 0xd7c55941038206 0x1fb266bc595184e 0x336641087cb06be) (w 0x217a66dc77f0f21 0x86242fc7350f3a 0x4c4078421987a6 0x1c0c2308b5899bb))) (q (q (w 0x20e4643883d0d2e 0x20e6611885306de 0x2d662038bf11845 0x1b1e203822d0d8d) (w 0x31e411689270855 0x2fc45ac84070d8e 0x10c4a8442b880e 0x26c2dd842a96b3)) (q (w 0x86463c870e8857 0x8a43c9878f1722 0x866215840717e2 0x86441cc4071071) (w 0x2e4606a86ec8433 0x8645c882291071 0x866299852d0856 0x23ea215c0430185)))))) (q (q (q (q (q (w 0x32bc062483980e6 0x8b44984c8794ae 0x2462657c4070a66 0x86610c8cdf80e6) (w 0xd7c670c53300b9 0x1cc6108b9a99c7 0xe225cdc2290f1a 0x2a8c3a54097812e)) (q (w 0x18c62783410136 0xe2404d80c48713 0x1041de8bfb0e92 0x2374322874710ea) (w 0x150434b869f05ca 0x1d6448d80d50d8e 0xe26116875308c2 0x32bc1c4809b171d))) (q (q (w 0x87401e43898a5a 0x10c59f469f83f6 0xe2409b88fb0136 0x21640798ae08713) (w 0x1df4594899304ba 0x1e245ce803f05ca 0x1b1e1c488910452 0x1b1c1148b9b1905)) (q (w 0x1d5a1c4c3891122 0xe243c6822d16b2 0x10406243898452 0x1a7c099803c8d8f) (w 0x1a7e421885c807b 0x7fc5e6849f0ad5 0x20ec33d84f9077a 0x5f442988671456)))) (q (q (q (w 0xe24355801e8ad7 0x216610f8bb88d57 0x1aac06780d50dce 0x217604d8b8f0432) (w 0x214c0ff85f515d1 0x1f744c6802b03f6 0x1f2c296881f0d7e 0x1c0405f806300ee)) (q (w 0x321a35fc85d0712 0x1afe04d86bf00e6 0x31e42b589231295 0x101c03b8bf10d3e) (w 0x1afc1c4801f0432 0x1b0a03bcc8700e6 0x35c06a8b8f140e 0x1b9a03bc0770433))) (q (q (w 0x33c061808f00e6 0x84355856b81aa 0x24f436f407780ee 0x17d4515887d18f2) (w 0x22ac41e469f90a6 0x1aae20381cd06be 0x224c031834100b9 0xedc01282f7018a)) (q (w 0x28ac34f83bd0772 0x21fc53f801f0d56 0x1a7e03b86bf0712 0x17d4047868b0e45) (w 0xe2434f878d10a6 0x1b7a34fc6bf00ee 0x33c06b872318f2 0x59a03bc0770d3e))))) (q (q (q (q (w 0x7f40ff81d9112e 0x1eca34fc13714be 0xd0c12e84cf1652 0x17443f82e514fe) (w 0x18c0398bf10d3e 0x101c02180c51126 0x28aa34fc0770712 0x1c7a355c2e51932)) (q (w 0x3cc0b98929161a 0xac12e817102da 0x29bc02382d505ae 0x22f432a84070d56) (w 0x23c04e8ce31456 0x1a7c03b83890136 0x1a7e2dd8076808f 0x23c06780d50dcd))) (q (q (w 0x1dc023869f0166 0x2c342d8804c808f 0x308436f820510a6 0x81424a870100e6) (w 0x2743c6872310fa 0x1a7c041809b011e 0x13602380770712 0x11c02680b31821)) (q (w 0x281c371404780ee 0x11c41082f5009b 0x2ce296882480ef 0x8a442985f50d15) (w 0x125602188928713 0x1c9a2d8c09b00ed 0x16c43c88389011e 0x1b8a03bc04700ee)))) (q (q (q (w 0x35c39385b198f2 0x11e0238077019e 0xd0c3a4822d1495 0x17fc46e884104ba) (w 0x192431f864305ae 0x18c0398bf1082a 0x1de2038045018a 0x1d2420a88e712e5)) (q (w 0x2f2234fc4071262 0x2fc43d4807314ae 0x1a7c1168a2b06be 0xe8203bc40700ee) (w 0x214453f87131506 0x1c94116835f10fe 0xf14385871f0e2a 0x17d434b8a4a8d3f))) (q (q (w 0x8b4355c85306be 0x1dc34f874b0f7e 0x296203bc5bb0a5a 0xccc05c46bf845a) (w 0x7e40e2851f003a 0xef410f856703f6 0x214c31f8a2b191a 0x3140158b3e803b)) (q (w 0x11c65180768173 0x7635f801c8667 0x2544e0818b1411 0x7409b80431702) (w 0x2e3c5f88c790666 0x101c023852d00ee 0xcce13287b8803b 0x26740fe81db0189)))))))) (q (q (q (q (q (q (q (w 0x8b4468451f827a 0x2540c58c608d7f 0x4dc0218b811382 0x25435f874a812b) (w 0x1dc63c801d0da6 0x13ba00ec533008e 0x173203bc0dd01be 0x51411d40958602)) (q (w 0x209c3d38bb3047e 0x219442a85f50782 0x17364298a2b0bd2 0x1e2c24f8c4313d5) (w 0x5fc4d584d50482 0x13fc22f84670d3a 0x14fc2a086cb09f2 0x26f434b8c790f26))) (q (q (w 0x29bc1e083c30bfe 0x189c46e83bd077e 0x18c1a083530c56 0x17466d80c50602) (w 0x1e3c0ab84950086 0x1e143bd872f0f12 0xd4e20382291122 0xa941a183331021)) (q (w 0xd4c355805c8667 0xd4e2998047003a 0xd4a355c06311f1 0x245c12d43538a5a) (w 0x21760c68102907b 0x1e4c27d83c3176d 0x19e243ac2290f1e 0x1741af87810452)))) (q (q (q (w 0x741a98679808e 0x17d4241401d8a66 0xac4c6435390a6 0x14cc6294483975a) (w 0x9405c487d803a 0x8c44940b9931a 0x2994181489383f6 0x22ae27d8bb6912f)) (q (w 0xedc17b896b09d1 0x13ec21188ab077a 0x1e243c787930f16 0x239e51488d18452) (w 0x2344473895f0f1d 0x123c0f2823a91cf 0xee417b829709de 0x250433383bd076e))) (q (q (w 0x1ae451584230bea 0x1e4c40e8853117a 0x23444738815104e 0x22ac1de830291a3) (w 0x225c114878f0f26 0xc0e00e887d11a2 0xc0e181887d19c5 0xd4a0e2c1c51645)) (q (w 0x22441818a2b077a 0x225e43e8ce310fa 0x17fc4fa8ba90481 0x90632188410c92) (w 0x904376807311f1 0x122424f84d902e6 0x199414b878b0846 0xef420a82b10c7e))))) (q (q (q (q (w 0x9061af83b70776 0xee447c81dd17e9 0x18fc2e9877c8c87 0xef41d684151326) (w 0x90432182f70f12 0xd7c11487890f1e 0x225c181853300ba 0x90643e801d008e)) (q (w 0xedc17b86ab0681 0x21fc5158a7f077a 0x14cc02e835f0482 0x14b443e801d112e) (w 0x1f8a120c09b003b 0x338c2e687df1452 0x1ba2181c2411122 0x19e416a88750bd2))) (q (q (w 0x5c407980290482 0x7401383030042 0x2741208ce30a66 0x266c00e4303803a) (w 0x2d22181c3031332 0x3cc31f89fd0ca2 0x5c42118415109a 0x1e3c3c58a6f189a)) (q (w 0x101c11488910f12 0xeb601380210052 0x1a7c626899300e1 0xa4023805d0cf2) (w 0x14cc00e8241004e 0xeb44298a2b0c7e 0x23c1208047003a 0xa7c3d94071803a)))) (q (q (q (w 0x9046718070875b 0x11c18189991896 0x1c404e801c80e3 0x1c60e38224803b) (w 0x1b0a00ec52d0039 0x72120c0d701aa 0x842b543038432 0x30b200ec303003a)) (q (w 0x2fc415240218846 0x114062806300e6 0x14cc20387cf175e 0x1f8441288bd11b6) (w 0x14b400e875b045a 0x324c3c84303940e 0xf0c53f8829007a 0x217440383fb054a))) (q (q (w 0x18c0398bf10166 0xc0c24a88f90f9e 0x1f8410c8047080e 0x312c4c3403d803a) (w 0x5ec5ad815f1052 0x2ce3c8875b045a 0x132181c8930905 0xc0c0ff883b02f6)) (q (w 0x2d72026c75b045a 0x20a46598727055a 0x5ec5ad80b3161a 0x1e443ad822d0dc6) (w 0x15d42fa85d1140e 0x2664026879118f6 0x8b401e8219008e 0x136296801d0eb6)))))) (q (q (q (q (q (w 0x9ac131830512b1 0x29fc15d83430682 0x1e44114887f1456 0x1e9439e88250172) (w 0x18c3e78813100a 0x101c47c807317e2 0x74026852d092a 0x12aa01ec03d0432)) (q (w 0x249c255404d842a 0x2ac2059c7590eba 0x303a05cc9cf0806 0x9dc24642198876) (w 0x24141a6427784a6 0xee41ec831487f7 0xa521ddc34d0776 0x4a40f74015802a))) (q (q (w 0x5544cf8a22852b 0xf661ee8ae701d6 0x2b9c1ec8ad50981 0xf661a6863d07ba) (w 0x120e3e784050f75 0x27449c80250775 0xc2a1ddc5330a5a 0x14cc462430b808a)) (q (w 0x20f21ddc3bb0616 0x2772246c37306f2 0x123223fc47f087a 0xa3c4ee44c186f6) (w 0x11fe58582ab08fe 0xfea2b5cb63107d 0xfee1a688cd0982 0x7f22e6c21511ad)))) (q (q (q (w 0x100c3de41db83b6 0x1142a845d38fc6 0x1c4c20187168aa3 0xa9e15389e48807) (w 0xdec1bc880704b5 0x334c4a782be8c7b 0x202c40188070ff6 0x3bc07480ed0ffe)) (q (w 0x15bc1aa853e8c87 0x2884568847e8c93 0x13440a447f8512 0x1732026c8110e3e) (w 0x2e62b985d30172 0x1e4a2e6c0fb14e1 0x7fc48f82151772 0x194606586c28ba7))) (q (q (w 0x235a05cc0c70171 0x30e438e8215018e 0xd544ef85731016 0x14ac1a683df07ba) (w 0x9c41b983db0c7a 0x2e21b9c34d06fa 0x27941f884030a56 0xdcc5008a051186)) (q (w 0xd541be8b5f04e2 0xd3205cc9f9069a 0x1d4610437393a2 0xf6e4f9841a80eb) (w 0xd3405c8a0d118a 0xfc650683da8173 0x1bc2201c4050f79 0x344362463d86ce))))) (q (q (q (q (w 0x17344074665818e 0xd2448e45cd8ee6 0x2e41a6841d152e 0xef446686428cf3) (w 0x15bc33c886f0836 0x190e29580b9069a 0xd3213ac3bb04e9 0x150233cc643121e)) (q (w 0x9d43a880fb13e2 0x108c230841d06aa 0x21bc1fd87f70ffe 0x201c3b687fb1006) (w 0x15bc29586430cf2 0x9d605c83bb069a 0x1c021fdc6510dcd 0x1b12321c6df01a2))) (q (q (w 0x15cc5da86e517de 0xa9c1a482d28ca3 0x1d3a153c34d0172 0xd2602082d70696) (w 0x17fc1a489d30db1 0x14bc3fb89d50d42 0x201c46686fb1836 0xa9c07780e901da)) (q (w 0xd344fc835506fa 0x106a13ac0b904ea 0x27e405c834d0cae 0xd2613a88d5054f) (w 0xafa1a5c52918ad 0xd2c4018c390d52 0x233426287ff0ff6 0x95c21d83550ade)))) (q (q (q (w 0xe0440583bd100e 0x9641cc841b0172 0xe741a689f904ea 0x231205cc2a70692) (w 0x9d61a680b91582 0xa9e05c8ac10699 0x2e41a6889f1996 0x31042ac427584ea)) (q (w 0x22ca1a4c82312fe 0x1f421a5c21509f6 0x101438943818806 0x11b442f44038e2a) (w 0x28544ea84ad095e 0x156c2a0849f1536 0x17dc2fc88e91082 0x28dc21c85050a0e))) (q (q (w 0x9c41aa80c711ae 0x15bc44f841d0a52 0x120c05c827b0ae6 0xd341ef8403077a) (w 0x100c2e982a704ea 0xa9c1c0834d07be 0x12be1a6841b04ea 0x10163e684050f71)) (q (w 0x1ab442086490839 0xf7c20182150bde 0x13ec13a834d077a 0x101420d82a70906) (w 0xa9c1c0834d095e 0xe0613a834d113a 0x1d5a201c21513b1 0x275402644058b9a))))))) (q (q (q (q (q (q (w 0xdce1ec8372809b 0x106c20e83dd08fd 0xe0413a80b9069a 0x315c1c043d9854e) (w 0x107413a8529054e 0x1341a4447f869a 0x3cc474884108ba 0x8fc49f85f70bf2)) (q (w 0x199441586510166 0x2ca401980410862 0xa3c14482d71442 0x2e42b9856f06aa) (w 0x11fc1ec838104ea 0xd341ef83bd083a 0x28943ad404d84ea 0x27c06080330092))) (q (q (w 0x1a44dd80c70f22 0x1ddc41288210e4e 0xe041dd804d0f9e 0xf7c23f83d9054e) (w 0x106c1388275069a 0xdcc13a404d869a 0x11fc1ec82a70702 0x2cc44f804c8167)) (q (w 0x1d7a026c34d0172 0x2ce3b8870d0462 0x1f4205cc8cd11bd 0x1c543e487cb0806) (w 0x9c62918a7a8463 0xdec46288d508a2 0xd3420e841b0716 0xdec1f84275809a)))) (q (q (q (w 0xd34026841d0716 0x148c13b89f2854f 0xdec20d8275054e 0xd34026841d0716) (w 0x9d63ff825a809b 0x30213bc09b140d 0x92455e42a7933a 0xd3633283fa8693)) (q (w 0xdce37680c70e1d 0x208a1c0c04d10a5 0x1f8a1ddc57f0aee 0x15e441043d99986) (w 0x35c36943f18aee 0x100e06b86dc87f7 0x294a23fc2291511 0x1343464483809a))) (q (q (w 0x15be1728782895f 0x1b52201c4030fd5 0x90612086f701a2 0x15ce02680fb0b9d) (w 0x2e622e6c2c513c5 0x31ea2e7c9d91176 0x32ec3f645d3809a 0x17e62c187ba8bef)) (q (w 0x1352324c5830fc1 0x63c64b46518aba 0x199606586d28caf 0x230a33cc17d0471) (w 0x13441d468d86f2 0x15f42c188288d3f 0x1aa61be841c8d43 0x3372355c57d0fc5))))) (q (q (q (q (w 0x1ab60fd81f90362 0x15be3be856f0f19 0x2dd22fbc5f70fe5 0x7fc5c646e98afa) (w 0x1dca3a8c23b02e6 0x22f23abc80f01f6 0x1340e4475d809a 0x1d463a8823e8393)) (q (w 0x1fb241dcb350f59 0x215a41ec723019e 0x134516484d809a 0x29e401381b290a7) (w 0x215e4e787ba8367 0xcfa31cc04d0c71 0x13420a433f809a 0xe9e02683a6882b))) (q (q (w 0xd0a1d2c04d0749 0x1341a24343809a 0xd060268340868b 0xb421d5c04d0755) (w 0x13451542d1809a 0x217e0268a2890bb 0x18022f3c04d0bcd 0x1345564601809a)) (q (w 0x2156026885490eb 0x15d2279c04d09e5 0x13435c4575809a 0x21f6026887e8d73) (w 0x295235ac04d0d69 0x13444a487f809a 0x7c602681f09127 0x7a278c04d09e1)))) (q (q (q (w 0x1340a1401f809a 0x22560268b788287 0x2bfa431c04d10c5 0x13453e4897809a) (w 0x22ee0268bde9157 0x219a45ec04d1941 0x1345364867809a 0x1abe02686ae918b)) (q (w 0xcc2468c04d14d5 0x1342f64331809a 0x23560268c5e8bdb 0x121246fc04d18f9) (w 0x1341674485809a 0x22060268880859f 0x238a473c04d16a5 0x13405a48e3809a))) (q (q (w 0x2be02680ae816b 0x252a482c04d1515 0x13416c4917809a 0x246e0268c2285b3) (w 0x24ca267c04d099d 0x134664491d809a 0x234e02688d29263 0x299a432c04d10c9)) (q (w 0x1346664933809a 0x76026801c927b 0xcca35fc04d0d7d 0x1340234333809a) (w 0xabe02682ae808f 0xd4a1c4c04d0711 0x13401e4353809a 0x27a42a28872807b)))))) (q (q (q (q (q (w 0x21ce2a284d4809b 0x107420d89e9058a 0x29fc1a1493f9006 0x253e2be87d09297) (w 0x305440a865d067d 0x202e2be880a8cbb 0x17b24acc521127d 0x9e400a45ed810e)) (q (w 0x9e635987ee802b 0x8ea08bc1170839 0x8e2359cc731532 0x48c2cb80e30402) (w 0x5840af80f501f2 0x58611585ff0ba2 0x35c3928c790dc1 0x106c3f7495f819e))) (q (q (w 0x26c589496b92be 0x25fe1c086a692e7 0x227c46149878ab6 0x26364af87ef1006) (w 0x200c0658c010e49 0x2676370895f0fde 0xe043538b4f161d 0x173c3c78bab1032)) (q (w 0x9c04d87df00e6 0x32c44e280c30106 0x15f41de803b140e 0x267463c8725042a) (w 0x10722e7c98d104e 0x304061801b073e 0x1fbc2e787b90082 0x17d21cfc99d12be)))) (q (q (q (w 0x8b411c85cf8702 0x13640b9818f0eb2 0x1c945248215058a 0xe7c40f8bf9083a) (w 0x2634413857d133a 0x25ac4af87ef1006 0x25ae08b841a873f 0x10741f6829114c5)) (q (w 0x34437080c70e4a 0x257c3f7839f0e06 0x257c3f7841b1006 0x245e1168916873f) (w 0xd4a4afc12903e1 0xa24510498d8b06 0x8ec0868a98933b 0x27c1dc49bb847e))) (q (q (w 0x13bc56683aa8773 0x89e1ef82269383 0xe920b3cb3d02cd 0x214a4e2c6230c62) (w 0xc041d548538602 0x1ba4405804c939f 0xdec13888b70d42 0x13645b86a10716)) (q (w 0x197421184971039 0xc0440a899908be 0xb14355858509aa 0xd544ac84df13be) (w 0x27a41bd894f0716 0x22dc374880b0d42 0x106c45b404d809a 0x26a4259404d809a))))) (q (q (q (q (w 0xe2c60e804c8cbb 0x15f445b880b0d42 0x2aca026c8b7083a 0x161c3f646a18b12) (w 0x2d2c35046ab8b12 0x1da2405c1c70dd3 0x1fa43f587ef0bbe 0x177e2c487e50f36)) (q (w 0x3b435048b7803e 0x1a824a7c0ef01d2 0x1345e98565043a 0x105c48488c29353) (w 0x245463688cd0982 0x1306026852f0a4a 0x13dc484c5831049 0x24524e9c2f70602))) (q (q (w 0x150c56949d5883a 0x27ae2c487e893bf 0x1faa4f8c41d0d55 0x70457b49f38b12) (w 0x149c29085df116a 0x11ec57d41c18a6e 0x291451e84da8bbf 0x202e405804c93eb)) (q (w 0x27d426985490ac9 0x290c02481708a93 0x12fc0ca883f0a4e 0x202c2a484d5107f) (w 0x13426089f51372 0x2da22a4c9d50bbe 0x152420b88c3107e 0x27d446689b90bbe)))) (q (q (q (w 0x152602684c113aa 0x108c41fc5890fdd 0x27cc09489eb0916 0x16243b449f9916a) (w 0x17440ae80fb13fb 0x7c09489f90cde 0x1a844f989eb031a 0x157c57b8417116a)) (q (w 0x149c29185190aba 0x12fc25a84d30a96 0x14840b98571093e 0x26fc374455f809a) (w 0x2aba374c04d0ad2 0x15242af8b690b0a 0x26e44ea84c113ea 0x6943c6454993e2))) (q (q (w 0x22d408a88b68abf 0xe2c35541158ae2 0x160c40d48b798da 0x28162c18c269403) (w 0x177e48a85df1015 0x132405c6470a91 0x2454466880b121e 0x9c6260880b04e2)) (q (w 0x2c2a13ac58704e9 0x31b429185490982 0x130434c427184e2 0x245234cc2711016) (w 0x283634c8a098a46 0x2a7c0264a15952e 0x26fc5024a2198da 0x135423b8a210316))))))))) (q (q (q (q (q (q (q (q (w 0x292422882c309b2 0x1346368399119a 0x9c440585490982 0x9c650a8a0d0d32) (w 0xb0e3ed858d1971 0x9c634c852304e1 0x1794228c3750ad5 0x1343748523097a)) (q (w 0x245413886ab0b4a 0x14944fa44778836 0x177c23b854b09a6 0x12fc3508c690ace) (w 0x245435585a50dd2 0x11de02682710836 0x134c4dc81c10a95 0x7c26384b50ac2))) (q (q (w 0x31a42918571031e 0x1344fa81910d42 0x245435582710b4a 0x9c45b48aae84e3) (w 0x245435584770a46 0x96a138c9150a4a 0x253c02684bd0c8e 0x1aac23b8271065a)) (q (w 0x2454355827110e6 0x233435288c284e3 0xcb6026847704e2 0xcb413a88b70839) (w 0x11dc13883eb07de 0x16243d64271809a 0x127c314432d84e2 0x108c1328abf0d82)))) (q (q (q (w 0x181c17186d488ef 0xeac18d840d048e 0x6dc2d581e91732 0x63c0c5860f0d42) (w 0x4a4259801f0ce6 0x199c4b48c2d024e 0x112432c86530c6e 0x14dc026854d0ae2)) (q (w 0xa7c35584c7122a 0xb8e21b8423065a 0x2d9c206c3070755 0x12cc33886750b16) (w 0x199c61680db024e 0xa7c32c86530c6e 0xc1c0d489c08983 0x1526093865c89a7))) (q (q (w 0x18dc0f7856d1731 0x30b4337866d0b46 0xa7c2a684d30a92 0x250419184e88ad7) (w 0x30b417e86690cd6 0x2242c585490bae 0x9a426088330ad6 0x10dc171824304c2)) (q (w 0x1aac263804d0a9a 0x1a12171c423065a 0x25041d183910646 0x1f921c8c4890cd2) (w 0x22426943a38b12 0xeac1c883a48983 0x1664349860d05fa 0x112400882610982))))) (q (q (q (q (w 0x18dc41888330896 0x1224334866d0caa 0x117c2a3847b05c6 0xacc25e84d909aa) (w 0x108c23b83d106ea 0x1aac1aa804d0a9a 0xe8c48a8537129e 0x20fa171c32d053e)) (q (w 0x22e417182fd8a42 0x12ec20442e3922a 0x167c5e1440991ca 0x19a42e88655111a) (w 0x63400f89f90cde 0xcb435585710326 0x27ac41f842303c6 0x2ad20c9c17313e6))) (q (q (w 0x2406c8247060a 0x22340ae833f0d76 0x19a42e888db0caa 0x15c409489f90cde) (w 0x1aac26389150a6e 0x20fc21181e30746 0xcb44f5826513e6 0x10ae031842a860b)) (q (w 0x43c32d81270b65 0x113c35d848b01b2 0x189c43089bd0892 0x1a840db842b0686) (w 0x131c29b85270326 0x20fc21183a30d56 0xcb44f5826513e6 0xdfc1e88305003e)))) (q (q (q (w 0xd5413d8173122a 0x2da424f84bf0ae2 0xb8c2908409125a 0x1aac48a804d13e6) (w 0x226a0c9c9eb129e 0x245402681930a8a 0x151c4d441938d56 0x12d444d82e392c6)) (q (w 0xc163558915009a 0x1aac48a82e309a9 0x22e455f82fc85c7 0xf44196891506aa) (w 0x196c09285b286ff 0x1aec24580d9021e 0x21844de8449089e 0x2eb401188f688ef))) (q (q (w 0x11dc313834300c6 0x16aa23bc571003e 0x48430281f7032e 0x25a435d848b0cb6) (w 0x189c3118861137a 0x6dc23b842b0686 0x131c29b83550a9a 0xf4413283a30d56)) (q (w 0x108c026827b065a 0x27cc48a8521107e 0x11de01589908857 0x2bac2b0842b15ee) (w 0xdd424f85270a42 0x245402686ab097a 0xdfc2048251129e 0xb8c24f84bd06ea)))))) (q (q (q (q (q (w 0x64c45a830513e6 0x1aac48a804d13d6 0x64e48a8523129e 0xb8e0c989e91401) (w 0x204a182c93f1211 0xdfe0c9858313d2 0x102627b89b71655 0x160c38280690eed)) (q (w 0x130654b81928857 0xe92269c3dd15d5 0x127c3188ae7077a 0x1b0455f83010c46) (w 0x24342698649053e 0xd5402689e506fe 0x280413885f90326 0x3a40768a0486ff))) (q (q (w 0xfbc0e544f781de 0x15262c187768a8b 0xa94315849103aa 0x192429880f30856) (w 0xa2448684d308ba 0x27945248431051e 0x15144d2837f04b6 0xd54026857109ee)) (q (w 0xa260c983050982 0x1b021bfc19313d2 0xc043fb83a51206 0x1f5c2c283bd053e) (w 0x1ec42f287c50ff6 0x134269837f087e 0xc14260835504e2 0xc160c9828906f6)))) (q (q (q (w 0xc141bfc3ef0975 0xc160c98289009a 0x10f42a388c31355 0xe2c02683051136) (w 0x204a144c1930512 0x106c0c943058b06 0x11762948288887b 0x1af4315863b13a5)) (q (w 0x14b42a4842b0686 0x194448686490ae2 0x1174216830504ca 0x1924171890d053e) (w 0x1a341c685fd051e 0xef446183dd07de 0x25642fc84f7087a 0x9c4026828909be))) (q (q (w 0x286a144c19306aa 0x132171c61715ae 0xe1445b8275117e 0x64e0c9828918da) (w 0x9d613885870f6d 0x1072144c19313e1 0x64c4ea43058326 0xf42215c525070b)) (q (w 0xc040c9842b083a 0x150c32884168857 0xbf64ac82fc885b 0xe16144842b070a) (w 0x13448a89d10c91 0x2da4472442b8326 0x22e44a7843d946a 0xe142158305009a))))) (q (q (q (q (w 0x6d222ec28905ee 0x44c00f41b58056 0x15c401580250382 0x152c4cb81c18a4e) (w 0x12d42b0855d0a46 0x28d4472847908ba 0x10ac182894f1172 0x64c02682f7070a)) (q (w 0x2392182c289098e 0xa244a78a3514ba 0x24521c2c04d122a 0x1344a78289087a) (w 0x148c0e0854a8857 0xe1421585610aba 0x28d44728479132e 0xa242638193009a))) (q (q (w 0xc520e0c94f122a 0x245429082510a4a 0x1a840da8114862b 0xca42a581c70a4e) (w 0xc5412d85170a46 0x14dc4a784c70762 0x148425a84bd097e 0x45602689150326)) (q (w 0xee42b380710a95 0x64c12d88e50a2e 0x1345ae894f122a 0x13425f84bd062a) (w 0x6943414071822a 0x27f41e888b504ca 0xc3441f8ae50846 0xc3c35089eb0a4e)))) (q (q (q (w 0x11ec239825b11ca 0x27cc038845f08f2 0xa2425f84bd096a 0x1344a78915060a) (w 0x23944ef40718382 0x253c48a84791152 0xa2403884d5009a 0x45626a828880e3)) (q (w 0x45402685430ac5 0xa0c35d4115922a 0x1a3c55f82650c96 0xe94292839107a2) (w 0x19b432a86370756 0x153421184890cd2 0x14dc1d18289098e 0x2454290883f053e))) (q (q (w 0x312c02641b5809a 0x10440e789ac8383 0x25041d0844f09de 0x99435e886111b6) (w 0xe941e886350c66 0x108c08a83bd0a4a 0xc140e089f3053e 0x26644f588b90a6e)) (q (w 0x245417e84df1412 0x27ca08ac28900e2 0x45424f84b5036a 0x1c445c8a0913d6) (w 0x10741828289009a 0x11dc09f40718326 0x1c420b832c822b 0x77c00a413f8326))))))) (q (q (q (q (q (q (w 0x2da42ae854b0a4a 0x136c0c7818d0316 0x64c09f88c308f2 0x17e4196804d0f62) (w 0x56038827504e2 0x271c056894d0ef9 0x152c24f84bf0232 0x1ed423c842d16d2)) (q (w 0x15c43b18015003e 0x4ec461847909b6 0x17e44ac84df027e 0x9d43d88193065a) (w 0x9c403887b3009a 0x1c413885f90a4e 0x9c403885f90a46 0x1361c088a0802b))) (q (q (w 0xd12038c301074d 0x1a2c38c413f8602 0x152a0c9c0150f06 0x7a0dac47b16ae) (w 0x21c14a41c19096 0x1c4c41d868a838f 0x1eac51a83dd07d2 0x13bc17b89890602)) (q (w 0x1d744a08537034a 0x1d8c11583810bea 0x9c600a830b0a4e 0x20ec42e83390bcd) (w 0x28d41de83dd0f5a 0x139418087ab0132 0x149c3b1822b05ee 0x14dc4c487b9002a)))) (q (q (q (w 0x13213ac5250616 0x11e441d8289919e 0x1ec400a88e507ba 0xc2c29387630456) (w 0xa5404f85fa852b 0x199c3ae89410132 0x1d8c11580150d72 0x1ee4138877d0a4e)) (q (w 0x1bc214ac5250616 0x152c0ef823b018e 0x87c056871308f6 0x159c57281ff043a) (w 0x8740da80ac83bf 0x20c0fc8c550ac2 0x1eac0ef83bd10a6 0x9d42778197052a))) (q (q (w 0x17d43ae894109f2 0x149c3b1822b0702 0x1ee4138877d002a 0x2b618585371312) (w 0x225c18082950f55 0x8ac29b8989015a 0x1ee400a85270ec6 0x14843dc84230616)) (q (w 0x2b6291830b0f66 0xc2c0568c4b0f69 0x98c22440ad936a 0x77e53f8344836b) (w 0x132131c97f0aad 0x2d4435c427182fa 0xa5600a869e84eb 0x165217ecaa50ae9))))) (q (q (q (q (w 0x5a40828453158e 0x1c52082c1391902 0x9dc02e43058816 0xc3e4fd86b4861b) (w 0xc3436880d70f81 0xca6637841a862b 0x32c3798bf90e29 0xc34368831501a2)) (q (w 0xca420e430d8f8a 0x11464a43158146 0x1f0463c80c10da2 0x24402e4315862a) (w 0xf0c20a4315862a 0xcb6322887c8653 0x98a1c2c9bd0d69 0xbf2131c4a10af2))) (q (q (w 0x4240b4439183fe 0x15401989508747 0x540be88e28763 0xec61d887490eca) (w 0x25c21dcc01511c5 0x1d943a4830d120a 0xc3402643b18762 0x102e2c3827087a3)) (q (w 0x3082208c0150701 0x139c1d5441780c6 0x752215c29f185a 0x1b443ae85e1082e) (w 0xc342fa823f030e 0x1d941d8801517fa 0x10b65fe80150702 0x1c543e883d30461)))) (q (q (q (w 0xc340ff823a8463 0x10f600a8bfd0bea 0x13222ec5371115 0x2bdc090848b099a) (w 0x2ff435a89bd061a 0x291a239c01500aa 0x11ca23bc0eb0a32 0x131c240847708ba)) (q (w 0x8344b7445d8a42 0x6140c0836906da 0x1f3c0e482af0476 0xc343cb87310f86) (w 0x11ce5fe80150eca 0x11ca175c2eb1155 0x10f621e85f508ba 0x18c048803f0175))) (q (q (w 0x60410b81b90bce 0x1bcc45d823b030a 0x1f0c21e8715062a 0x78c3b2830d0e62) (w 0x2ff400a80550762 0x2ee4d9854d0bea 0x61417582ef0d65 0xc5437988bb1376)) (q (w 0x1f0c05d87d10462 0x1d9418687970e62 0x2ff400a842d098e 0x2ee35385f50902) (w 0x1541868a370609 0x1f442fa8bfd0762 0x78c42386d083c7 0x17d45fe8015061a)))))) (q (q (q (q (q (w 0x17d4186884683c7 0x3082118c01517fa 0x1b4446383b100f2 0x2ec3e081e30462) (w 0x2ee5fe80150702 0x1541d889b5154d 0x2ec3e4842d01e6 0x5cc0e4876483c7)) (q (w 0x10b4079813902d2 0x2ec3e481e30f9e 0x2ee02a830d0762 0x5a63b2830d0391) (w 0x14d20f1c139134d 0x325c46142318a6e 0x221c22a84da85d7 0x5a40b980bb0f96))) (q (q (w 0xbac5428352860b 0xd4e0888aba862b 0x138c3018aef14e1 0x159424f848b05b6) (w 0x219429e836909f2 0xc543e082df06a6 0x1e5c39887c3036e 0x110c0b987cb0f8a)) (q (w 0x26f42ba84910d2e 0x8ec0a281ff0d6a 0x165418683810bea 0x1d44090813118a2) (w 0xc143d483810bea 0x1f243e68765061a 0x15405d87cb03c6 0x2ff400a816902e6)))) (q (q (q (w 0x1d440908942860b 0xe0435a85f5137a 0x2ff418287c70846 0xc3400a816902e6) (w 0x1f2c0f187c90f9a 0x135a0b4c0550176 0x122c24f8bd3075e 0xc343a881210262)) (q (w 0x26f41c085f500aa 0x1f2c00a8bfd0d6a 0xe042fa8ad90176 0x1f2418687c70846) (w 0x1f3c2918bfd002a 0x1543e681e302d2 0x25c20b4c0bb0f96 0x5cc0e441e38886))) (q (q (w 0x21a2182c765061a 0x117c18acbfd0702 0x30ac18284db075f 0x2ec3e581e30aee) (w 0x8c40f1c1690fa2 0xec60b983d08463 0x2ec3e589750745 0x12a40d3895a8747)) (q (w 0x122c275801101ee 0x250422481b70896 0x117c2ca8861137a 0x25d421186b50eba) (w 0x4e409887c909b6 0x2ff41d883a30242 0x1e5c39887c3002a 0x1f2c02a87cd0eca))))) (q (q (q (q (w 0x1f1c0b487d10176 0x4611887cf03c6 0x1f242118c7f0d69 0x1541d181210272) (w 0x543e380bb0f96 0x1f4427d87cf17fa 0x3dc0b9804c81ef 0x78c008801517fa)) (q (w 0x463e6830d02d2 0x2be207bc3050f9d 0x3dc5c681c31706 0x1f2c4cc81050a46) (w 0x4421881390176 0x117c422401180aa 0x13543e780f782e6 0x3dc26a410589b2))) (q (q (w 0x146408240f789b2 0x545dd830d0b2a 0x1f2c25a856509f2 0x1542ca821b0176) (w 0x1f2c14e8430820b 0xeba098c9990176 0xec426d4169802a 0x1f3c61581690387)) (q (w 0x2ec3e580111776 0x266429180150262 0x4d408e81048263 0x1544d389e11136) (w 0x4409880bb0f96 0x4766158314820b 0xf4209ac13d00a9 0x7420b4c0111776)))) (q (q (q (w 0x180c15d88c509c6 0xf442ba8491163a 0x1134225831704c2 0x165407d825b036e) (w 0x1f3c23d891108f2 0x1cc43e1845f023a 0x1f2c3e287650f2e 0x1ad443087cd0176)) (q (w 0x1f4400887491776 0x2eec082830d0512 0x1f2c25c87a90022 0x126424f8b6b0176) (w 0x1222082c131026a 0xef414f869509c2 0x146c60185670f7e 0x165412d83150436))) (q (q (w 0x244462884750f9e 0x12f425f8bb10f8e 0x136c26c845f093e 0x1f143b280550762) (w 0x1f243e680bb0f96 0x41435a89bd10c2 0x443a487a91776 0x2ec448887ce8263)) (q (w 0x2ec3b2845f023a 0x1ad443087490f9a 0x5a2008c0111776 0x4c400884db02e6) (w 0x2ec3e581050f92 0x1022008c0150616 0x39c0d886ad0626 0x41614f830e81cf)))))))) (q (q (q (q (q (q (q (w 0x39c64081371719 0x1f142b38565096a 0x144c3e28c3481cf 0x320426c85151902) (w 0x4407385150b2a 0x148405d87cb00aa 0x5417e40e78022 0xc34098c1ff023b)) (q (w 0x39e073813597fa 0xa2207bc30d01ed 0x3dc25e825b08fa 0x13e428885130f9e) (w 0x2ec3e587c5061a 0x5a65fe80150022 0x1f1412d847d0385 0x70e2b28567058a))) (q (q (w 0x5cc0e88c51142d 0x65c2ba81c90922 0x14dc0e183270812 0x159425a8567061a) (w 0xe4426f89790e92 0x2ec3e58011002a 0x5a45fe830d0eca 0x3152073c0e70b2a)) (q (w 0x4407381b10136 0x26c0fc40e780aa 0x13e407b87ce82d3 0x87425f8a95177a) (w 0x4405d87cb01ce 0x465fe801500aa 0x5418685cf146d 0x1c545fe80110fa2)))) (q (q (q (w 0x4d402a81f90122 0x28dc5b887148177 0x179c03183810bea 0x1d9418680bb032e) (w 0x15400887d1002a 0xa7c1d5401197fa 0x1d8c3b880558602 0x1d7a05dc7750ece)) (q (w 0x126a073c229115e 0xb8453040f78242 0x6c600a885c826b 0x4dc5a385290225) (w 0x44c22d81708387 0xb5c16a802b0092 0x12bc05d41e38092 0x14bc4cd80150022))) (q (q (w 0x5c408984590a52 0x304041809d004e 0x2ee0f1875f0452 0x2ee05d809b0385) (w 0x5c606582050529 0x21f205dc0430175 0x21f20f1c2651296 0x8c653f821b802a)) (q (w 0x1d72130c1870905 0x32c43644289802a 0xc161038986853b 0x2712171c29f05c5) (w 0x123a187c3a10602 0x4f44b24313870a 0x1584261431592e6 0x54189431782aa))))) (q (q (q (q (w 0x1ae21c2c129064f 0xe8e4b48391802a 0x7c2167c015059d 0x5f40ae43af834a) (w 0xf462d08ab88763 0x10b655c88d908fd 0x91412484890f3d 0x155c191850a8863)) (q (w 0xe043538207060a 0x113647e89e0887b 0x9ba22ac1731935 0x2a42137c387071a) (w 0x4f45c54387843e 0x11660c580f0871b 0x1ed43d980950f51 0x1fa222dc7ab0f72))) (q (q (w 0xd84361445d9256 0x2174602834088e7 0x4fa23ac75d11b6 0x8b443e413f84ca) (w 0x17dc5bb4477802a 0x11da23dc0150fda 0x5f4411447d9296 0x12e610a86c4895f)) (q (w 0x18e225ec1390931 0x1a41a144c18b02 0x135e0e688ae8987 0x136a014c0291159) (w 0xa44c9445788ae 0xa40e681e08053 0x784457874283c3 0x78611481cd0466)))) (q (q (q (w 0x23b4114809b0e85 0x2ea270c22d0e8e 0x76a0f0c4e103c2 0x142e04d84f7826e) (w 0x144627088f503c1 0x14443be88fb09c1 0x14443be850b0452 0x78611484e103c2)) (q (w 0x21b2081c10301e1 0x3ac5ca44e187ca 0x14461af84148a17 0x2a3a0a7c43f029d) (w 0xf940e5451384aa 0x11fe2be847e8a2f 0xca228dc23310f1 0x160400e43298af6))) (q (q (w 0x14d6114868a803b 0x9ca1d8c22d0761 0x23344f142738b06 0x15264a481e08a8f) (w 0x5c22a5c24f0b99 0x10d41a941718452 0xc16114830486a7 0x9ba216c57d0859)) (q (w 0x15ec499426f871e 0xc0e04d83028abb 0xaba2b0c22d0475 0xeec48d42af8b12) (w 0xe2606783888777 0x722b5c0150479 0x15fc267401d8a6e 0x15b61198572899f)))))) (q (q (q (q (q (w 0xc122a5c2570a95 0x28460943058afa 0xeee29b83ba8ae7 0x13021c4c5890711) (w 0x5d41a9457986be 0x15f62998cc08af7 0x1e0a2bfc5f110b9 0x12fc57145819722)) (q (w 0x1fc441b853c8b07 0x1e4a2c3c9130fda 0x162648f870f042a 0x11622d0c69d06a5) (w 0x99419f4459831a 0x125c0a7849c8b4b 0x25e1568096829f 0x1bf224bcc310f6d))) (q (q (w 0x16941a0876f00d2 0x1c6406586d48b9b 0x20ac34f408b8116 0x177e54084148b9f) (w 0x27b22f8c0630bcd 0xc0444944f589ea 0x17ee1328c488bf3 0x18161f9871d1185)) (q (w 0x1ed2307c2050e25 0x5ec0b846178252 0x18ce09480b48c53 0x8ea31ac18d1935) (w 0x186435a423b802a 0x205c04a880e8c73 0x18ee3e5881f0fba 0xc044298acb04e9)))) (q (q (q (w 0x192641a84488c8f 0x33c38288c10fe1 0x1b8a325c807018e 0x318a328c7f101ae) (w 0xaf4244465380d6 0xfd447f42b5856a 0xe042fa85f2857b 0x1b9c06786f687eb)) (q (w 0x196e06387188cb3 0x19763c584230f11 0x146a334cbbf0ee1 0x267412d466b8252) (w 0x542ba44a7894e 0x18740138c4c8cdb 0x1a0e30d82d08cdf 0x6564f0844d0329))) (q (q (w 0x1d7424386550b3d 0x99431c82d10ada 0x219419d81d48c73 0x2d3219dc5750922) (w 0x26f41ff468589f6 0x1fac22e8b3687ff 0x30cc3e1468b8fda 0x10e421987d51002)) (q (w 0x1b6c04a86dc8d33 0x132352c6d30d43 0x29fc1a046ab9056 0x1ace5f588d68d5b) (w 0x107420d82c71491 0x120c2668304858f 0x215418f8554899b 0x8e454c860d0a0a))))) (q (q (q (q (w 0x11ac1c086a70bea 0xc7e1c0867b09a2 0xe0611c84cb0aad 0x241a268c1870db9) (w 0x16743ad45558092 0x17bc3ad459d8e16 0x1af61168b7a8d77 0x1b0e115853101cd)) (q (w 0x182374cb711121 0x2c1c5938b8f0032 0x8b4448874d0122 0x18613284008033) (w 0x297c0fe81d902cd 0x153402181370136 0x8ac05d88fb1952 0x766293879082cf))) (q (q (w 0x1e3c200c52d1111 0x105431f88dd0d82 0xe746548cc506e6 0x1b0c3c4805d0ae2) (w 0x14cc1148ca703c2 0x15f22b8c1671112 0x2224654839d0a9a 0x59c11485710f06)) (q (w 0x15c60b388890a4e 0x14cc02e81f503b1 0x10044e682290f1e 0x1c3c2c4857100e6) (w 0x8a465481671112 0x149c3ad41678a9a 0x2e3c3a4808303ea 0x1d64493870b0a66)))) (q (q (q (w 0x8b40e0854d0a5a 0x2f942ce41d982ce 0x7640e0822b0a4e 0x7020ecc167045a) (w 0x7640fac22d0d7a 0x14cc3a441d982ce 0x62200c22d0382 0x59c0e083bd0786)) (q (w 0x1aea00cc1d9045a 0x1d5435b81ff0a4e 0x184311829f11d2 0x9940e08063068a) (w 0xc040f0822d0ea6 0x22440ec81f50802 0x1ba400c86c302ce 0x1cda00cc16703b2))) (q (q (w 0x18606d80df185a 0x138c0b3c6930879 0x8bc2458895109e 0x168c46a89bd0942) (w 0x8a410382630aea 0x8a4427816683b3 0x7d611483f482cf 0x48409a88f10f75)) (q (w 0x5f40ec884f003e 0x1e9439e81f502e6 0xc8c26383f1100a 0xc14114820704c6) (w 0x4d63c8881b0942 0x6640e98ac30661 0xfc42ba8491026a 0x1e441038229098e))))))) (q (q (q (q (w 0x7661b38548826b 0x7f411681370eb1 0x1c0a09bc2290f1e 0x18c039882503b2) (w 0x204402180c50a4e 0x1dd429987cd0a62 0x766116822b0eb2 0xfc6114809b0f1d)) (q (w 0x26c09b41d983b2 0x5b209bc2290f1e 0x10c22c8a5f03e6 0x8a43c78803035e) (w 0x76440f83f1026e 0x8b43ac41379756 0x5b62ba8137826e 0x7520d7c89f07b5))) (q (q (w 0x4dc13841d992a6 0x7ce06a80150eb2 0xcb600a81370659 0x51419182850b41) (w 0x13442a8865037a 0xcb420a82bb05fa 0x5409b87a30e76 0x1c0c0f9836f01aa)) (q (w 0xcb607d872a83e7 0x148c4bc87751022 0x4dc0b684910a4e 0x209438180150eb2) (w 0x5dc02641f383e6 0xf6e2ff816c86df 0x5cc0f9896b0fdd 0xe7c138804d103e)))) (w 0x7ce09b80150eb2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,19949415999091713996111878),(8,14362787926),(10,129),(12,8389353535),(14,126456119107681),(15,11677450286),(16,109412029908202684592807978),(20,1695919),(22,113809990754440),(30,9150620989089882570849),(35,9150666050926625685601),(38,70372905320480),(42,104576326629737570555781146),(46,14362820694),(48,1630431714076123171),(56,12765664863547799822362),(58,118209245290641),(59,203417369329699),(64,972878684850552855),(69,123155772473377),(74,111829881547431942942285874),(75,1026941125456887965),(76,9335142492817742848157),(86,1139547611097399374),(87,188022327369750),(89,6369256027706776000641441565368346),(90,576493741612023834),(91,123616539322239865447612450),(92,9298280541963685626060),(93,12215246902),(105,1135039612953657449),(113,14905419600110310195234),(115,12214329398),(123,129758144315435),(127,10846928735012546469894),(128,10847144907794660253719),(129,8412539555311223431340),(130,38689611206323248063561770),(131,1040432130981970062),(137,1035927981598785678),(138,73148646149317538956542123),(139,132506252452016),(142,4161241120),(143,132506990387373),(149,1342104577880981547),(150,1342130966160048171),(151,1342130966965354539),(152,12684083232),(154,74962034730071763123576887),(155,16241279039),(157,76473487400253688838365405),(159,103367400792108542871592982),(161,846849518089030855946956030024),(165,1026919682966642856),(167,1058470170803470504),(169,9335151511563211866289),(176,589390329183402363656569190938310137233422),(179,174245343485126069527058789792326628024354),(180,12617998514),(182,237510752993394),(184,32438814482449),(188,13577348635934796931113),(196,2271877479334687806636249575604240),(201,96722330548270654896455712),(202,9335137998011524022416),(213,11289668611578937106450),(214,2312442300355490579888528234397714),(215,125359426855065),(216,436899747295903776),(217,133603280773303),(218,13208337187768711700553),(223,15532680960609123450900),(224,12215238702),(225,842273197621723278),(226,139102986346675),(227,94904624852840719457837085),(228,66524144861216),(229,9335169527061703000269),(236,1396193953971626022),(237,842273747041992855),(239,1932092074401251350),(240,639039),(241,38689426653311919024750614),(245,1414163272303001642),(246,1414163272303001626),(247,1414163272302936090),(248,576493191252230170),(249,133052585148530),(250,70377133269040),(267,2515266397298923014271456770277404),(268,1925349),(269,3506238),(275,76170628665970734161887404),(279,11585118260682304167978),(280,2809918),(283,1693419988130340967),(285,175926021685280),(288,123155504037921),(294,14794739153262386675778),(304,563012079787966481),(305,4612208498113751007292),(307,16617195862012337906097615703833329682),(310,1396146124410445865),(311,76473487373228242582053017),(313,11806461176816637050897),(314,4722888963653842223154),(315,1532049),(316,1089994268951576690),(324,3440702),(329,96218677100583),(330,34088887386144),(332,2028466291749516073564784185065478),(334,120408737497104),(336,1486237360290627659),(337,129207784661199),(338,12618090910408166268950),(339,15772434586),(343,4464621025927824392224),(346,199018786078797),(347,1630361895557636173),(350,1139544310683238557),(351,114852565094406983399596124),(353,52176945458194211648724393209652174875),(355,125359426314381),(358,139104396075057),(359,481918149437308975),(360,1504245711217672206),(364,4722884429816101527578),(369,371416772350995155627658633295),(373,76473450461725696653500592),(380,15975555966604409176111),(382,70372905418784),(385,1089991518964900023),(386,68726725247035),(388,1247046469598402444111371694857565554346160134192789567782743683227720),(389,207),(390,14362001441),(391,34760011924706101771714630),(392,113811198918825),(393,4722848421910810181674),(394,1090000314990772378),(395,130307833176253),(399,1427417853996285966247357308516074821542805538),(400,931043344366755122988932988980),(403,481939041164967978),(404,12987070831177367224352),(405,307042983687456028022492430370),(406,93695551441260201340428313),(407,139104932888801),(408,576493741612089370),(409,846824135369716858559388114966),(411,76473708761182573084483798),(413,316949223900415312442702618662),(415,1540279456911474758),(416,1540279456911474710),(417,1540279456911376406),(418,1540278906820018198),(420,3911169165216524156934),(421,37783396492987538264555549),(422,85772108693537),(423,1085497268139040913),(424,11585073225236054728730),(425,277330306866150144393750085666),(437,1117024662808625249),(439,576494840318337056),(441,837755302798901281),(442,1121521666105204940),(443,1026940026482163865),(447,9335174030110500790477),(448,7708107969703015840642138135576636),(450,3948044625223417815087),(451,139100771729565),(452,6510043165),(454,15772123323),(456,3407934),(457,1117015867454570701),(459,1117015867454570648),(461,1026944424931352718),(463,16241279009),(464,12618090910408166268998),(465,3039294),(466,1558296054712647754),(467,1558296054712647706),(468,1080992567254663265),(469,1558295504352788506),(470,8486430074260350001227),(471,4722884429266077171738),(472,1360149213027319846),(473,130306826453197),(474,990912328638873743),(476,463901001410535438),(477,76171255940843675956478014),(486,123314123386407213708361757),(487,122408351372412926619615298),(488,1544797898066550806),(491,2515266406971510306941989988876316),(492,9298140883638609731611),(493,176487857651826),(496,1026944424662507673),(497,1026942225773822109),(499,1121521666105114777),(502,1026944424931295389),(509,981863890114265121),(510,58491143595836943550005854831098126368),(511,1052357241145241328294950420550),(513,1053965467771551777),(514,93700606493217123155705906),(516,74962403921718345767469234),(517,62126568103968),(518,12765664862996902658067),(520,3383358),(523,11745239063),(530,194620672491619),(531,194621209362531),(532,194621209395299),(533,7343088965789655503642497999257626),(534,4612203964823819780118),(535,13208765035231608365154),(536,199027308986435),(550,139104396075177),(552,9187514501980541804748),(554,9335137998015349202993),(555,1085476923818508455),(557,7505090787060779112545627602010162),(558,8634112177563386011744),(564,136904500322461),(567,13282160193960348811304),(568,13282196226605859799080),(569,5608458770086332391440),(570,4442229027421021012352150330933270),(571,3506223),(573,911200040096166724809433808943),(574,396364600662417430),(575,175930249535520),(577,68723436552224),(578,63145347830456800377835441619514777626),(582,626472622171585122909514571991),(584,3547447),(585,1843289),(586,118209782341786),(587,8855473096552094556231),(595,8670996655769617293516),(597,37783396492985339241529376),(599,1135039055814598703),(600,127007486197961),(601,13429788193594314162220),(604,702640715096104976),(605,9335174030110165246157),(606,1062978719843836079),(608,4464634536726975152160),(609,12617969311017995788313),(610,76171182131347190535807180),(614,563012082002780192),(615,544997684231733310),(616,1053921485226065969),(617,9335142496116613497044),(619,12549873719),(622,136904500322523),(624,9335142492817743012045),(632,7708172398800220013494626989596701),(633,563016481660272702),(634,125359426822301),(635,842273747377537175),(645,9335142475223409205418),(646,13724936101522781667380),(647,13724936103172250435636),(648,106390195037559124419862560),(649,9335147007963584798933),(651,9335169527061702992077),(653,11142297321521979711530),(654,9335169527061702738093),(655,1058470169796862106),(666,1441222253462421533),(674,9335169527061703041229),(675,1117025214578606280),(676,36574175471422336863297558),(677,1117025214175879373),(680,1925327),(682,127008023109807),(686,4612122915973915475997),(687,8855274888140710928435),(688,1441222253529653280),(693,1441185969645944864),(694,4722830383870988599310),(695,1080987069697179706),(697,1089991520709730447),(698,28992077886),(700,4464634536726975143968),(701,277330306866150144393750110242),(703,5111677298569826727285816451121184),(704,1008908581313396769),(705,139104395952301),(706,136905372827879),(707,113648177709826071799431264),(708,138550948626493),(709,1751936541212688390),(710,11585037196439035723823),(711,1769950939722170374),(712,12550815914),(713,14315123789751604543522),(714,963869287847886934),(715,1823994135250616326),(716,1842008533760098310),(717,15089887040847405711394),(719,108202661326189092844003375),(721,3547451),(722,12618036865563303231567),(724,3186967),(725,921139219441970303187357696050),(726,3186971),(727,1080977172749623354),(728,136349978918928),(729,14499591230488700059682),(730,14794739135668052885538),(731,15385107008019447037972),(732,14499591248083033849922),(733,1433754),(734,10884029392041627942946),(737,3186987),(740,14020538874663015440444),(741,1121528813870096557),(742,846820506821127387566534443087),(743,72541969292404120653103136),(744,3547439),(745,27717009467),(746,3219763),(747,14315123807345938333762),(748,3187043),(749,3187015),(750,3383607),(751,67797767510161627584789409332214644768),(752,3449143),(753,96768767647783),(754,16980418780),(755,576494840855281686),(756,4612122917624927993888),(757,60487216347533177735584826015986638892),(758,27808651491857247890653213),(759,14020088512500852293692),(760,680113916638322738),(761,175930249535536),(763,9298240005718076661856),(764,316949224343263281998092230681),(765,886401642377635721902182555727),(766,1139543212648243401),(767,3547457),(768,4722758330125778305049),(769,14942313105852063088706),(770,1139534415615557660),(771,14647165200672710262850),(772,13318999609771288756258),(773,12282175630),(774,15052993570294320398402),(775,927827290380279867),(777,4125806661722910743014263376384913609589063714),(778,3187019),(779,8634004010904221769771),(780,3481935),(781,3514703),(782,11745312913),(784,1843293),(786,13208413754460270772294),(788,32438747373585),(791,76473450484245344258850973),(792,3416411),(793,4722848401019082498074),(794,9335137998015349252265),(795,3514715),(796,2596413379568870830008062401961998),(797,7505090788874315469965556129333298),(798,7600743172038122463310),(800,13208413748962376736809),(801,1080947483117223969),(802,3514721),(803,3813556033751113162182670510907454),(804,59485062437019639940397353020015870024),(805,1139547053219913757),(808,1117015862554853409),(809,93694961032858202682998803),(810,3449191),(811,1085494517279613073),(812,1008892088638775320),(813,1008892084880678937),(814,8634112156672665083962),(815,122408203798455938494070850),(818,981863889644036125),(819,3416427),(820,8634112154473641828406),(821,91277847448039477437923375),(822,3539006),(823,16174669969),(828,11806492730052984668207),(830,120960977182803),(831,1228815),(832,4237577169922119083631047376055497164075794466),(833,1932087675817869326),(834,916113412467674390415538610231),(837,7342856270845887814182767992504394),(838,9335079445721964552407),(842,38689574245281106435366974),(844,1666464917665529957),(845,1612345298024734790),(846,2454431560583041301546289728946210),(847,576494841190809632),(848,7505070978808051422927532427984912),(849,117659959247000),(850,7505070978810781671668024774901776),(852,15101255833),(853,8855220860889174884384),(854,1932092624492707862),(855,12483674158),(856,810743601982406719),(857,554661820739554943554105606176),(858,28455206974),(859,129205234262173),(860,27918336062),(863,70371898556433),(864,103367400792108542938767439),(867,113809789468817),(917,11437373172956054994969),(935,13892763793),(939,8855473083357954695207),(942,28186771518),(959,8265105217604838694970),(1046,1117005965339533409),(1047,1117024664017289336),(1048,196819561537603),(1049,196819561537571),(1051,9150621011627119288416),(1052,102816619552921),(1054,1080987066341130273),(1056,3449209),(1057,4464621029226359152672),(1060,487304290122605574901487157182466651111458),(1061,12215238719),(1062,5030631855189759344536764891512864),(1063,15089945614031377539106),(1064,316947410474810426097557692478),(1065,38689869393186286123597850),(1066,576527280542253118),(1067,9298276038911934242894),(1068,16980074653),(1069,3383611),(1071,563016481593032766),(1072,3481959),(1073,38689869460746876463071270),(1074,576527279736946750),(1075,4464634545523806371902),(1077,1058466873409683663),(1079,15503909071),(1080,1695899),(1082,38690238436154151035953181),(1083,1058448728514674830),(1085,175929444130848),(1087,35063091961364546388115530),(1088,38689869460746876731506730),(1089,1080949679992578107),(1090,13892698183),(1094,11142315338119512449038),(1095,284758551638698843234070356047),(1096,12483674175),(1097,38690090862199362336251929),(1098,68723436568618),(1099,4722888963654916128830),(1100,2629947),(1101,139104396075240),(1102,16980386011),(1103,15101141145),(1105,16711950489),(1106,14429659278),(1107,14429667481),(1110,13892968602),(1112,11806492700915725107232),(1113,4612208486565859000352),(1118,576493191117930525),(1120,139103523578009),(1121,1139536065151606984),(1122,4722929496601989447742),(1124,1090003058870198289),(1125,3481903),(1126,1974501),(1128,4612231017210392854588),(1129,58491143595840572172175143684769849376),(1133,3449175),(1134,3383639),(1135,4612194984015730008106),(1136,2292159902540046336915620455915554),(1138,1139536064883155144),(1139,4722645732437975711782),(1140,3416445),(1141,113811198787734),(1143,102816551649334),(1145,1135006073687965820),(1147,120409073827982),(1148,11745312918),(1149,12550791318),(1152,1135020364117450849),(1154,544997681010171936),(1157,1896072624640409638),(1159,139103523578056),(1163,62126433886240),(1164,150),(1166,5111781311527983705351631355232316),(1168,8929215044004330766538),(1169,1035930179346415677),(1170,1089973374874959933),(1172,13208413754460270542886),(1175,3481969),(1176,846820508149126327687409426454),(1178,129206173802669),(1179,1139543212648308937),(1180,1794190),(1181,16174678121),(1182,188030850195478),(1184,3449203),(1186,132502963200105),(1187,1400986),(1193,1163287),(1194,11843327642267988451354),(1195,76473450448206100000374941),(1198,2170465435547780508135207559380998),(1199,4722848400468722704410),(1200,1441220607819079721),(1203,1089973926376063130),(1204,3416435),(1205,16175079600),(1206,16175169585),(1209,15772115122),(1211,104576695564622343550132250),(1213,9298140877039728304144),(1214,7651115062),(1216,1794255),(1217,14698127502),(1218,13651153631026661179442),(1221,1261591),(1222,9335043359741414195232),(1223,1089991520709853338),(1226,13208332681418425950255),(1228,16242229475),(1229,15772434587),(1231,1117027414004408500),(1232,131955220938849),(1233,1751958533056069675),(1234,9335137998015148269772),(1235,1139543212648317098),(1237,1139544862318485724),(1239,16710811702),(1240,13651108582383788974135),(1243,1859767),(1244,1695915),(1246,3481963),(1249,96218408771726),(1252,1139543211641249949),(1253,1135030815786868892),(1254,1228827),(1255,12765664862997775466522),(1259,131951059410991),(1260,14020088508102268911676),(1261,123709823819987),(1262,1135039612953886923),(1264,139104396075184),(1266,1026944424662982860),(1267,851282596235452572),(1268,1121521666642092236),(1271,16174129201),(1275,15772016806),(1279,16711950551),(1281,247607957310063223078939590662),(1283,1261713),(1285,1080983767000760399),(1287,8043708243427744768027),(1288,139104060383445),(1289,57128644878783260614418486),(1292,1693423836756484184),(1293,284757342233196325944452268058),(1294,8486484121854260568154),(1295,8486186851289478258712),(1299,8412701705241055789210),(1303,15101288653),(1304,4612122917624525439038),(1305,2028466290842674116885172300431366),(1306,14765744338),(1307,1441220604396306461),(1308,120409141239986),(1309,2535548817784198423396314847182882),(1311,222108463186019),(1312,13356005721448725102666),(1314,136905372786864),(1316,1026944424662892697),(1318,8265123242997524987979),(1319,15369371760),(1320,8633913996085943459883),(1325,16175169641),(1327,103366643802266),(1329,10537279624),(1332,927841586380546102),(1336,170427993702438),(1337,8486511180284925698087),(1338,13892796566),(1339,13893189777),(1341,1035945575932575944),(1343,3514711),(1345,1695815),(1347,9335151511563212128460),(1350,15839617250),(1353,1139536064882999453),(1355,1843413),(1356,15089999657227509891106),(1357,8892393559566422884384),(1358,132506654679185),(1360,13893157009),(1364,108202698242195238399959087),(1365,1396179110363324454),(1371,277331515939597768003812868140),(1372,1396179110363324438),(1377,221207),(1378,1008919578443644982),(1380,1139543212648267957),(1383,13892796561),(1389,1085496717980950733),(1390,1693419987324903511),(1391,1666456664415027250),(1393,1139543212715376813),(1395,9335169527061367455961),(1397,1089992070801309908),(1398,37783175050993312379519038),(1400,11142527033691016134703),(1401,1080987069697146934),(1402,10537320593),(1404,1058448728716075162),(1406,30225285546890752019488808),(1408,1121521666642108633),(1409,13892722759),(1410,1612416766616059942),(1412,139104396075113),(1413,1035947225669820618),(1415,114852675792881974466011165),(1416,1080977172481187894),(1418,11806479223652149010464),(1419,14315123789751940145186),(1420,1639378441600868396),(1421,1441222253462593568),(1422,14905419600110645796898),(1423,819754099772031030),(1424,13651153631026661310546),(1426,120958493655094),(1430,8707908137971828523062),(1431,1035941725963935914),(1432,109411734719758510718410799),(1433,139104395583661),(1436,111829881506892948957519927),(1437,1135011021960085660),(1440,594245071879327059109264850984),(1441,131956429406352),(1442,27586958531725566733702461551460960173513735553030),(1443,1089973926376104090),(1445,139104395698349),(1450,1035926881885814886),(1452,1532079),(1454,139102919409821),(1456,128108541427911),(1458,1286286),(1459,122407096840672632358789126),(1460,136905372827849),(1462,927843787484307514),(1463,1008892086827352125),(1465,1080990368231374945),(1470,19949416053143706691321862),(1471,11812593834),(1474,837748702038319162),(1475,927843787484176442),(1476,8633913946059842347066),(1479,12282183833),(1481,13577348635934797389872),(1483,1089984367172526097),(1484,12765628834750780792858),(1487,1080983771161567322),(1488,990912328639266973),(1489,1080977172750008378),(1490,1139543212648366256),(1491,139103523578071),(1494,120409141239978),(1496,108203104088588605979025455),(1498,9298248963432396005392),(1500,1540283),(1502,1139547611231781052),(1504,118759470399542),(1506,1139513522210095274),(1507,819754099772031039),(1509,15100256345),(1510,13577348635934797389871),(1511,1121528814205739184),(1512,931005871798895159291025457210),(1514,1139544862318485692),(1515,1441218404366417937),(1516,990912328639144093),(1517,886401642303803698614343491631),(1518,15053101674829869383732),(1520,9150639005135377129515),(1521,9150548933144977547322),(1522,783709904019308590),(1523,83568655515672),(1524,9150404799260976144438),(1526,1117015863091470423),(1528,1117015867252736089),(1529,7896134288640320413774),(1531,11812593830),(1532,125359426347161),(1535,15101288605),(1536,1026944424930943129),(1537,626472622208528145703354466485),(1539,13208386729564038815782),(1540,1135020365459718241),(1541,8855491099955487432747),(1542,990912328102002771),(1547,11812593819),(1548,1117005966950203505),(1551,9298276032309361516649),(1552,11745280145),(1554,9150639029324163661929),(1555,1116991675178483832),(1556,846818694760842776950768074774),(1558,13355924648408021327914),(1559,139104395591853),(1563,8412728729038313152669),(1565,76171477310752275358351477),(1566,124806650757288),(1567,9298167937122211668057),(1570,9150404784419448447030),(1571,9150548930945954291766),(1573,139104396075234),(1574,132502896590993),(1575,103367622207080622914215958),(1580,9150620988537844391975),(1581,247616118481759394950677676038),(1582,139103322177693),(1586,1441220607819079727),(1587,777516413555760094553181634604),(1589,11807051242930184871984),(1592,13892968598),(1594,1666447868389384290),(1595,1914089222441812010),(1596,1286289),(1601,9150422813660022513722),(1602,810742502202146832),(1604,126457730220207),(1605,129208052793519),(1607,125903745851471),(1608,9298212957725321977899),(1614,16980385949),(1615,810742502202245148),(1617,1695901),(1618,96768768688143),(1620,1433757),(1621,1286294),(1622,1286167),(1624,1794193),(1626,1441222252657115153),(1627,911198831170329092483483123760),(1630,123157584068704),(1631,1117016417008943256),(1632,76171477234211975232454808),(1634,8043618171438351753274),(1635,8486466127797655748697),(1639,8486484144393913065499),(1640,1053921485226065999),(1642,15975362285431414972430),(1643,74961665921321318558793817),(1644,9150666047630171045977),(1645,9150593984536695742522),(1647,1499289),(1648,12483747926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x209c10a8bf90e49 0x7cc40182fd1182 0x7ce1cf8015026e 0x6560ca8b4b0a39) (w 0x3043708045172d 0x1e3c392809118f2 0x7cc3f78207042a 0x5ec1ed823c84e3)) (q (w 0xbf211eccb10dc2 0xe7c00a813704e2 0x1c940e3878e84e3 0x5b463c85a304ee) (w 0x5ec4f086e11032 0x9c4413801502e6 0xe7c48b881f0fbe 0x5409b869f0eb2))) (q (q (w 0x1d6409b823d073e 0x7ea0e3c39f002a 0x21c40e381ff1372 0x22340198b64847b) (w 0x71c11e878f124a 0x540b685d11032 0x9dc492416d8eb2 0x9e211ec1c718f2)) (q (w 0x5b213bc23d03e6 0x1d6411e86e102f6 0x150c0ca416d84ee 0x5b4464889b17aa) (w 0x71c0ff823d0dc2 0x7cc3f78271104e 0x656021893882db 0x71e0b7845705ad)))) (q (q (q (w 0xbf20f9c3670985 0x54026423d9532 0xe7c09b804c84e3 0x4de1428352809b) (w 0x148c2a289a50839 0x30460b816c84ef 0x5b45bf816d02ca 0x1320b2c16d17ee)) (q (w 0x13600a816502e6 0x11f20b2c3671319 0xbfc277416d86ce 0x19cc2c586070342) (w 0x132c259832b0ce2 0xa0400581470222 0x1744603816311ce 0x25a435a88610aea))) (q (q (w 0x108c18982b90d72 0x2a405385ee8017 0x68610588d0814f 0x9e619a822b17cd) (w 0x219c27d890f0e0d 0x1bec1bc835504f2 0x1341bd87050e02 0x9e629786fd0a56)) (q (w 0x9e41bd852f0919 0x8ac42a42798df6 0x1c1c2bb85330dd6 0xdec13c83550e0a) (w 0xbf6295804c8573 0x9e438382b909f6 0x9e620e837b0e0a 0x12d42fe8a110731))))) (q (q (q (q (w 0x2e6431883908573 0xef41f986e7010e 0x1bfc11486f50836 0x1bc413c82b9113a) (w 0xdfc4f442798e02 0x9e638086fb04f2 0x168c55585e303d5 0x78a17fc1a50922)) (q (w 0x8d447343358826 0x31e432c437f816a 0x14a4026439f8482 0xfc6290804c87b7) (w 0x694555815903d5 0x100663c824087eb 0x105638080690ee5 0xc0437a83670fc1))) (q (q (w 0x257221ec343068a 0x4222bc1a70336 0xf741db44598a4a 0x1342958010876f) (w 0xc04297801088fb 0x12ce50181ea891b 0x1714134869b0c0d 0xa7c189812b16fa)) (q (w 0x4ae00a875d0caa 0x213c11cc0150471 0x1a41cf43138c1a 0x132e00c87928987) (w 0x205a271c0150cf1 0x13ec44b4521984a 0x2312294c0150602 0xf1e00a83c7095a)))) (q (q (q (w 0xab615683e31741 0x132256c0150be1 0x1454026452b8a5a 0x8fe00a823e8a2b) (w 0x1502296c0150a7d 0x5429d453f802a 0x14f600a853c8a77 0x155a2a0c0150ab5)) (q (w 0x542ac4543802a 0x156600a88b08aaf 0x267a2adc4df1331 0x542f3457189be) (w 0x15de00a86008aeb 0x21d2289c5130099 0x5442a457d802a 0x168600a86b48b3b))) (q (q (w 0x224a2e2c0150d29 0x540f845e3802a 0x13c600a84f083e3 0x24822f3c4df15d5) (w 0x5442845f189be 0x180626f8ae68bfb 0x72a2e9c0150ba5 0x5458d41cb89be)) (q (w 0x196626f8b468c0f 0x225a338c01510c5 0x137c5da4673802a 0x1a5600a88bc8cf3) (w 0x30ea28ec4df0a39 0x2ef4026469b89be 0xcc600a83308d3f 0xc82242c0150909)))))) (q (q (q (q (q (w 0x544404321802a 0x1ae600a88e68d6b 0x32d235dc0151431 0x5405a46bd802a) (w 0xff600a83fc816b 0xb62361c01517a1 0x137c1dd42d9802a 0x1b8626f891c8777)) (q (w 0x234a374c4df1805 0x5443246f3802a 0x1bde00a8b0e8deb 0x2622b9c4df0ae5) (w 0x5435f409989be 0xcce26f83328d7f 0x145a023c015008d 0x5401e451789be))) (q (q (w 0xc0e26f8302807b 0x1322b6c0150ad9 0x137c42b41b38366 0x151626f85448e07) (w 0x452385c01510a5 0x137c269411589be 0x58600a816089a7 0x4ea204c4090099)) (q (w 0x541d7413b89be 0x14d600a8534875f 0x78a2b0c0150ac1 0x5408241e3802a) (w 0xc5626f8314820b 0x11d2288c0150a21 0x137c22d4475802a 0x138626f84e088b7)))) (q (q (q (w 0x9ba38ac4df12cd 0x542bf426f89be 0x9d600a82748aff 0x263a285c4df0a15) (w 0x137c31d471989be 0x1c9600a884c8c77 0x257a2e7c0150b9d 0x542ef4731802a)) (q (w 0x17e600a85f88bbf 0x132323c0150c8d 0x541b7404d857a 0xdbe00a8632857b) (w 0x18e2319c0150d55 0x540fa4639802a 0x1a6626f869883eb 0xc7a1c0c0150701))) (q (q (w 0x540b3431f802a 0xcee00a833a82cf 0x9da11ec0150479 0x54005427789be) (w 0xcd600a83348017 0x1e3200ac01506fd 0x81408e437f9106 0x1f4c00c87f289bf)) (q (w 0x643bc46ab8dc2 0x293434546e18ece 0x125402181c28e77 0x12140f741c38136) (w 0x7be04383c90416 0x2d0a105c08f11f1 0x6942ba448580ea 0x16842118c76892b))))) (q (q (q (q (w 0x41450e848a8e87 0x1e02082c5a1137a 0x17d2265c2290996 0x19c43c447478822) (w 0x1184603474d8f16 0x1e245d8875e8ea3 0xbbc47047598f16 0x1d761de81b08eb7)) (q (w 0x1672398c1a50e61 0x6c2204c40909f2 0x217c3bc40c98192 0xfbc1c947658eee) (w 0x1e3e043870a8eeb 0xdec37580c90ed1 0x1c341aa83bd0706 0x1da41aa875c8193))) (q (q (w 0x1da4067876d0d1a 0x23421bdc76d0d1a 0x1ddc1bd8779042a 0x32638683bd0192) (w 0x39c1bdc35510bd 0x32420d43838eee 0xd544c6468d81ce 0x33c1c187790eee)) (q (w 0x324292868d0ed2 0x1572064c0e70e1a 0xc942f34383819e 0x1d9c1de80c9146a) (w 0xa721e2c70d078a 0xf942f840cd819a 0x6c214ec2550552 0x1c341aa83c5019e)))) (q (q (q (w 0x18843c743c581ce 0x1d7c04d80be87cb 0x29fc152806307ca 0x1d9c00883550436) (w 0x39c06483c50ed2 0xf143b4889d0e1a 0x1d9c3b68b0087cb 0x39c10d8a7f054a)) (q (w 0x1886064801106aa 0x18843b480cd0ab9 0x1c341aa82a50ece 0xf943bc821b14fe) (w 0x33607380c90022 0x1c341aa83830ed1 0x273438543838ef2 0x27a451787670792))) (q (q (w 0x1db406680630706 0x441f287790e1a 0x1722064c0e70192 0x1044353870d042a) (w 0xf943bc80c90eee 0x127c59640c981ce 0x1d7c0ff8bb8819b 0xf1406487688707)) (q (w 0xf163b683e08193 0x1d921f0c2310549 0x1db420d83f308d2 0xf9606480e706aa) (w 0x9c22e4c52f00b9 0x4743068203016e 0x1c3205bc4fd09fe 0x3543b483f3018e))))))) (q (q (q (q (q (q (w 0x23043b444fd8dd6 0x13f4310c76d019e 0x1d7606b87688d1b 0x1e3e346870d07e6) (w 0x1db4549801314c5 0x1a34386878f0d92 0x1884386401389fa 0x35459244fd98f2)) (q (w 0x13f627e86eb0026 0x4c310c0d71649 0x2d2009c4fd0d92 0x1de43af80b301ee) (w 0x33c54b87688167 0x26c05940f78e1a 0x2fc2d187410106 0xb1403f866d1842))) (q (q (w 0x3dc1fc841d0582 0x6bc20d821501ce 0x32c36480cf0ed2 0x1c3406386eb0eda) (w 0x1b2203fc0130ef2 0x2ce38680cb0076 0x1fc05982c7009d 0x32c3b486eb0d92)) (q (w 0x1db438680cf018e 0x2ce01d8b6500ff 0x3de05986210d91 0x1fc07b8c010eb9) (w 0x2ce05986c90eda 0x39c2f983830471 0x150207bc0130ef2 0x5cc11a8681019a)))) (q (q (q (w 0x1d84396876b01ee 0x1ddc009877901ce 0xe2c20885f50d4e 0xef41f6827b051e) (w 0x1fc073876d0836 0x3543b44013883a 0x4e05986eb0026 0x23ba03fc3e50839)) (q (w 0x81c11d40b38596 0x10442fa8013019b 0x1de207bc2cb03c2 0x2cc3af80f7193a) (w 0xcc14c82d08167 0x186c53f80c30b4a 0x78c10d806300ce 0x1b8413d801104ca))) (q (q (w 0x1dac1f983ed186e 0xd54375876d0e5a 0xf6c3b7841b0ece 0x19e059876307ca) (w 0x19a059c4f90a59 0x19e20e83c517fe 0x1c9c34a8bad0f21 0x52c0a8808b0392)) (q (w 0x39407581730322 0x3961ee83e901da 0x1362075c8610b41 0x12fc57184bf01ca) (w 0x12fc5b440e587e2 0x70401a83b881ef 0x5460e681730316 0x160c07680f711c9))))) (q (q (q (q (w 0x3dc5a5851c81ef 0x64426c40e581ca 0x192c39340f78116 0x856111851c8317) (w 0xa244208a5b0a79 0x12fc2b284f90456 0x644617428f8ca2 0xfbc12d4191851e)) (q (w 0x10741aa859c851f 0x8ac0c883f30316 0x12fc2b4856509f2 0x1e0a08fc4bf023e) (w 0xb0a0c8c70f019e 0x69416c8c4b059e 0x168c0c883f10ab6 0x22c62681c10cda))) (q (q (w 0x7fc11580e5039a 0x8740a682230b96 0x47c076832f023e 0x3de25f80f6843b) (w 0x272214cc479069d 0x12fc07682991526 0x9d418084588533 0x1b2c0d2856509f2)) (q (w 0x12fc34f81cd01ae 0x87414c83fb10b2 0x47c07280f70456 0x1fa424682748583) (w 0x159427c8bcf02a2 0xfdc54983e7015a 0x1e0c12081a51392 0x216416086d50fa6)))) (q (q (q (w 0x3b40e680f70532 0x12fc10e869f0456 0x47c19780e5023e 0x19ac40940ad81da) (w 0x3ac22540e58f22 0x47e115827081ef 0x54638984df0ef9 0x21c29a820512a9)) (q (w 0x8763ed87210f16 0x212214cc20505b1 0xa6438f42c182ee 0x21c3f04299999e) (w 0x5cc08f42c38e4e 0x2b625f80ad09b2 0x15b40ba89a3162d 0x66c031867f0772))) (q (q (w 0x3ec53881d51556 0x19b424887f9101a 0x115c538411f8456 0x10d407d84230c82) (w 0x5dc11c42c79762 0x69c0fb895d03fe 0x74409081970336 0x90c13482c70f22)) (q (w 0x30b422784350252 0x17fc2118bb101f6 0xa2432a866d0922 0x1012134c5a1137a) (w 0x5cc0be849f09b2 0x257433f815f020a 0x9b41ce85d1039a 0x19b424881d101f2)))))) (q (q (q (q (q (w 0x1032082c57500c6 0x2ac5cc4085810a 0x8340df811d014a 0x214144810509fe) (w 0x2161c88631053e 0x2960cb81210b21 0xe940ff80a90239 0x30b404184e703f2)) (q (w 0x1e240cb80a50856 0x1fd44098299010a 0x47c14f82690f3a 0xe4431880a3073a) (w 0x8cc2d089bd00c2 0x74c08081d080c3 0x2961af84ce810b 0x1252054c0d51851))) (q (q (w 0x2ae114830d0986 0x22456782670f59 0xd141d383a50106 0x1f943998a7f0c6e) (w 0x1f4c18082410436 0x8a41b0836506b6 0xef41f4830d073e 0x8c4054410187e6)) (q (w 0xfa41cf82290202 0x17f465e40a987e6 0x1f4c120874f0f5a 0x2a4031807d01aa) (w 0x160411480ab0026 0xfcc1f4830d073e 0x12b457a407d90b2 0x2ae11a83f48153)))) (q (q (q (w 0x2a611481a50151 0x160405485330025 0xfcc03e824110b2 0xe7c06a865a80fb) (w 0x1bec063871c8153 0x13c00d80c081ab 0x2a420e82910076 0x2a406a88c3069a)) (q (w 0x32c64f401b80fa 0x227c147407d990a 0x6c03e80e901ab 0x35203ec08b07d6) (w 0xfac00d807d01de 0x3b406a407d8116 0x22c1f5801b00fa 0x1b8c065872680fb))) (q (q (w 0x93c3b6809681ab 0x34c29d40978192 0x1db41ba8777188a 0xa24420854d06aa) (w 0x153c63a8bd881a7 0xa5c35a848914a2 0x250433380d31616 0x6c41448391077a)) (q (w 0xd54009876f0cd2 0x1dc41f287690192 0x34e3b68097094e 0x148c3bb8c450b39) (w 0x1dcc069810186aa 0x96c19282ac81a7 0x1222082c0c90eda 0x12843b886690542))))) (q (q (q (q (w 0x2e42eb87730c2a 0x1dac128827b0a46 0x4143b8854d0ec2 0x199c15d8763094e) (w 0x6c41e5876d0722 0xf943b485e90ece 0x289a05cc01306aa 0xc94064876d0126)) (q (w 0x17a43b3876d04b6 0xf943b483550026 0x15ac15e8a3a820b 0x291432b81730e82) (w 0x4c3b0872d0ed6 0x173208fc4110bea 0x1b24082811f0cfa 0xb9417382df0ee6))) (q (q (w 0x3242f487670172 0xd5400981b1077a 0xa2446d83e50ed2 0x1db41f383750022) (w 0x1b0417d83d68173 0x1d843b5876f0b9a 0x28c1aa82df0a46 0xaec1f287690192)) (q (w 0x1db41ba801107ce 0x47e3b68450820b 0x6fe17d83230ce5 0x47a0dac2850369) (w 0x2e408287630a46 0x1da41aa80130362 0x2e614488db07ca 0x6fc0da885f07ad)))) (q (q (q (w 0x1d843b5876f0cd2 0x6c415d80c90146 0xf943b483550026 0x4163bb82890caa) (w 0x50a08fc37b0eed 0x1d8c43780110602 0x12ec28b41b58886 0x6fc0808778837f)) (q (w 0xb943b981b1077a 0xd541f287690026 0x7e6191852c837f 0xf5c2eb85db0369) (w 0x210446d82bb03f2 0xd542a681b10512 0x28c00987610ed6 0x7841f287690192))) (q (q (w 0x7843bb83550eca 0x78405c811e8147 0x1dcc1578776836b 0x4c0f083e50ed2) (w 0x7e60f080b906aa 0xe8411086e90ecd 0x14bc54e8011163e 0xbc413e82150d92)) (q (w 0x236c3bc80a304f6 0xa2405c81b503f2 0x1da4064835503c2 0x7142b840a387ca) (w 0x32450983870ace 0x6d61de83e50ed2 0x1bd42ce8285016d 0xf043b0872d0ed6)))))))) (q (q (q (q (q (q (q (w 0x1de40da875f0eee 0x39c0d880b90bd2 0x4c1aa83e50ed2 0x129c08240b78ece) (w 0xe743b682cb0146 0x1b22051c0b9016e 0x1d8c082c2e718f2 0x1db41bb80110146)) (q (w 0x28e06483e50ed2 0x260c05f83470769 0xef404980a3072e 0x4c1aa81b10172) (w 0x2dc1f287690192 0x216406440a381ce 0xcc40de850e816f 0x1bc0d4808909da))) (q (q (w 0x180c2eb86910b52 0xe841df800f04fa 0x236c0d883e10602 0x1dba037c2891282) (w 0x294414b86b5037e 0xa742f887630ee2 0x1d7c037876709c2 0x14dc03d822d016e)) (q (w 0xd540088393072a 0x1da400987610ed6 0xacc12a824f07ca 0x3243bc83f70e82) (w 0x31e4064406f8146 0xbd40e5877280f7 0xf943b4807b0d92 0x149405180c907ee)))) (q (q (q (w 0x47a037c77900de 0x1ee0378741045a 0x1d9c051809714d1 0xd54009806f0bd2) (w 0x19a2044c3e50ed2 0x28c2108adb0202 0xf943b485e90ece 0x1dcc009835500de)) (q (w 0xc243b740978112 0x1ec29b87710202 0x199c14489410caa 0xf3c33080970722) (w 0x1d8c16f824d0c3e 0x1d9c3a0808901a6 0x6c41e5876b0bd2 0xf943b4801306aa))) (q (q (w 0x1d8405182b300de 0xaa425b82c880f7 0xb9c364803100f6 0x2243b980d30ec6) (w 0x17a40d88767077a 0x1da4064801306aa 0x1bc3a080a307ca 0x32a406440319096)) (q (w 0xa4c0e840318062 0xa242f083af0242 0x13ec2f1406f834a 0x22604d865880f7) (w 0x1b5204bcbf30f59 0x14c404440a388e6 0x2de0ef821a8113 0x2ea05cc7470471))))) (q (q (q (q (w 0xf2403840c98456 0x1c2c2a9827481a7 0x39e0d2830105b2 0x4064ec88e90721) (w 0x1f5a08fc22b0ed9 0xf742f241a987c2 0x122414b8a7a836b 0x1ffc3fd84a10846)) (q (w 0x199c3d888cd098a 0x6d4479839103c6 0xe3c37d80690352 0x1db408f841d06aa) (w 0x14942938b550022 0x10ec07783f10a46 0x95c07680e904a6 0x6845dc87868353))) (q (q (w 0x23440ff83df0e3a 0x6861de81a9100e 0x191c4c281e70f0d 0x6843eb83010e16) (w 0x234414481ff1282 0x23cc0d488070d36 0xef407780ed01d2 0x6fe2a387fe8343)) (q (w 0x201c21f8253099e 0x3a40768b550352 0x7161ed849301de 0x8dc40341a18342) (w 0xa2442081bf0352 0x14bc17e8b550d36 0x10fc12981a10f8a 0x3bc07680e90352)))) (q (q (q (w 0xa2442082368343 0x6860d0841a837f 0x1ac42f3822714bd 0x1f5c04f852b0a66) (w 0x8a400c811f0f0e 0x3a407788f30342 0x21fa00cc25901da 0x108c14f830f0a72)) (q (w 0x1fec132888f0602 0x14cc5468b550b2a 0x78408f852b0a62 0x3b4074843b01de) (w 0xef40d48807087e 0x640da87d70bca 0x70c030801e813f 0x14bc043876d0f0e))) (q (q (w 0x18c43e28b990a66 0x6a42e283910602 0x17941de82530c0a 0x640da809f0fae) (w 0x2a0c31240618ff6 0x3bc2978b550846 0x6a440380ed01d2 0x23343ff82890caa)) (q (w 0x27c3fd80610f62 0x1f40c3856a810f 0xe9414b8a770db2 0x18c404385950602) (w 0x1ffc33683910bfe 0x3bc03087b1119a 0x7fc1f980ed01d2 0xef421f84410aca)))))) (q (q (q (q (q (w 0x6d404f87d70bca 0x5f405c40618032 0x1ffc3c384bd003e 0xa5c09088cd0bda) (w 0x3bc030814f0932 0x94c30280e90876 0x10fc220856503fe 0x6d43eb85e5077a)) (q (w 0x27c0e2809f0032 0x89405888ac8033 0x11042b280ed01de 0x323a030c5e5087e) (w 0x1f9c03087b10c3a 0x3bc11280b10032 0x10fc220856501da 0x5f452740618bca))) (q (q (w 0x304019888d02e6 0x19b42e88061003e 0x89405882190ff6 0x159407680ef0f0e) (w 0x1862f2843f0882 0x87c38e80cf0261 0x1f9c21f84410aca 0x1d0a030c0610032)) (q (w 0x2bb43eb40878942 0xa5c17287b1098a 0x1f9c12b843b029e 0x3bc03088f30032) (w 0x27e3ff80ed01d2 0xa5c1728a7b0f61 0x27c3fd84231482 0x643f382530ffe)))) (q (q (q (w 0x199c2ca8b5511e6 0x3a407780610722 0x148c29288cd01da 0x1a6c0df409f87e2) (w 0x3bc07680e900c2 0x2c646687ff100e 0x2c417e80a50b29 0x3bc07680e916aa)) (q (w 0x23343ff809f100e 0x14bc058c0190fce 0x18442f88f2823f 0x3b40778cd7100e) (w 0x2c2030c01901d2 0x27c08f806107b6 0x27e01d88a480c3 0x14c4293801d100d))) (q (q (w 0x643f38061178e 0x6607680e901de 0x2302030c35f055d 0x102c3c640b18032) (w 0x3b661f882881d3 0x230a077c01909e9 0x644f2411f8032 0x53e00c8a488263)) (q (w 0x2692078c01901e1 0x641f141a18032 0x6d600c832e8353 0x11a20dfc0190c5d) (w 0x645fc41c38032 0x4ee00c813a838b 0x52a0e5c01905d5 0x64081414b8032))))) (q (q (q (q (w 0x77e00c826e8207 0xe6a0f3c01912ad 0x640d741f98032 0x85600c84dc835f) (w 0x2e9a10cc019094d 0x6413b421f8032 0x91c1248b208033 0x92427d8672844b)) (q (w 0xe143574227848e 0x1dec1148249048a 0x48465282d0849b 0x90c10d83270c36) (w 0x1e92127c249048a 0x12c24f81c90b0a 0x186c33382d10862 0x914121821b0722))) (q (q (w 0x63c366822b0902 0x12e115824f02e6 0xb44019815b03b1 0x19b4193861b0922) (w 0x924122824308ee 0x12c0e681c10456 0x2241ed404b8f2a 0x1e941af879a8113)) (q (w 0xcfc1aa8523083a 0x11dc53f852f0f2e 0x91c12180890382 0x18c6384089839a) (w 0x13bc3438a7f015e 0xf6c1238249034a 0x12c044824d0ef6 0x2bc2aa8796815f)))) (q (q (q (w 0x12e0258089049a 0x26c2044c2cd047d 0x2be1d182470492 0x18020e0c22907b6) (w 0x1e9c25a81a10eea 0xcfc3118969044a 0x1e94123824306aa 0x33c3cd41d98f2e)) (q (w 0x2641ee80890e22 0xc3c31587990bfe 0x91c1228243067e 0xf6c297822b0f2e) (w 0x12c3cf81c10ef6 0x643cd4099877a 0x1a5c059401986be 0xcfc04c88dd1356))) (q (q (w 0x1e9412382430032 0xf6c29787970a46 0x1e6200cc04b0f3e 0x10641de81af074a) (w 0x18dc19f835f0f36 0x1ec34386ef14fe 0x76400c87a7044a 0x148c29787a50f2e)) (q (w 0x1e7c12382450486 0x322a00cc3db0096 0x113a025c019039a 0x1d1403dc0fb01d6) (w 0x1e7412482430096 0x90c03d404b8032 0x24f203dc79d0492 0x8ac02540998a4a))))))) (q (q (q (q (q (q (w 0x168432a83fe8097 0x92412282430512 0x1e7c00c879d0456 0x18943d240198096) (w 0x90c1ed83f10f3a 0x2652025c0eb0492 0x12a059c2490486 0x28e43cc40eb8466)) (q (w 0x65c2b383bd074a 0x13e44a0863709de 0x91433982890436 0x70611982470492) (w 0x1e9c0e081ff0171 0x5f411987a5044e 0x1e720e0c0190f42 0xa2432a80b30a46))) (q (q (w 0x2ce3a281c10466 0x643d080eb0e89 0x8cc05740b38166 0x2ce059877b0e8a) (w 0x8cc05983db00f5 0x12c3d0407b8e8a 0x2ce16581e10032 0x13bc3d281cf0131)) (q (w 0x19544a08625089e 0x924121828911b6 0x78400c87a1048e 0x2663ce80b30596) (w 0x24f2057c229015d 0x12a059c07b082e 0x643d080af0452 0x21dc218404b8ef6)))) (q (q (q (w 0xb4407980330992 0x18644de8449089e 0x90c14485a10caa 0x1e7403d8249048a) (w 0x2643ca80190f42 0x12e02584d70096 0x1e6204cc22b0435 0x2be404183ab0142)) (q (w 0x3c2075c247048a 0x1e9c188850b178a 0x168409089bd1482 0x914075879f064e) (w 0x643d081cd0492 0x1ec04c86370456 0x65c1d184ee80f7 0x8ac123824900f6))) (q (q (w 0x1ec057877a80f7 0x1b3429780b280f7 0x1e8403d879505d2 0x26453f804b0032) (w 0x1d8200cc04b07b6 0xcfa025c0190a56 0x1ee12382430462 0x26600c85330ec1)) (q (w 0x2be1af85270f49 0x1e7a059c0190ec2 0x31340908139091e 0x189c3d086cd137a) (w 0x2cc19f82e505ce 0x1dec3a285330f2e 0x90c11481e1045a 0x1d841238249048a))))) (q (q (q (q (w 0x1d84057807b0032 0x14c43b0407b8032 0x14cc3cb40af8032 0x1e6c00c876100f6) (w 0xcfc29c883080f7 0x19cc1448a7f0caa 0x1e5c29387a50436 0x8b4057879d0132)) (q (w 0x91c12482430e8a 0x26602580190ec2 0x14e419f821f0f2d 0x29fc32a87a71062) (w 0x86c3398289044e 0x1ec12382490486 0x20e404c407b8096 0x643b082290ef6))) (q (q (w 0x16fc2ea81aa815f 0x13bc08780ff09fe 0x25a4227883109d2 0xcfc313862310c2) (w 0x1e5c05786ef06ce 0x1e7403d82290a66 0xc00082490486 0x55c00c8761048e)) (q (w 0x14c402587a50132 0x1d8429380190ec2 0x35c0e440018032 0xe41087730dbe) (w 0xcaa00cc0010eb5 0x12e0a3817d02ee 0x1e3203dc0c70a69 0x47204cc823019a)))) (q (q (q (w 0x102c3db40af845a 0x401b858a8167 0x7940fb878c819b 0x2c5c06681630242) (w 0x7240cb80590372 0x1d5c41081d503a2 0x102c3fe87390ee6 0x232c14485e10166)) (q (w 0x2ce05781ff0b42 0x1194224827f0a75 0x8a4293875e81d7 0x65444840f18456) (w 0xae45c48a1a821f 0x1e0c3c6841d0a56 0x41c3c4801d0a92 0x30c5f18063004e))) (q (q (w 0x14cc02e81e10c16 0x1e4408784cb0f02 0x8ac3af85bb0106 0x224402182291122) (w 0x15cc47b40f181e2 0x26f4616410781e2 0x4cc08a86270e96 0x18c0ed83430242)) (q (w 0x3c404d874903c2 0x1d2a087c22d0eaa 0x108c087810705c6 0x8b43a482650eaa) (w 0x2e3c5f2851f03c2 0x14cc078822b0136 0x14ac298855b0ea6 0x3c447d8107845a)))))) (q (q (q (q (q (w 0x3c427b8106821f 0x3c6078809b021e 0x32607880c91095 0xd645198c5b0749) (w 0x3c6000830106c6 0x41b8858b0c59 0x3de06480f6820f 0x3242bf82e70145)) (q (w 0x43e064821a8147 0x28c208ac0c90cd9 0xdfc08e41338192 0x32420841398192) (w 0x6ae331846e82c7 0xe420dcc0c90ae9 0x32408e41c18192 0x7462118816823b))) (q (q (w 0x6c20ecc531008d 0x32438541b18192 0x7de17b8ade83c3 0x106a10dc0c90659) (w 0x81c411422583f2 0x57e064815e844f 0x8fa0aec0c902b9 0x3242b542298192)) (q (w 0x8b606482388457 0x7520e9c0c903a5 0x32411d41d58192 0x75e06481d68463) (w 0x28da119c00112b9 0x32442f42398192 0x8fe06485e88477 0x1672121c0c90aed)))) (q (q (q (w 0x32427942458192 0x9260648288848f 0x1712126c0c90b41 0x32454d424f8192) (w 0x94e000865e84a3 0x166212ac0010b2d 0x430142578002 0x96e000860c84b3)) (q (w 0x162a133c0010b71 0x42c742698002 0x9be06488b284db 0x7a13ac0c90bf9) (w 0x32458a401f8192 0x9ee06484aa84ef 0x19c213ec0010d39 0x324339427f8192))) (q (q (w 0xa260008ab6850b 0x2d12147c001079d 0x2342149c0c90002 0x32414a42998192) (w 0xa760008a02852b 0xf32150c0c90d71 0x45b342a98002 0x160008004855b)) (q (w 0x133a159c0c90775 0x32437a42c78192 0xb36064855c8593 0x2632157c0c9055d) (w 0x32413842d18192 0x586000816084e3 0x9ca0c9c0c90325 0x3240f142738192))))) (q (q (q (q (w 0x98e064826283c7 0x11d2171c0c9064d 0x3242bf42eb8192 0xbee064872485e3) (w 0x194a184c0c90b9d 0x42ef430f8192 0xaf606482bc8623 0x18ca192c0c90815)) (q (w 0x32431c43278192 0xcb606483808657 0xc7e00080c9063d 0xcea197c0c90d65) (w 0x3240b2433b8192 0xcd6064833482cb 0x521a2c0c9078d 0x32400540158192))) (q (q (w 0x324095400b8002 0x4259412b8002 0x40648312868f 0xc4e06485288003) (w 0x8f21a7c0c909c5 0x3240a8423d8192 0x186064806082a3 0x21a052c0c90149)) (q (w 0x3241a540878192 0x2de06480b68697 0x1ba1adc0c90929 0x324080406f8192) (w 0xd8606487428203 0x1d321b2c0c90811 0x32405c43718192 0x21606480848173)))) (q (q (q (w 0x3a2073c0c901cd 0x32439540e98192 0x226064808886eb 0x2ca04cc0c90131) (w 0x12440ea40b38192 0x1dcc00f8757022a 0xdde0b185f48193 0x6ca1bdc0cb0e45)) (q (w 0xf4c13741b38606 0x207423f878a84df 0xe0653f810e8607 0xe0e0bd803502bd) (w 0xe1660388610499 0x6e408784e50d59 0x74a1c3c069048a 0x16221c5c52d09ca))) (q (q (w 0x16ec1c8c09b011e 0xe4e60b81730172 0x106a1cac47f0dc9 0x6742db43978036) (w 0x16cc100850900be 0x3fc2df826d04ce 0x3fe04788a680bf 0x1ac032805d0e02)) (q (w 0xdfc100859304d2 0x19639c87fd0f1a 0xd820cec2690b25 0x254c09f400b8016) (w 0xe6e1ab8a3284cf 0xe761328683021d 0x13aa1d0c55f0ee5 0x226411843a3888a))))))))) (q (q (q (q (q (q (q (q (w 0x320c26043a786a2 0xd4c29e43ab8f22 0xeee427825a876b 0x6221e2c3bd05a1) (w 0x29c41008203021a 0x75a0c4c2310392 0x48c14e43c78922 0x4542d181ed016a)) (q (w 0x7b61e381148247 0xa821e3c06303a9 0xa3c07143c994e6 0x1e0c66a81148797) (w 0x35c3f943cd8fd6 0x24ec16443cf8dca 0x1b6c06b87e887af 0xf862c482d887bf))) (q (q (w 0x22a1f1c4f90489 0x31e404fc0a9013e 0x14408d801687cb 0x3fc1204017809e) (w 0xd32027c09f07ca 0x13c077841d06fa 0x27e0be81f480a3 0xde4098802f002d)) (q (w 0x14401d86a9083a 0x4d44144017809e 0x13e0c7801e805f 0x922028c32d0a79) (w 0x74a098c33b1216 0x4d608a84910346 0x100c0678c790e41 0x81c08e418f880e)))) (q (q (q (w 0xa9615287e083a7 0x942196c3c50361 0xe2c1a0433b896a 0xd0642085e111b6) (w 0x78a1bcc0f303a9 0xd04152437d80d2 0xe8431d42a591b6 0x34a1c5c1c112d2)) (q (w 0xc042be40a7814e 0xe860e987f281a7 0x2f521e2c2050239 0x7d21f2c5150442) (w 0x14443dd416782ce 0x16f404243e785ca 0x10a412b864e87d7 0xfb635d880484af))) (q (q (w 0x309a0dfc4b5037d 0x884111822b08aa 0x6220dfc1bf03fe 0x84c1da4189834a) (w 0x1e0c4bb878a8443 0x8ae10383a68447 0x2b461e813b1591 0x5aa1dacc4b0c6a)) (q (w 0x24d45d2802508a6 0x15a458f89e7029a 0xed4033813b1592 0x4ee25a8c4b0c6a) (w 0x5363c8823b0f25 0x5ae3c18cdb0651 0x1e0a194c35f0b91 0x1c32157c791055e))))) (q (q (q (q (w 0xf4c14c43b5878a 0xfbe3c9870f0b12 0xfde24181c90ef1 0x1e421fdc2550b8d) (w 0x83c11043ff8392 0x53408e869706da 0x1e4c27d872f02c6 0x6141f542218f22)) (q (w 0x2082201c2030402 0x7221f3c51107ce 0x8863c1875f0442 0x1de439f88090311) (w 0x100e20182308313 0xb7c12d83690621 0xec439c431185b6 0x5e418f440581b2))) (q (q (w 0x1e4c0be84a105ba 0x1df43c8878b0f1a 0x10260b1867b0f0a 0x20c3f080550f75) (w 0x6202ac03d003a 0x724361836909fe 0x1e443c6875f055e 0x58c34b87850e5e)) (q (w 0x72448284028033 0x1fd439a876f034a 0x17840b185f5101e 0x12a424542af8492) (w 0x17ac2d54403824e 0x80c2cd86770d26 0x102e12489410402 0x49e09381470915)))) (q (q (q (w 0x102c088810d0709 0x51e211811d04e2 0x127c2338afd06c1 0x2fdc07984d9180e) (w 0x6dc0ab878b0f0a 0x77c62e41038206 0xda412c8674836f 0x6c415a82831632)) (q (w 0x166c34983208507 0x1fa405886fc870b 0x226c1458546881b 0xd54168428b896a) (w 0x10461aa82c685a3 0x105e21c84370a85 0x10ae1f2844d184d 0x1f82128c35f04a1))) (q (q (w 0xe72218c813027e 0x141c028439d853e 0x10de0e2870680a3 0x1bb421dc0b10f25) (w 0x8a60c28228887f 0x2052220c1d31039 0xecc2b1444b912a 0x13bc27c82f7150e)) (q (w 0x237c39f43b389d6 0x113606d80df0e6e 0x1f82227c63d0f75 0x114627587e309f6) (w 0xf36446818f0799 0x1faa1c3c3870dd9 0x37c12b418f831e 0x67c10482ce84af)))))) (q (q (q (q (q (w 0x2e043800a833f 0x66c005826b0465 0x75c1b88463034e 0x1cbc3c280fb0eb2) (w 0x17843c5875f0f12 0x1df2005c2490caa 0x21e3c48781027e 0xdd437641a78702)) (q (w 0xb1c3c8420981f6 0x169a1c0c7890f1a 0x1c01cc03904da 0x1b41a48b3884db) (w 0x114e02b826c8693 0xab659c82ad147d 0x117c12e89dd05a5 0x19743ac8789132a))) (q (q (w 0x1e040b5879285a7 0x2fc03182ea82d7 0xbee24282fa85d7 0xe6a153c99b054d) (w 0x8fc099806d00d6 0x1df43c9808705be 0xc0403b810f14fe 0x1c62099c2491282)) (q (w 0x114211fc09d0562 0x1922158c1a51672 0x11841e083bf05de 0x1eac3db87bb0846) (w 0x92432a87b30f5e 0x208c0f787228737 0x18dc17285af173e 0x1a9c08a85a3021e)))) (q (q (q (w 0xf4c37b41ef82c6 0xbc40518096877f 0xdd422382c8812f 0xe8c29e40a383e6) (w 0x7ce0d284fb1556 0x106a178c493058d 0x2f8c1c0411f823e 0xe0604181e086eb)) (q (w 0x21a1d1c1a50765 0x1df21d9c6ed00d2 0x1e343c4879117b6 0x6560ca801e8783) (w 0x7e21e9c06d04ad 0x4c20fcc41b0082 0x1e343c8813188c2 0x13c43f0444781f6))) (q (q (w 0x3c2228c7911052 0x21c13a806b00da 0x18dc53f87810efa 0x5cc4b54455821e) (w 0x2f8c1c3879088af 0x8ea234c05d070f 0xd14212864d04a6 0x1e443c084fb0626)) (q (w 0x7a129c78d0f26 0x63400f416f82de 0x10e021801e831b 0x7a01fc03f003d) (w 0x270c00f40498092 0x44e089801e8627 0x7a1a2c9f7003d 0x2fdc00f44259666))))) (q (q (q (q (w 0x11d6475801e88e7 0x7a23ccc21003d 0x305c00f44858c3a 0x1256456801e891b) (w 0x7a05dc0bb003d 0x55c184407580ea 0xc9e0ab83268613 0x7a253cb2f003d)) (q (w 0x32a400f44a98cde 0xbfe17f801e8957 0x7a0e3c1c7003d 0x322c00f406f80de) (w 0x12ce5ac801e895b 0x7a105c20b003d 0x55c06443938726 0x4ee09d801e8193))) (q (q (w 0x7a0abc2fb003d 0x40c00f40298052 0x7e644801e8207 0x167a17dc0170619) (w 0xe0405f430d87a6 0xa8c0fb886a87a7 0xaac25881a883ef 0x5c35141a983ee)) (q (w 0xaae1c9849483ef 0x2221bac0b106e9 0x156c151439386ee 0x6600c87828547) (w 0x3cc07d804902dd 0xabc248817314e2 0x6940e681150392 0x1e3200cc1cd0032)))) (q (q (q (w 0x12c63c18789014a 0x127c14b89cf196d 0x48411a8499093a 0x2fc04183af06a2) (w 0x19ec31b85a300c6 0x174c08781150372 0xd460d282fb0ab6 0xa8c00c82fb0962)) (q (w 0x3cc0b9816e8033 0x4542488aab04e2 0xe2465187268547 0x6600c87910fe2) (w 0xa8c24cc03f1685 0x8fa151c1cd0166 0x127e151849d802e 0x15bc24f83510545))) (q (q (w 0x662ad8c4b0032 0x320c48280750d95 0xb1c17d801105ea 0x1e343c487830962) (w 0x12b2151c1cd0f22 0x3ec09842c7839a 0x60410083848263 0x72408e8697030a)) (q (w 0xd4641b818582c6 0xc9c064804112a5 0x50a1c2c1cd120a 0x1a3c308850d063a) (w 0x80c10085b50b66 0x11ac236834f0e6a 0x50e21a835f014a 0x4c63f481310fd9))))))) (q (q (q (q (q (q (w 0xd4639987e506a1 0xb1c2a881cd0165 0x50e172814288d7 0x1edc064830f0619) (w 0x19540a1880f0eae 0x91453f85f50922 0x58c08a82490592 0xd7c0e682a308ee)) (q (w 0x11ac17d854d061b 0x120400c8551058e 0xb1c23582fb0262 0xc3c12b859e8263) (w 0x45412484910caa 0x1544098882e84af 0x1eb2235c3930263 0xa5224fc7e90b3e))) (q (q (w 0x2c2416444b183fe 0xa2c16b44b786be 0x2040ea428b8082 0x12445d281190236) (w 0x30f407b811508be 0x90404580fb07ca 0x2b400c828b07be 0xcdc1638c4b0842)) (q (w 0x206098846b002e 0x92425b8655093d 0xb1c62584210102 0x20623582fb0262) (w 0x11ac040842b0315 0x6600c8131015a 0xa8c4828227015d 0x952040c019058e)))) (q (q (q (w 0x324071830f00da 0x5d40bb87390eae 0x81c2f98507069e 0x91435d84ad061a) (w 0x12040e6835f0566 0xa8c00c808105f6 0x12440b186970bea 0x2040c551022a)) (q (w 0xb7410385050a0e 0x1eb43f9858705c2 0x20439987e50fda 0xa8c0b185f50d2e) (w 0x20b2040c5510032 0x2043f888210aa2 0x18c04784748103 0x16240b780f303aa))) (q (q (w 0x45408e81730922 0x2b602480190392 0x97432784291329 0x80416b859b1556) (w 0x5d40bb84910caa 0x454124811d0082 0x1afc07d86e50392 0x1e4c39f8809102a)) (q (w 0x3de63c858881c7 0x74c35f86cb023a 0x6424080ad01c6 0x38e63c86ca815b) (w 0x1624188823d0306 0x7240b1811d0c7e 0x1cbc3c287930efa 0x73417381888233))))) (q (q (q (q (w 0x45424881630bea 0x162463c8c088237 0x74c00c80ad023a 0x2b600c80ad0232) (w 0x1e0a08ccc790dc9 0x6405681318742 0x2f4019856c815b 0x48a05ec08303d2)) (q (w 0x1b405e801503ca 0x119c53881d500c6 0x3ec08a82c90922 0xbec3c98809102a) (w 0x84c0ba80b88307 0x29c40ea8059035a 0x91424884670a0e 0x3ec08a82c90476))) (q (q (w 0x62639787850f12 0x1b4091c0bd0245 0x3ec53881d500c6 0x2e40bb81150922) (w 0x7a439a813683d3 0x2e421a850702ea 0x81c1af82c9048a 0x640c181890427)) (q (w 0x12b417d835f098e 0x2060e68081015a 0x1fcc10381e9058d 0x2043c187e50fd2) (w 0x20600c80ad05f6 0x18c03681770245 0x12440ea80b914e2 0x74c17d80ad822a)))) (q (q (q (w 0x204c10382c718b2 0x2043c888051052 0x2e200cc1cd0032 0x1e32040c20708ae) (w 0x58c2fa808905e2 0xb42091c0190f12 0x248a0c1cc5d07e6 0x60c391841d0822)) (q (w 0x48c00c811d0a6a 0xae2091c1630bea 0x89e62e80ef038a 0x58c2fa80890245) (w 0x8f648282c68247 0x264145c4570391 0x640b185f5047a 0x12411241238246))) (q (q (w 0x152c10c83f8844b 0x86620e841b152e 0x1c0211ec0c70819 0x86c058841d0822) (w 0x48c17d81150922 0xf8a151c019058e 0x31741f9856706aa 0x8f41a7871f03fe)) (q (w 0x58c2fa82a3101e 0xb1c00c8123080e 0x8f449b811e847b 0x1cbc22a411f8032) (w 0x1ef407887e2847b 0x7cc06f806b00da 0x1a5c11e82b11572 0x18dc08a849102c6)))))) (q (q (q (q (q (w 0x37e1248941021e 0x2aac15884450591 0x250434c823d01be 0x37e08a82490922) (w 0x1bb45f1837d0ef9 0x28a078c2fb002e 0x45424886f1089e 0x45a051c10f14fe)) (q (w 0x1b0a027c41b009e 0x20520f9c79309f6 0x2ae407d8339130a 0xacc0f98aab034a) (w 0x45424881630d2e 0x57211ec2491282 0x275c22380b903ca 0x124407d8a710ba2))) (q (q (w 0xd3c3db415d822a 0x2f400a81e504ae 0x1b40ae81f90782 0x3ec53881d500c6) (w 0x12440b185f50032 0x8f41248655022a 0xbec08f82c70902 0x319440a415d8246)) (q (w 0x17d40ae8789101e 0x576163811f02c6 0x7140d7821901bd 0x5c00c8aab0dda) (w 0x86c07d815d023e 0xbec16381150922 0x17cc10440df8246 0x25ac0e2843702e6)))) (q (q (q (w 0x640ae811f0432 0x48c17d82c70436 0x1be42c481e883f3 0x86c0d78bff0412) (w 0xe92104c1150922 0xd8c19c8a33198a 0x1df43c081c506b2 0x1e143c986ed0312)) (q (w 0x1ebc0f4421980da 0x2f400a81e504ae 0x37c0fc82090432 0x37402c806300da) (w 0x18dc10d8a7103aa 0x45408785f50922 0x6424080fb02c6 0xb1c08f812305f6))) (q (q (w 0x37e0408814802b 0x57408f80150f12 0x327439340158032 0x47e0b185f50a6a) (w 0x6408f8c9d0315 0xb1a091c0150f22 0x48c4148207069e 0x20843c881630bea)) (q (w 0x204414415d802a 0x1e4400c812303cb 0x120a00ac15d002a 0x18c23c401988ae) (w 0x5bc36580f303aa 0x12441388173030e 0x10cc2754123822a 0x1d5c555415d8872))))) (q (q (q (q (w 0x734192816f8f1a 0xfea0fcc1150922 0x36c0a0812f00b2 0x2aac53881d5000e) (w 0x1e07d83b90a36 0x2aac10080f50c25 0x1e2439a81a50406 0x4be0be834f000e)) (q (w 0x1e0be8007069d 0x1fd409742098902 0x5429b84810412 0x17d40e6816f0a9a) (w 0x45424885d102c6 0xfc416382491282 0xfc365416f802a 0x48e1388123030e))) (q (q (w 0x4be0d2815d025d 0x1212104c47f1045 0x64406b86cb011e 0x20c03742198f06) (w 0x208a037c049092a 0x17440b185f5025e 0x9244a081150922 0x20c4c581b8825f)) (q (w 0x694097820705b2 0x2fc1de8380825f 0xecc031838f0832 0x1e3211ec781034e) (w 0x58c2fa8789000e 0x4bc08a84910ba2 0x5429b8481058e 0x4be00a83f102de)))) (q (q (q (w 0x5be0e188a306e5 0x205412bc0fb1555 0x2f52151c1150922 0x6340a581ff0a32) (w 0x269c09089e103d6 0x636034842c8297 0x4ce3c0813308b1 0x7ae00a8525047d)) (q (w 0x4ce0e687850265 0x4cc158c47f0545 0x1fca099c1630bea 0xb463c182b388fe) (w 0x58c2fa81eb0266 0x156c62580150aa2 0x1274099c2c7025e 0x1ac00281e083d7))) (q (q (w 0x1e4c04383c300da 0x2ae2178c72f0f02 0x81c16c80831316 0x33c0f582f10546) (w 0x43c53f81150922 0x156c625813305f6 0x4ce0978551058e 0x4cc3c18a731555)) (q (w 0xb1c08a8491039a 0x1e242cf877c8267 0x5409983f083d7 0xbc62c4811c8267) (w 0x18c0e28cc507a5 0x8543c080870766 0x14940088c4b0f26 0x4cc2a8812f039a)))))))) (q (q (q (q (q (q (q (w 0x540878a7f0ab6 0x16241ec82d8861b 0x52c0e982150386 0x4542d1830d034a) (w 0x4bc2ad8133002a 0x41c28085568297 0x7141438589198a 0x9d4034806d00d6)) (q (w 0x8543c080870766 0x14943c980111552 0x73439787890efa 0x312c09984070a6e) (w 0x58c353855b025e 0x92432a810f14fe 0x21e00a85510296 0x21a083c6bf0729))) (q (q (w 0x312c0b185f50562 0xfc4097855b0296 0x29fc11e4087802a 0x3ec0eb414b821e) (w 0x4542488ccf1316 0x70c16c8083034a 0xb1c0a582a3040e 0xbec2a8855b1896)) (q (w 0x4bc0998087042a 0x5600a83f1002a 0x1e32043cc791685 0x3641f541238246) (w 0x2aac1018201021a 0x454248811d04e2 0x694124894102ba 0x4be1e88c4e821b)))) (q (q (q (w 0x4ce221810d0245 0x3cc1a2414b802a 0x4542488a71047b 0xa1e0a58219034a) (w 0x2ffc23481b704a5 0xbec00b84430902 0x540a58785050e 0x2c404e8252836f)) (q (w 0x1c3c06586cb090a 0x12043c281b706e6 0x540a582fb0886 0x77c20c41b7850e) (w 0xd34198858900fa 0x18c4c584790106 0x121203ec1a50372 0x12ac03e41df8106))) (q (q (w 0x1f60db82870296 0x5c1a6807908f1 0x6de12880108297 0x171c04280e118cd) (w 0x6da042c2550b82 0x3860e684b50a5e 0xb9c3c089810ef9 0x1b2c07f83ab0786)) (q (w 0x2e120dbc78318f2 0x2604049877d090a 0x442bc83c30f02 0x7343c88783036e) (w 0x1624137870e836f 0x3843c984fb036e 0x1f400a87830f22 0x3402b808481c3))))) (q (q (q (q (w 0x216c5558ab901b2 0x8c41d385f50bba 0x110c08680e0801b 0x12a40454085802a) (w 0x1f404284ab01c3 0x13ec2fc8780810b 0x1e4c3768bff0022 0x73411381c501de)) (q (w 0x6de3c8808500fa 0x6862a281a10839 0x9ea128c08500fa 0x16243c9834b1796) (w 0x1e440db870f04a2 0x1a40974251810a 0x10b2097c4370fc6 0x4be097822b1586))) (q (q (w 0x4bc414818d0e09 0x7140778bff0022 0x32097c1cd044e 0x110c24081a10b12) (w 0x94409781a5002a 0x1b2a006c07d010a 0x6dc38784a90196 0x1b92097c00d00fa)) (q (w 0x1c5a0c6c7290196 0x5cc11641b78cca 0x1a1434485ff05fe 0x12a406a818d036e) (w 0x12ac2c4814b035e 0x3417d812f0276 0x1f400a81cd010a 0x1e44482878c801b)))) (q (q (q (w 0x275c001407d801a 0x31e409c40038fda 0x3448281cd0006 0x21619288208007) (w 0x262001c00d0006 0x174c09c85f5193a 0xc03e800d120a 0x1e02001c00d010a)) (q (w 0x103c22981a903c2 0x73c172815f0efa 0x1ac10b82930282 0xd040de846d00da) (w 0x91416485d11282 0x33c08a82490172 0x6440be823b01ae 0x1e143c68cdb0f06))) (q (q (w 0x5c00680150e5e 0x58203ec00305f6 0xcc41d7823502b6 0x57406c80bf0106) (w 0x2504031806b1556 0x45412481b90922 0x1f4042c1a505f6 0x94a03ec003001a)) (q (w 0x2e4058858917fe 0x54221848108d2 0x1f400182fb002e 0x343c6817d0f0a) (w 0x168c1fa85f280fb 0x35610385ff0922 0xc006808500f9 0x1f4042879080fb)))))) (q (q (q (q (q (w 0x1e42001c00d0006 0x110c0e683930442 0x162203ec4c7002a 0x8c423f8bd70232) (w 0x174c2fa800d0112 0x14d4393408980fa 0x4662e985f5037e 0x464097c47f1051)) (q (w 0x1f42e985f50112 0x1e4203ec003002a 0x22603e80030516 0xa2c00c81a11051) (w 0x66001807d0112 0x1e0c66d84b70299 0x1f617d80170f22 0x22603680f903ad))) (q (q (w 0xc006808500f9 0x29c3c940038032 0x1a9c31b87810e1e 0x43c0d781c50162) (w 0xbec00b846902c6 0xe00180190f22 0xc00c80850019 0xc1ed80148007)) (q (w 0xf2a001c0150a46 0x1334281840305de 0xb5c2178360801b 0x15bc02484a70242) (w 0x1e241248655039a 0xc3c6878b0cba 0x660e6801e802b 0x4203ec3a90fd5)))) (q (q (q (w 0xe8a053c15707ce 0x204a08cc2491282 0x29c0c94121855e 0x108c08c83bd07d2) (w 0x17d40e6807d0242 0x5400c81630c7e 0xce455c413b8006 0xef40d885250022)) (q (w 0x12440e684ef0232 0x9244a081a5022a 0x5042118b728283 0x4641f481928283) (w 0x4ec03e814108ba 0x6400181630bea 0x8040ce4119802a 0x36407e805b0302))) (q (q (w 0x2aac55c8271023a 0x6940ae81150922 0x17d411482491282 0xb941cd413b82c6) (w 0x504030836a8283 0xb7c0938b408283 0x9c43db864109fe 0x29c15b81411042)) (q (w 0x199c32a81630c7e 0x13ac277831d0382 0x25040e681210846 0x1fb2053c1a50492) (w 0x108c27780a70276 0x25040e6807d0242 0x1c8203ec1a50492 0x29e3f583890956))))) (q (q (q (q (w 0xb941c480870e25 0x1ce40a3880e8283 0x6940ae81c10cce 0x11620abc2491282) (w 0x5043f487d3012a 0x1f429b80a702ae 0x7342a680190232 0x69400182491282)) (q (w 0x24c1f0407d802a 0xef460640a78106 0x1ef208cc4ef052e 0x108c27582e5001a) (w 0x6940ae81c10cce 0x17d411482491282 0x11042268b7302c6 0x26040b185f50412))) (q (q (w 0x3600a800300fa 0x117434581190609 0x29c00685f70fe6 0x70433382491282) (w 0x1f400a81a50006 0x1ef425581ee801b 0xb62053c0030882 0x81c266897b03be)) (q (w 0x3400c80a705ea 0x7ba053c01500fa 0x110405387b7010e 0xc03e800d0032) (w 0x64220873b002a 0x199c00a807d001a 0xd6a006c0030382 0x126400ac0c300c6)))) (q (q (q (w 0x7340068219003e 0x1f60e8880e801b 0x21e37f807b0e41 0x29e40a82610db5) (w 0x2504211813b09dd 0x4aa08cc1a50492 0x13bc275831d060e 0x128c25282491282)) (q (w 0x704333829f0912 0x4ac0cd8afc8257 0x8414f8489094a 0x70433380190efa) (w 0x1e2c32e87890f0a 0x1e3411481950f02 0x4ae00181630bea 0x4ee0018c9d0439))) (q (q (w 0x4860e681190241 0x4ac09d81190219 0x19209dc00d032a 0x8c45388ab901fa) (w 0x55c03e81270c82 0x4ec407881704e2 0x12440b185f50a9a 0x199c1248655022a)) (q (w 0x4ac0d280030382 0x29c0ef80e680cb 0x46400888150fb2 0x340e6812113fe) (w 0xc03281950882 0x17d403280990256 0x2c41c3406582c6 0x1f617d801702de))))))) (q (q (q (w 0x73c1b8406f80de 0x69c3be8265012a 0xc3c4878b0f02 0x282c17486a0812b) (w 0x39e22d8015007e 0xe2c0378095034a 0x9244a081cd113a 0xbec00b800d0006)) (q (w 0x7cc3c8406f80ca 0x340b1869702de 0xe2a006c06f00ca 0x69400c819501ce) (w 0x19400b82fb001a 0xc1248941039a 0xa12032c1f9001b 0xcf411984ef0376))) (q (q (w 0x118c036806b0762 0x1e3400580fb132a 0x1e2432e87590f16 0x4542e881cd0f0a) (w 0xc12489410caa 0x1c406400b801a 0x17440b185f5102e 0x3400181150922)) (w 0xf 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6490650877843657917288518311641122),(1,15772106807),(2,2139975450332613459974),(3,8855473085557179760695),(5,72544035516884415324569655),(6,8855473085557179342894),(8,14362787926),(9,12214255649),(10,78073043574839),(11,1761313),(12,126457729179694),(13,1139532211961094177),(14,126456119107681),(15,126457730220078),(16,109412029908202684592807978),(20,1695790),(22,113809990754440),(23,76171477274726773384159287),(24,119309226369078),(28,2877845207782699163654),(30,1117019163707261025),(31,9731956782),(33,1171502),(35,1117024664419754081),(36,13892706350),(37,37480722140563735369343010),(38,1139527816330846322),(39,132506251829294),(40,940948080690412007721328410677),(42,57494141424797629246681498348306571351),(46,14362820694),(47,38091735754146744303198525659517859394725582487558),(48,544997683829071904),(50,8855473085557179342880),(51,123707273224246),(56,12765664863547799822362),(58,118207768829998),(59,203417369329699),(61,175925820104729),(62,76472859963191221100666913),(63,123707272880182),(64,132506251665467),(66,517946396431999009),(67,11806970135259026112571),(68,11437373169107428827143),(69,123155772473377),(74,7505061071663247397075353378177079),(75,41875225656876670220566574954529349664),(76,11807051246234088898592),(79,68727060521007),(81,614080524773613960345766445111),(82,544997684231807063),(83,76170812786576019994140704),(84,123155772538913),(85,777520040665255825968759955489),(86,255045874448282419600975847462),(87,4026916896),(88,16980385945),(89,74962256289203565623631904),(90,32989308600346),(91,47834259308566),(92,491568),(93,12214255662),(94,45338518530570396226674715),(100,8855473083357954695190),(102,14351922699557398528015),(105,37783212025546253091168285),(106,15975443381011771482159),(111,9298244507118747828283),(112,1085490665967960097),(113,102265117949968),(114,6125901788082387373775800200724527),(116,1080966169043001376),(117,113652235457531251960594505),(118,9298276029016866521177),(119,15101255837),(120,614080526028132168944518094881),(123,138550948536381),(127,14429692057),(128,563012083009683516),(129,32703786693610579435913168632201347667239115276332),(130,819741450354417718),(131,11807051193449007407136),(134,4243210536554473046048),(135,428),(137,1035927981263011886),(138,432),(139,132506252452016),(141,343025231344696959471501345438227298107424),(142,491552),(143,9335169517707732672544),(145,8855274856800804257824),(150,1342130966160048171),(151,11807051250627705790496),(152,1135030263882711072),(153,72544072410372560596090912),(154,32439284187155),(155,33853797224860848480419874),(156,1080966175620202528),(159,103367400792108542871592982),(161,31243165930260197831965736066169017520474280124463),(163,492749472769627473792103545274663564492832),(165,819740904289320993),(166,9298276008119501520954),(167,123709622419609),(168,927843788289327136),(169,9335151511563211866289),(174,203417369485362),(175,1360113478899417102),(177,413),(178,9335043359741346840601),(179,2535598340524442603880711335608354),(180,12617998514),(181,7140032177226853760242391315857440),(182,4464503917491354017814),(183,1121520014756102177),(184,32438814482449),(188,13577348635934796931113),(193,1139534411319943200),(194,20605488388512722830974282736544792608),(196,569508637734118009074925101103),(197,1139547055636545569),(198,1134992877669023777),(199,128657893703713),(200,1008908581581832225),(201,11806925115755695177760),(202,1794094),(206,30225064149929771279728646),(207,4612203991212367454255),(208,9335169526511544574067),(213,15053047625036465766440),(214,2312442300355490579888528234397714),(215,15101288601),(217,120409141239991),(218,16980582625),(220,3691397142),(224,416),(225,16711950493),(226,15100780697),(227,8892262988718240022574),(228,66524144861216),(229,9335137995815923720368),(233,8389091360),(234,170427993604118),(236,136355549470817),(237,842273747041992855),(240,517964540790104090),(241,463919145969901590),(242,9298276038363453521979),(243,9335137985368885264541),(244,31133529595737600048947247),(245,7261672152791911627048988138987567),(246,30239925518358),(248,32438948806682),(250,8389091376),(251,100065894137889),(261,10537320494),(265,4665263730423844093488632621883439),(266,16711950555),(267,2515266397298923014271456770277404),(268,1008908575005065249),(269,11437445244293988343833),(271,16980386007),(273,7018293146508572174869041974296602),(274,15101190190),(278,21475328048),(279,11585118260682304167978),(280,21475328032),(281,264949393471234821048244518918),(283,1693419988130340967),(284,175930249314333),(286,15770959911),(287,129207314858099),(288,123155504037921),(289,47832447205401),(290,8121122904),(291,68727597858920),(292,420),(294,424),(295,481935743771099215),(299,11437499296285878313007),(300,1824012830304206920),(301,1837523629186318408),(304,563012079787966481),(305,563013732679901244),(307,103368396970338316054093903),(308,213857293451270),(310,2877845210531612459023),(312,393248),(313,1441218403963764753),(314,4243215057748501389391),(315,1441220608355901472),(316,626465669962570495073618190360),(318,299613227610234533879222730786),(319,517972787932479526),(321,4036603681094880910121575425590015564813008928),(322,63779392733266),(324,33853944816845430664527916),(325,1085491213375037472),(327,14942425704640249831496),(330,4026925088),(332,563016481593065532),(334,30225322453892447099748358),(336,26391433527334),(338,1042420474522404676952757035030),(339,1925346),(340,15052993577442286829597),(341,16913129518),(342,503637012845616319352831089184252593659910),(345,11807051237431955644448),(346,199018786078797),(348,76473708761182572614697112),(350,3154452512),(351,114852565094406983399596124),(352,3991996744684384869592982791661288652735299618),(353,9150566931048664883227),(356,8121024600),(358,563003285641101341),(359,481918149437308975),(360,11807051237437995745312),(361,3992176435210577874688896659963236571008131119),(369,58830449360938),(373,8080367511959618904096),(376,138550948626464),(380,15975555966604409176111),(381,704545),(382,1761394),(385,11807051242935553966112),(388,1080943079433035808),(389,207),(393,91269868142638),(394,1058448728984338547),(395,130307833176253),(399,2535600816102105216254874847871010),(400,113652751979878864227467316),(402,7583686688),(403,131951059394592),(404,1040433776624935001),(405,32342566095827116572925966),(406,1139477232688496672),(407,67707741789496453070553120),(409,846820507706404471567714803734),(410,3800466176182080249878),(413,9335137998007966564384),(415,1540279456911474758),(416,127243907144467899847467030),(417,1540279456911376406),(419,6368924221690545846916723656425478),(420,503637012845616319352831089184252593627154),(422,85772108693537),(423,175929444237359),(424,337598327834016569008942954248533120049184),(425,277330306866150144393750085666),(429,63225878470678),(432,517973337956999210),(434,614088989542148389490777800792),(439,481918149437284378),(440,70730646787462470421659686),(442,626472622134691633112089575482),(443,321),(444,170435509936150),(445,1080949679992348689),(447,1080966175620202557),(449,1360130521329647633),(450,72544035611463303886659616),(454,15772123323),(456,16912703549),(459,1139534410984349729),(462,3948067152569081389070),(463,123155503128600),(464,1135030257842610208),(470,8486430074260350001227),(471,517946396431958042),(472,1360149213027319846),(474,819740898048262176),(475,1139534415481421978),(477,279804675123381625397363220514),(479,14020088505352818483229),(482,3959685149),(483,170434436194342),(484,69521499588894111385903146),(486,6125867123947898378954145863573518),(487,1135030261064368161),(491,132502963298392),(493,1892466),(495,1035951069262037025),(502,206724829847640),(503,76169189527145128001282106),(504,2039922),(507,9297978734806208741408),(510,7140032177226189398194071995605024),(511,9150422761980157100064),(512,123155839647777),(514,1360219032015683619),(516,5111781310923889676399085554622498),(517,4036603680928788265304912132200573380002644002),(522,8855256894083166822423),(523,208915598712892),(530,139104395567150),(531,194621209362531),(536,6937198172229634782358807857717270),(539,1135030811692597272),(541,1013412181008416826),(542,846825948315481241548315213846),(543,1013412179061719064),(544,1135035756071837728),(549,9298194897142962077738),(550,1135035756541599779),(551,9150512885652033036366),(552,63145348291008883589319002928257589277),(555,16175079473),(558,8634112177563386011744),(564,74961296860323657812492343),(567,13282160193960348811304),(568,13282196226605859799080),(569,11812519982),(571,3506223),(572,10067517486),(573,911200040096166724809433808943),(574,12214747222),(575,175930249535520),(577,68723436552224),(578,10335952942),(582,11812429870),(584,3547447),(585,1843289),(586,13892796462),(587,8855473096552094556231),(596,16174424110),(597,1286190),(599,1135039055814598703),(600,12683968544),(601,1531950),(604,702640715096104976),(616,1053921485226065969),(617,9335065931624077754483),(646,13724936101522781667380),(648,12987052816778924843040),(649,9335133493865563725938),(653,11142297321521979711530),(656,9150666053128802877545),(661,1499250),(662,206716307144792),(666,175925820129309),(671,206716307046488),(675,1117025214578606280),(683,1711436585662906428),(684,1441184870067208224),(685,15436898419),(688,175925887361056),(694,463901001343385614),(697,986405978688839795),(701,277330306866150144393750110242),(704,1008908581313396769),(708,138550948626493),(710,11585037196439035723823),(713,14315123789751604543522),(717,15089887040847405711394),(721,3547451),(726,3186971),(727,1080977172749623354),(728,136349978918928),(737,3186987),(744,3547439),(745,3383355),(748,3187043),(759,14020088512500852293692),(761,175930249535536),(763,9298240005718076661856),(765,886401642377635721902182555727),(767,3547457),(771,175925820301344),(772,13318999609771288756258),(773,12282175630),(775,927827290380279867),(779,8634004010904221769771),(786,13208413754460270772294),(788,32438747373585),(795,3514715),(801,1080947483117223969),(802,3514721),(810,3449191),(814,8634112156672665083962),(819,3416427),(820,8634112154473641828406),(821,91277847448039477437923375),(828,9297807598024261525520),(844,1666451723256750181),(849,117659959247000),(850,7505070978810781671668024774901776),(853,623996741465770981068261556284),(859,129205234262173),(861,206716307021912),(862,175925014822929),(863,3154378769),(867,113809789468817),(889,7140032177226632345236223594078240),(897,9298276019114752237646),(906,842273197286178931),(920,4243233054552609906714),(936,108203325485551235583762470),(940,7261682063565781206096727329161263),(959,8265105217604838694970),(1047,1117024664017289336),(1049,196819561537571),(1051,9150621011627119288416),(1054,1080987066341130273),(1057,4464621029226359152672),(1068,16980074653),(1072,3481959),(1085,175929444130848),(1090,13892698183),(1094,11142315338119512449038),(1098,68723436568618),(1102,16980386011),(1103,15101141145),(1105,16711950489),(1125,3481903),(1152,1135020364117450849),(1154,544997681010171936),(1163,62126433886240),(1164,150),(1169,1035930179346415677),(1172,13208413754460270542886),(1175,3481969),(1176,846820508149126327687409426454),(1184,3449203),(1186,132502963200105),(1187,1400986),(1193,1163287),(1200,1441220607819079721),(1206,16175169585),(1209,15772115122),(1214,7651115062),(1216,1794255),(1217,14698127502),(1226,13208332681418425950255),(1232,131955220938849),(1239,16710811702),(1243,1859767),(1244,1695915),(1246,3481963),(1253,1135030815786868892),(1255,12765664862997775466522),(1259,131951059410991),(1261,123709823819987),(1262,1135039612953886923),(1271,16174129201),(1283,1261713),(1287,8043708243427744768027),(1295,8486186851289478258712),(1320,8633913996085943459883),(1336,170427993702438),(1338,13892796566),(1343,3514711),(1355,1843413),(1356,15089999657227509891106),(1360,13893157009),(1364,108202698242195238399959087),(1365,1396179110363324454),(1372,1396179110363324438),(1377,221207),(1378,1008919578443644982),(1383,13892796561),(1390,1693419987324903511),(1400,11142527033691016134703),(1401,1080987069697146934),(1402,10537320593),(1409,13892722759),(1410,1612416766616059942),(1416,1080977172481187894),(1419,14315123789751940145186),(1422,14905419600110645796898),(1432,109411734719758510718410799),(1436,111829881506892948957519927),(1437,1135011021960085660),(1441,131956429406352),(1454,139102919409821),(1456,128108541427911),(1462,927843787484307514),(1463,1008892086827352125),(1475,927843787484176442),(1479,12282183833),(1481,13577348635934797389872),(1489,1080977172750008378),(1500,1540283),(1504,118759470399542),(1509,15100256345),(1510,13577348635934797389871),(1515,1441218404366417937),(1518,15053101674829869383732),(1520,9150639005135377129515),(1524,9150404799260976144438),(1526,1117015863091470423),(1528,1117015867252736089),(1535,15101288605),(1539,13208386729564038815782),(1541,8855491099955487432747),(1548,1117005966950203505),(1551,9298276032309361516649),(1571,9150548930945954291766),(1573,139104396075234),(1580,9150620988537844391975),(1589,11807051242930184871984),(1596,1286289),(1601,9150422813660022513722),(1608,9298212957725321977899),(1614,16980385949),(1617,1695901),(1621,1286294),(1622,1286167),(1624,1794193),(1631,1117016417008943256),(1632,76171477234211975232454808),(1634,8043618171438351753274),(1635,8486466127797655748697),(1639,8486484144393913065499),(1640,1053921485226065999),(1644,9150666047630171045977),(1645,9150593984536695742522),(1647,1499289),(1648,12483747926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1be3988ac306b5 0x19417d800b000e 0x95c2254007801a 0x1b52005c1a50252) (w 0x4cc003400d88f2 0x39e03e821880cb 0x273c03584870691 0x43c31b83af06b6)) (q (w 0xbec18080771672 0x5203bc2491282 0x19407380158086 0x46600a821881fb) (w 0x1e440a68bcb057d 0x19408c81630d4e 0x1e4c3c680030f16 0x19408c816f01fa))) (q (q (w 0x36c2024065802a 0x3a6074806481b7 0x2bc207ec87b102d 0x48608a85d102fa) (w 0x20840e48c7913ad 0x1cc404181210e46 0x17d4057820501fa 0x194003852302c6)) (q (w 0x9b2057c0e90006 0x1ac119815f05ca 0xd0423684ff00da 0x1e4466d8add0a5a) (w 0x17440b186970492 0xc3c58785022a 0x35c291878302fa 0x1f417d80170f06)))) (q (q (q (w 0x36c05780070f1a 0x1f603281150ba2 0x80c03580f50339 0xb3c1ad83b10402) (w 0x17440c780e98252 0x224124894102ba 0xc08a8491034a 0xab403b40fd85f6)) (q (w 0xbec12489410fb6 0x174407e889d01d2 0x224124894102ba 0xc08a8491034a) (w 0x1bc40b407785f6 0x110c06d807d00ee 0x19408a85d1000e 0x53203bc0af0006))) (q (q (w 0x1c3c184130a46 0xc7a003c077015e 0x1e4415f81790576 0x5f4250800702de) (w 0x1e143c5878d0f26 0x2bc0b186a70cf6 0x4542e880db00ee 0x31aa003c0650006)) (q (w 0x1dc00181630bea 0x194003806f000e 0x168c05780070156 0x1e03281150922) (w 0x5f41ff406587e2 0x1c1f8878d0246 0x19421d80f080ef 0x15341ed80290f12))))) (q (q (q (q (w 0xa603b8219000e 0x2e4c16e85070775 0x1cbc3c8823705c2 0x58c34b867b0f0a) (w 0x78c05b831902de 0xba4365847900c6 0x1e2400f877d04ca 0x1e4c2508219039a)) (q (w 0xc014878b0f1a 0xc4a00fc07705f6 0x1f6031802986f2 0x7e00383db003d) (w 0x23c1a180630d8d 0x16bc2098aa104ba 0x35c365810f14fe 0x1dc17d87830322))) (q (q (w 0x5c03283748113 0x1e42055c0770112 0x128433d8bcd02de 0x1e24055879302c6) (w 0x7c03b80030f16 0x1c1ed80890f1a 0x1de2308184803f 0x1cdc29081851035)) (q (w 0x73423e40898ff2 0x1841a840ab800e 0x7c0558019105e 0xbf2030c0070a9a) (w 0xc8c13e40ab800e 0x144456e82450576 0x804055801119b2 0x20840e48231028a)))) (q (q (q (w 0x18439c880f0fda 0x18fc2fa801f039a 0x392030c1630d2e 0x1c482808902fa) (w 0x4542e8854d003e 0x2ca044c0610006 0x1840448821070a 0x12440144061839a)) (q (w 0x3040618063022a 0x50c12240298086 0xf240728add06be 0x153400381cd02fa) (w 0x17440b186970bea 0xbec0878a7f022a 0x63c00f80290252 0x19aa044c00300c2))) (q (q (w 0x203c055c1e9046a 0x63c01480890ffa 0x4542e8806105f6 0x1c1ed8003003e) (w 0x1ae03580cc80c3 0xd4c17b825f067d 0x16340cb819906ca 0xbec00b823502ea)) (q (w 0x22608a85a30592 0xa742c9806b0371 0x186032806080d7 0x11fc4048c1f0309) (w 0x2642268007005e 0x7c00181630bea 0x2be00383db00c2 0x2940be81f51029)))))) (q (q (q (q (q (w 0x2082052c003005e 0x7c05288230426 0x1fb441b847a814b 0x19ec05782fb014a) (w 0xc030802902c6 0x1fb404f87f2814b 0x1c1ed80a4813f 0x240403082aa814b)) (q (w 0x7c0e980611046 0xc94030801f0742 0x2bc0e98822815f 0x1ca2057c061003e) (w 0x103c08040b38956 0x12ac41e40b7840e 0x63c06780b3016e 0x61c031800c8167))) (q (q (w 0x59c0cc85f30372 0x1f943f685f70fe6 0x58c2fa80b30e66 0xe40318134801b) (w 0x3e448082cb15ea 0xf3c39483b1079a 0x63c0948823095e 0x3408a85d101b6)) (q (w 0x7c03080a50a6e 0x33c06b8003000e 0x3e40ea4039815e 0x2bd41a380630167) (w 0x275c0ba8177107a 0x81c0fa80b7082e 0x1a9c0c781290072 0x4542d1849102c6)))) (q (q (q (w 0x7c0528537001a 0x2bc0018061000e 0x14dc057800d013e 0x1c0018061014a) (w 0x1c2403b400d803e 0x60c09c89230e36 0x17d408e8535023e 0x153400f83db02c6)) (q (w 0x19401cc00d000e 0x474255858880c3 0x1252030c06100ef 0x27e02480c300fa) (w 0xba052c1c305e1 0x58c2fa8099120a 0x19400180610072 0x2c464e814a8073))) (q (q (w 0x2c464e834c80c3 0xe4030800c80cb 0x4b405a4061839a 0x164c24285c30106) (w 0x25840c084d100a2 0x1fe440e8c6b040e 0x1a9c34b85f5089a 0xfc03e409982c6)) (q (w 0x4542488479090a 0xb841ea800080fb 0xc8c0c386cf0d8a 0x98c02880b9082e) (w 0x12ac2c4818d0202 0x113404c807d013e 0x1a5c2fa802f003e 0x45424881630d4e))))) (q (q (q (q (w 0x600180610072 0xbe37280d10e0d 0x1f436f84ab06f5 0x1c1f880390002) (w 0x146255818c8003 0xcc27c815300a5 0xa44446824503fe 0x62c0438355069e)) (q (w 0x2c464e841d0732 0x17440b185f5002e 0x194289817d022a 0xe40068007003e) (w 0x340da80010006 0x1c040638722800f 0x1c0588c9d00a7 0x7c2003c039001a))) (q (q (w 0xa7413481b900ae 0xec400480f50b26 0x80c4048c91111a 0xd3c2f98c6b0402) (w 0x58c2fa801f02fa 0x1c08a85d101b6 0x2ca006c0010006 0x5dc14e806180da)) (q (w 0x302c0fa889502ea 0x7c00687fd1046 0xbec00381150922 0x600080030072) (w 0x1e26d8b611541 0x9cc2cd82ed04b5 0x29c403a819b0d96 0x336c641836906da)))) (q (q (q (w 0x51423983d701e6 0x4742fa849102e6 0x40b181150392 0x1e0c3c887850e5e) (w 0x39c145400d8432 0x3600687910002 0x7e079817308e5 0x71a006c0150019)) (q (w 0x9c089403982e6 0x7341ed80430182 0x2c40a5400d801a 0x9a2013cc9d039a) (w 0x56458b83af00ae 0x2aac0ae80d901f2 0x38c10081a51572 0x250408a84910d7e))) (q (q (w 0x47400681c90492 0x8cc141836080af 0x166c232800f0552 0x1d641b880590336) (w 0x1e143c5865d0e1e 0x2aac0ea8a710e5e 0xc0e6892301f6 0x124408e8001098e)) (q (w 0x199c1248655022a 0x7240bb81750382 0x3c19483d6801f 0x17d42a680570326) (w 0x7240b9800102c6 0xd7c23e400f801a 0x1d60e68057865a 0x1afc03a8c790da9))))))) (q (q (q (q (q (q (w 0xcb203ac00f001a 0x15c0c9407d86be 0x58c2fa800f00ea 0x5ec2d8400f839a) (w 0x31e435f86e280af 0x1c9a03ac00f001a 0x1e4403a8099878a 0x2c0c365400f801e)) (q (w 0x197406b899503d6 0x2143c180758f12 0xa8204fc00305f6 0x1b40d6823302ea) (w 0x29c40ea81bb00b2 0x2b7407d824508ce 0x1e143c1878919b6 0x12440b186970e5e))) (q (q (w 0x1b5c0f44059822a 0x5cc0bd800707be 0x1b617d80170172 0x2a840f3828d0059) (w 0x8d4026866b07be 0x4542e8806d03fe 0x92432a809f00b2 0x63c00b82fb0002)) (q (w 0xb60068003001e 0xfb40f480890f65 0x2e40b1869705f6 0x1fa2026c2cf01ba) (w 0x1341af87e503d2 0x1aa026c18f05f6 0x1fd43d9800901ea 0x19ac44682a10e6a)))) (q (q (q (w 0x13411a82030402 0x4a408a85d105f6 0x19ac4914009831e 0x1b4016804d846a) (w 0x195404f80590012 0x4541248a7f0ba2 0x5c00084c708ee 0xc007818f05f6)) (q (w 0x32b41a04009801a 0x5c0c88cdb07b6 0x3c004824905f6 0x16604283da805b) (w 0x340078009005a 0x174402b80e48013 0x1bc1ed402d822a 0x243c8818b005a))) (q (q (w 0x34001800f031e 0x86c10f80108013 0x15340e68789087e 0xa72007c009001a) (w 0x29c400880a3006e 0x87c05880070ada 0x1c6c362812901f6 0x14d40c187211246)) (q (w 0x17d408e86bf001e 0x5cc08a849102c6 0x240e4817702ea 0x3400081cd0006) (w 0xb40e5841a805b 0x400481c902e6 0x1e4408f8008805b 0x1244007402d805a))))) (q (q (q (q (w 0x2c4043400f822a 0x3ec1e380bc80af 0x134167836f199e 0x340078c9d00ae) (w 0x58c2fa802d113a 0x2408a84910ba2 0x31c21f400f8006 0x1362a68c9d0e1e)) (q (w 0x1340068059001d 0x85a004c009005a 0x1824238400d8336 0xdc4603810b0502) (w 0x5cc23980f30212 0x4741388211041a 0x1e143978537098e 0x92432a87890f16))) (q (q (w 0x4004800307e2 0x148c255870f039a 0x5dc006400f8012 0x4741388a71028a) (w 0x146a006c1150922 0xb02016c12502ea 0x474138800d041a 0x153400084c70cba)) (q (w 0x3ec3c2872f0a6e 0x174401682490caa 0x1e2c3c48009022a 0x148c00483f10006) (w 0x9c2006c009001e 0x1244555800f803e 0x241f8800d022a 0x1b6c57a871e803f)))) (q (q (q (w 0x1afc29a80fb00c6 0x58c2fa8aab1572 0x3400f81150922 0x24291800907e2) (w 0x195404f8218801b 0x5200fc00d0492 0x341248655013e 0x214013401f803e)) (q (w 0xfc4006801f009a 0x2600485230012 0x336c64180ff07dd 0x243c8814d0f06) (w 0x46c65187bc801b 0x81c2c487f31052 0x4263800d023a 0x38c1f7400d8012))) (q (q (w 0x243c8878317ae 0x17d4181800d0016 0x2408a849102c6 0x12401c400d8006) (w 0x12ac2c48b87052a 0x240e687830952 0x1cfc0a3401f8002 0x58c2fa847f021a)) (q (w 0x6940ae81c10cce 0x7c22082491282 0xc0048001098e 0xb0200fc00d0a6e) (w 0x17d41188271041e 0xb4124865502c6 0x19743c4879301f6 0x131c39787850f16)))))) (q (q (q (q (q (w 0x2408a85d10002 0x35440e40278006 0x7c013802d8016 0x454248800d0a6e) (w 0x862006c0030012 0x3417d878300ea 0x7e00182490caa 0x7c00581190019)) (q (w 0x63c00481150922 0x107a005c003001a 0x7241aa8173022e 0x40048791029a) (w 0x36004800b014a 0x10dc07782430021 0x73408e82070b12 0x2c00681a50012))) (q (q (w 0x8540d78468801b 0x6417d8017012a 0x2c1248941001a 0x124c0c4400b802a) (w 0x197416981ea802b 0x92432a8001039a 0xbec00580030012 0x1244005802d001a)) (q (w 0x2e0018009022a 0x1b2a006c00900ed 0x1e445eb823101ee 0xfc200fc0090033) (w 0x17d4006801f0016 0x2c144ee401f82c6 0x9e16b82d504ba 0x15b4019895303a9)))) (q (q (q (w 0x454248881501f6 0x58c2fa83030252 0x3400f80030012 0xb41038560805b) (w 0x3400f81630bea 0xb60f482fa803f 0x92432a8041004d 0x1e2400080030012)) (q (w 0x93c02d8004804f 0x1e041e183350446 0xcac01b80331306 0x33c36580270efa) (w 0x1e0c0c880fb01ae 0x1cbc10c87890f26 0xbec004810f0c6e 0x1600f8003031e))) (q (q (w 0xbec40480ab1029 0xb8c1d6808c804f 0x1b6c21380cf000e 0xb42ec85ad0fd2) (w 0x5ec06e81a3162e 0x2254117836f02e6 0x9c103841703ea 0x63c00280290252)) (q (w 0x58c353800b0002 0x2408a85a30ba2 0x1600f80170006 0x71436580cb0e1d) (w 0x8943c480f10952 0x1e0008005003e 0x1a01bc04f00a1 0x7c00280370102))))) (q (q (q (q (w 0x2c1f880010012 0x1e4c00a8790800f 0x2e00380050012 0x1fe440e820703d1) (w 0x81c20b80ac802b 0xbec07d8015004e 0x17440b186a701be 0x24000800b022a)) (q (w 0x1c002801f0006 0x70c45180868017 0x105c0168cce802b 0x5bc00a802706de) (w 0x17d40e182150b12 0x4542e881630d4e 0x1c00580030012 0x62002c01f000a))) (q (q (w 0x3400481630bea 0x17d40378302800f 0x34001800902c6 0x4dc190400b800e) (w 0x8040bb859b0d26 0xfdc39f88090406 0x131c0e6847f0462 0x17d400284430002)) (q (w 0x4bc00481630d2e 0x58c2fa80070016 0xa82003c00d0012 0x2e07a82c90222) (w 0xf6a006ca990355 0x24002877f029a 0x2f7200ac007002e 0x5d42bd859b0496)))) (q (q (q (w 0x6616780b90332 0x1a4c237824b0a19 0x80c100859b0cc6 0x2b74296800b0032) (w 0x1cfc40487f301da 0x2e09481630d2e 0x105c00cc061068d 0x7d4103817502ee)) (q (w 0x5409480850016 0x1a9c0028443098e 0x4542d1849102c6 0xbec00b80090002) (w 0x1c001818f0052 0x5d40bb80188017 0x20a45f081f5040e 0x12440058791100a))) (q (q (w 0xc00481150b46 0xe014800705f6 0x6bc2c48cc50531 0x1c00b8469038a) (w 0xf6c00487930006 0xa40038059000a 0x7943c84007800a 0x40048003000e)) (q (w 0x2ea000c0050a46 0x2ea001c0010a56 0x120a002c5270002 0x1c5a003c81d09a2) (w 0x23c04c400980f6 0xaca005c01d007a 0x312a00ac55b1896 0x23c5c74019936e)))))))) (q (q (q (q (q (q (q (w 0x9e22b8294803f 0x4c2c0801f0321 0x81448b40298002 0x1d7c3b980670e1a) (w 0x403f402d8002 0x42938012806f 0xc2c0008af28073 0x4588404183b2)) (q (w 0x1cc23c40498616 0x1042938048809b 0x429987688083 0x1345f6853e80a3) (w 0x1fc417488370daa 0x43b48531009b 0x1740b186970f5a 0x10418587ed00a2))) (q (q (w 0x4293876880a3 0x1df2020c04100a2 0x122028c30b0c2e 0x126024852703b2) (w 0x10402483250fd9 0x1a5c0268ce08083 0x1eb4000876902c6 0xdc02040498616)) (q (w 0x15e1858ba2809b 0x8fa02cc1710e4d 0x1ef202dc04d0a66 0x11842fd8703048e) (w 0x20a2030c24d10c2 0x1c03086e304c2 0x15c02d889d014e 0x14cc02e830b0082)))) (q (q (q (w 0x2742424007809a 0x14cc0264057800e 0x1861858b6c80b7 0x1b3c132823d1251) (w 0x9344308271030e 0xbcc135805e80d7 0xa5431282b50292 0x9cc21187511726)) (q (w 0x436787b5030e 0x26f449781c10616 0x118441981150bfe 0x334202fc24d10c2) (w 0xc2c035805f0bf6 0xc2c60c824d10c2 0x12ac491405f88f2 0x17c36d8187052a))) (q (q (w 0xcca02fc47900c2 0x24c2035c7ab089e 0x1ac1328431198e 0x18c039806d887a) (w 0x16c02e869900be 0x43c1248a7f1282 0x15e026830b00ae 0x8fc40b800f04fd)) (q (w 0x134299805d092e 0x3e02b880f0616 0x4fc03180430185 0x3c3ee853300ba) (w 0x1edc407810f14fe 0x14185804d00ae 0x10401680038006 0xb60168040801f))))) (q (q (q (q (w 0xc240038bff06fd 0x14ac02080031962 0x1e0078527001e 0x172026c3250005) (w 0x1f74299803b04ce 0x29fc02687b7101e 0x3c003830b021e 0xc193800f0a56)) (q (w 0x1b2424684848007 0x81414a8173030e 0x1d7c3b980670e1a 0xc29880410002) (w 0xe0018531005a 0x1c8c305807b0e01 0xa9a003cc790076 0xc009852b0ab6))) (q (q (w 0x5b41cf400f8002 0x5f417c806300e6 0x1fa4024811504ca 0xa40c787ad0fe2) (w 0x4c17d800f008e 0xa6001830b0002 0x121401f81dd0625 0x4001801308f2)) (q (w 0xc0588396805b 0xc66f8012807f 0xe441b740418002 0x223401980c10106) (w 0x36c01f840918d6 0x9340b188cb0bea 0xb4014817d0616 0x4009852b001e)))) (q (q (q (w 0x10c305400f8006 0xb4255834c805b 0x40018013001e 0x1042f9802e8067) (w 0x1940b185f500c2 0xcc00789d70006 0x14ac009400f8052 0x4c298800e8053)) (q (w 0x1a007c0010006 0xc009878d06ee 0x337c32140078002 0x40018013000e) (w 0xe0018039001e 0x81c2f7828f1639 0xa003c48304ee 0x4562400f8952))) (q (q (w 0x312c001402f8616 0x18fc1fe81928067 0xe618581630bea 0x338201fc0730415) (w 0xe6017803f0072 0xcba01fc09305d5 0x1fc43f9820709f6 0xfc04b40418f06)) (q (w 0x14cc02e8bf10082 0xfe01c802f0616 0x17d431f86f305a1 0xe401f81630616) (w 0xce007855b0066 0xe6185800b170d 0xa7c13889ef0911 0x1eb422e87d30fd6)))))) (q (q (q (q (q (w 0xbc00181950072 0xc2c12689bd001e 0x14d438640338066 0x8414b876716ba) (w 0x19a43b88a51091e 0xb7c00387791896 0x9342fa86a7137a 0x1d8c3b787770ba6)) (q (w 0x1d7c396876b0ed2 0xc2c2ad80030002 0x7409787908043 0x312c0b185f50073) (w 0x312c098855b0006 0xcc010855b0006 0x106043878a807f 0x102c14d804b0ab1))) (q (q (w 0xd8415e8607091e 0x204c40d8be10846 0x1e44402873d0f76 0xc263854d003a) (w 0x9344de81630bea 0x58c2fa80390616 0x10e5ae81928073 0x3ac58e831b04b1)) (q (w 0x120c103855709d2 0x10c3f9819f09f6 0x4a424782970536 0x1fc43f4845d0fd6) (w 0x1e0c3f287330f5a 0x58c35386970bea 0x250412689bd10c2 0x1c82021c30b0492)))) (q (q (q (w 0x1c4a023c6dd0c52 0x1b12024c6cf0c52 0x4a402483830a6a 0x17440b185f5008e) (w 0x10a023c30b022a 0xcc010803f0072 0x2e005816a8073 0x312c00e80551035)) (q (w 0x1742ad80030016 0x11dc32286370a66 0x1faa005c0210616 0x1f4c00a845d1662) (w 0x17d400187830f5a 0xc2c12689bd02c6 0x2e01980390016 0x2c0078531005d))) (q (q (w 0x1de403e805c801f 0x1a9c2fa82df000e 0x3c18587630ba6 0x1d7c396876b0ed2) (w 0x2c29780010eee 0x1c32003c00b0a62 0x1da43b183c5020a 0x2e18580010ebe)) (q (w 0x144507860f0169 0x1624013400f8616 0xc44e8bff002b 0x104180824e803b) (w 0x87c0d080b100ba 0x86001841b077a 0x842c485ef0f25 0xef4185877d0f02))))) (q (q (q (q (w 0x8400440278836 0x684058800f04f2 0x107402784c70616 0x58c2fa86a7004e) (w 0x25b414a40098006 0x241fc8589058a 0x106c00e8c79152e 0x172004c0070006)) (q (w 0x1c9c0388451043e 0x243c887e10586 0x1a9c2d1863718f2 0xef40b18115021e) (w 0x26003841b003a 0x1d7c007c0670769 0x14d4373401d8002 0x14cc02e81650dda))) (q (q (w 0x6bc00e8bff07ba 0xbc40b185f5000e 0x26200ec00717fe 0x743c8800717fe) (w 0x156c6258014803b 0x5600180070956 0x9c40b9817f0205 0x218400186cb0f12)) (q (w 0xc2c0a84021849a 0x1c5c1b38274804f 0x47429a89230dce 0x17401381630bea) (w 0x5421280210a66 0x12ac0018009005a 0xbc400e8007006e 0x1c01b85310956)))) (q (q (q (w 0x1e442558098802b 0x1af43654015802a 0x58c2fa81068043 0x17d40048021193a) (w 0x8600a800702c6 0x19e436280d30dc9 0xa540bd86cb0da6 0xd41ce40278b12)) (q (w 0x1b2c3c087890f16 0x312c023830b0efa 0x14cc02e8021004e 0x5400480030ab6) (w 0x14c400e8007006e 0x162003c007006e 0x1e44371817b0042 0x1e0048015000e))) (q (q (w 0x2625580e10005 0x24027802d0699 0x1c00980030956 0x7c20040098002) (w 0x5600080070026 0x10f44988265198d 0x18c48c401d80d6 0x11dc53f801d003f)) (q (w 0x714185801705f6 0x24003801517fe 0x400380130a62 0x1c1406885b0803b) (w 0x1c00a81c5003a 0x4c66f80a8802b 0x7600a80070002 0x16240f082990fc5))))))) (q (q (q (q (q (q (w 0x20c20d80b1077a 0x4c17d81af171e 0x7400a8001000e 0x32fc65889ca8043) (w 0xd3400b841b0036 0x7400a80070042 0x1c140d784508037 0x31c35386370b46)) (q (w 0x1c9c2e98477022a 0x7400d87910316 0x1e0038009002a 0x1c0e181050ed1) (w 0x149c000830b0ec6 0x140034009800e 0xd741ab8288800b 0x1de416682db077e))) (q (q (w 0xc26384811896 0x58c353830b0ec6 0x1d7c102829502ea 0x112200ac0010026) (w 0x1dc4528848b128a 0x26bc13280150cd2 0x1dbc3b1855b0006 0x5cc12689bd10c2)) (q (w 0xc2c3af8205052a 0x2438680010026 0x2f040008005000e 0x1c29380010062) (w 0xc29180068007 0x1d7c007800a8007 0xc29540058002 0xc0008029000a)))) (q (q (q (w 0x2001c13d0003 0x26c00040058142 0x260488000800f 0x2005c1fb0001) (w 0x2ee4000400f83fa 0x6e2b98000802b 0x200ec9730001 0x5a4000402183b6)) (q (w 0xa618a8000804f 0x2016c38d0001 0x2164000402f8e2a 0xce0d980008063) (w 0x201ac4b30001 0x14e414240018d6e 0x218418082750892 0x1fac126852b0846))) (q (q (w 0x1f043f482650fa6 0xe620080a8806f 0xfe3f98b6f0d55 0xedc1ee89db09a5) (w 0x10e24982a48083 0x2d0c023c007140d 0x12e4dc802e8093 0x2682024c0070092)) (q (w 0xd419287ed140e 0xe2026c0070616 0x1340038049171e 0x1364a3802e8093) (w 0xf2027c23f0a66 0x14602685270a62 0xfc08e81ff0001 0x149c028804f0032))))) (q (q (q (q (w 0x472000c04d0092 0xce026803303fe 0xf43d680370fe1 0xcc29885330a4e) (w 0x12c000c04d0002 0xde0bd86a48067 0x11416a802b0041 0x453a80330002)) (q (w 0xec1204001800e 0xbe011802e8057 0x3040268b8f0055 0xb2000c0070002) (w 0xd400c89d70962 0x9401080c48033 0xb459d81550936 0x281c00c8003003a))) (q (q (w 0xc01040198052 0xe00c8cab0052 0x1b9200cc21f0001 0x7635f811d0972) (w 0x3bc00c8035140e 0xbc06240198002 0x1b4200cc01900f2 0xdc14a40258d7e)) (q (w 0x2c00781ff032e 0x1b403180c50046 0x25042988041004a 0x149c087824914fe) (w 0x2e0008a07006a 0x72014cbff0039 0xa403680631956 0x43c53f80250a62)))) (q (q (q (w 0x14cc503800b0a4e 0xd400080030032 0x18c442843c8007 0x29fc4c08a75008a) (w 0x14cc2938025021e 0xd40018acf0032 0xc5c7804c8007 0x5c01080788007)) (q (w 0xc06080bf0046 0x10c00088a30017 0x9240058b8f0026 0xbec00b80010036) (w 0xc05f80c100c6 0xe17e8001800e 0x1de403382390e19 0x2e000852a800f))) (q (q (w 0xf6a00cc00107e1 0x7fc00a401b8002 0xe4010c11d003b 0xc9420a80c8804b) (w 0xae420e4029806a 0x17d400e834e8057 0x1a40b180c9003b 0x2aa2016c03505f6)) (q (w 0x1bf412484610caa 0xb437887050e02 0x2e2016c03505f6 0x115c1648281001a) (w 0xd9c0b686bb102a 0x75462c80f501f6 0x6e434b849101ba 0x940348163022a)))))) (q (q (q (q (w 0xb4263803505f6 0x124400f81d4801b 0x3437e811501f6 0x5c1ed802d0056) (w 0x9400080350042 0xbf4623400d8032 0x4c00080351086 0xddc003401f8eee)) (q (w 0x1dcc4be8be90676 0x1ddc1ed876f003e 0x400c800d0026 0xbf43514007804a) (w 0xa2002c001000a 0xc008800107b6 0xd40b1801c8007 0x4600481f6801b))) (q (q (w 0xe001800d00a6 0x6e45388069143d 0x124401a8027032e 0xc5c26a400d822a) (w 0xb2420d800d08be 0x107401883550316 0xc00083db0032 0x4c17d8007004a)) (q (w 0x5c66040038042 0x6401080030022 0xc2c0058025000a 0x3c0cb81ec8007) (w 0x2fc06080630046 0x22c009800901f6 0x6c023802107be 0x7fc1164005806a)))) (q (w 0x275c08a80150bfe 0x151a003c047006a 0x106c1c7814f058a 0x1c1ed889f083a) (w 0x14ac00180050002 0x2 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h28 h32 h40 h55 h59 h61 h69 h79 h80 h95 h96 h111 h123 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4147,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u32 Z1501 32),(R u63 Z2394 63),Z3620⟩,⟨(R Z616 u80 80),(R u34 Z1802 34),Z2700,Z3833⟩,⟨Z940,Z2076,Z2971,Z3936⟩,⟨(R u32 Z1197 32),Z2258,(R u63 Z3270 63),Z4055⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z4163,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,Z1545,Z2488,Z3716⟩,⟨(R u69 Z664 69),(R Z1874 u5 5),Z2755,Z3864⟩,⟨Z1023,(R u34 Z2131 34),(R u127 (R u123 Z3045 123) 127),Z3956⟩,⟨Z1245,Z2281,Z3337,Z4095⟩⟩,⟨⟨(R u79 Z335 79),(R u32 (R Z1632 u28 28) 32),(R u98 (R u82 Z2587 82) 98),Z3759⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u98 Z1936 98),Z2802,Z3886⟩,⟨(R u18 Z1081 18),(R Z2193 u59 59),(R (R Z3096 u28 28) u59 59),Z4017⟩,⟨(R u82 Z1316 82),Z2331,Z3505,Z4115⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1752,Z2652,Z3799⟩,⟨(R u18 Z890 18),(R u40 Z2017 40),Z2920,Z3915⟩,⟨(R Z1154 u55 55),Z2230,Z3223,Z4036⟩,⟨Z1440,Z2361,Z3575,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4151,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1507,(R u40 Z2446 40),Z3637⟩,⟨Z637,(R u98 Z1827 98),(R (R Z2721 u55 55) u61 61),Z3841⟩,⟨(R (R Z967 u67 67) u81 81),Z2086,Z2981,Z3941⟩,⟨Z1205,Z2265,(R u63 (R u32 Z3274 32) 63),Z4059⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4167,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,(R u63 (R u32 Z1557 32) 63),Z2513,Z3722⟩,⟨Z675,Z1886,Z2762,Z3874⟩,⟨Z1038,(R u98 Z2151 98),(R u127 (R u123 Z3055 123) 127),Z3960⟩,⟨Z1254,(R Z2300 u61 61),Z3422,Z4103⟩⟩,⟨⟨(R u79 Z346 79),(R u34 (R u1 Z1669 1) 34),(R (R Z2615 u55 55) u59 59),Z3764⟩,⟨Z790,(R Z1955 u104 104),(R u40 Z2871 40),Z3901⟩,⟨(R u18 Z1094 18),(R u123 Z2204 123),Z3112,Z4023⟩,⟨(R u82 Z1331 82),Z2339,Z3536,Z4119⟩⟩,⟨⟨Z522,Z1765,Z2657,Z3805⟩,⟨(R u82 Z909 82),(R u40 Z2021 40),(R (R Z2933 u59 59) u61 61),Z3922⟩,⟨(R (R Z1177 u95 95) u119 119),Z2235,(R (R Z3227 u125 125) u128 128),Z4041⟩,⟨Z1464,Z2365,Z3589,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4155,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1514 32),(R u40 Z2452 40),Z3644⟩,⟨(R u79 Z647 79),(R u98 Z1840 98),Z2732,Z3848⟩,⟨(R u18 Z983 18),Z2102,Z2992,Z3947⟩,⟨Z1224,Z2269,Z3320,Z4063⟩⟩,⟨⟨Z288,(R u63 Z1568 63),(R (R Z2539 u81 81) u97 97),Z3735⟩,⟨Z707,(R u69 Z1898 69),Z2776,Z3878⟩,⟨Z1051,(R u98 Z2160 98),(R u127 (R u123 Z3062 123) 127),Z3995⟩,⟨Z1268,Z2320,Z3451,Z4107⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R u98 Z1736 98),(R u123 Z2622 123),Z3784⟩,⟨(R u32 Z794 32),(R Z1984 u55 55),(R Z2881 u55 55),Z3907⟩,⟨(R u82 Z1113 82),(R u123 Z2216 123),Z3195,Z4027⟩,⟨(R (R Z1363 u28 28) u59 59),Z2344,Z3543,Z4123⟩⟩,⟨⟨(R Z534 u15 15),Z1777,Z2673,Z3810⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u40 Z2029 40),(R u123 Z2941 123),Z3928⟩,⟨(R (R Z1181 u95 95) u119 119),Z2249,(R u63 Z3236 63),Z4045⟩,⟨(R Z1473 u61 61),Z2370,Z3602,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4159,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,Z1532,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3684⟩,⟨Z654,Z1854,(R (R Z2748 u119 119) u125 125),Z3859⟩,⟨(R u82 Z1007 82),(R u34 Z2119 34),Z3004,Z3952⟩,⟨Z1236,Z2273,Z3327,Z4083⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R u32 (R Z1628 u28 28) 32),(R u34 (R u18 Z2561 18) 34),Z3741⟩,⟨Z722,(R u34 Z1911 34),Z2783,Z3882⟩,⟨Z1064,Z2174,Z3085,Z4009⟩,⟨(R u18 Z1293 18),(R (R Z2326 u111 111) u125 125),Z3495,Z4111⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1742 98),(R u123 Z2635 123),Z3791⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2010 u111 111) u119 119),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3911⟩,⟨Z1130,Z2226,(R Z3200 u61 61),Z4031⟩,⟨Z1381,Z2356,Z3564,Z4127⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z1798 u67 67) u97 97),Z2690,Z3823⟩,⟨Z934,Z2065,Z2965,Z3932⟩,⟨Z1189,Z2254,(R u63 Z3266 63),Z4049⟩,⟨(R (R Z1496 u95 95) u125 125),Z2380,Z3616,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4148,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u32 Z1502 32),(R u63 Z2396 63),Z3632⟩,⟨Z618,(R u40 (R u34 Z1810 34) 40),Z2706,Z3835⟩,⟨Z948,Z2077,Z2972,Z3937⟩,⟨(R u32 Z1199 32),Z2259,(R u63 (R u32 Z3271 32) 63),Z4056⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z4164,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,Z1546,Z2499,Z3718⟩,⟨Z671,(R Z1875 u5 5),Z2756,Z3866⟩,⟨Z1025,(R u34 Z2134 34),(R u127 (R u123 Z3049 123) 127),Z3957⟩,⟨Z1247,Z2283,Z3339,Z4097⟩⟩,⟨⟨(R u79 (R u69 Z340 69) 79),(R u34 (R u1 Z1663 1) 34),Z2594,Z3760⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u98 Z1937 98),Z2804,Z3895⟩,⟨(R u18 Z1083 18),(R Z2195 u59 59),(R u123 Z3099 123),Z4018⟩,⟨(R u82 Z1319 82),Z2332,Z3517,Z4116⟩⟩,⟨⟨Z512,Z1754,Z2654,Z3800⟩,⟨(R u18 (R Z900 u2 2) 18),(R u40 Z2018 40),Z2921,Z3916⟩,⟨(R Z1155 u55 55),Z2231,(R (R Z3224 u125 125) u128 128),Z4038⟩,⟨Z1447,Z2362,Z3577,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4152,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1510,Z2448,Z3639⟩,⟨(R (R Z639 u5 5) u15 15),(R u98 Z1828 98),(R (R Z2722 u55 55) u61 61),Z3843⟩,⟨Z970,Z2089,Z2989,Z3943⟩,⟨Z1212,Z2266,Z3317,Z4060⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u63 (R u32 Z1560 32) 63),Z2525,Z3724⟩,⟨Z684,Z1892,Z2763,Z3875⟩,⟨(R Z1044 u5 5),(R u98 Z2152 98),(R u127 (R u123 Z3056 123) 127),Z3981⟩,⟨Z1256,(R Z2302 u61 61),Z3428,Z4104⟩⟩,⟨⟨(R u40 Z362 40),(R u34 Z1720 34),(R (R Z2616 u55 55) u59 59),Z3765⟩,⟨(R u32 Z791 32),Z1958,Z2872,Z3902⟩,⟨(R u82 Z1103 82),Z2205,(R Z3123 u128 128),Z4024⟩,⟨(R u82 Z1332 82),Z2341,Z3538,Z4120⟩⟩,⟨⟨Z528,Z1766,Z2664,Z3806⟩,⟨(R u82 Z910 82),(R u40 Z2025 40),(R (R Z2934 u59 59) u61 61),Z3923⟩,⟨(R Z1178 u119 119),Z2236,(R Z3228 u125 125),Z4042⟩,⟨(R Z1469 u61 61),Z2367,Z3591,Z4136⟩⟩⟩,⟨⟨⟨⟨Z185,Z4156,Z185,Z185⟩,(R u32 Z1515 32),(R u40 Z2453 40),Z3651⟩,⟨(R u79 Z648 79),(R u98 Z1841 98),Z2733,Z3849⟩,⟨(R u82 Z997 82),(R (R Z2112 u73 73) u97 97),Z2997,Z3949⟩,⟨Z1227,Z2270,Z3321,Z4064⟩⟩,⟨⟨Z300,(R u63 Z1571 63),(R u34 (R u18 Z2551 18) 34),Z3737⟩,⟨(R Z719 u80 80),Z1905,Z2779,Z3879⟩,⟨(R u69 Z1057 69),(R u98 Z2163 98),(R u127 (R u123 Z3063 123) 127),Z3999⟩,⟨Z1274,(R (R Z2323 u111 111) u125 125),Z3488,Z4108⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R u98 Z1737 98),Z2624,Z3786⟩,⟨Z795,(R (R (R Z2005 u104 104) u111 111) u119 119),Z2898,Z3908⟩,⟨(R u82 Z1115 82),(R Z2218 u111 111),Z3196,Z4028⟩,⟨(R (R Z1364 u28 28) u59 59),Z2345,Z3546,Z4124⟩⟩,⟨⟨(R u79 Z544 79),Z1778,Z2678,Z3813⟩,⟨Z917,(R u40 Z2030 40),(R u123 Z2952 123),Z3929⟩,⟨Z1182,Z2250,(R u63 Z3246 63),Z4046⟩,⟨Z1478,Z2371,Z3613,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4160,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,Z1533,(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z3686⟩,⟨(R u79 (R u69 Z658 69) 79),Z1855,(R (R Z2750 u119 119) u125 125),Z3860⟩,⟨(R u82 Z1008 82),(R u34 Z2122 34),Z3010,Z3953⟩,⟨Z1239,Z2274,Z3328,Z4085⟩⟩,⟨⟨(R u79 (R u69 Z328 69) 79),(R u32 (R Z1629 u28 28) 32),(R u98 (R u82 Z2577 82) 98),Z3745⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u40 (R u34 Z1916 34) 40),Z2787,Z3883⟩,⟨(R u69 Z1065 69),Z2179,(R Z3092 u59 59),Z4011⟩,⟨(R u18 Z1297 18),(R (R Z2328 u111 111) u125 125),Z3496,Z4112⟩⟩,⟨⟨(R u1 Z421 1),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u123 Z2640 123),Z3794⟩,⟨(R u18 (R u1 Z836 1) 18),(R u40 Z2013 40),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3912⟩,⟨Z1141,Z2227,(R Z3201 u61 61),Z4032⟩,⟨(R u123 Z1383 123),Z2357,Z3566,Z4128⟩⟩,⟨⟨Z565,Z1799,Z2691,Z3826⟩,⟨Z935,Z2067,Z2966,Z3933⟩,⟨(R u32 Z1190 32),Z2255,(R u63 Z3267 63),Z4051⟩,⟨(R (R Z1497 u95 95) u125 125),(R u63 Z2385 63),Z3617,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4149,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u32 Z1503 32),(R u63 Z2399 63),Z3633⟩,⟨Z625,(R u40 (R u34 Z1811 34) 40),Z2710,Z3837⟩,⟨Z950,Z2080,Z2977,Z3938⟩,⟨(R u32 Z1200 32),Z2261,(R u63 Z3272 63),Z4057⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4165,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,(R Z1547 u96 96),Z2511,Z3719⟩,⟨Z672,Z1880,Z2757,Z3868⟩,⟨Z1027,(R u98 Z2145 98),(R u127 (R u123 Z3050 123) 127),Z3958⟩,⟨Z1248,(R Z2297 u61 61),Z3341,Z4099⟩⟩,⟨⟨(R u79 (R u69 Z341 69) 79),(R u34 (R u1 Z1666 1) 34),Z2598,Z3762⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1948 98),Z2805,Z3896⟩,⟨(R u18 Z1087 18),(R Z2196 u59 59),(R u123 Z3105 123),Z4020⟩,⟨(R u82 Z1323 82),Z2333,Z3521,Z4117⟩⟩,⟨⟨Z515,Z1763,Z2655,Z3801⟩,⟨(R u82 Z906 82),(R u40 Z2019 40),Z2922,Z3917⟩,⟨Z1167,Z2232,(R (R Z3225 u125 125) u128 128),Z4039⟩,⟨Z1452,Z2363,Z3578,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4153,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1512 32),(R u40 Z2449 40),Z3641⟩,⟨(R (R Z640 u5 5) u15 15),(R u98 Z1829 98),(R (R Z2724 u55 55) u61 61),Z3845⟩,⟨(R u18 Z971 18),Z2091,Z2990,Z3944⟩,⟨Z1215,Z2267,Z3318,Z4061⟩⟩,⟨⟨(R u69 Z275 69),(R u63 (R u32 Z1562 32) 63),(R (R Z2537 u81 81) u97 97),Z3725⟩,⟨Z695,(R u69 Z1893 69),Z2767,Z3876⟩,⟨(R Z1046 u5 5),(R u98 Z2154 98),(R u127 (R u123 Z3057 123) 127),Z3983⟩,⟨Z1260,Z2307,Z3441,Z4105⟩⟩,⟨⟨(R u40 Z369 40),(R u34 (R Z1729 u2 2) 34),(R (R Z2619 u55 55) u59 59),Z3773⟩,⟨Z792,(R u40 Z1959 40),(R u40 Z2875 40),Z3904⟩,⟨(R u82 Z1107 82),(R u123 Z2210 123),Z3177,Z4025⟩,⟨Z1341,Z2342,Z3539,Z4121⟩⟩,⟨⟨Z532,Z1768,Z2665,Z3808⟩,⟨(R u82 Z912 82),(R u40 Z2026 40),(R (R Z2935 u59 59) u61 61),Z3924⟩,⟨(R (R Z1179 u95 95) u119 119),Z2240,(R Z3229 u128 128),Z4043⟩,⟨(R Z1470 u61 61),Z2368,Z3595,Z4137⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4157,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u32 Z1516 32),Z2458,Z3661⟩,⟨(R u69 Z652 69),(R Z1850 u104 104),Z2745,Z3854⟩,⟨(R u82 Z998 82),(R (R Z2114 u73 73) u97 97),Z2998,Z3950⟩,⟨(R Z1229 u96 96),Z2271,Z3324,Z4079⟩⟩,⟨⟨Z310,(R u32 Z1620 32),(R u34 (R u18 Z2557 18) 34),Z3738⟩,⟨(R Z720 u80 80),(R u40 (R u34 Z1906 34) 40),Z2781,Z3880⟩,⟨Z1058,Z2170,(R u123 Z3068 123),Z4005⟩,⟨(R (R Z1285 u73 73) u81 81),(R Z2324 u111 111),Z3489,Z4109⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R u98 Z1739 98),(R u123 Z2629 123),Z3787⟩,⟨(R u32 Z796 32),(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3909⟩,⟨(R u82 Z1120 82),Z2223,(R Z3198 u61 61),Z4029⟩,⟨(R (R Z1366 u28 28) u59 59),Z2349,Z3555,Z4125⟩⟩,⟨⟨(R u79 Z545 79),Z1789,Z2679,Z3816⟩,⟨Z922,(R u40 Z2031 40),(R u123 Z2953 123),Z3930⟩,⟨(R u32 Z1184 32),Z2252,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4047⟩,⟨(R Z1494 u95 95),Z2374,Z3614,Z4141⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4161,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,Z1535,(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z3697⟩,⟨(R u79 (R u69 Z659 69) 79),Z1860,(R (R Z2752 u119 119) u125 125),Z3861⟩,⟨(R u82 Z1009 82),(R u34 Z2125 34),Z3013,Z3954⟩,⟨Z1241,Z2276,Z3333,Z4091⟩⟩,⟨⟨(R u69 Z330 69),(R u32 Z1630 32),(R u98 (R u82 Z2583 82) 98),Z3756⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u40 (R u34 Z1917 34) 40),Z2793,Z3884⟩,⟨(R u69 Z1069 69),Z2185,(R (R Z3093 u28 28) u59 59),Z4013⟩,⟨(R u18 Z1306 18),Z2329,Z3498,Z4113⟩⟩,⟨⟨(R u1 Z426 1),Z1746,(R Z2643 u119 119),Z3795⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 Z2014 40),(R (R Z2911 u104 104) u128 128),Z3913⟩,⟨(R Z1151 u55 55),Z2228,Z3220,Z4033⟩,⟨(R u123 Z1387 123),Z2358,Z3572,Z4129⟩⟩,⟨⟨Z572,(R u40 (R u34 Z1800 34) 40),Z2692,Z3829⟩,⟨Z937,Z2070,Z2968,Z3934⟩,⟨(R u32 Z1191 32),Z2256,(R u63 (R u32 Z3268 32) 63),Z4053⟩,⟨(R (R Z1499 u95 95) u125 125),(R u63 Z2388 63),Z3618,Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4150,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z1504 32),Z2435,Z3635⟩,⟨Z628,(R u34 Z1813 34),Z2719,Z3840⟩,⟨Z961,Z2083,Z2978,Z3939⟩,⟨(R u32 Z1202 32),Z2262,(R u63 (R u32 Z3273 32) 63),Z4058⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4166,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,(R Z1552 u96 96),Z2512,Z3721⟩,⟨Z674,Z1881,Z2761,Z3873⟩,⟨Z1032,(R u98 Z2148 98),(R u127 (R u123 Z3051 123) 127),Z3959⟩,⟨Z1251,(R Z2299 u61 61),Z3384,Z4101⟩⟩,⟨⟨(R u69 Z342 69),(R u34 (R u1 Z1668 1) 34),Z2604,Z3763⟩,⟨(R u32 Z789 32),(R u98 Z1949 98),Z2859,Z3900⟩,⟨(R u18 Z1089 18),Z2200,Z3111,Z4022⟩,⟨(R u82 Z1325 82),Z2337,Z3524,Z4118⟩⟩,⟨⟨Z521,Z1764,Z2656,Z3803⟩,⟨(R u82 Z907 82),(R u40 Z2020 40),Z2932,Z3918⟩,⟨(R Z1176 u95 95),Z2233,(R (R Z3226 u125 125) u128 128),Z4040⟩,⟨Z1453,Z2364,Z3579,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4154,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1513 32),(R u40 Z2450 40),Z3642⟩,⟨(R u79 (R u69 Z646 69) 79),(R u98 Z1839 98),(R (R Z2726 u55 55) u61 61),Z3847⟩,⟨(R u18 Z974 18),Z2096,Z2991,Z3945⟩,⟨Z1218,Z2268,Z3319,Z4062⟩⟩,⟨⟨(R u69 Z277 69),(R u63 Z1566 63),(R (R Z2538 u81 81) u97 97),Z3733⟩,⟨Z706,(R u69 Z1894 69),Z2768,Z3877⟩,⟨(R Z1048 u5 5),(R u98 Z2157 98),(R u127 (R u123 Z3061 123) 127),Z3985⟩,⟨Z1262,Z2309,Z3445,Z4106⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R u98 Z1735 98),(R (R Z2620 u55 55) u59 59),Z3774⟩,⟨(R u32 Z793 32),Z1976,(R u40 Z2878 40),Z3906⟩,⟨(R u82 Z1109 82),(R u123 Z2212 123),Z3194,Z4026⟩,⟨Z1355,Z2343,Z3540,Z4122⟩⟩,⟨⟨(R Z533 u15 15),Z1769,Z2670,Z3809⟩,⟨(R u82 Z914 82),(R u40 Z2028 40),(R (R Z2938 u59 59) u61 61),Z3926⟩,⟨(R (R Z1180 u95 95) u119 119),Z2242,(R u63 Z3235 63),Z4044⟩,⟨(R Z1471 u61 61),Z2369,Z3596,Z4138⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4158,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1525,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3683⟩,⟨(R u69 Z653 69),Z1852,(R (R Z2747 u119 119) u125 125),Z3858⟩,⟨(R u82 Z1000 82),Z2117,Z3003,Z3951⟩,⟨Z1235,Z2272,Z3325,Z4081⟩⟩,⟨⟨Z319,(R u32 (R Z1627 u28 28) 32),(R u34 (R u18 Z2560 18) 34),Z3739⟩,⟨(R Z721 u80 80),(R u34 Z1910 34),Z2782,Z3881⟩,⟨(R u69 Z1063 69),Z2172,Z3071,Z4007⟩,⟨Z1288,(R (R Z2325 u111 111) u125 125),Z3493,Z4110⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1740 98),Z2630,Z3789⟩,⟨(R u32 Z797 32),(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R Z2907 u119 119) u128 128),Z3910⟩,⟨Z1129,Z2224,(R Z3199 u61 61),Z4030⟩,⟨(R Z1367 u59 59),Z2354,Z3559,Z4126⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z1796 u67 67) u97 97),Z2680,Z3817⟩,⟨Z926,Z2064,(R Z2963 u125 125),Z3931⟩,⟨(R u32 Z1187 32),Z2253,(R u63 Z3265 63),Z4048⟩,⟨(R (R Z1495 u95 95) u125 125),Z2375,Z3615,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4162,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,Z1536,(R (R (R Z2487 u80 80) u104 104) u128 128),Z3703⟩,⟨(R u79 Z660 79),Z1866,Z2753,Z3863⟩,⟨(R u82 Z1012 82),(R u34 Z2128 34),Z3015,Z3955⟩,⟨Z1242,Z2277,Z3335,Z4093⟩⟩,⟨⟨(R u79 Z334 79),(R u32 (R Z1631 u28 28) 32),(R u98 (R u82 Z2586 82) 98),Z3758⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u34 Z1922 34),Z2794,Z3885⟩,⟨(R Z1071 u81 81),(R Z2191 u59 59),(R (R Z3094 u28 28) u59 59),Z4015⟩,⟨(R Z1311 u28 28),Z2330,Z3500,Z4114⟩⟩,⟨⟨Z469,Z1751,Z2647,Z3797⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 Z2016 40),Z2912,Z3914⟩,⟨(R Z1153 u55 55),Z2229,Z3221,Z4034⟩,⟨Z1436,Z2359,Z3574,Z4130⟩⟩,⟨⟨Z600,(R u34 Z1801 34),Z2697,Z3830⟩,⟨Z938,Z2074,Z2969,Z3935⟩,⟨(R u32 Z1196 32),Z2257,(R u63 Z3269 63),Z4054⟩,⟨Z1500,(R u63 Z2390 63),Z3619,Z4146⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
