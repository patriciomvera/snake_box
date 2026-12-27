import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 105565599039546) (lf 90119) (lf 90119)) (lf 62125695672337) (lf 132506252353737) (lf 3277077)) (node (lf 7600770206283894702214) (lf 35737953558581) (lf 53332555817045) (lf 3342667)) (node (lf 120407194837147) (lf 1532087) (lf 136905372803273) (lf 3539321)) (node (lf 1482921) (lf 113813212455051) (lf 134706483716307) (lf 10940039198))) (node (node (node (lf 10134560903) (lf 126456722931776) (lf 10134560903) (lf 10134560903)) (lf 32439284441139) (lf 133605361361107) (lf 3309861)) (node (lf 14161240211) (lf 136902151184553) (lf 106390194929471084095537232) (lf 3539291)) (node (lf 10478164998020038606860) (lf 581699) (lf 1630361895557480490) (lf 100065222246416)) (node (lf 3288670247) (lf 7315497035) (lf 16712114389) (lf 1425571))) (node (node (node (lf 5033287691) (lf 126457662455886) (lf 5033287691) (lf 5033287691)) (lf 1482805) (lf 16443416725) (lf 3424567)) (node (lf 30238650327047) (lf 12685107379) (lf 893029) (lf 3260777)) (node (lf 15100797085) (lf 127007486189767) (lf 16175177963) (lf 10939990040)) (node (lf 58827831861259) (lf 12322848423038629232654) (lf 16443613373) (lf 15704809578))) (node (node (node (lf 17043571204103) (lf 133055940280416) (lf 17043571204103) (lf 17043571204103)) (lf 1499191) (lf 1794139) (lf 3506497)) (node (lf 1269787) (lf 11658617006051033448476) (lf 127558852591782) (lf 3482023)) (node (lf 1008911880251703440) (lf 15638077641) (lf 13577380161131920359472) (lf 10469269532)) (node (lf 12684992683) (lf 62128917192781) (lf 3187075) (lf 15704899690)))) (node (node (node (node (lf 1204359) (lf 123157785346106) (lf 1204359) (lf 1204359)) (lf 11215908654132547092496) (lf 8265082710607389065360) (lf 3293467)) (node (lf 5570207763) (lf 66524279136297) (lf 51133398229021) (lf 3539279)) (node (lf 120407194820755) (lf 1499295) (lf 1117024664621465768) (lf 3359103)) (node (lf 56628540153895) (lf 129207314800843) (lf 133605831098546) (lf 105563719991326))) (node (node (node (lf 11208417415) (lf 136352327729216) (lf 11208417415) (lf 11208417415)) (lf 63225475784723) (lf 133605361344659) (lf 3309863)) (node (lf 10182981059645284720658) (lf 9150449853405433594008) (lf 1843408) (lf 3318163)) (node (lf 846763051944411276) (lf 630857) (lf 129758144512202) (lf 113259361976336)) (node (lf 7046832169) (lf 14027432139) (lf 66528306077785) (lf 12483584058))) (node (node (node (lf 10403045515) (lf 136353267253326) (lf 10403045515) (lf 10403045515)) (lf 4094107701) (lf 14094483606) (lf 3359035)) (node (lf 10268893319) (lf 103916399583387) (lf 57731273482279) (lf 3441003)) (node (lf 15101075615) (lf 15503843527) (lf 15906726061) (lf 105563317338136)) (node (lf 129204361715851) (lf 936862535504150670) (lf 1933500) (lf 16241680498))) (node (node (node (lf 9961593089371192508422) (lf 16107044965) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1396146674501828646) (lf 50033349713947) (lf 3195205)) (node (lf 50029859676187) (lf 12685107373) (lf 62129454243913) (lf 3424627)) (node (lf 417827) (lf 1663051) (lf 132506990739664) (lf 105563585773596)) (node (lf 12684992653) (lf 123709085573325) (lf 3285391) (lf 102266795671606)))) (node (node (node (node (lf 1335443) (lf 131953878499386) (lf 1335443) (lf 1335443)) (lf 132504104607919) (lf 63228026200147) (lf 3440927)) (node (lf 5570453523) (lf 66524816023593) (lf 6510338139) (lf 3277139)) (node (lf 120409073868939) (lf 35738222010417) (lf 1925227) (lf 3473791)) (node (lf 127005338443943) (lf 1053962173398221003) (lf 66528305913909) (lf 123155906297886))) (node (node (node (lf 40133852274697) (lf 15435874371) (lf 40133852274697) (lf 40133852274697)) (lf 63225878437907) (lf 6241820755) (lf 3309867)) (node (lf 954862087250813074) (lf 33539064487963) (lf 106994141352965631956762658) (lf 3514795)) (node (lf 1288081172555055126) (lf 1745101) (lf 1062978719843958954) (lf 126453501706256)) (node (lf 15637749927) (lf 1062963875027697804) (lf 13872528070710125068344) (lf 13825761358))) (node (node (node (lf 13624369291) (lf 128657491050586) (lf 13624369291) (lf 13624369291)) (lf 93091568025198314593337364) (lf 14094483606) (lf 3522875)) (node (lf 10671546503) (lf 846779546229620890) (lf 1612345298024710182) (lf 3178861)) (node (lf 12953297041) (lf 1646665) (lf 1080994218401956012) (lf 123155503644696)) (node (lf 3288703019) (lf 1712209) (lf 25636634718) (lf 12483674170))) (node (node (node (lf 113810124972175) (lf 133056342933606) (lf 113810124972175) (lf 113810124972175)) (lf 12416639155) (lf 12765570287405265141786) (lf 3342661)) (node (lf 32437673615371) (lf 12953559197) (lf 108807456308923179341512744) (lf 3178869)) (node (lf 1466531) (lf 58829979639883) (lf 1085497268139327664) (lf 123155772080156)) (node (lf 11879702695) (lf 132505178595529) (lf 3449251) (lf 119858981978166)))) (node (node (node (node (lf 2617368583) (lf 113262583201856) (lf 2617368583) (lf 2617368583)) (lf 132504104607913) (lf 12470512450370236071954) (lf 3178789)) (node (lf 10403111059) (lf 136901614297257) (lf 6376087583) (lf 3359067)) (node (lf 8043618171440365453450) (lf 1581245) (lf 58830516477995) (lf 85771570872336)) (node (lf 6715398561535624495238) (lf 1053962173398212746) (lf 136905641320661) (lf 131951999451166))) (node (node (node (lf 900812294115631238) (lf 16643981379) (lf 900812294115631238) (lf 900812294115631238)) (lf 133603213615283) (lf 5973385237) (lf 3277107)) (node (lf 30238247673875) (lf 1414163272303001642) (lf 133056343859362) (lf 3342691)) (node (lf 1302683) (lf 56630151012359) (lf 62129722712109) (lf 136349106503696)) (node (lf 15637749897) (lf 12322848423588720623686) (lf 136905574121656) (lf 15033720928))) (node (node (node (lf 112711552966797) (lf 15033213024) (lf 112711552966797) (lf 112711552966797)) (lf 12685090997) (lf 53332287234073) (lf 3375425)) (node (lf 48932092846101) (lf 35738222026781) (lf 127558852821190) (lf 3285391)) (node (lf 15101075609) (lf 7047094345) (lf 62129454063665) (lf 131951596797976)) (node (lf 3288702989) (lf 62127843434569) (lf 8657969249) (lf 14631157850))) (node (node (node (lf 113810124955783) (lf 136355146301546) (lf 113810124955783) (lf 113810124955783)) (lf 12282388631) (lf 14698561690) (lf 3342663)) (node (lf 50031738707979) (lf 1581243) (lf 132506789404873) (lf 3252619)) (node (lf 1384611) (lf 99740291179273090748661770) (lf 1666395641519816786) (lf 131951865233436)) (node (lf 792729753094504590) (lf 132505178595473) (lf 3383707) (lf 128655075131446))))) (node (node (node (node (node (lf 286739) (lf 12482797626) (lf 286739) (lf 286739)) (lf 35737416572945) (lf 123709085524113) (lf 3211543)) (node (lf 1187857) (lf 35737953558569) (lf 53332555817037) (lf 3359055)) (node (lf 120407060603027) (lf 1532079) (lf 136905372803241) (lf 3187075)) (node (lf 1482925) (lf 129207314784459) (lf 134156727894226) (lf 11678236702))) (node (node (node (lf 11208302727) (lf 128655746220096) (lf 11208302727) (lf 11208302727)) (lf 63225610018867) (lf 16309248211) (lf 3326245)) (node (lf 14161436819) (lf 136901614182553) (lf 12987084341976450695256) (lf 3178845)) (node (lf 12684861595) (lf 614467) (lf 130307900334283) (lf 102264245534736)) (node (lf 3825541159) (lf 6241787981) (lf 16712114357) (lf 12214255651))) (node (node (node (lf 2885902347) (lf 128656685744206) (lf 2885902347) (lf 2885902347)) (lf 3825639475) (lf 134154714497172) (lf 3473719)) (node (lf 10256632912558071889926) (lf 12685107371) (lf 958565) (lf 3309929)) (node (lf 10671562897) (lf 113812943986823) (lf 132507057873101) (lf 11678187544)) (node (lf 10994520700901422022666) (lf 114912858300615) (lf 1999084) (lf 16107044899))) (node (node (node (lf 43432789811215) (lf 136354475212896) (lf 43432789811215) (lf 43432789811215)) (lf 31339772796967) (lf 51133398278219) (lf 3522881)) (node (lf 17044376608787) (lf 11658630518499183001628) (lf 127008761233574) (lf 3539313)) (node (lf 1008911880117485712) (lf 14027399305) (lf 132507057856721) (lf 11678220316)) (node (lf 15906218155) (lf 62128917192777) (lf 3195139) (lf 16107552880)))) (node (node (node (node (lf 1335431) (lf 12483076154) (lf 1335431) (lf 1335431)) (lf 11216124826914660876304) (lf 8855378520966094717072) (lf 3522845)) (node (lf 3422740499) (lf 66524279136281) (lf 53332555767837) (lf 3211601)) (node (lf 120407194820747) (lf 1433759) (lf 1080992019110232232) (lf 3383707)) (node (lf 56628540137479) (lf 120410416439435) (lf 2007157) (lf 10603749406))) (node (node (node (lf 13355901063) (lf 13825065027) (lf 13355901063) (lf 13355901063)) (lf 32439284424723) (lf 1089990970819895442) (lf 3162411)) (node (lf 86321931657363) (lf 9150449853405433495704) (lf 1859683) (lf 3375457)) (node (lf 1302559) (lf 11953940565911115726914) (lf 129758144512170) (lf 119856431841296)) (node (lf 7046897705) (lf 15906480331) (lf 66527500640313) (lf 12885426211))) (node (node (node (lf 11476787339) (lf 123159932829786) (lf 11476787339) (lf 11476787339)) (lf 3825639445) (lf 1720470) (lf 3391803)) (node (lf 12282175639) (lf 12550824107) (lf 1612345848116297798) (lf 3457387)) (node (lf 10537345169) (lf 13893165191) (lf 16175177933) (lf 10201096216)) (node (lf 6862972516324592599178) (lf 114363102478478) (lf 16376496316) (lf 16643981347))) (node (node (node (lf 113809185431691) (lf 16241279077) (lf 113809185431691) (lf 113809185431691)) (lf 1396146674501828630) (lf 12765570287955625001034) (lf 3227973)) (node (lf 50031738724379) (lf 12685107357) (lf 66527500755017) (lf 3473779)) (node (lf 811043) (lf 50033081294923) (lf 132506990739632) (lf 10469531676)) (node (lf 15906349229) (lf 132505178595533) (lf 3293443) (lf 105565330604086)))) (node (node (node (node (lf 89070240874630) (lf 133053390143546) (lf 89070240874630) (lf 89070240874630)) (lf 132503030849681) (lf 63227623530515) (lf 3473695)) (node (lf 10403094675) (lf 66524816023577) (lf 6510338127) (lf 3293523)) (node (lf 6862900449933387776138) (lf 1441222253865304120) (lf 59930565173323) (lf 3506559)) (node (lf 127005875314855) (lf 981897982156300426) (lf 13724904574675183108148) (lf 10604027934))) (node (node (node (lf 110510650499207) (lf 15704342595) (lf 110510650499207) (lf 110510650499207)) (lf 92484965266054652776169490) (lf 7852433491) (lf 3211569)) (node (lf 954862087519248530) (lf 33539064422427) (lf 106994141370980030466244642) (lf 3539297)) (node (lf 1288081172555055118) (lf 14228750536) (lf 129207784521898) (lf 128652524994576)) (node (lf 12416589993) (lf 1695823) (lf 13872528070709319761976) (lf 14630469667))) (node (node (node (lf 13624500363) (lf 131956025983066) (lf 13624500363) (lf 13624500363)) (lf 12416622771) (lf 66526963769429) (lf 3178813)) (node (lf 12282224791) (lf 1548349) (lf 128108608643271) (lf 3244397)) (node (lf 15100780689) (lf 5973286983) (lf 1974385) (lf 10201374744)) (node (lf 4094009387) (lf 53331750412365) (lf 8658034801) (lf 12886327360))) (node (node (node (lf 113811198713999) (lf 136354877866086) (lf 113811198713999) (lf 113811198713999)) (lf 12416639143) (lf 120410684874907) (lf 3162439)) (node (lf 50029859659787) (lf 12685058205) (lf 108807751456828358694338600) (lf 3277173)) (node (lf 1859747) (lf 50033081278475) (lf 1990771) (lf 10469810204)) (node (lf 11879702671) (lf 114912858284177) (lf 3482023) (lf 123157516910646)))) (node (node (node (node (lf 4764852231) (lf 119859653066816) (lf 4764852231) (lf 4764852231)) (lf 132503030800529) (lf 14698586323) (lf 3195173)) (node (lf 12013723795) (lf 136901614297241) (lf 6375989279) (lf 3391835)) (node (lf 8043618172539877081226) (lf 1581241) (lf 1630362445917470794) (lf 86871082516496)) (node (lf 8486322021408760414342) (lf 1679437) (lf 136905641320629) (lf 133051511095326))) (node (node (node (lf 1138699) (lf 119860592590926) (lf 1138699) (lf 1138699)) (lf 133602945163411) (lf 7852499029) (lf 3391797)) (node (lf 17044108140551) (lf 1414163272303001626) (lf 133056612294818) (lf 3359079)) (node (lf 1302679) (lf 12027628456416746422278) (lf 59930564993069) (lf 85772107743256)) (node (lf 8560118009301034123400) (lf 100948774286038799349235726) (lf 16712106168) (lf 15435874339))) (node (node (node (lf 918828891648401546) (lf 126458870415456) (lf 918828891648401546) (lf 918828891648401546)) (lf 16443187381) (lf 66526963769369) (lf 3408193)) (node (lf 10330573028832560988168) (lf 33539064438813) (lf 127558852821158) (lf 3375473)) (node (lf 15101075601) (lf 7047159881) (lf 13577380161132188991568) (lf 133051108442136)) (node (lf 7315267629) (lf 62128917192783) (lf 8657969217) (lf 15033811040))) (node (node (node (lf 113811198697607) (lf 133057014022256) (lf 113811198697607) (lf 113811198697607)) (lf 12282290327) (lf 14698496154) (lf 3162443)) (node (lf 85231410240267290920763402) (lf 1581239) (lf 132506789404841) (lf 3375481)) (node (lf 1417379) (lf 99740291233316286277107722) (lf 1666395641519816754) (lf 133051376877596)) (node (lf 1450033) (lf 132506252353741) (lf 3211535) (lf 131953610063926))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 113262180548666) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 62126769446953) (lf 132505178546321) (lf 3375385)) (node (lf 44533509398543) (lf 35737953558553) (lf 53332555816989) (lf 3457359)) (node (lf 120407060603019) (lf 1532063) (lf 132506789159081) (lf 3219847)) (node (lf 98967590600866) (lf 120410282221707) (lf 134156727894194) (lf 100066161770526))) (node (node (node (lf 10134610055) (lf 131954281152576) (lf 10134610055) (lf 10134610055)) (lf 32439150206995) (lf 14698569875) (lf 3162407)) (node (lf 7748434236364146507923) (lf 7084382990303170461848) (lf 12987084341976450695248) (lf 3244381)) (node (lf 103914386186389) (lf 680003) (lf 130307900137643) (lf 105562780467216)) (node (lf 7046766631) (lf 7315529805) (lf 1117027414004367540) (lf 12215148598))) (node (node (node (lf 5033385995) (lf 131955220676686) (lf 5033385995) (lf 5033385995)) (lf 4094074931) (lf 14161600663) (lf 3506487)) (node (lf 10268893331) (lf 12685107355) (lf 1892455) (lf 3342697)) (node (lf 15100797081) (lf 15503794375) (lf 132507057873069) (lf 100065759117336)) (node (lf 10994736873683535806474) (lf 114912858300559) (lf 16376496316) (lf 16107462768))) (node (node (node (lf 43432789794827) (lf 15435874405) (lf 43432789794827) (lf 43432789794827)) (lf 31339772796951) (lf 51133398278171) (lf 3547567)) (node (lf 17044376608779) (lf 12953559227) (lf 1908841) (lf 3359091)) (node (lf 319523) (lf 15638012041) (lf 132507057856689) (lf 100066027552796)) (node (lf 12685025453) (lf 62128917192721) (lf 3227907) (lf 16241770610)))) (node (node (node (node (lf 1204363) (lf 126456320278586) (lf 1204363) (lf 1204363)) (lf 132503030849709) (lf 8855446076609772716176) (lf 3359007)) (node (lf 5570224147) (lf 35737953542169) (lf 53332555702301) (lf 3244369)) (node (lf 120409073901723) (lf 864793395251757214) (lf 1117020816129196200) (lf 3408255)) (node (lf 10846928731713944436742) (lf 129206509461643) (lf 66528306159701) (lf 113260301500446))) (node (node (node (lf 13356032135) (lf 14630469699) (lf 13356032135) (lf 13356032135)) (lf 63225878470707) (lf 1744981) (lf 3195179)) (node (lf 117108525670547) (lf 9150449853405299277976) (lf 63229100089443) (lf 3440993)) (node (lf 17044242358287) (lf 1679561) (lf 1062978719843958954) (lf 123154966773776)) (node (lf 11879653543) (lf 15906513101) (lf 13872528070710125199448) (lf 12886237248))) (node (node (node (lf 13624270987) (lf 14630559834) (lf 13624270987) (lf 13624270987)) (lf 7852204085) (lf 14094483606) (lf 3440955)) (node (lf 10671546515) (lf 12550824091) (lf 1612345848116297766) (lf 3506539)) (node (lf 12953297049) (lf 15503777927) (lf 16175177901) (lf 113259898847256)) (node (lf 8633913990596238000266) (lf 114363102445710) (lf 16376496316) (lf 16644333688))) (node (node (node (lf 87420906365063) (lf 16643981413) (lf 87420906365063) (lf 87420906365063)) (lf 1396146674501730326) (lf 12765570287955625000986) (lf 3260741)) (node (lf 32437673615379) (lf 12953559221) (lf 66527500754985) (lf 3506547)) (node (lf 1368227) (lf 58829174317131) (lf 132506990543024) (lf 113260167282716)) (node (lf 11879702699) (lf 114912858316945) (lf 3326211) (lf 12214362166)))) (node (node (node (node (lf 1105927) (lf 136351925076026) (lf 1105927) (lf 1105927)) (lf 132504104607917) (lf 63228026183699) (lf 3490079)) (node (lf 12013707411) (lf 136901614297269) (lf 6510338079) (lf 3342675)) (node (lf 8043618172539944263826) (lf 1441222253865304112) (lf 59930565173291) (lf 3539327)) (node (lf 127004935774343) (lf 1053955576194228362) (lf 13724918087123332661300) (lf 126454441230366))) (node (node (node (lf 92919001325703) (lf 16107044931) (lf 92919001325703) (lf 92919001325703)) (lf 92487031301390908245950482) (lf 6241853525) (lf 3244337)) (node (lf 1237015) (lf 32439015923739) (lf 133606435250403) (lf 3162467)) (node (lf 1288081172555022350) (lf 1630279) (lf 1941613) (lf 131951059927056)) (node (lf 15637815465) (lf 44535523139655) (lf 136905641238713) (lf 14631067738))) (node (node (node (lf 7453250302387237781643) (lf 133055537627226) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12685058227) (lf 53332287332377) (lf 3277117)) (node (lf 12282159239) (lf 35738222026805) (lf 128108608643239) (lf 3309933)) (node (lf 15101075613) (lf 7047028807) (lf 62129722695761) (lf 126454038577176)) (node (lf 7315234859) (lf 62127843434573) (lf 8658034785) (lf 1425475))) (node (node (node (lf 113810124955787) (lf 131957099724906) (lf 113810124955787) (lf 113810124955787)) (lf 12416639127) (lf 14698561738) (lf 3211591)) (node (lf 50031738740763) (lf 12684992669) (lf 108807751488355205353373736) (lf 3309941)) (node (lf 434221) (lf 58829174300683) (lf 64329148424243) (lf 126454307012636)) (node (lf 11745452199) (lf 132506252353743) (lf 3514795) (lf 12214640694)))) (node (node (node (node (lf 2617434119) (lf 123158187999296) (lf 2617434119) (lf 2617434119)) (lf 8855301943827363070096) (lf 16309199059) (lf 3227941)) (node (lf 14161207443) (lf 136902151184565) (lf 1843297) (lf 3440987)) (node (lf 1286173) (lf 1581233) (lf 1630362445917470762) (lf 9663963152)) (node (lf 8486322024707295297670) (lf 5436448843) (lf 16443662549) (lf 136350046027806))) (node (node (node (lf 1812062219) (lf 123159127523406) (lf 1812062219) (lf 1812062219)) (lf 133603213598867) (lf 16443416787) (lf 3359031)) (node (lf 30238650343447) (lf 1414163272302936090) (lf 827491) (lf 3424615)) (node (lf 10671546511) (lf 12027736542807803314182) (lf 13429720636300764741676) (lf 86871619387416)) (node (lf 1400875) (lf 12322848423588720623630) (lf 16712007864) (lf 15436374118))) (node (node (node (lf 1171471) (lf 128657893703776) (lf 1171471) (lf 1171471)) (lf 16443220149) (lf 66526426767385) (lf 3440961)) (node (lf 12416393367) (lf 35738221977629) (lf 1044962122311188646) (lf 3441009)) (node (lf 864778000343957648) (lf 14027399367) (lf 13577380161132188991536) (lf 136349643374616)) (node (lf 7315365933) (lf 53331750412305) (lf 8657838145) (lf 1425509))) (node (node (node (lf 113811198828687) (lf 136355548954736) (lf 113811198828687) (lf 113811198828687)) (lf 828762948696850582) (lf 120410617757850) (lf 3195211)) (node (lf 85232590957988797898440714) (lf 1581231) (lf 136904835915977) (lf 3424633)) (node (lf 1482915) (lf 120410416455883) (lf 1666395641519685682) (lf 136349911810076)) (node (lf 35737416605713) (lf 123709085556881) (lf 3244303) (lf 133053121708086))))) (node (node (node (node (node (lf 1138823) (lf 119859250413626) (lf 1138823) (lf 1138823)) (lf 62126769446929) (lf 132506252353681) (lf 3244315)) (node (lf 1204243) (lf 66524816023607) (lf 51133398294557) (lf 3490127)) (node (lf 120409073885339) (lf 1499311) (lf 136904835670185) (lf 3416479)) (node (lf 1368103) (lf 129206375243915) (lf 134156727763122) (lf 102265185058846))) (node (node (node (lf 13355835527) (lf 133053792796736) (lf 13355835527) (lf 13355835527)) (lf 63225878454323) (lf 16309182611) (lf 3211559)) (node (lf 46732801122323) (lf 9150449853405433594024) (lf 12987084341976450662480) (lf 3342685)) (node (lf 12684861589) (lf 811075) (lf 129207851638955) (lf 9664225296)) (node (lf 3825606697) (lf 7315628109) (lf 2039929) (lf 12482723875))) (node (node (node (lf 9597722763) (lf 133054732320846) (lf 9597722763) (lf 9597722763)) (lf 7852171315) (lf 1720518) (lf 3522871)) (node (lf 10671562903) (lf 103916399648939) (lf 57731273482311) (lf 3391851)) (node (lf 15100797073) (lf 13490512007) (lf 15906726093) (lf 102264782405656)) (node (lf 129204361732267) (lf 114363102478534) (lf 1999036) (lf 16241279011))) (node (node (node (lf 43432789794823) (lf 15704342629) (lf 43432789794823) (lf 43432789794823)) (lf 30239992635415) (lf 51133398212635) (lf 3178821)) (node (lf 32437673631771) (lf 12685107381) (lf 66528037642343) (lf 3391859)) (node (lf 352291) (lf 1044949476249747592) (lf 132506789224625) (lf 102265050841116)) (node (lf 15906250925) (lf 101553901283135817486237712) (lf 3260675) (lf 16644423800)))) (node (node (node (node (lf 1335435) (lf 128655343566906) (lf 1335435) (lf 1335435)) (lf 132503030849705) (lf 1728595) (lf 3408159)) (node (lf 3422773267) (lf 66524816023605) (lf 12839352759550854397980) (lf 3162451)) (node (lf 120409073868947) (lf 1581121) (lf 1117024664621220008) (lf 3441023)) (node (lf 10847144904496058220550) (lf 129207314768011) (lf 66528306159669) (lf 119857371365406))) (node (node (node (lf 7305658333200028598407) (lf 15033172035) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 63225610002451) (lf 5973385299) (lf 3244331)) (node (lf 117108525703317) (lf 33539064487979) (lf 106993846205060452603936802) (lf 3490145)) (node (lf 10551960965571011592206) (lf 1745097) (lf 129758144315562) (lf 9664503824)) (node (lf 12416524455) (lf 14027432077) (lf 13872528070710125199416) (lf 13825064995))) (node (node (node (lf 11476885643) (lf 126458467762266) (lf 11476885643) (lf 11476885643)) (lf 7852236853) (lf 1622166) (lf 3473723)) (node (lf 12282159251) (lf 12550758555) (lf 1612345848116068390) (lf 3539307)) (node (lf 15100780697) (lf 1035941177416278150) (lf 15906480301) (lf 119856968712216)) (node (lf 1417261) (lf 113813011087502) (lf 1056863) (lf 12215238710))) (node (node (node (lf 113809185431687) (lf 131956831289446) (lf 113809185431687) (lf 113809185431687)) (lf 1396146124410372118) (lf 12765570287955624935450) (lf 3293509)) (node (lf 50029859659795) (lf 12953559213) (lf 66528037642281) (lf 3539315)) (node (lf 1400995) (lf 58829979623499) (lf 132506722107568) (lf 119857237147676)) (node (lf 97318524510351) (lf 123709085573321) (lf 3350935) (lf 113261912113206)))) (node (node (node (node (lf 1543626759) (lf 12885450816) (lf 1543626759) (lf 1543626759)) (lf 132503030833297) (lf 12470404363979179180050) (lf 3522847)) (node (lf 14161191059) (lf 136902151184567) (lf 6376087631) (lf 3211609)) (node (lf 8043618172539944263818) (lf 1441222253865271344) (lf 59930564976683) (lf 83572547584016)) (node (lf 127005338427527) (lf 1053962173263995018) (lf 16712114419) (lf 128653464518686))) (node (node (node (lf 110511187435657) (lf 16241279043) (lf 110511187435657) (lf 110511187435657)) (lf 92487031319405306755432466) (lf 7852466261) (lf 3162419)) (node (lf 17044108140563) (lf 11584825526706189451290) (lf 128658297348258) (lf 3309923)) (node (lf 10671579287) (lf 56630151028807) (lf 62129722712141) (lf 133050571571216)) (node (lf 15637881001) (lf 44535523139599) (lf 16712106216) (lf 15033172003))) (node (node (node (lf 95118293049483) (lf 136354072559706) (lf 95118293049483) (lf 95118293049483)) (lf 16443154611) (lf 66526963769417) (lf 3350935)) (node (lf 6715326495144419672198) (lf 35738222026797) (lf 128108608413863) (lf 3342701)) (node (lf 15100747921) (lf 5973352521) (lf 62129722499121) (lf 128653061865496)) (node (lf 4094042157) (lf 53331750412361) (lf 8658034753) (lf 13825851470))) (node (node (node (lf 113811198697611) (lf 133056611369066) (lf 113811198697611) (lf 113811198697611)) (lf 101717107859607) (lf 120410617757850) (lf 3293511)) (node (lf 50031738707987) (lf 7084401006900703232156) (lf 136905372803303) (lf 3342709)) (node (lf 10773348927599370633250) (lf 58829979607051) (lf 63228563054643) (lf 128653330300956)) (node (lf 11745452175) (lf 123709085573265) (lf 3547567) (lf 126456051843126)))) (node (node (node (node (lf 4765048839) (lf 12885729344) (lf 4765048839) (lf 4765048839)) (lf 1466419) (lf 14295916691) (lf 3260709)) (node (lf 12013756563) (lf 136901614280857) (lf 53332555800657) (lf 3490139)) (node (lf 10478164998020038606868) (lf 12953559225) (lf 1630362445917274154) (lf 11678122000)) (node (lf 1384489) (lf 6241755211) (lf 16443662517) (lf 1425443))) (node (node (node (lf 2885804043) (lf 13825253454) (lf 2885804043) (lf 2885804043)) (lf 6863008549520194945170) (lf 14295916693) (lf 3408183)) (node (lf 30238650327059) (lf 1414162721943142426) (lf 860261) (lf 3457383)) (node (lf 10671595673) (lf 13893181639) (lf 13429734148748914294828) (lf 10200834072)) (node (lf 58827831877675) (lf 12322848423588720590862) (lf 136905574121656) (lf 15704342563))) (node (node (node (lf 17043571204107) (lf 131956428636256) (lf 17043571204107) (lf 17043571204107)) (lf 16443154581) (lf 12691900403601361141784) (lf 3473729)) (node (lf 828746454143238280) (lf 35738221912093) (lf 1044962122311188646) (lf 3457393)) (node (lf 1008911880251736208) (lf 15638012103) (lf 13577380161132188794928) (lf 86871887822876)) (node (lf 11879686315) (lf 62127843434513) (lf 3162371) (lf 15436464230))) (node (node (node (lf 6420178585566483398790) (lf 136355683172466) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1515577) (lf 120410617757850) (lf 3244363)) (node (lf 87421711769747) (lf 1581215) (lf 136904835915945) (lf 3449251)) (node (lf 1417385) (lf 129206509478091) (lf 1666395090623021106) (lf 10603487262)) (node (lf 62126769446957) (lf 132505178579089) (lf 3326223) (lf 136351656640566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14f2440c423088d 0x81c3e948838982 0x14f2443c71f110b 0x22262ad856103b6) (w 0x222e1ed84930771 0x132a444c4c11111 0x1332446c321064e 0xf2a447c16502d6)) (q (w 0x111a448c3cf06ba 0x221c2b04893866a 0x225e38586ba912b 0x1964306c70b0c19) (w 0x218a44dc1311133 0x1d6244ec85b09ce 0x227e43e885f08b6 0x1244450c0f50261))) (q (q (w 0x228e42b879d102a 0xf2a452c04b00fd 0x17dc33148a787da 0xc5c2fa86609153) (w 0x1bfc37e48ab8c2a 0xc5a457c65d115b 0x3d440448b1840e 0x22d625a84d89167)) (q (w 0x1bf637e86ff0d59 0x125425348b7894e 0x22ee27385ac9173 0x22f642780f51019) (w 0x4d445fc60d0d55 0x230e38985d09183 0x4d4462c6150bea 0x17e438485d0918f)))) (q (q (q (w 0x22e2464c6fb0bf3 0x1c2c38448b9917e 0x129c45fc5d10d56 0x192638586489197) (w 0x5dc33786a90c41 0x23242d848cd8656 0x23462f986be919f 0x22e409848d389a2)) (q (w 0x22ee46488ba9173 0x143a46ac38908e9 0x108c23a48d78362 0x236e01283cc91b3) (w 0xd2c19983810025 0x1c2c36d48dd867e 0xfb41f9833291bf 0x238e1c0833291c3))) (q (q (w 0x4cc472c5f70c2d 0x239e2e8871501ea 0x1874474c6f90da5 0x19aa475c1770a7a) (w 0x14f6195853d11d2 0x23a642984850ef1 0x1dba476c2d90ef1 0x129a477c31305b2)) (q (w 0x32422748f187ca 0x23d607a813291e7 0x225247bc04908f5 0x12543c7489589ce) (w 0x12643c848f98922 0x158247cc8f91096 0xc5c25388fb8b56 0x23f632c86ab0db6))))) (q (q (q (q (w 0x8f60b8823d0025 0x9a231bc7030c6d 0xd7422748ff850e 0x156c46f86ba9203) (w 0x237e1f583328d77 0x4d2481c35d069e 0x94c11f4905817a 0x24263248658920f)) (q (w 0x161a485c5410ad1 0x1504294490d8b2e 0xbc41758800921f 0xbfc17e87829223) (w 0x1abe35886ae9227 0x1b8434249158cc2 0x1e442ee8788922f 0x1d242ee87509233))) (q (q (w 0x1a1e35886869237 0x4a2f8c5f10c81 0x1a62320c103020a 0x1c1c32546998e16) (w 0x20042ee8808923b 0x212c2ee881a923f 0x1ed63da80129243 0x4a491c7ad0025)) (q (w 0x1ea400949258f72 0x180436c861e8f53 0xf1a054c0a902ee 0x1c3c2e846018692) (w 0x24a61c58818924f 0x452495c37d08f5 0x11d208ac117001a 0xfa4199411780a2)))) (q (q (q (w 0x4a497c819125b 0x18f2498c1090216 0x17d4322463d8e16 0x1842499c61504da) (w 0xeb42e149358be2 0x1b8a49bc3330b4a 0x198e33185610bee 0xc5449cc5f90cb1)) (q (w 0x1e963d280129277 0x218a2fac5f50c29 0x24f63f9881d050e 0x187c11b85e90c71) (w 0x24fe333832a8bd3 0x17be0bb85ef0c45 0x11e2311c38b08f5 0x165c2dd4941813a))) (q (q (w 0x251645f84a49287 0x15a24a3c4250895 0x247431f49498a96 0x25362cb85849297) (w 0x1a0a4a7c4b50a55 0x1c1c34d46838e16 0x1e242eb879c92a3 0xccc1fd84a892a7)) (q (w 0x16ec2de85a10a02 0x255e19f83cc92ab 0x20a24acc5970b6d 0x184a4adc5d30bb6) (w 0x257e1df895d922e 0x25862e985d910c5 0x20a24b1c54b0ad9 0x218a4b2c81d0baa)))))) (q (q (q (q (q (w 0x25964b285dd0bae 0x1fa4b3c0c501bd 0x25a61e683c7009a 0x25ae3eb849b0f05) (w 0x1dd24b6c38b08e9 0x204a4b7c80d05b2 0x215a4b8c77b05b2 0x133a4b9c79d0932)) (q (w 0x126c424497589ce 0x22ac09a49778f3a 0x25e63d080129157 0x1e523d8c7b10025) (w 0x1e5a4bdc85b092a 0x25fe3cd897d895a 0x21844c0c4ad10b9 0x1e024c1c97f092a))) (q (q (w 0x212a3dcc7b9092a 0x15ba4c2c77101d2 0xbd409449039206 0x262620f844a930f) (w 0x262e0d681b10add 0x15b42b583610a19 0x1e540738774931b 0x1ac4389498f901a)) (q (w 0x175443e46158c2a 0x1b7a389c96110be 0x7ac29749618be6 0xcc4206499183c2) (w 0x6041544993865e 0x1bfc37442a98556 0x1b92326c64d0557 0xd2c1e646e58e16)))) (q (q (q (w 0x5fc0c182a6932b 0x1b9c383863e854f 0x26661a583ce932f 0x266e06880cd0025) (w 0x177a4cec3d10799 0x1430c899f8e06 0x1c1c37349a182ee 0x21e414388228dcf)) (q (w 0x17842ef80049347 0xa14143875c8bbf 0x1f3c14387d28bc3 0x269e1f88332934b) (w 0x12e22fbc5f70ca1 0x132413444b982e6 0x26ae1c483ce9353 0x10224d6c9970af9))) (q (q (w 0x26be2b5856d06c2 0x14aa4d8c287062d 0x17cc32f49b38a82 0x124c24a878c8be7) (w 0x20f424d8790936b 0x23e41c489b5936a 0x26e62c585c2936f 0xc5c2f9c5f30dbd)) (q (w 0x26f616985c69377 0x15042e149bf8b16 0x1cf424a87509383 0x271614387889387) (w 0x271e3f984950f09 0x15e24e4c22d0afd 0x1ee400949cb8b52 0x273612b85c68f73))))) (q (q (q (q (w 0x273e2bc85351371 0x27463ed84950f05 0x11e24e9c58b0b8d 0x12543cb49d5821e) (w 0x252c15c49d790ba 0x1b2e37086ca9297 0x27662e4825d0b85 0x1b1a4edc22d0575)) (q (w 0xfc41e646c78e0e 0x277e29a85c893bb 0x1bfc36449e185a6 0x1ba62bc851b0dd2) (w 0x146a4f1c4f90ad1 0x1c0c34749e58a6a 0x19ea4f3c6670d1f 0xfd4254467b8e06))) (q (q (w 0x1e403e897893d3 0x22c62e788b080f3 0x1f8a4f5c5a10b8d 0x24c423d49ed910e) (w 0x27be14588289263 0x113a4f8c33f089d 0x1af24f9c4a90786 0xd241e749f58dfe)) (q (w 0x20641f7892e93ef 0x27e602483ca925f 0xf1a4fdc33f0665 0x26422549fd867e) (w 0x2806212844693ff 0x280e40c892f0799 0x206a502c3610951 0x24a624884931252)))) (q (q (q (w 0x1432503c1830439 0x14362b4856d036a 0x28261be81390229 0xe0c40c84971035) (w 0x11cc2254a0b86fe 0x283e0288393141b 0x206c24889f31039 0x282c507838913e7)) (q (w 0x283e0f282f69417 0x206424d81390f11 0x28341cb4a099412 0x282650580511412) (w 0x1904506c34b08a1 0x1e22320c7ad08e6 0x124424c881d0282 0x126c40c4a119036))) (q (q (w 0x284408086410f12 0x126c08687888c83 0xe6602888190732 0x11cc0878a0d1245) (w 0xc143c4410f80a2 0xe64087881b0932 0x43e50586411412 0x113c1d4835d0665)) (q (w 0x190620d83998952 0x125c40e881b08f2 0x113a504c10f0926 0x1eb420d842511ba) (w 0x282440c810f08f2 0x43e504881913e6 0x11d246ec13908f5 0xc2c3e949f38142))))))) (q (q (q (q (q (q (w 0x24bc20d844a9413 0x1e2424c849b1036 0x24c2504c4a91412 0x1eb424a87890696) (w 0x2064248881b021e 0x2824227881d0926 0x1d422283ce821f 0x1e243d6899b1252)) (q (w 0x20742498819092a 0x24a4085847f021e 0x207424a87891336 0x208a23fc10f0f5a) (w 0x1e22494c821095a 0x206424d89318276 0x248c01584469413 0xf0c2234a0b8132))) (q (q (w 0x43c50584789423 0x284c08b84789427 0x206449783c8822f 0x42c02487890936) (w 0x273c28d492f80a2 0x11ec1c58a08939f 0x43c222847f125e 0x280a497c1170836)) (q (w 0x248c3c480250936 0x27420d892f1336 0x1eb423f8117088a 0x12644984117821e) (w 0x43e08b881b021e 0x139408bc58b0b6d 0x1eb627285bc88ff 0x94c152492f84fe)))) (q (q (q (w 0x16ec0db850a9263 0x1b2c28f499b8b6e 0x24b61f7892c9407 0x199a3a0c7410025) (w 0x199e1958005133e 0x886110822b1341 0xcca0bcc1790025 0x7ec2b8422b8802)) (q (w 0x267e16985c88ae3 0x1f6a504c5f70575 0x112a509c7d70926 0xe0c23d4a158846) (w 0x28661c483c6942f 0x286e2db81b70b75 0x15422f4c5e902ed 0x160c1d581eb0a46))) (q (q (w 0x183a50ec5c70b86 0x22fc2514a1f8e0e 0x288e4a8870c9443 0x199a512c5d108d6) (w 0x1382513c36b06e6 0x170a514c36106ba 0xe52515c5c703d6 0xe5623c847500a2)) (q (w 0x28b613589350269 0xcbc25481530815 0xad42bf4a2f8662 0x11142214a318a42) (w 0x28d610c856a9467 0x1a6a51bc4f70add 0x1c442e8469b943e 0x1afc51cc6e1143f))))) (q (q (q (q (w 0x28f6272856e9477 0xa4c18b85b303f6 0x8ae1fd822a947f 0x29061b880e908dd) (w 0x16ca521c0e70261 0x22de273845b116e 0x2916199841b0725 0x27e2523c34908a1)) (q (w 0x185409949f980a2 0x1ac437646158ba2 0x14a2376c69f0af2 0x292e1bf8a498a8e) (w 0x13a627483e30ab5 0x4c2526c4230fb1 0x18c46348c5918a 0x24d649a826a949f))) (q (q (w 0x15140c24a518262 0x174c2a087e294a7 0x295e1ed855a94ab 0x1f8a52cc3d7094d) (w 0x231252dc4a707b6 0x1c342e84a5d81ea 0x1e0c52e87d08e1b 0x2986175876294bf)) (q (w 0x19c41954a63890a 0x29962ce85828ce3 0x9e42254a67896a 0x1e0c24c8a5e94d3) (w 0x112c05a80d30602 0x139c51d84ca94bf 0x32c3a14a3b8fc6 0x286c529899a94d7)))) (q (q (q (w 0x29b648385ba94a7 0x26c536823914a5 0x8e62cc85870896 0x1f7a529c3d10951) (w 0x12442a08a3b9476 0x1292536c447066a 0x12ac5364a6f87a2 0x8e43f3859d0b06)) (q (w 0x29b63ec8a5f0f42 0x190c13581591349 0x139c26586bf0dc2 0x1afe3ef87cf0fc6) (w 0x56402e89a51459 0x126435f83f50796 0x2d43e7878301ae 0x139c35d84ca8d7f))) (q (q (w 0xf2c1e883f50fc6 0xcd400986bf00ea 0x1f6c22584470136 0x161c255821f14da) (w 0x8e43f3859d0b06 0x1f7c29a87a114be 0x158c2db42398fb2 0x1afe51c86de8d77)) (q (w 0x111a36fc6ab0949 0x8e611c8a5f869e 0x174415f85f70e29 0x8e623a823894db) (w 0x1c32538c8bb0fc5 0x148c5324a738e0e 0x199432342398472 0x174413587150c8f)))))) (q (q (q (q (q (w 0x28fe51f87d294eb 0x112a53bc15700fd 0xf1a015c4470056 0x128253cc3cb004e) (w 0x941e748bf917e 0x2836506834b14f7 0x1e0c38a80f51411 0x1f4411f83090ba2)) (q (w 0x171c16982c104aa 0x8e2504c21f0f42 0x266a11cca670056 0x16642c184b50a82) (w 0x8e611c8a550fce 0x129252fc02b14bd 0x151c1994a6787b6 0xcca11cc23914fb))) (q (q (w 0x8e611c8547083a 0xccc53fc3ad0951 0x1aa437a4a81883a 0x2a0e19585930cde) (w 0x16f2542c4e70995 0x2a1e27f84db035e 0xcaa138c2710b09 0xf6c45f466b8cd6)) (q (w 0x136446b84e2917f 0x192e539864a91af 0x13dc2db4a73857a 0xa2c0ac87429513) (w 0x170a545c7cf134a 0x231c3c14a8d8b2e 0x2a4611c8a8c951f 0x1f64549c38308e9)))) (q (q (q (w 0x2a5e19a844c952b 0x132a54cc0f508dd 0x1c3c37f86bd1126 0xdfc29484ab0ba2) (w 0x1af624882390666 0x160a337c66f0655 0x16ca37fc58b0956 0x1af43ed470f9192)) (q (w 0x1f9c27385d314be 0x1af63ef87e31522 0xf2c16180470395 0xfa429789910762) (w 0x1af42e48a5f06fe 0x11e19982390f42 0x1f6235ec9a50625 0x11e1998a93008e))) (q (q (w 0x16b2464c1db0a79 0x69427a46fd8dfa 0x1d0a54dc4cb09a2 0x2a7622d844b018a) (w 0x1f4a54fc3fb0a19 0x1e0c48983090d7a 0x196432882bd01ea 0x1c2438a870b0cca)) (q (w 0x175416987d10ba2 0x284c2e481bd0586 0xea4115852f0fb6 0x2a343f3850d07d6) (w 0x11e02383330472 0x3d40748a610fa1 0x19464f3832a8587 0x11e19980471529))))) (q (q (q (q (w 0x1af63e883010f9d 0x1a7a4f3c3150fa5 0xc143c1469f8d62 0x28e434246b18fa2) (w 0x298653887de9473 0x170a023c59d008d 0x11e0238a718472 0x1ac607480eb0d61)) (q (w 0xaea54ac0af0885 0x28843ed464b8c96 0x14a402983929543 0xa4c5354aa38a56) (w 0x170a535c7d3134a 0x288c2364aa58b3a 0x7840e54a238ba2 0x14a402985c9058e))) (q (q (w 0x11c4a784b50b12 0x111a023c7a10472 0x13dc2b442c78692 0x2a9e03181328f43) (w 0x5543c1876301d2 0x1b6c30b88950292 0x1c2438a870b0cca 0xf441fe85d10e3e)) (q (w 0xefa30bc4970952 0x1b842278685066a 0x17444638711016a 0x257c099468580c6) (w 0x174c3f346e180c6 0x18c38f4709951a 0xf441fb88948e17 0x12de0b984b68e23)))) (q (q (q (w 0x6720ccc16d0331 0x5cc25d419d82da 0x72e0b781ca8977 0x66a0e6c16f0399) (w 0x5c411f419b82da 0x241e0b88906847f 0x1e24afc30f13d9 0x59c0e2407580ea)) (q (w 0x71625f84f080f3 0xcf2278c4c30b25 0xc8c1bd433d8642 0xde6191837886f7) (w 0x13d2279c4bf09e5 0x130c2ca44f5897e 0x8de0b482368b27 0x8ca11ac1690469))) (q (q (w 0x5940c6423382d2 0x14fe260853e831b 0x106220bc325082d 0x59c0e14419864a) (w 0x63e0b2818e8387 0x12c219dc3210675 0x5ac25744b182d6 0x12ce0b584b2895f)) (q (w 0x26222cac4951209 0x1644c34905818a 0x228624c88a0930f 0x23d2478c5d911e1) (w 0xc8c5134989892a 0x22e624a88b893db 0x22da370c49b0dc1 0x175c47e48b78baa)))))))) (q (q (q (q (q (q (q (w 0x17ae2f5800491fb 0x122f6c5ed0009 0x179400245e38bc6 0x162f380048bcb) (w 0x5da2f3c61902ed 0x18740bb46198c36 0x187630f81768c37 0x9420bbc62102ed)) (q (w 0x19a419542518c76 0xcae336832a8c3f 0x9422e8c7150ba1 0x199430542518e0e) (w 0x188638186b48c17 0x189231dc7030ce5 0x1c0c31546258e06 0x18b6382862c8c57))) (q (q (w 0x178a332c7050cf9 0x1c1430c45e38e0a 0x187e382861e8c33 0x186a2f2c6f90bc9) (w 0x1be4335461b8df2 0x19ae36c86c08cd3 0x1872002c6d90009 0x1b64195461d8db2)) (q (w 0x182635486088657 0x1a4a336c6a90ced 0x1aa42f546738d52 0x19be354866e8bd7) (w 0x17b22ffc6570bfd 0x5b400945ed8cae 0x5f60be801282db 0x4a0b9c1730025)))) (q (q (q (w 0x5c4009416f82de 0x5ee0bd801282e3 0x4a32bc7810025 0x1f2400946778f7a) (w 0x1a4e3e280128cfb 0x4a354c7cd0025 0x2c0c240138f82 0x3e00781848017)) (q (w 0x12c2008c0110309 0xc9c2574185864e 0x12c619384b2895f 0x12ba0c2c4bd0309) (w 0x12f425844af897a 0x12ce2e988948963 0x11c199843d0b85 0xea425446b58472))) (q (q (w 0x8e42c085290d83 0x25e236cc0470d6a 0x29c237cc3cb0096 0x12dc2c146d98db2) (w 0x1c0e199859d0db2 0x171a382c3110b5d 0x175c3e987078632 0x1e0635d85c28e2b)) (q (w 0x1c0e199841d0e05 0x1ef6007800b02e1 0xc4a3e0c3e90951 0xdc451247c585b2) (w 0x1f362a585c28f93 0x12dc2c18a810b85 0x185c3eb48958db2 0x12a41fd83e90fc6))))) (q (q (q (q (w 0x185e38187df0fce 0x1f62512c54b0a19 0x13b446646178c2e 0x165c30b4a2789d6) (w 0x1afc2af4617912a 0xacc28f46bf910e 0x17ce2f9855e94e3 0x174c3f1854b153d)) (q (w 0x185c2cb87030fce 0xe044bc4617912a 0x2a063608474912b 0xaea54fc38508f5) (w 0x2a02554c2d901ce 0x185e38186170846 0xeb41fd87090fc5 0x1c262cb85828e07))) (q (q (w 0x2a062c2843d0b11 0xf04555c95d0265 0x2abe0998782955b 0xf1c558c04d072d) (w 0x27942e14ab3879a 0x12ac50f86cb13cb 0xe543ec859d06e2 0x1b6419987e10766)) (q (w 0x110c04a8a08956b 0x44a04ac3330b0e 0x8fc1848a098246 0xb3404f85c704aa) (w 0x2543ec847912da 0x167455a87d70b0e 0x2561998a650666 0x171c166c1eb0aa1)))) (q (q (q (w 0x25255ac5c314cb 0x1f6204ac333083a 0x1f5c24b841d072a 0x2ae609c8478956f) (w 0x2adc55dc41d058d 0xccc30b86d9012a 0x2ade443855e812b 0xef255ec5991511)) (q (w 0x1c2e1e884070e16 0xc5a55fc40f148d 0x221c1498ac19272 0x28e41de4ac38e86) (w 0x17ce2f983149473 0xda41b886010fad 0x2b1e2f68694958b 0x3c008800b12f1))) (q (q (w 0x2aae55583bc9593 0x24ea565c2c300c6 0x1e0c0a487d3110e 0xdc4169871f1596) (w 0xfa42e487e30fae 0xf441fe83ad07f6 0x2b2e04a86d90fc2 0x2aae03183df1555)) (q (w 0x12a2566c3190b91 0xb942e44acb9596 0x1f641d488d8959f 0x15b2565c0951596) (w 0xeac2e4431d863a 0x33c06a897895a3 0x11441a6897895a7 0x12a256ac1370212)))))) (q (q (q (q (q (w 0x103c23c4acb9596 0xea423a4ad781c2 0x334213845095b3 0xfa41a483cd00ea) (w 0x125c24c87d70f06 0xd342284adb8fb2 0xdf456a896a95bb 0x108c23c8475070a)) (q (w 0x185c04a8acb15b6 0x167436c8ab4812b 0x1c543f346d98666 0xccc2ce86d9157a) (w 0xc7236cc617012a 0x174c3e987e30a96 0x165c383431d8bae 0xc743f385db0fa6))) (q (q (w 0x1c1e04a86d90e06 0x1c1c3f184f71291 0x1c0c30b831d0fce 0x27b204ac0950db2) (w 0x11b4237831d882a 0xcd41dc4617892e 0x1c1e45483128e07 0x4ec38ac8c50f05)) (q (w 0x2b224a4c44b016a 0xc4a14ec29d0542 0x10f42e349399272 0x2b2e22582d3157b) (w 0x196456ac0b50626 0x3a42fc8293118a 0x55c3c187d30e86 0x102c3b1814702b6)))) (q (q (q (w 0x2b6e2548333145e 0x1f4405e822d14a1 0xbe43a187cf1516 0x29460ac891305f6) (w 0x24ea545c1310f05 0x252421e85c705a6 0x1ac452887d3110e 0x252625483f70fc6)) (q (w 0x5540a78ac30fa5 0x2b6c1fb89490ec6 0x1f943f383330952 0x113a4a4c7e3012a) (w 0xb4c49c4a51816a 0x162c2bc4ac38b8e 0x2b7e33786c295b7 0x1d8c03180e90c29))) (q (q (w 0x5140a78ae18f06 0x7141b58ade95c7 0x22b448b85af0776 0x4d410186110c26) (w 0x4ec3c180631156 0x297c19a80b5098a 0x1f543ee84470896 0x1f5c2a98333085a)) (q (w 0x101c38f83d113d2 0x18c30a41c58952 0x5540a48ae086d7 0x4ec093815c8777) (w 0x7142c584430b8e 0xeec3e982930896 0x101c38f8ae30e86 0xccc4f487d70952))))) (q (q (q (q (w 0x1e0c0318134824f 0x36c302813b0c1a 0x27a43eb844b016a 0x36e25484070e3e) (w 0x1c7c4f48ae30fad 0x2b0a0e2c4a9080e 0xa4c0938605887a 0xeec3e981c50e86)) (q (w 0xccc25484070e3e 0x36a093c9e90fae 0x49c018845d0c0a 0x1f4c0e287430526) (w 0x12a4203871f0776 0x252419989e90fae 0x1344bc40318fce 0x49e086847a81b7))) (q (q (w 0x112c015809912f1 0x11d423c8051038b 0xccc22ec41b0777 0x27e453c89788c0b) (w 0x18143ec461588e6 0x245c38540318062 0x1c7c03181330c26 0xa4c4dd4605880e)) (q (w 0x1d0c3e98711110e 0x12a40a28149028e 0x27a43f184990f06 0x113a385c4970fae) (w 0x1f7c1a487118276 0x1e0c24b87d70e16 0xc422e87d90932 0x25e2018c7e70666)))) (q (q (q (w 0x2b22385c10b0212 0x171c2a4894984b2 0x168450d85bb0b86 0x2b0e19980311377) (w 0x170c2e386bb0599 0xccc01884a90b42 0x168455a40319586 0x2b0e070847a859b)) (q (w 0x11d2570c5a10b85 0xb240e54ae386d2 0x2b96207844a8593 0x1722331c663062d) (w 0x276449b4ae784ba 0x2540188331075a 0x2ba612e85a4926f 0x1a7249bc9370951))) (q (q (w 0x1bb4235469d8556 0x170c57485c88ddb 0xc52575c3ad15d3 0x14fa576c56b03f6) (w 0x1484577c51b03aa 0x198435784a695e3 0x13ec2b483d115da 0xbc417a87d31592)) (q (w 0x170c2e4859f05a6 0x198624287630a96 0x1d0c36782930e0d 0x12ac057851b0fa6) (w 0x110c29a82d305e2 0x10742e185c70b06 0x1d8c33083330b3a 0x194420c40af890a))))))) (q (q (q (q (q (q (w 0x1b3e53185c88ca3 0x222c531c01b0679 0x136a576c3db077a 0x16cc47f84e5030e) (w 0x26943e987d1045a 0xc2448983050f9e 0x8b43e74af38f06 0x146a57ac3090fa2)) (q (w 0x1f841b88af7895a 0x1f4a57cc5350a82 0x17b433c4afb8626 0x2bb420a803d0036) (w 0x11ac237888b077a 0x31c225467987b6 0x2bfe16185c895fb 0x2bb444584c70ab5))) (q (q (w 0x1b1c34386db0a36 0xdc438688c30bf2 0x115c29a82390fc2 0x167420e8a9495db) (w 0x2c062f786d6952b 0x2c0e10d82171591 0x298a582ca3108e1 0x187c1de83b90cea)) (q (w 0x23f2583c457093e 0x5340a587d3110e 0x121422d87630e86 0x111a584c4a5094e) (w 0x11ac19a8b0b881e 0x6840bb4b0d9116 0x17e43578b08961f 0x1f9c584c3db1186)))) (q (q (q (w 0x111c04e842a9623 0x5c30b4b13889e 0x1e0c07488c50266 0x1c7c0a581430ec6) (w 0x1e7c3ee84a507ba 0x2c5627c84d88c2f 0x185c3a14b17868a 0x17d422b845308b6)) (q (w 0x1f9c46186af0d3e 0x32c0cc46179442 0x2c6e09d844a9633 0x2be43f08371160d) (w 0x120c3ea87dd0a82 0x18c4c44af98902 0x4fc3e8871f0f06 0x12143b186cf0296))) (q (q (w 0x2be43f3845b0e86 0x1c342fa86870d8e 0x1f8c30b87e71186 0x28fc3a14af99622) (w 0xf7438f814b02a2 0x230c35784a707a2 0x249c45488ad0fce 0x185c24287630ba2)) (q (w 0x185e57c8b110fc6 0x251251fc34509b1 0x2c243f14af987b6 0x2be43f14b098fce) (w 0x3bc34884189623 0x2bf4237832b0f06 0x2514207895107a6 0x1f741b887c90e1a))))) (q (q (q (q (w 0x12d458b4b1d8faa 0x2c742a087e0963f 0x115c229845b0e86 0xd7c1ae8568963b) (w 0x2b242cf85c29643 0x15a438f81b5042e 0x12941e883dd0ada 0x2c743f288c30d5e)) (q (w 0x2c763f386171612 0x2c8e2b683610ad5 0xee258fcb1f0471 0x23ca531c3bd14c6) (w 0x2c745104b25869a 0x29ae5358316963b 0xd141b888b50fc1 0x139427387df160e))) (q (q (w 0x287c34389610ab6 0x19d424f8aed1186 0x1f543ee84570c3e 0x2bb629a84810906) (w 0x11940468afd0e29 0x4fc3c14715881e 0x17b438a847101de 0xee41de8339007e)) (q (w 0x1b1c343851f160e 0xdc438688c312a2 0x2bb43f185410fc2 0x12143b1879f0a6a) (w 0x1f7422b8671093e 0x1d0c24084830faa 0x12d4294471588b6 0xae407b823495db)))) (q (q (q (w 0xa1c0bb81d1057a 0x17dc1898315051e 0x2b240cf85d11152 0xbc417987d10fa6) (w 0x172436782d305ea 0x12143b1879f0e2a 0x18e433786170fca 0x1f743f384570656)) (q (w 0x2c7424084830faa 0x16cc12684f0846b 0x2c9e20e85828e2b 0x146c2558b17015d) (w 0x14d458f87e106e2 0xd140c984e0815f 0x233c19984fb134a 0xbcc2c5859d1592))) (q (q (w 0x17242e182f505e2 0x1d8c38686c7015e 0x1f943f38661090a 0x2c7458482350c2e) (w 0x64e2ce8b26815f 0x2bea330c7150b59 0x13c42e3824f05e2 0x174445488cf0b16)) (q (w 0x26960a587428e2b 0x1c540a887d30526 0x131c1dc83dd0e3e 0xd4419586f30cc2) (w 0xdc428d81930666 0x15042a587e1096e 0x1f943ea87dd0a6a 0x12143b184810906)))))) (q (q (q (q (q (w 0x1c343638927115a 0x5463ef88c30d0e 0x129c18a83d10ae1 0x162c3e985ad09ca) (w 0x17242e182d305e2 0x22a445686af02a2 0x2bc2e889271186 0x12143b187e71612)) (q (w 0x2be11a8617163a 0x16120a8c34509c1 0x152c1ca42358b3e 0xe7c1dc432b8a82) (w 0x2c0c20445718746 0xcbc19885690ad6 0x9742d684e515d2 0x1f9c2e485c30b16))) (q (q (w 0x10400b85ec84bb 0x2b2230bc3bf0772 0x1a94247471585e6 0xf6c46546a58cd2) (w 0x15e404884169607 0xe3c0e24b098af6 0x14a258ec47508f2 0x2ba258fc5430706)) (q (w 0x25e2593c54108ba 0x11d423d8425020a 0xee4020837a9653 0xcc0174b2b877e) (w 0x1c2c068806d068e 0x134409981870f06 0xf741da83b70e3e 0xda423d80e1094e)))) (q (q (q (w 0x2c5c3ef84ad0a36 0x12ec1ca841b0666 0x14d42a0854b0fc2 0x239424e83b304ba) (w 0x249c45689f50ba2 0x230c357870d0d8e 0xbe2b980af0fb2 0x296a019c3db094d)) (q (w 0xbe46186af005e 0x1f94036c4230775 0xbe057802f0fb2 0x23ca12ec0d515b9) (w 0xe3c1998979068a 0x10944bc43b58706 0xe3c58e88f30777 0x2b7658b833294b7))) (q (q (w 0x2c9c57484bb0a96 0x2cac000833c965b 0x2c1c33a867f06f6 0x114c22b861f0cd2) (w 0x23cc5944001893e 0x12342b88763066a 0x2c7421283b50002 0x1d0c3ea87dd0a22)) (q (w 0x1f643ef845d08b6 0x2d40638a8a8003 0x15fc28c8a6c876b 0x1f4446286170462) (w 0x25e438581110f06 0xed42278335069a 0x11ec207842501c2 0x19c4583836908ea))))) (q (q (q (q (w 0x115c3cf87d50fba 0x116c3a1849f08a6 0x249c15585d111ca 0x14663ef88c30d0e) (w 0x18b40bb82270385 0x19b401f81d10afa 0x103c2d484ef0cea 0x157c1de8a630a3e)) (q (w 0xe9c1cf83950ab6 0x43f085190736 0x1f7c22e8b2d0fc6 0x115c1d9879f0fba) (w 0x1b1c49382ab093e 0x258446186870e1a 0x15cc3f3802f143e 0x2322000c0af0fb2))) (q (q (w 0x13be2ad8561074e 0xb2423c451989ce 0x14ac21e81e1071e 0x270457485c90a52) (w 0x144428c87e30a82 0x12e43f387d50fba 0xcd422742c9898a 0x16a41da84cb0c2f)) (q (w 0x103c23d857901c2 0x152c28d839506d2 0x1f9c22e8ae90a6a 0x18b63f084ad0ae6) (w 0x19b61d3839f0a35 0x1744472862d0fb1 0x1b1c49382ab13ea 0x14e4587462d8e1a)))) (q (q (q (w 0x18b43f1855b0ac2 0x2c242c785a9099a 0x19b4337893f0d1e 0x416487e1095a) (w 0x27d415586c712c2 0x15cc493870d143e 0xecc3cf87d50fba 0x114c22b80af0fb2)) (q (w 0xbc22d8743093e 0x1f6403687e50fce 0x17bc3624001815e 0x11c1a284468593) (w 0x232622e8b2c8c5b 0x15ec5848091158d 0xec2d4818b0af2 0x25e43e784cb09a2))) (q (q (w 0x111c01580cb066a 0x1e7c3ea8a9d0896 0x24622d874308a6 0x179c1b6853b0a35) (w 0xec2f685df0ce2 0x1f3c4bc822f0312 0xce422780cb0192 0x163c26584cd066a)) (q (w 0x10942bc857f0b52 0x1f543ee8091081e 0x1f6422984570f3e 0x1f7c256845b0e86) (w 0x27d415586c71192 0x2c9c3f089270e1a 0x1f643f3802f0fca 0x2bc3ec806d015e))))))))) (q (q (q (q (q (q (q (q (w 0xccc2728a3e805f 0x14a429a85470ab6 0xcd4571888a815f 0xbc588453b888e) (w 0xd7c26d40018002 0xb142e4402f89c6 0x23261a6844e858b 0x25e2563c659062d)) (q (w 0xae2571c0c9018a 0xfec0184b078a2a 0x2c4a587c4a90802 0x2c4a588c32f06ba) (w 0x2b9258ec32f068a 0x103c2be4b27816a 0x2cb61b4847a9653 0x2ba2597ca7f15d1))) (q (q (w 0x1f6a598c3310a96 0xc4a49bc001126e 0x1e0a467c8cf137e 0x1afc0a48b338d0a) (w 0xf441978ae90a6a 0x100c38f8b0f0fc6 0x43ed89370952 0x458787da8d7f)) (q (w 0x1f4c4438a6a926f 0x1c7c34287830292 0x12a41e884031202 0x2543f385d11152) (w 0x1f8c00087db0d7e 0x2c9c2364001926e 0x24de13f83128d7f 0x186e30d862f00f1)))) (q (q (q (w 0x113a535c0d11191 0x29144bc834701a2 0x6cc2de4b35871e 0x168c0f28ac9166f) (w 0x270427b85c90ad6 0x13f408b4b398a82 0x285c20783330afa 0xb643b1411788f2)) (q (w 0x45c07081010576 0x1c34155891d1376 0x1f443e7822d124e 0x244c3e983050612) (w 0x279a08bc0010f06 0x14045918a3503f6 0xe0c0f083331592 0x14ac2d085a305a6))) (q (q (w 0x15044e085c90a52 0x285c2128b349677 0xaea59ac47908f6 0x1f443e7822d05b2) (w 0xbfc18283090fa6 0x2cf6118857c85ff 0x10433f858b0bca 0x222c1df8b2b1336)) (q (w 0x113c2078335068e 0x344015848d0fa2 0x40400a8763021a 0xf6c2528b350e16) (w 0x1abc4548b3b0fc6 0x230c2e882ab122e 0x45c25c8927143e 0x1f941d9879f0faa))))) (q (q (q (q (w 0x428887d90f06 0x2b7c27940d18fb6 0xb60168198822f 0x136c26c83091316) (w 0x1f341ca4adf89ee 0x15fc2bd840f0b16 0x2bd61828af48f9b 0x11ec2078369139d)) (q (w 0x2bd43e649cf88f2 0x1f7c25689270556 0xf441ed87e315be 0x1f3600087e10766) (w 0xb626d802d09b1 0x162c1698b070af5 0x156c29a85c30b92 0xb427284f70fc6))) (q (q (w 0xc2457a8a870fa2 0xd6c4664adf860a 0x24744b08ade919b 0x249c3868a1f0556) (w 0x1d8a56fc0010fca 0x273c070810105fe 0x1c34155891d0d8e 0x2b7c3ef84ad124e)) (q (w 0x1f8425d87e50f9a 0x3443c187db0fb2 0xbfe1a2844e81a3 0x2a1c2de82730059) (w 0x150c294427389b6 0x2b7e02781ca8f9b 0x28fa57ac4fd09b1 0xd145004a3f89fa)))) (q (q (q (w 0xe0c1c7833312f2 0xb3e1678ade9403 0xaf256fc5430ad1 0x6cc5644b3f81ce) (w 0x13f401484e09683 0x280419988c9069a 0x26444a44a018706 0x162c2e385bb1436)) (q (w 0x280405784ab0af2 0x26ec3f2853b081e 0x2be59c87e307b6 0x28062a489910b91) (w 0xaac48b8961015d 0x2be0008927143e 0x13942638adb0b6d 0x129c252845509de))) (q (q (w 0x296c2238743081e 0xda41dc8335066e 0xf6c28887d50fba 0x2804167853294b7) (w 0xd6c44484e8859f 0x19fc33d86690da2 0x113c19a85711656 0x4c425280b5086a)) (q (w 0x11ec07083db094e 0x14443ea87dd14b6 0x258448b89270556 0x230c35785f5143e) (w 0x17444548b3b0fc6 0x1f7c25c80010fb2 0x3443ed87e5015e 0xeec22340af8fb2)))))) (q (q (q (q (q (w 0x45e0d481168777 0xe5233dc10308f1 0x13dc139467f887a 0x15e423f84ca9113) (w 0x112c227840f066a 0x273c07088c5016a 0x249c15589f50002 0x1f7c256870d0d8e)) (q (w 0x296e000888908ff 0x1f42595c99f0625 0xbd41748763167e 0xb4c2bc8ac90a2a) (w 0x170c2e4858b0b46 0x139427f855b0a6a 0x6bc13b81988a2b 0x2cee22784df0052))) (q (q (w 0x14ec207851504e5 0x230c34385f90db6 0x1c3448e89270556 0x12ec52d87e307b6) (w 0x1f6406880af0fc2 0x11fc00087db0fca 0x2bc3f080d10fca 0xe140e240af8fb2)) (q (w 0x16e2068c47508f2 0x2922139c5a3052a 0xba42e4447f8706 0x168c17385c68a2b) (w 0xb3e167847a85cf 0x179c29dc62b0385 0x78425c853094b7 0x1c2c09b82f71192)))) (q (q (q (w 0x48c1c18149021a 0x172438f85a31666 0x151c1fe8a170b86 0x1f6400084a907a2) (w 0x4dc59a410d815e 0x100c38f89011666 0xf441d9810d0062 0x43605787d90952)) (q (w 0x1c7c23d81391665 0x12a41e883fd0752 0x15e2298c0af0fb2 0x12b4385c9270556) (w 0x16f42c58b3b0fbe 0xd841ae840f0b6e 0x12ec2988031072a 0xecc254810d0fc2))) (q (q (w 0x1f6405780010fca 0x43603188aa815f 0x1f8a298c4e509b1 0x1afc09848ab94ce) (w 0x2cce14a85ba8d7f 0x172259aca871591 0x259dc54905ea 0x286c38a4b399672)) (q (w 0x151c59547158b8e 0xd142fc83330cb2 0xa740d787d309c2 0x2b2427f85bd04fe) (w 0x1d8c59d87150b46 0x1f8c57c84851376 0x405787db1672 0x9cc14c8ac895f3))))) (q (q (q (q (w 0x15242ad84e50b7a 0xa642de4b2b8a6a 0x140c59b856a9673 0x26a42bd4b378a82) (w 0x7fc1898177048a 0x16f413f82a10fa6 0x156c3e7866f09ca 0x14d459584e90abe)) (q (w 0x67c3cf87d50fba 0xaf24d4cb370fc6 0xdcc233862b00f2 0xcdc441888b0da2) (w 0x16f427284ef0ab6 0xc4c18a827f03fe 0x120424187d50fba 0xb4c17887d307b6))) (q (q (w 0x26a436785c90fa2 0x2b2459b87e307b6 0x2cec38a858b0b46 0x120c24084850ec6) (w 0x196400087db0a22 0x230c34385f90db6 0x247449382ab0be2 0x1f7c3f280af0e1a)) (q (w 0x168c564437395f2 0xea42b689c103be 0x2cdc2948aa30a56 0x1aac1b988ab0a82) (w 0x1f6c57c84b90bf2 0x2bc23080010766 0xcbc198803086e7 0x15840a4888489df)))) (q (q (q (w 0x17e434286db0f06 0x12a41e883fd0e3e 0xd7c58780310fc6 0x2bc2308b1309ca) (w 0x242a315c37309de 0xb4c57d46858456 0xc42a385c9063e 0x2c44254471584fe)) (q (w 0x11842fc86590e2a 0x18ac00085bd015e 0xbd4564437386e6 0x1d8c2e4862b85e6) (w 0xd4c33c4715890a 0x156c29a8715117e 0x13fc3f183db1116 0x1e7c3ea84c509ee))) (q (q (w 0x13943ed83710002 0x1a7c34385f90db6 0x2bc1b987e11186 0x10542f646798fca) (w 0x19c43e88b050382 0x1f7424184810d9e 0x14d4290879f0faa 0x2c2c3e448838a36)) (q (w 0xcd419c83371106 0x19e43ef84ad0996 0x1a7c4fa82ab0d8e 0x1f9446189270e1a) (w 0x2bc1b987e106e2 0x1e0a33cc4e50fb6 0x153459a488595fe 0x156c1aa81169157))))))) (q (q (q (q (q (q (w 0x1f8c1ed888b0abe 0x1f543ee85351156 0x1c0a08bc4c50b4e 0x15a426c870387a2) (w 0x1c540d784de9157 0x22ac3f1888b066a 0x16dc2de85a3022e 0x2bea26fc4810906)) (q (w 0xabc11687cf052e 0x16f42c5827f0af6 0x14d436787d10b6e 0x1f7c256851b0a42) (w 0x1a1c15586c709be 0x249c38686590db6 0x12ec3f285f91186 0x2bc1b987e106e2))) (q (q (w 0x137e33c80010fb6 0x45c58688ab0fc5 0x104458e83330736 0x1f2436d86870d3e) (w 0x1f9423085f91186 0xdcc3f083710976 0x168426f87db015e 0x433c85b70b46)) (q (w 0xb0c35880fa822f 0x70c31882d10c12 0x15ec10f82b50fa2 0x75402185b70b16) (w 0x146c29080e1037a 0xaac363841508de 0x249c38687c90d3e 0x45c3ef84ad1186)))) (q (q (q (w 0x1f94000867909be 0x2bc1b987e106e2 0x45e19a8b1281f7 0x1a1c25487031625) (w 0x1f841b884611186 0x3ec27780af06e6 0x3ee208831c815f 0xb4605a80d31515)) (q (w 0xc762428b3b0ec5 0x2b7a1b9c62b0b99 0xaac49344df8456 0x19e61e8856c8c13) (w 0x2a42358c59b1665 0x18ac3b1470389fa 0x4c238ac4850b8e 0xeac23a48ab817a))) (q (q (w 0x15bc2a28b40917f 0x15342e249a98ad2 0x171c0f589489517 0x165c50d85bb151a) (w 0x28fa000c001015e 0x23d43e840af896a 0x1362489c2f91226 0x1d455749498692)) (q (w 0x78c0e54a9180ba 0x1f7c25684ca955f 0xf1c3008adf866a 0xb1c56f844695f3) (w 0x18643194adf881e 0x236c227420b8416 0x16844cd46338696 0x150457dc33311b7))))) (q (q (q (q (w 0xcfc25c85290a8e 0xcca586c3c70c02 0x103c223833f1376 0x2c341b4837f08d6) (w 0xda456f846a961f 0x75c4664adf95f2 0x1f4c18983171442 0x8b411187d105f2)) (q (w 0xe6c22582750f9e 0xccc0d2840f0822 0xcfc26885790af6 0x1f7c58984ad066a) (w 0x25242c585a104fe 0x2b7c27285b70b7a 0x1f7458787e10976 0x43eb879f0faa))) (q (q (w 0x1a7c2fc865908c2 0x249c15589f51186 0xcbc46d41a58fca 0x236e0c587ce919b) (w 0xcca587c06b079d 0x26ec5894b2b887a 0xf0c5244b338692 0x29265888b130666)) (q (w 0x69459ac3d11289 0x1ac4bc41a58fb6 0x1d44524b3f80de 0xda41e7852d004a) (w 0x113c207841f08d6 0xf0c294452d888e 0x91c2c9452d8a5a 0xcca5a0c5790afe)))) (q (q (q (w 0x23042524b438b42 0xf4402e813d0f06 0x1f5c1c483c7079e 0x2be2460c0b50002) (w 0x1aac4fa837d14de 0x17e4493833309ca 0x1f8425d8a3f1292 0xd2420d844f1182)) (q (w 0x43eb87e5058e 0x2d1e1668332968b 0x6943ec8b450fb5 0x2d261c482ce968b) (w 0x132c1c583350775 0xeee31984ad15f2 0x111c19f80d10665 0x162c2d08579081e))) (q (q (w 0x12b41dd84e50b6e 0x12941e887e50fc2 0x249c35589f50556 0x43eb8b490bf2) (w 0x2b8419940d18fb2 0x1f7c25c80d095f3 0x3463ed81a5168a 0x180431980db0799)) (q (w 0x4d43c140db8692 0x36c04e844e834b 0x1f5c06dc2c70692 0x4f40d24b458002) (w 0x2ba20d2c05d016a 0x1bb25a5c3330a8e 0xf3c1b485231372 0x264c20f84ab167e)))))) (q (q (q (q (q (w 0x2c742078b1311ae 0x1f643f282c70692 0x34400087d7168a 0x112c20f8a7c8ddb) (w 0xcfc02581a512f2 0xf1c1e585290a66 0x29f600087d70c66 0x25e42078a9d1441)) (q (w 0x29f41b4838d08d6 0x17d400087d70c66 0x1abc53788c30d3e 0x1f6c37684b91186) (w 0x1bb63ec80d10fce 0xb1c589843d1381 0x29f600087d70692 0x2a76197833f1625))) (q (q (w 0x14cc5a6c04b0795 0x15042864b4f871a 0x1a642a0852c96a3 0xfac19984a50d56) (w 0x2a745a883d107f2 0x43eb8a7d0972 0x3443ed86ed0fb2 0xd24460844e8a5b)) (q (w 0xb3a376c0010fae 0x1f5c1c486ed0972 0xb3e29687db0002 0x2c4c20f8b3f1325) (w 0x1d0a296c349058e 0x1bb622d844f15c6 0x25e23e6c37f0f99 0x1852460cb4f0c66)))) (q (q (q (w 0x2bfc35f46158142 0x191c34c88ad15e6 0x1acc35586ad11ca 0x1f943f387db0942) (w 0x235c2b183d10fb2 0x2d141b080d10692 0x1f5c16784bb1292 0x1c58c44a18002)) (q (w 0x116c376844f0e86 0x1afe20d82c68d5b 0xd8446b83eb0666 0x6c435684a101b6) (w 0x1f6c1a4894909c6 0xb3c25d80d10fce 0x171a250c0010fae 0xed421e87830586))) (q (q (w 0x2c4c2278447018e 0x17d42568a3b066a 0x1f643f287df1186 0x112a53ec45b0e86) (w 0x146c2078469076a 0x14342d485350af2 0x2a743a18a7d15be 0x1f5c3ec8a2108b6)) (q (w 0x1a7c2fa84ad0002 0x249c15589f51186 0x1f9c3ef870d0d8e 0x16a41dd4a7d8fca) (w 0x2884048840f0af2 0x43eb8a7d08c2 0x249c15589f5095a 0x29bc3f287e70fbe))))) (q (q (q (q (w 0x1472048c5f90d56 0x5dc29c855d03a2 0x16cc266866f0346 0xf8c1f0858d0b1e) (w 0x1f743f18a6109ce 0x1b6c256879f0faa 0x249c4fa85f90df6 0xeee3ef870d0d8e)) (q (w 0x19d2048c0910fc1 0x12840484a7d8c3e 0x24606887db059e 0x34617782ed1591) (w 0xb3e0ff82050bdd 0x128627681890999 0x11a56fc3690795 0xdfc5764af3867e))) (q (q (w 0x2bc0c982390666 0x2afc23540af896a 0x23941e68ac5034a 0xd2435586990d66) (w 0x1e0c1d68afe957f 0x2cfc03a8901081a 0x11b41b483cf034a 0x1acc4728abf08d6)) (q (w 0x29341a486ab0d32 0x1036163840f084e 0x165c1be8a651519 0x109c1b088c0949b) (w 0x12d431688b511ae 0x1bfc51d462d8692 0x29bc06d46ff94c2 0x25e41c683ca9183)))) (q (q (q (w 0x33c2254a65967e 0x2bcc2234a6f884e 0x8f411d830c957f 0x2cfc03780710b0e) (w 0x244c235871f081e 0x1b7c2fa869f07ca 0x43eb85f91186 0xe241c687d900ba)) (q (w 0xd841e383cd06d2 0x1f5c381899b06be 0x16dc3f187db0002 0x8ee3f380910b2e) (w 0x43eb840d1181 0x8ec3f080910fb6 0x293423587d8847b 0x1c7c59f83c906d2))) (q (q (w 0x230c36f869f07ca 0x1f8c00087d70bf2 0x160c2c280a3081e 0x266c25b835f06c2) (w 0x165c2db823b047a 0x8ee04887db0fce 0x43eb8b3501b5 0x10361bf88a6847b)) (q (w 0x1b7e266801f0675 0x133c09a818b00d1 0xcd43c187cf0076 0x2bf405a80cb15c6) (w 0x2b7a267c44b088e 0x103c213846b167e 0x1c7c33885ff099e 0x25141e883e507c2)))))))) (q (q (q (q (q (q (q (w 0x1f7c27387d50fba 0x17d43f1845708a6 0x249c4fa88c30d3e 0x43eb845b0e86) (w 0x8ec03687d9047a 0x8ee04887db1542 0x269a11ec37f078d 0x18cc37c44cf87d6)) (q (w 0x8e4199852f07d6 0x17fe55f8427083a 0x26a237cc3f113f9 0x166e2db85bd0b36) (w 0x25e4280838d0bfd 0x2afc21386330b36 0x166e55f841d099e 0x2a322ffc1b30add))) (q (q (w 0x1712381c5970d76 0x2b243e7c56d03ca 0x161419982530a96 0x16ec2cd84b70326) (w 0x16dc2808a891436 0x2443f387030b2e 0x166e00087d70476 0xd243008ab10799)) (q (w 0x36c20e84ce8e07 0xcfc55948a7858e 0x8fa489c32d1183 0x152c44249a784aa) (w 0xccc3ec80751522 0x114420e8423084e 0x128c35988e5034a 0xf341e3804d0dda)))) (q (q (q (w 0xcca228c0010fae 0x8e42a584b70326 0x1f5c22883490a1a 0x12da11cc5a70002) (w 0x1ad420e8193058e 0x1f5c11c83eb0666 0x69422742398002 0x1bb425186b311ca)) (q (w 0xcfc1e683c7009a 0x43eb823907e2 0x2443ed823b0b36 0x69631c82328123) (w 0x2522119c66f0de9 0x13ec356423989ee 0x8ee1a4894909c6 0x1f9a228c3590995))) (q (q (w 0x148211cc2390476 0x10a433d423b8382 0xe3429683ce8853 0x172a2cdc0db0692) (w 0x10f429181310586 0xac58988d7016a 0x2ccc1e78a9d089e 0x1f641a486b311ca)) (q (w 0x2832161c0010fae 0x2cfc1e289930856 0x36c2cd89790586 0x25e2161c0010fae) (w 0x1d41e7838d14d6 0x1f5c1a482c30f06 0x165435e40758002 0x27416342c391ea))))) (q (q (q (q (w 0x1d42cac349089e 0x36a03ac0010fae 0x1f5c03a84a707a2 0x1c0a03ac7db0002) (w 0x129c1e8860115a2 0x17e40d886ab0c56 0x1d425d84e309b2 0x1f6c3ec84850ec6)) (q (w 0x43eb83490122 0x166e0d684e080eb 0x172431584fb0ad6 0x10f416346398a82) (w 0x158c19985cd0cf7 0x6c431580db07d6 0x12ec27184d9162e 0x12143b180750c72))) (q (q (w 0xd243ed80910fb2 0xb1a03ac0010fae 0x2cfc4ca45cd881e 0xb0c4d246ad94ca) (w 0x1c602e80710f06 0x1f9c530858b0885 0xccc20f80ad1376 0xf2c1e6837f067e)) (q (w 0x12143b186ad00e2 0x17d400087d70122 0x1c7c25383d11186 0x1f8c2fc86ab11e2) (w 0x7c26542c38fb6 0x146c4418555099a 0x12b41dd8b4108c6 0x1b1c461869f0fbe)))) (q (q (q (w 0x249c4fa870d0dce 0x1f8c1f1866f0dea 0x120c24087d50fba 0x1f821ddc0910fb6) (w 0x1aac25383bb0586 0x72a161c7db0bf2 0x1b3c294852b071a 0x17b218ec541063a)) (q (w 0x132c36b8415003e 0x14fc58281c1099a 0x15a40ea87d109ca 0x152c28d85210d9e) (w 0x1f541e38ab306d2 0x154c3ec84830f3e 0x2921ddc7e1095a 0x87c03f8a3301fe))) (q (q (w 0x3420f80ad0b16 0xf2c54885790afe 0xda423384630106 0x1a2c28d833307ce) (w 0x15a430f85350a96 0xd2c26584e506b2 0xf441dd8335067e 0x1b1c37389f5094e)) (q (w 0x249c35585f50d3e 0x12b42fc88c30e1a 0xb0c2a9831d0fc2 0x1f7403a87df0972) (w 0x1f9424084830faa 0x1f6c3ec84850ec6 0x1d600087d70122 0xf3c3f3838d0dd9)))))) (q (q (q (q (q (w 0x2c4c31c852d1376 0x2963ed834901b6 0x2b624f84570a31 0xccc524837f1619) (w 0x2b43f389bb153a 0xc743f185f90db6 0x144405287df0972 0x1d8c24087d50fba)) (q (w 0x2443ed87d9090a 0x16ea052c0010fae 0x6c4014819904ee 0x2c4c227843d11ae) (w 0x2c7427184d90472 0x236a11cc349058e 0x1194225888305a2 0x162c2bc840f08c6))) (q (q (w 0x1f9c272835b0b6e 0x1f6c51d84cb09a2 0x1a7c2fa84ad0122 0x1c3437386c71186) (w 0x9de3ef892713ea 0x13342738b0b1681 0x18ec37a833b003e 0xcd41a9893f0cde)) (q (w 0x1f543ee87e304ee 0x1f6c04884810906 0x1c3437384ad0002 0x9de3ef892713ea) (w 0x168450d86bb06e5 0x4d403088828587 0x31c1da878308ce 0x116c3a1844f016a)))) (q (q (q (w 0xccc16187e708ae 0xfe41f583f10e3e 0x1f6424287630776 0x2bc2161c7e1095a) (w 0x2a6c2d4857908c6 0xd6c33786c30daa 0x154c16183350996 0x1b1c37389f504ee)) (q (w 0x1c3449385f50d3e 0x8e43ef84ad1186 0x1d405287e10976 0x43eb87d50fba) (w 0x1f643f284810906 0x129a03ac7db0122 0xbc44f340a58dfa 0x162c2be423985a6))) (q (q (w 0x13fc15185bc84ef 0x25e401288c88587 0x109423d83cf0092 0x1f5c1a488d50712) (w 0x1241e742d18002 0xa41be892b12f2 0x11742ca844f0666 0x252427180db06c2)) (q (w 0x1d41a482d10976 0x2bd2168c0010fae 0x4243c143418682 0x1740708a910266) (w 0x45a487d68213 0xdce16884b900ea 0xed630a89f90389 0xcca0e2c96d0389))))) (q (q (q (q (w 0xd742e183bb875a 0x11cc2bc83cf0b16 0xed422e81c5081e 0x12b436389cf0212) (w 0x230c2fa870d0dce 0xb443ef83730fc2 0x43eb80750fca 0x42636f84ca80eb)) (q (w 0x2702057c0af0c59 0xf943f1831d0b02 0x2afc21386ad0e3e 0x1bfc3f341c587a2) (w 0xf3450e83350b2e 0x23c438f80710796 0x1d400087d70fc6 0xf4404884850ec6))) (q (q (w 0x129a168c7db094e 0x1f5c2fc86ab038a 0x1d43ed80910002 0x14141f8890a838b) (w 0x17242c0862b008e 0x1d8c18e85411382 0x7143ec4047890a 0x155c11c85c8838b)) (q (w 0x6141b4851b0a6a 0x24fc03886210796 0x23c41e883e30e3e 0x1abc32c86c7094e) (w 0x230c2fc870d0bea 0x1f5c3ea87dd0fc6 0x120c03a85730002 0x24424287630902)))) (q (q (q (w 0x1f5a0c2c7e10fb6 0x13140c28001114e 0x6163ec8075038a 0xcfc1a588950665) (w 0xf341e58193084e 0xb44478871f00e2 0x1d424287630fc6 0xf4400087d70122)) (q (w 0x1432038c7db094e 0x244c199854b151a 0x1c411cc4b70326 0x17d435784a707a2) (w 0x1f5c0c284b71186 0x7143ed80750002 0x5fc2a840718fb2 0x9ec2c081990b86))) (q (q (w 0x1c1b08a291292 0x10741d483970666 0x17409e8a8e830b 0x113c05a8185079e) (w 0x2bc1a480db058e 0x2be00087d700ea 0x36e2cb8a1b0e29 0x1f5c03a88a7015d)) (q (w 0x225c08440af8002 0x115c05684b10db6 0xa3c2f740ad89ce 0x162c0cf87d30b5e) (w 0x17242e1862b05e2 0x1b6c2ad85350a72 0x2b449385f9115a 0x43cf87e309ce))))))) (q (q (q (q (w 0x12143b180750ae6 0x18843ef8671093e 0x1f5422b893f0c76 0x1f6c24184810fba) (w 0x133c11c40ad8122 0x1d0c54a80ad008e 0x36c3f3845b015e 0x1d8c03a80010fae)) (q (w 0x1f6c04887d9090a 0x156418b404780e2 0x22b432c84a70b66 0x230c49385f90d5e) (w 0x11c036807480e3 0x1b61c58978808f 0x13bc03ac92d0951 0x602380010fae))) (q (q (w 0x16ea023c637046d 0x168c2e340918b46 0x171c2a58b42815b 0x140c06880af8b92) (w 0x168c2df40db8a02 0x153410c829d1592 0x42606d85690ade 0x4f62e48a3501a1)) (q (w 0x34456485a30b89 0x6162b58a35042a 0x6142a6829d0b79 0x6162ee87d301b6) (w 0x17643f185d50fce 0x716254819f8fb6 0x210ac31b0b79 0x29fc56641c5838a)))) (q (q (q (w 0x176c3e9815b0816 0x28b211bc0010fc6 0xd8410a4239817a 0x8563e981c5046e) (w 0x1f8c2e985db0fce 0x171211bc001033e 0x158c2e1429d8b3e 0xbc611585a105a3)) (q (w 0x16da18ec6870d99 0xbc611585a105e2 0x4f406884fb0971 0x1f8452a85c91546) (w 0x1d8c074860506e2 0x1f4c0a481550f06 0x25417887e70bae 0x8dc0e283fb0802))) (q (q (w 0x40cf87d70fb2 0x16fc15080d0812b 0xccc2d080db0b8e 0x424068c3eb07e2) (w 0x17643e987e70fc6 0x25400085dd0baa 0x4f625487da81b7 0xa406b419f81b6)) (q (w 0xa5c25d844f09c6 0x16ec59985950692 0xfa436c85a1119a 0x24b42e987e707de) (w 0x176c3e9814902b2 0x40cf83f50fc6 0x25606d87db012a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677991006),(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,1053922586415644778),(21,1720455),(22,8560329705972183711912),(23,127008761258150),(24,1013422079767593088),(25,106390195001530327535124559),(35,14352080331592878678034),(54,8080606261019757658246),(56,316949224232501754411876884536),(58,15101231311),(60,1342130966025822218),(72,16711614645),(74,14631157854),(82,316949224343213745701196070992),(84,2028448950009426134912252296470546),(86,16711647413),(87,136905372532924),(104,9187564031130411212974),(125,2332724719933924086383570313297926),(132,1121528812326625454),(134,2596381185873482732103407134490641),(135,12885680192),(138,981886983952629915),(139,133055538430023),(147,120410080764063),(158,13960069216),(168,127558852616358),(182,91819019944070),(183,94018043199622),(184,98416089710726),(185,124804368777350),(187,14905419600110310195234),(188,92918531571846),(189,95117554827398),(190,99515601338502),(194,1121528810044399713),(198,1324087979945549830),(199,1324114368224616454),(201,16309305557),(204,819750800968704134),(205,1035927981128999046),(206,1035927981531652230),(210,14757656497436332810258),(225,1342104577746755594),(226,13960069214),(229,837765199746654346),(230,1053944578930204810),(261,277328793864097631546246447120),(266,75264487721589224243970112),(272,16616688732438838669006218255830958086),(277,132506252378321),(281,13761721485134651785282),(282,133605830860978),(284,28411823044005510452027406),(285,13355924648406880313355),(286,1058460275534569670),(287,837769598330101906),(296,126034796609696959604080660),(302,127007687368839),(312,1099011914909294775),(313,136904768413877),(315,1666466560019677234),(334,133606502006965),(339,1116998273120780461),(340,1116998273120780440),(341,3449203),(353,136904701190297),(354,15839223963),(355,15503868111),(356,13318999609771288756258),(358,1121528264315805900),(359,123616834470152191827386402),(360,134156593733841),(371,16711639221),(376,136905372737745),(383,15503794326),(398,2974031),(405,1085497817022742734),(413,1468216364308684806),(414,1468229558448218118),(416,1121523315976560841),(437,4722789864667407925265),(444,12175328513094859710474),(445,12175328519691929477130),(458,1053962723422486732),(460,123709286867094),(477,130306356682952),(518,1058459725644046478),(523,1522266157712302098),(524,1522279351851835410),(532,133605360902291),(552,13208332681419164295238),(558,14698586286),(575,129207784661197),(592,13208413748962376736809),(599,194620672491619),(600,194621209395299),(601,911181903773496907051444265040),(603,15705358563),(604,16242229475),(605,16242262243),(615,132505379938511),(623,8892389116998885998797),(628,111225898279994892151955529),(632,1675403390463148084),(633,13282196222757367775272),(634,13282196226605859799080),(646,9150670557827942711496),(650,15839223981),(652,4103511361208363789542352484517682080536657986),(664,127008761233513),(669,1751932143837470730),(670,269902968788159846498022473772),(671,1639371844329504812),(696,12322848430735546228806),(713,1675405039931916340),(714,15503843475),(717,1044962120431968425),(742,15503843411),(744,28992077918),(751,14351864145614343323654),(752,1116976274834137143),(753,14499438098204019736582),(754,14647012050793696149510),(755,14315123789751604543522),(756,2312442300355490579888528234397714),(757,14942159955973048975366),(758,15089733908562725388294),(759,15089887040847405711394),(760,3449143),(761,38689795678261536532955184),(762,3514655),(763,3547451),(764,27717009502),(767,1085495067505270953),(768,127007553347786),(772,24898437214),(773,3547421),(774,3383583),(779,1228871),(780,14499591230488700059682),(781,262473513392650549699564290058),(782,14794739135668052885538),(783,14499591248083033849922),(784,3187043),(785,120410416038027),(786,3186983),(793,13960339591),(797,3187015),(798,3383607),(800,1013430326843236502),(803,3547447),(804,3383611),(805,4722789854223926706202),(806,3039547),(808,282280555201983913344918634514),(811,711649014735487006),(816,931043344366741608341088960596),(817,38689795660247138023440432),(818,3219787),(819,2028448957264014187361744988487686),(820,14647165200672710262850),(821,3285353),(822,1630361895557636173),(823,14942313105852063088706),(824,15052993570294320398402),(825,3318099),(827,1035908187906162790),(828,132506990280785),(829,134705678295247),(830,1089951383434608754),(831,9039958558841304105164),(833,3383631),(834,1085496718383653076),(835,3514703),(839,3187027),(841,1080944184179867760),(844,3383643),(845,2842911),(846,3039579),(847,3514715),(850,247616118703174372530829410332),(852,1116972981198831736),(855,3514721),(856,136905506611381),(861,1121530463809020113),(863,127008291594447),(864,15101173963),(867,3416427),(869,3481963),(880,2951834874649078087697),(882,3383667),(883,3416435),(884,35063092006408789468790858),(892,132505044336841),(898,930969599633468175431185702961),(899,1950129011758170168),(900,136905506963666),(901,4722888963654916227154),(902,27918336094),(903,4722911475605470642232),(904,1622175),(905,136355549806721),(928,684627416971264024),(960,136905574195409),(976,1121528814205984976),(978,819735405792378934),(980,837749804301860922),(982,16711614569),(984,927821796849270862),(986,981864992377716826),(988,8264852994036614611039),(990,810746350761476242),(992,15101190349),(994,11806492703664504242205),(996,38689574254288856049926223),(998,1085496717980852429),(999,1099010816068944045),(1088,16309248198),(1091,864786795631353905),(1092,1121528813870399662),(1093,12322934001327489499206),(1094,196819561537603),(1095,196819561537571),(1096,113813011112078),(1097,1720391),(1099,3383655),(1100,2629919),(1101,1445707159513022486),(1102,9150621011627119288416),(1103,9150666047626010296409),(1104,1288079525166702614),(1105,708176663915671796788658708502),(1106,6420237140058287759494),(1108,3547457),(1109,10551960978765486702617),(1110,3449209),(1111,3088705),(1112,11806425166163170754577),(1113,8264979067335235330075),(1114,1094503917638443206),(1115,299615645461932319830211756057),(1116,38689205292379182997913622),(1117,38690090862213657397018712),(1118,8486484160886587252763),(1119,130306826453197),(1120,8634058125577939419337),(1121,28723642462),(1122,576512431430516758),(1123,576512431430483982),(1124,15503376519),(1125,576514084926324816),(1126,136905305669845),(1127,96718788480640441486155832),(1128,3481959),(1129,1914086473058533414),(1130,129207314825423),(1131,9150666051479267770566),(1132,16309248202),(1134,14698496159),(1135,1085484072456282312),(1136,116562259992721),(1137,954876934080757899),(1138,3547423),(1139,4722789871266356781070),(1140,8855419025868775497821),(1141,269902968788123804504984715298),(1142,8855139778499468304443),(1143,792347517355773034457530327096),(1144,12987016787982040104977),(1145,13288808583),(1146,10551960998558575091726),(1147,120410080403595),(1148,123159933337695),(1149,911162559004888571988586995760),(1150,1020099166546597750554042572848),(1151,11437526296992653131814),(1152,14027399318),(1153,72846340956976084891861126),(1154,14295441555),(1155,837771247731761298),(1156,2629947),(1157,132506923630800),(1158,136905506832562),(1159,132506923581642),(1160,103914385440826),(1162,2892097),(1163,3481935),(1164,1008911880251514910),(1165,1008911879848861720),(1166,3416379),(1167,1008911882130563130),(1168,1008926176184377434),(1169,864771402066083904),(1170,1008886590141939808),(1171,28186771550),(1172,8634112159971199967296),(1173,120410416455834),(1174,123709286916303),(1175,16710967353),(1176,7084382990303103352984),(1177,1292563883072208918),(1178,1292563883072307222),(1179,1441253594174595132),(1180,576512433712496696),(1181,576512433712496688),(1182,9150593972441799458873),(1183,14315123807345938333762),(1184,120406859243667),(1185,16712097976),(1186,576514084926357584),(1187,14698070163),(1188,127558852821199),(1189,1400652473420890154),(1190,136905506963634),(1191,1094504467595583658),(1192,3416411),(1193,1116998271308406814),(1194,136905372737720),(1195,114363102470286),(1196,16712098024),(1197,136352327802993),(1198,2744607),(1199,1080959577744744497),(1200,3481969),(1201,132505111470256),(1202,136354475802753),(1203,828746454009012360),(1204,62871780463815627174445190),(1205,113261375897695),(1206,120410617798795),(1207,8486340029205837258813),(1208,8929061886975671803965),(1209,1117012564959494239),(1210,13208413754460270542886),(1211,1117005967889727583),(1213,1035951070201561183),(1214,8633787858466026315806),(1215,8929278060856559296542),(1216,8634085096041432768608),(1217,73148646171804746002489439),(1218,8265123215508995563547),(1219,923333041904107668),(1220,10551974509357457203214),(1221,132505111175335),(1222,9150670557827942449320),(1223,8486340030308973068315),(1224,129206173802669),(1225,1080987070167130256),(1227,3039543),(1228,113813010628743),(1229,1121530463741853896),(1230,113812742193233),(1231,1933373),(1232,2028404384168011861222355525255174),(1233,9150639008432972570679),(1235,851282596369686674),(1237,1058466322848465038),(1238,1400683263504826418),(1239,72846488503903778604712080),(1240,11806492734451232464944),(1241,132506923581610),(1242,123159128031327),(1243,1058469071358771295),(1244,1933429),(1245,136904969986222),(1246,1998909),(1247,958525),(1248,16376537323),(1249,1008893188150911000),(1250,7084261359569871495198),(1251,1008906382693097526),(1252,13651108582383788974135),(1253,111830102944390724457275474),(1254,12617949363),(1255,111838994743435552883564642),(1256,123156980547679),(1257,1540213),(1258,120410617634963),(1259,1053965468711075935),(1260,1933493),(1261,11585073225236054728730),(1262,1085481323140268174),(1263,1540205),(1264,892989),(1265,1085497268072218825),(1266,1630437212708159562),(1268,16175079631),(1269,16711852220),(1270,2028466290842674116885172300431366),(1271,9150449786876590481433),(1272,13893181590),(1273,120410080501907),(1274,3449191),(1275,127007486197902),(1276,114363102093451),(1277,116562125750471),(1279,14094131347),(1280,15772237997),(1281,1914089222441615402),(1282,15638208713),(1283,8855301946026721869968),(1284,6973707016264723087498),(1285,7748497287308752535616),(1287,7084401006900703273116),(1288,115462748365003),(1289,123159128162399),(1290,16309248150),(1291,129207314784410),(1292,1058466322915647686),(1293,16712106153),(1295,28455207006),(1296,576514084926357592),(1297,4722789871818260496410),(1298,9150670554527931408584),(1299,20106703344301110340738612848971055138),(1300,127007620407462),(1301,1999021),(1302,28411823044005510452002830),(1303,1080987619922919581),(1304,7505387856700126030729720984199195),(1307,1121528813870252208),(1308,4722789865220385357838),(1310,132505111232617),(1311,136904701657289),(1312,856686849419560108616812060701),(1313,10551960980964509982742),(1314,7785453852792479875210),(1315,127007687565462),(1317,129207784562893),(1319,4722789864667407892497),(1320,1622039),(1321,1843281),(1323,111225898279994892219064399),(1324,106390194929471083827028041),(1325,247605539200120032794440384522),(1326,4722789871266356781078),(1327,126457931743432),(1329,827042477460491789297842208840),(1331,106390195001530327535157327),(1332,14094360755),(1333,15503450247),(1334,4722789853673566847002),(1335,16308953235),(1336,109411771653769707727052827),(1337,4722789854223926640666),(1338,4722789852024635015190),(1339,68008497531913405362946182),(1340,114363102478471),(1341,932356186828890247),(1342,12064621030353373036610),(1343,15906644173),(1344,133605831123122),(1345,289712427268365160154757873716),(1346,13208413754460270772294),(1347,136904701657257),(1348,136905574195431),(1349,134156593365165),(1350,16712098028),(1353,129207314825421),(1354,133604958249113),(1355,14094090311),(1356,104575551798932479471476767),(1358,133055538389193),(1359,120410281820299),(1361,8707921672962785788108),(1362,16309387477),(1363,10551960991959626235921),(1364,11584848044704326213661),(1365,34155622747824186154237969),(1366,28412671679812289127727118),(1367,1067455377946534026),(1369,8634058125577939419334),(1370,134156526633164),(1371,911181903773496910899735003216),(1372,14698561695),(1373,133606166667471),(1374,14295916732),(1376,576512433712463920),(1377,14698496027),(1379,1855553419583356976),(1380,98967724851368),(1381,14295416893),(1382,1933505),(1383,15839273147),(1385,100616992120970),(1386,11806875544267849662487),(1387,14697521179),(1388,120410617815245),(1389,1666466560019808338),(1390,1085494518957637836),(1392,16712040661),(1394,1228883),(1395,16443605173),(1396,136355684122836),(1397,1117025762723635405),(1398,1094504467595583690),(1399,901329760518984575619112189995),(1403,13355960682703672369226),(1404,136905037021384),(1405,1121528264047296712),(1406,14094164121),(1408,13466573562360965169186),(1409,4722875442960160981071),(1411,94904698711896048877920306),(1412,111838108835827811588194388),(1413,1622099),(1415,932356186828841099),(1416,133055538405577),(1417,133055538430150),(1418,1085494518957547718),(1419,132506655146185),(1421,1720479),(1422,133056410894537),(1423,1085496717980950733),(1424,132506990485703),(1425,132506990485680),(1426,15503401095),(1427,679959),(1428,1666447868389384242),(1429,134704336044232),(1430,14698102859),(1431,1117025763596075213),(1432,136355684163789),(1435,136905372819625),(1436,136904768413865),(1437,15772000413),(1438,13651113095329265180691),(1439,932340790176391311),(1440,112443752355270242096283730),(1443,1121528264315732168),(1445,1117025764267163848),(1446,936862535503929483),(1447,1058470171206344843)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f4c3f381090fc5 0x36e2ee85d50bb2 0x1f8a084c2a10b79 0x1f6c00085d9030a) (w 0x1f8c2ed8214830b 0x61417881850002 0x11741154185838a 0x17542e987db0fc6)) (q (w 0x40e281850fce 0x3443f14095812a 0x17742ec80db0fa6 0x2d1a06dc13d01a3) (w 0x24b41f783f51376 0x3443ed80db07d2 0x1f6c4f487e281a3 0x3443f385d50ba6))) (q (q (w 0x11b2000c001012a 0x24f42d7409581d6 0xa404e816c81a3 0x4f61a5844e81b7) (w 0x10e412580890151 0x11b40d381d901b2 0xc4c18a8121023e 0x1aac454860b0d32)) (q (w 0x24ea044c2d90d66 0xa4c3ff40a985b2 0x47e25a853281b3 0x48607680f10bd9) (w 0x61616a828d0625 0x1e920cfc3ff12c5 0x7160058011001e 0x17220ecc1f109c1)))) (q (q (q (w 0x1dc1e7421585d6 0xccc1d6852e846f 0xdce4f9847a8497 0x19e21dac2f30b8d) (w 0xea41cb44398a6a 0x8ce119866088bb 0x15b2232c1b10335 0x126409944ef83ca)) (q (w 0x10944ff452d81d2 0x181603d89d08aab 0x286429489010775 0xd2c30283ce8c17) (w 0x7ec0fc4605936a 0xccc20d84748c2b 0x26d450888f90c57 0xfcc47c83330836))) (q (q (w 0x1ee21f6c9b507da 0x11d447c43f38132 0x26d403583ca8c5b 0x1bc1e4463787da) (w 0x109431643c98696 0x18dc3dc462d91f2 0xfb44da83c90c5a 0xd2c03783cc8793)) (q (w 0x1bc2aa87b880df 0x23e41e4838b07da 0x1ee42128479136a 0xf241c583ed00de) (w 0x1ee21e4c8f9136a 0x273a1f6c0cf01aa 0x2d3a2aac6c70dce 0xcfc3dc8333075a))))) (q (q (q (q (w 0x26dc4da85290696 0x9402587b88c5b 0x14cc316860b079e 0x1094211841b0972) (w 0x23e44da89b711aa 0x182e47b87b88097 0x26d431bc3cf0c0a 0x9b231cc8f9084a)) (q (w 0x162c13f8579132e 0x7e2330c5b70b7a 0xbdc0bf81e50336 0xc1c17e85a30cf3) (w 0xeb42e18ae90b92 0x44408289d113f2 0xccc23d804f0092 0x18e41a5833f0f72))) (q (q (w 0x108c21284c5136a 0x22c231cc8f90836 0xbf432d810f050a 0x1e641f689c70aaa) (w 0x1ec1e683f11202 0x108c4c1879b13ae 0x270c23984c50096 0x10941c587b911e6)) (q (w 0xdf420d8333067e 0x1c6c47c89b50c72 0xbe4087404b8792 0x12e02589d08793) (w 0x111c1a583f30895 0x23e44da896d08f2 0x2742025c04b07e7 0xf3c30287b900ee)))) (q (q (q (w 0x26d402587950692 0x155647c83f3084a 0x12ec19980db005d 0x15544db837d0716) (w 0xfcc211841b089e 0x12c3ca834911f2 0x36c227404b936a 0xdf423a4555888e)) (q (w 0x5fc106898c8c0b 0xf1c37c88de8c73 0xfcc21286368cb7 0x271a345c9b511f2) (w 0xaec11689d1060e 0xb4c2bc86ef0bee 0x103c2e185c90b16 0x23e41f9842310c2))) (q (q (w 0x444404804b092a 0x18b44c1847b01c2 0xd2c4bd84b90f72 0x26d41d6868b0692) (w 0x106c1998423084a 0x12c24a88f907e6 0x18cc30583ca8c5b 0xfcc21289b50c5a)) (q (w 0xcfc31b460b91f2 0xfcc21289b50c16 0xc0c4e8460b91f2 0xa2c2de88628c5b) (w 0x1bbc323826b04fe 0x18b4404822d0afe 0x23cc4e18861081e 0x271c05a84250f72)))))) (q (q (q (q (q (w 0x260c1b0844f07da 0xcfc2aa8a2912f6 0xe2c20d837d0666 0x108c0258495136a) (w 0x182c4db88f907e6 0x182c1c587b90c66 0x23e41f98425136a 0xfb61d484088097)) (q (w 0x8fa1f9c09b02e1 0x16242c1860b84ae 0x117622e83cc8c5b 0x162231bc4230b11) (w 0x95e211858304ae 0x108c12b823f0b11 0x1a2e185804a84af 0x136427181b10331))) (q (q (w 0x14cc55785288d5b 0x1af61a484e28d6b 0x1ab2361c3450665 0x12b42bc46cf8692) (w 0x1b66326857c8dab 0x12a36fc1390095 0x29f419d404b8276 0x1b9c2be46ed8642)) (q (w 0x1bfe11682688dfb 0x11e423d842500d9 0x1f6c248813d0fb2 0x12e36f868b0096) (w 0x9fc14585bd10e5 0x1b7e1a4844e80db 0x1c0e19384bd1341 0x113a38ac9f10665)))) (q (q (q (w 0x12c509471f86be 0xc7c152404b8d16 0xc7e2dd8a1b04b2 0x2302345c313021d) (w 0x11ea3b1c32d1202 0xd0c4ee479f8202 0x1ee655e84788687 0x28f23e8c4f709b5)) (q (w 0x12b442847db87a2 0x1f7e2d085ba8fbb 0x15a23f0c4ad0af5 0xb042e347e38a02) (w 0x152417485c49107 0x286c48382530f7a 0x16142c180a30b76 0xeac29948858b2e))) (q (q (w 0xf7c37048958a56 0x23061ef8560914f 0x1db2019c5d90065 0x236e402878d01ce) (w 0x20443cc80e70ef1 0x23de2a2852a91bf 0x295a47cc3db0779 0x17ac31849138bb2)) (q (w 0x2c33e49638386 0x2c3d44979801e 0x195a4bdc011001e 0x260e008800b001e) (w 0x2c00780111245 0x269625a84e2932b 0x14aa4d4c54d0c71 0x21124dac1c70a92))))) (q (q (q (q (w 0x1d3a4dbc3dd07ca 0x1d9a4ddc85708b6 0x15aa4e1c809090a 0xdc41dc49c78a82) (w 0x2746213844a939f 0x171220fc41f0665 0x12b43fb49d78b2e 0x112c01580d693bb)) (q (w 0xff4201833293cf 0xe3c082847a93e7 0x27f6273855c93f3 0x133a506c63b0bcd) (w 0x2b9c4e0467b8cf6 0x13dc2b54a138a82 0x28ce2a685c8943b 0x153451981e51645))) (q (q (w 0x28ee2698446946b 0xe4c004811308f1 0x13540fc804d0102 0xba40f088f71322) (w 0x17240f2856b05ea 0x168431c843d07f6 0x15343c185c30456 0x125c1b88a388103)) (q (w 0x15419a855491ef 0x1a1c02e83b903f2 0x125c1b888c311ee 0xe543c781150722) (w 0x16844a980810f2e 0x8ac1fd85c3087a 0xbd40f481e107a2 0x1e0c3c682ef05d2)))) (q (q (q (w 0x57c2a685c903ca 0x15342e482ef05ea 0x170c33d898c80ab 0x2882040c3eb15f2) (w 0x121407584a50112 0x5fc04080548113 0x153451a85c903ca 0x1e4c3bf808880ab)) (q (w 0x14408940818bba 0x2414044c47508f2 0x1394052845b0e7a 0x10f42c5879d0ad6) (w 0x2043c78af90b86 0x12c3c883330bba 0x1e2402a840707fe 0x79417787870ebe))) (q (q (w 0x28d42e482e905ea 0x15fa02ac54d07a2 0x140c2ff40818556 0x456175815c814b) (w 0x15ea0f4c22b0951 0x1c2a1c8c97f0c12 0xccc4bf835d1616 0x15bc26d854b0f2a)) (q (w 0x12c3c885dd0ad6 0x1e6c25d878903d2 0x16840d782a10366 0x286c2de858b0b2e) (w 0xb9c4c18503166e 0x1e5411683908543 0x6bc14c84db0f0a 0x140c59b85bd0976))))))) (q (q (q (q (q (q (w 0x1e1c2cb879b0b16 0x4243c442a18542 0x12c28182a10bba 0x286a084ca1b093a) (w 0x1e440f482a18b42 0x9642e341098212 0x17122ffc5a30723 0x17fc2dd46098a82)) (q (w 0x4244c1867b8b46 0x26462d185c28213 0x11ba51ac3710f1d 0x10141994a3986e2) (w 0x2c4c004834e947b 0x9c44424a498856 0x13fc26d4271896a 0x295625a8192949b))) (q (q (w 0x13c202ac0550ad9 0x9ec2274a578dee 0x29861c483ca84f7 0x287a532c5bd0f39) (w 0x143a469c4ad11a6 0xa5c2de4a7d86c2 0x2a3e22d873c852f 0x2a4619783310815)) (q (w 0x2a6e223835f14bd 0x182a550c92d0795 0x112c2c1809b04f2 0x1722305ca81083a) (w 0xf6c3f74aaf8a8e 0x39c3b24ab18ff6 0x2afe0398b3e957b 0x1ef254cc4991531)))) (q (q (q (w 0xfc43f147bd8022 0x1f8e24b8a4087e3 0x23d2520c49b154d 0x5ac38148f58932) (w 0x299e2ec8a668e07 0x258a328c3250ca1 0x174c45d496382ce 0x2a9e24d8aaa9177)) (q (w 0xca513c4bf144d 0x176427440338926 0x23e624988f889d3 0x1f22533c49314cd) (w 0x174c28c47c9892e 0x17942fe80688a33 0x1c00481128bfb 0x2b1625684cc9557))) (q (q (w 0x732568c38908f5 0x2b7e292805303c6 0xbe26d802f0a1d 0x14ac29480530395) (w 0x2b8e313818c8a1f 0x20f2164c2c909e5 0x195a279c72d07be 0x171a573c07b00ee)) (q (w 0x443544af185ee 0x11c2579c00b001e 0xdc42904af586e2 0x1562a6805495ff) (w 0x5ca582c43d0895 0x2c2e005800f0022 0x211a586c01102d9 0x195258cc73707be))))) (q (q (q (q (w 0xd8428546558c3a 0x2cd627385ae9667 0x17b259fc4230055 0x17b2071c0e501c6) (w 0x41c23d40e58176 0x2d0e1678670820f 0x15ea5a2c3610b79 0x18645714b498dce)) (q (w 0x2d463f08796969f 0x1d025a9c22d04d5 0x2d56005800f0022 0x38420786d9057d) (w 0x4a15fc47b08ea 0x1b66008800f0016 0x5ba473c06311cd 0x1ec25abc0110016))) (q (q (w 0x2d66008800f0016 0x17062dc85c10ad5 0xccc5adc54b0b91 0x16f428080ae96bb) (w 0x2d7e073876e815f 0xb25b0c13311ea 0xbf4564402d89ee 0xbb605782ed05de)) (q (w 0x86405785030b81 0xdc442540af85da 0x3d45af4219907a 0x2be18d80ae85db) (w 0x25122e0c0b50895 0x2c4924b5f8baa 0x232a5b1c00f0022 0x3d43af4b658baa)))) (q (q (q (w 0x12643c64b6781d6 0x3a43b34b69892e 0x44005867696d7 0x444bc4b6d801e) (w 0x2dbe211847892f3 0x12a2556c49b1559 0x39c4554b7186ba 0x2dd6142831296e7)) (q (w 0x2dde06280c902dd 0x21f25bcc5a312c9 0x2b025bdc5db0bae 0xa8c5ac4ac1850e) (w 0xe3c2994b7d853e 0x296622b8a5896ff 0x29825c0c01d031d 0x1741e64b8380e6))) (q (q (w 0x179c312818e970b 0x14f61d3853c970f 0xdca5c4c6cb0a39 0x115c3764b8b8712) (w 0xe2c06d4b8d88a6 0x29e61c48a78971f 0x16e25c8c0f10bbd 0x64452645b989ee)) (q (w 0x2e4e203856c949b 0x14ba5cac4951271 0x23025cbc54306fe 0x3042ef48c1840e) (w 0x2e6e0de81f89733 0x171a5cec4fb138d 0xf845a14b9f8b2e 0x2e8e02e8b9a9743)))))) (q (q (q (q (q (w 0x164a5d2c4850129 0x18942f34ba78866 0xa8c28185be9753 0x273612a89cc9757) (w 0x2702594c58b1651 0x8b43254bad8b16 0x196432489da975f 0x2ece2e98b349763)) (q (w 0x13d25dac4851289 0xd5626684d106aa 0x179c268c0ed1721 0x2e4605f8b9889eb) (w 0x2e662f38621095d 0xcca5dbc673082d 0x16842674bb98a96 0x15ec5d3857e9777))) (q (q (w 0x188437b84af174f 0x22125dec5e70bde 0x163c2bd4885896a 0x2efe35b8177095e) (w 0x171a5e0c331168d 0x15042b64bc38b3a 0x17bc21b8a56978b 0x2e562ee8b9494af)) (q (w 0x2f1e299804f08f5 0x117e30f869708bd 0x1a5e0ef81e70a5d 0x17121ffc3ff1479) (w 0x2be251ec25b04b2 0x2eb42d74bc9963e 0xc4c5e5c65d115a 0x2f3e0f08a32979b)))) (q (q (q (w 0x13c24f1c40513c5 0x10de2d785b3086e 0x14fa278cb010a7d 0x10142b743a18742) (w 0x14141994b0189f2 0x139c38289fc8a0b 0x233403a47058bae 0x2f4e143876497a3)) (q (w 0x3f62f2860701f9 0x17960e285030ff5 0xa0c303c203062d 0xb8632a82e097ab) (w 0xa042f34655848a 0x19403380fc97af 0xccc28385bc97b3 0x7ac0f28a1c8a0f))) (q (q (w 0xd961b2803897b7 0x26dc39483db0e69 0x2f760a5872c936f 0xfe4281821b0add) (w 0x178406c874497bf 0x17844f7874881b3 0x2d5e0078b5693df 0x2f862d1829f0b75)) (q (w 0x2f8e39c82870e41 0x14ba5f2c2871271 0x11040594be7871e 0x3a442940938126) (w 0x177c3684be98ef2 0x2fb642686a497d7 0x122e246848b0ce1 0x12363c28be50f39))))) (q (q (q (q (w 0x14b25f2c4f70b79 0xe742374bef8bea 0x120c386894512a2 0x1c004811a97e3) (w 0x2fd607a87e897e7 0x2fde08281030f61 0x2ab2061c6030185 0x11b2301c3210646)) (q (w 0x17aa07dc46f01f6 0x2f4c3be4bf9807e 0x1fbc143884897a7 0x7141438af297f7) (w 0xbd4179897a97fb 0x2c008869297ff 0x17740544c01801e 0x3dc07c85ea8153))) (q (q (w 0xcd4298891281f3 0x244648887688a63 0x11f2283c8cd0a0d 0x12143b4447d881e) (w 0x1f8e24287e29807 0x3016079837708e1 0x6d40efc1df16ad 0x203c3f18766980f)) (q (w 0xbbe1778a328fc7 0x20344088b351029 0xbce17989949813 0x302e3a3845b1029) (w 0x3036099869b1471 0x253235ac3890d69 0x10ec1194c0f8f7a 0x22ec1f183a3115a)))) (q (q (q (w 0x2d94510892709ce 0x143e2a0850e8467 0x4a245dc3ab0ad9 0xe34587405780ae) (w 0x2c745c78600961f 0x252446b8a7d058e 0x2c4a017c02f0692 0x235e1a482c7087a)) (q (w 0x2c36007800b1619 0x19fa5c7c4e70e1d 0x171c2e485a50a9e 0x30464e188068cff) (w 0x1692609c3670665 0x3a440345a5960a 0x14ca60ac767160b 0x97c0494c1782de))) (q (q (w 0x1f603e8ae68127 0x273a12fc2eb17fd 0x176c46049cf892e 0x12462488ba49183) (w 0x301224ac4951485 0x124c52c4ae78932 0x27f62e989fc8927 0x296a164c4bf0591)) (q (w 0x130429e4a5982ce 0x296e4168bec8a7b 0x882278c4c109e1 0x126c1b5422182d2) (w 0x124e2ea849286d7 0x2ad22eac4971471 0x175c5604a398b3a 0x2e9617a8a329583)))))))) (q (q (q (q (q (q (q (w 0x239a07dc49701f5 0x78c5ab48e7892e 0x1dd4075884e97db 0x69600281a497ff) (w 0x3016266801f0dd9 0xf2a60cc33514a1 0xba0f7c52f03de 0x252435e86df0362)) (q (w 0x6c62428856805f 0x306e5b382ed0f1d 0xcca4a3c0cf128d 0x1d5260ec33f1256) (w 0x2842254c1f8296 0x10742254c218132 0x309618380009847 0x161a5bfc1c916fd))) (q (q (w 0x300c40d4587883a 0x309e480834e9807 0x208c40d8af51031 0x30a60a5873495eb) (w 0x2fe249bc2d3126d 0x2d0a5fcc177002e 0x192c1f1842f0486 0x12441898a2117e2)) (q (w 0x121405480eb176a 0x1a7c2fc865905b2 0x52c39c40a99186 0x2ed618387e69687) (w 0x30ae0b4816b0afd 0x1d6a5a6c0531699 0xa443034c2d8296 0x289651283328c0f)))) (q (q (q (w 0x143c5e7cbcf1365 0x5cc0b789b28a1f 0xcb41d5850c985f 0x18e2618cab3078e) (w 0x52c39546398a8a 0x17e432c88ce9867 0x30d612c82f6919f 0x27e04f80a10b11)) (q (w 0x2bc261bc4ad15fd 0x2f440254af19456 0xccc53f85c89873 0x2aaa61ec04b1877) (w 0x30f409183010612 0x112c227841b068e 0x5045f94c3f81aa 0x24003804b0232))) (q (q (w 0x11ea004cc3f0602 0x106c1a383330d82 0x12c06a844b089e 0x126c41d40098012) (w 0xc2408ccb690f1e 0x354227834b16d3 0x28e449640098012 0x126c4204bf387d2)) (q (w 0x126c4224c3f8f2a 0x126c3a64c418f32 0x12643ca4c438e7a 0x126c3d84c45909e) (w 0x29a42c447b18cae 0xe3c23a4a698846 0x12dc5378173188f 0x29a6004842314d2))))) (q (q (q (q (w 0x312632b84990f69 0x312e42984990f31 0x1e0e3ec84990f05 0x1d42c3c59d0b0d) (w 0x34c025811904f2 0x1341e64c4d94d2 0x1d3c24c873c989f 0x139c149866298a3)) (q (w 0x16644cd4c538b9e 0x3156254804a8b33 0x315462bcc231259 0x29a45b4804b189a) (w 0x2b4e1838ad294d3 0xab42e3814f05ed 0x2b4c13e85a50602 0x5f40b68a6905f6))) (q (q (w 0x12c0bc817b02e2 0x243d88bd10012 0x112a13ec9470096 0x33c3e089f1083e) (w 0x9f4624804b0232 0x284423a40cf8012 0xab6496841b04fb 0x107e42884990f2d)) (q (w 0x11ec20d80491541 0x1f06025838b12da 0x15440c181eb0cfd 0x15461ca841b15d2) (w 0x12a42a8833115d5 0xbd402b467f8096 0x574058800f020a 0x3414b82731672)))) (q (q (q (w 0x41417d815c80af 0xd845a3838508f6 0x233425489f300ae 0x1f0402580cb0cfe) (w 0x1542058ca69019e 0x113a14bc04b165e 0x1f0405884a9184e 0x2c606780090096)) (q (w 0x211a2a8c38508e9 0x126c421467f8936 0x19fc3cd47c18f2e 0x27c620d8a5e8cff) (w 0xe3c53484b9178d 0xc52058c0cf0162 0x314445480cb1596 0x221c2598c530dc6))) (q (q (w 0xfdc49682fb021e 0x31142e784a907a2 0x12c08c83071896 0x1e6a067c0b112e6) (w 0x33a259c8550932 0xc2405881191872 0x2c44f4804a8163 0x42e0858a9e819f)) (q (w 0x4461c2811108f5 0x33c08c89f10455 0x12c0588c550802 0x2844069844e9423) (w 0x33c62a8401069e 0x2c6004804b0162 0x16542aa81730d79 0xf3402680cf8692)))))) (q (q (q (q (q (w 0x1ec421289d4869f 0x126c3c34a118222 0x15441ca4a69900a 0x1f5c24b87d88aa3) (w 0x1ca424d871a892f 0x2a8662383948fb3 0xccc20d89470f62 0xfd420083fb0232)) (q (w 0x2662a80090096 0x24b2200c30712d5 0x1afc4964acb8836 0x1004058804b18aa) (w 0xb4c2f9810e8d7f 0x171c17d88870a6a 0x312c46b83070b86 0xf4405885cf0d7e))) (q (q (w 0x315420083f70012 0x2aec49640098096 0x12c62a84010162 0x1fba004c3090012) (w 0x2c600487850936 0x276a200cad90729 0x162c169857d0c9a 0x11ec2e185c901c2)) (q (w 0x28fc19983a914fe 0x276a24dc22d0096 0x30f423d82d301c2 0x2d4a2f9c32d0752) (w 0x24045a280b504fe 0x191c2fb85f30666 0x30fc256857f0dde 0x19fc11682970936)))) (q (q (q (w 0x103c25d87c10162 0x12c200841b0456 0xb1423d449b98aa 0x28fc19983a914fe) (w 0xd406f42c58096 0x57400580c90546 0x2b3c17582e90126 0x284461e899b08f6)) (q (w 0x8ac19683a914fe 0xb9c0258c5513e6 0x22a445883c8806b 0x9fc2c586d50dde) (w 0xccc1b08b450b6e 0xa5c1628c3f006a 0x1f0433f849b14d2 0x8ac620840f0976))) (q (q (w 0x100420d89f30fb2 0x1ec201ac04b18aa 0xa5e23c8aa10132 0x8ac20d802b0896) (w 0xa5a162c04b07f6 0xa5e015844b1526 0x29fc15f81bd0a5d 0x43a15fc04b0752)) (q (w 0xa1c62183c982b2 0x126e058804b0516 0x139c2c7816b1731 0x15fc0d48201097e) (w 0x1b9c2af855b0afa 0x2d4c321863f12c2 0x126c29a8901016a 0x173c4bb8ae91696))))) (q (q (q (q (w 0x27cc3ec851107a2 0x19fc058822d0096 0x29fc4dc82be8403 0x162c4d642bf8096) (w 0x2d42db827f16a6 0xccc4808361168a 0x19fc1168201057e 0x103c1628c410162)) (q (w 0xd462a82970836 0x29a4181896a806b 0xb943454035806a 0x16bc2c585c705a6) (w 0x1b8c36e88a9115a 0xab462a40b18b9e 0x198a01ac04b006a 0x1fc2100c10f040e))) (q (q (w 0xab600487850932 0xafe40384990f0d 0x56444389b1021d 0x9406780d700ee) (w 0xab4004804b0b9e 0x4641a4844f0b2a 0xa1c1e48c50858b 0xb96156804b0516)) (q (w 0xf2639584990e35 0x16ec01480dd01ad 0x235c2ca86bd089e 0x126608c80090692) (w 0x43c331861512bd 0x944fb85270636 0x37427284d501ae 0x113c2dd85b704fe)))) (q (q (q (w 0xd2446b85950932 0x46462580090b9e 0x225c4498a848013 0x162c21e85af0df6) (w 0xb9449685cf156a 0x12cc20f84ad07d2 0x12ec0178c4509ce 0x31541fa8c4b12e6)) (q (w 0xc6e01a81190096 0xfd418d84991871 0x12c08c84bb18aa 0x8dc55b431b806a) (w 0x9432f80cf12c2 0x148c18c89f7058a 0x113c2e185c70a6a 0x173c017834911ae))) (q (q (w 0xfd462583f707a2 0x464025831b18aa 0xae2162c03512e6 0x16bc116858b137a) (w 0x2c42fb88ad057e 0x6f42ad86e30dba 0x173c29485330a6a 0xb941e882ad0966)) (q (w 0xb1462284e70972 0x31541fa8c4b12e6 0xd408c804b0636 0x43c38386e28163) (w 0x14d416983190ab6 0x111c21e85c30b8e 0x139c05883c30b9e 0x25cc17282c5188a))))))) (q (q (q (q (q (q (w 0xfd4625892d07a2 0xd408c804b18aa 0x2c40048c388163 0x31541e883f507ee) (w 0x12c01a81190636 0xd60a9875e8013 0x108c02584010951 0x9f425440b18012)) (q (w 0x12c00484230162 0x108c46a82968163 0x25ca058c0b10012 0x1074163859905ca) (w 0x31541fa83ef125a 0x2c402580090232 0x31541fb83c8821f 0x9f605881190096))) (q (q (w 0x9f42e782fd0401 0x25cc273810f0f06 0x10741638c450b32 0xfd41f7892d1896) (w 0x2c408c8c5507a2 0x662004c04b0012 0xd9c4c581f10046 0x8e27c856f09c2)) (q (w 0x22058c0dd1285 0x10841ca410f9572 0xc2c24b41198662 0x1b0c44041998012) (w 0x286c49885848403 0x23043fd427d8b76 0x2e7a14bc7ef0e42 0x111a156c597063e)))) (q (q (q (w 0x150455142bf86ba 0x43c320847a858b 0x12c00481390276 0xc2c018410f8332) (w 0xfbc1f480090b9e 0x2662a804b021e 0x1232018c9ef0fd5 0x94227404b8012)) (q (w 0x3d42364027804e 0xa14086410f8012 0x1d1c3918207017a 0x5540a781531002) (w 0x24461410d8012 0x6660048a208273 0x245ba80bd1135 0xc6e2818b3885cb))) (q (q (w 0x25121e4c14b0e99 0xf6c42943e98012 0x175c42444019076 0x175c40d441f9032) (w 0x2dec412442190ae 0xd1c479446d92b6 0x125e00485f8891b 0x112c316809b0b11)) (q (w 0x2449981308933 0x12ce1098b008937 0x1e622cac5411645 0x179a2ccc78d07b6) (w 0x165c13845cf851e 0x17642ee882484e3 0x17e65b382ba8be7 0x128a30ac8ed1049))))) (q (q (q (q (w 0x2449d44a38012 0x190e00489388c83 0x25ea326c0091819 0x2a5a10bc2170436) (w 0x65c271465f881e 0x245af4197869a 0x1a2e00489268cff 0x2b0235fc1470e41)) (q (w 0xc0c3eb46c38012 0x1b8e0048a228dbb 0x1722383ca350f2d 0x2c2c60747838a82) (w 0x1f060c381f88f63 0x4d413681fb00ba 0x22a44728647062e 0x2409847d98012))) (q (q (w 0x4d600481348263 0x4ca253c009094d 0x2409741338012 0x220600488f0825f) (w 0x11aa237c00908dd 0x24252446b8012 0x11c60048470894b 0xef2443c00911f9)) (q (w 0x241df43bd8012 0xee600483b8877f 0x231a1e0c0090781 0x2451648938012) (w 0x226e0048a42912f 0x29d2458c009116d 0x242e848b78012 0x1c36004870c8ba3)))) (q (q (q (w 0x298a460c009143d 0x2453648c38012 0x231600488c4918f 0x22b8c0090ae1) (w 0x2446540018012 0x25600480949197 0x1c2a469c00911a5 0x24455470b8012)) (q (w 0x235e0048b609157 0x2dca325c0090c95 0x245b248ed8012 0x23ce0048bf091e3) (w 0x293a47ec00914e5 0x2411c49278012 0x24c60048bae8473 0x2e3a119c0090465))) (q (q (w 0x2438749338012 0x24e60048c248e1f 0x2c0a49dc00915e9 0x2403849458012) (w 0x256e0048a5c80e3 0x233a054c0090151 0x2fbc09c40098012 0x25ae34f8138919f)) (q (w 0x12a23c0c5a10f01 0x1a5c2b642f185e2 0xc2c00045458a8a 0x25ce07086e08d2f) (w 0x25de09888a116d5 0x4d24c5c2fd0001 0x155435e49ad80c6 0xe2c1a483890976)))))) (q (q (q (q (q (w 0x9e01380ce93df 0xefa508c8e51359 0x2c9c2384a1f9832 0x115422c86709443) (w 0x116612d82a488ab 0x288e2e48a7f0815 0x19f2035c06b0799 0x14045954a2d8716)) (q (w 0x129251ac5bd0b76 0xefa521c3d30906 0x1c7c2854a4f92ba 0x298e073813294bb) (w 0x1cda534c0b70bd9 0x15342774a6d8426 0x29ce2d08a8889df 0x79e3d081e7146d))) (q (q (w 0x4c2164c1ab0591 0x23942e84a758bea 0x2152097c12f1527 0x7ec3204a9781ea) (w 0x2ae62eb8008956f 0x1e6a054c5d90151 0xf7c3924abb8616 0x117622e83ce9583)) (q (w 0x1a762bf869d08e1 0xfec26f84fb1449 0x1a12196c32d0662 0x3a448844df8a0a) (w 0x4243ce450581ea 0x244610780008d0b 0x1cd234dc69b08e1 0x2fac29f4acf82ae)))) (q (q (q (w 0x1a24472813295a7 0x18c52789ac95b3 0x37c04b80b2949f 0x2ce0b18afd018e) (w 0x3344c380970895 0x1e7a063c0ff0022 0x10ac58d40cd86fa 0x2ce05980c7019a)) (q (w 0x31e4ca85dd16c5 0xe040bd80ab12cd 0x57c0b080590762 0x2de406386330166) (w 0x159431983330072 0x16ec26785010a06 0x1664aa89430b7a 0x31a055c9e912c9))) (q (q (w 0x14042a685b716f2 0x28f406340b387e2 0x6cc05983330a96 0x1f3c055805913d2) (w 0xccc2a585690b6a 0x133c4f481b30166 0x2ee202cc0ab00b2 0x1642b7856d0a02)) (q (w 0x207202cc0ab099e 0x2ce2f9885f0bb6 0x171a02cc05900ea 0x16ec06e8275063e) (w 0x11b446685a10dbe 0x3362a685c280eb 0x286c4f48259018e 0x1d405585a10b76))))) (q (q (q (q (w 0x2ac2d085c700b2 0x200202cc05900ea 0x21ca03ac8150bae 0x2ae43c887f15ee) (w 0x3fe41385d710fd 0x57e42d85dd1041 0x58e43d85db104d 0x6ce42e85dd1045)) (q (w 0x9d62778259018d 0xc7e3f985dd0fd5 0x17244ec84ef018d 0x30042ed89948703) (w 0x17ce11688108763 0x28042e382590761 0x2de414f85be8f3f 0x21842ee88268f9f))) (q (q (w 0x21e42eb882292cf 0x25940528274930f 0x1d742eb874884eb 0x20442ed8800947b) (w 0x1de42ed876895d7 0x206c2ed885295eb 0x1e642ed878895ef 0x1d642ed874895fb)) (q (w 0x171c13a85ba9603 0xe042a680c716f2 0x12a44b280b317be 0xfdc059427580b2) (w 0x16613a805907f2 0x16440c85dd1079 0x1054118869c84eb 0x7040df8ad28703)))) (q (q (q (w 0x3de07b83808d3b 0x241a1c0c5dd0ed1 0x94c05180c70532 0x94e4b2894d0b06) (w 0xc207fc2f101fd 0x175c3f5403181b2 0x176c42249078ffe 0x1d22569c0591032)) (q (w 0x55c3924b0382ae 0x16ec50d879e9637 0x2cae41183690f3f 0x22ac597c9390fd5) (w 0x2caa59cc6a111ca 0x27cc4e783b90b42 0x229c3098725122e 0x111c05a83350262))) (q (q (w 0xf4423688250896 0x2cae07480b30952 0x5723cfc79f08d9 0x16844ca89f30586) (w 0x11b4500879f0b46 0x113a3cfc0b30952 0x2c619a8b130162 0x27cc392815d114e)) (q (w 0x11b4230812b104a 0x3a408e80b30952 0x11c41b4879e914f 0x2ce423080591276) (w 0x2a4446681571602 0x3a4595840f114e 0x11b40958059023a 0x2cca3cfc0b30952))))))))) (q (q (q (q (q (q (q (q (w 0x250c4ac8271036e 0xdc419a88231626 0x11844128aa70dc2 0x28bc25483d108da) (w 0x2bd40a9872500b2 0x30ea0dbc0b30f3e 0x6dc2828b9f1622 0x12a43cf8af5145e)) (q (w 0x2cc236805908c2 0x26b44ae83bc836f 0xe6439280b500c6 0x12a41e8841b13e6) (w 0x2cc23d836908f2 0x248a138c1b715ee 0x32c06a815d020a 0x171c11682768a0b))) (q (q (w 0x103c083812315d6 0x8b4575410788ea 0x162c19981110afa 0x3242dd8b451246) (w 0x1fac083815d01ba 0xcd4373844f0a0a 0x1c9452086e10c1e 0x103c20d816313e6)) (q (w 0x11b423a837311b2 0x12a41e88af70256 0x9c407080b3036e 0x11cc505844a84ef) (w 0x2bdc138827700a2 0xd7438841b7836e 0x12a402c83a90816 0x6dc57e80b3028e)))) (q (q (q (w 0x9c60db8afd11ba 0x14bc48b89cf1045 0xbdc15d81e10c9e 0x8b44ec85c905a6) (w 0xf4440d8aeb01d6 0xcd40b1814115ea 0x2c441998a7f1626 0x2bf40a38a9104e2)) (q (w 0x2cc2548059036e 0x2cc0a282ad060a 0x1fac23681b715fa 0x9de0db8afd0612) (w 0x2c42184c30915f9 0xccc1b0895904e2 0x16454882770752 0x12a40db8afd028e))) (q (q (w 0x1b820dbc46d0166 0x1cd45488be90162 0x5140ab814f15fa 0x6dc2ed846d00b2) (w 0x2c605984a907a2 0x4a407a82eb15d5 0x1a5c57e815d0dc2 0x2a3421580970142)) (q (w 0x112c2058a7f075e 0x2bdc1e8846d1202 0x6dc2ed87350162 0x2cc25480591522) (w 0x293c09d8afc812f 0xf4439a8097016a 0x6dc2ed80b30952 0x171c17483b0812f))))) (q (q (q (q (w 0xec2050c46d05ce 0x170c5a382590a92 0x16ec50d846d0b8e 0x100c1fe89f30b42) (w 0x9c605984a908da 0x1ac414c81eb0761 0x250c5468b9f055a 0x2a4404b83351626)) (q (w 0x11b402c80b104e2 0x15a04bc0b30952 0xec43498a2b0b6a 0x11b4069829501aa) (w 0x2cc06e84a913e6 0x384370830880af 0x113c1cc833508f6 0x1cd41e8894700ae))) (q (q (w 0x6dc2ed84a913e6 0x11ea02bc0970166 0x113c1cc833512e6 0xa940a280dd15fa) (w 0x27cc39a83d100ae 0x17fc0db85db0952 0x15e23680b3012e 0x2c60858a6b0d25)) (q (w 0x247406589db0ff5 0x290401c860f01be 0x2c457e815d1556 0xba4070809315d6) (w 0x11ec1b982d305ea 0xec453f83a90b92 0x58c2d1840b0a16 0x250c2dd85bd168a)))) (q (q (q (w 0x25c236805900ae 0x2cc25489f30e6a 0x5e201cc1b70bb6 0x24c08880df0192) (w 0x172423d837305ee 0x6e42058a7f0752 0x53c15185bd168a 0x60405984a900b2)) (q (w 0x15e2368a1b02fe 0x4dc17b89011445 0x12a402c847b024e 0x4ec1cc40938166) (w 0x5fc0c0815d0126 0x2cc25489f300ae 0x2d4508868880af 0x18c1b48399077a))) (q (q (w 0x35408387fa8127 0xcd4307844f0dce 0x4143708a4102f2 0x24c23d837301c2) (w 0xf4402b814115fa 0x12a44f98735012e 0x58c0db85db0166 0x11b401c8a1b0b2e)) (q (w 0x286c0508c348073 0x16842e38a2b0b76 0x11b402c8039145e 0x2a6c2db40398166) (w 0x1ba2049ca8900af 0x16dc0af858b095a 0x259c0d98535162e 0xda44b289590976)))))) (q (q (q (q (q (w 0x106c19940978a82 0x170c2d08a488143 0x259412989428163 0x11c419c80f88167) (w 0x1bd4265888f111a 0x1b342c989f50d3e 0x12b428d86e90d92 0xb9c48f80b312ce)) (q (w 0x12dc21685a10482 0x13dc19980c702be 0xe427285010a06 0x6cc1b889650b4e) (w 0x3560f285c88197 0x108207ccae103d1 0xe54055810786e2 0x14d42b184dd0d8e))) (q (q (w 0x172419a860f087a 0xbac52789ad0b8e 0xf44203815d0e72 0x254c02c84a903d2) (w 0xe44b28b310d2e 0x9b40c384bb130e 0xe407f8b5300ea 0x28f405e803112ca)) (q (w 0x2ae34b8953120e 0x12a42e484070229 0x2d4c03a80ab0a82 0x28f405e896501fe) (w 0x241c018869712a6 0x161c0f440ab8072 0x261c08383bc8217 0x10f42a08917072a)))) (q (q (q (w 0x26b42e385c90c26 0x57439282eb00c6 0x12a40f483d1080e 0x2ac5a985d700ea) (w 0x87c08580ff1662 0xe44b2805904d6 0x241c51e80bd0062 0x12a2055c69712a6)) (q (w 0x41e39280ff880e 0x1ce2085c9650072 0xe44b289ad01fe 0x254c4838a3d017a) (w 0x175c08540ff8d2e 0x19142fa89ad01fe 0x254c51e80bd0156 0x111a055c9070d2e))) (q (q (w 0x261c07fc9c1087a 0x245c1de83710217 0x14b43708613066a 0x254c031842101d2) (w 0x12a41e881e90d2e 0x2902088c9650072 0x38408ac3bd12ba 0x106c23a847906d2)) (q (w 0x12a40f483d10222 0x1c943b480630223 0x55c0a7869712a6 0x1df2093c9650072) (w 0x1ce4031814f0222 0xe40ab81270bae 0x44634b895312ca 0xefc1b883350215))))) (q (q (q (q (w 0x23d43098917077a 0x1d41e881e912a6 0x2ac25486970602 0x1d601c89650222) (w 0x2ae39c85d70e49 0x11e419581230b91 0x18c03a84210836 0x7a4203815d0156)) (q (w 0x254c02c81110952 0x1d601c89650d2e 0x384055cad90779 0x42e23a847906d2) (w 0x44639685dd0e49 0x1d4093c78107fd 0x103c06541378072 0x2a6c29a854d0a96))) (q (q (w 0x28dc2b7856d178a 0x4dc03a803900b2 0x18c00081110426 0x1a5c01c89191242) (w 0x32e03a803905e2 0x31c21e83911469 0x140c2a6832b0666 0x1642b7856d0a02)) (q (w 0x18c0888213033e 0x32c17889190002 0x49c01c869700ea 0xbc448c80630222) (w 0x32e01c869700ea 0x2f22088c5010add 0xda41e041278a82 0x384227847b066a)))) (q (q (q (w 0x245c09a8133016a 0x4de37786eb11ca 0x58e5158a1b018d 0x57c256890f0365) (w 0x8b448f83031112 0xe42bc857d0956 0x9640b141b780ea 0x6ca0b1c5c70b76)) (q (w 0x31c0af8b37095a 0xe418182e91112 0x15f2129c4ab00ea 0x9de44b8271964e) (w 0xa8c20789d513cd 0xba412980c70af2 0x9fc13b822d123e 0x246409b8939063e))) (q (q (w 0x168c2c580cb0d2e 0x1d40b1859712ce 0x103c36a81b284a7 0x2a6c0af84b9024e) (w 0x1642de8be50a02 0x1a5c48c81370072 0x165c4b3858b0196 0x6da13bc07502c6)) (q (w 0xcac199840f012e 0x16d412985c90a96 0x16842cb896704ee 0xc7c09b81630b16) (w 0x1d401c80591272 0xbc434b89190196 0x12ea04bc0750072 0x140c4ac8a87166e))))))) (q (q (q (q (q (q (w 0x4d44ae83c0826f 0xc7c0d980bd06e2 0x7a448d83351242 0x16f42d082a31626) (w 0x25c0658b371436 0x1a5c0bf81090636 0x1d401c850312b2 0x6de5d280c682c7)) (q (w 0xe40db8b790769 0x223c34e41b782c6 0x3dc28d85210cda 0x12b436389f50672) (w 0x1844301864d155a 0x235c07a89670c1e 0x12dc48f83710166 0x2de450982e70366))) (q (q (w 0x246406585530306 0x6dc04b89210d2e 0xe427b815f09ca 0x2c452f40b380ea) (w 0x2cc063854d151a 0xe402c850109ee 0x2c604b816300ea 0x248407483811309)) (q (w 0x256408b8aac8167 0x6dc05980750162 0x1a5c48c80cb012e 0xdc450081b28167) (w 0x170c2d080b306d2 0x248403a80390a9a 0x8b411c4097812e 0x246c18f891f04fe)))) (q (q (q (w 0x1f3c13982e70b7e 0x259c04b80c716f2 0x32c03a80b112b2 0x25e34b891902c6) (w 0x2c607a869b11e9 0xe403a82f1012d 0x1d61e883bc8073 0x4cc30989170952)) (q (w 0x3e413a409786e2 0xe45698059083e 0x12a40f485a10d76 0x2b4c13a8059083e) (w 0x2f6c2e440398072 0x168c09b8b590a9a 0xd0419940599512 0x79c3d08b0b0a96))) (q (q (w 0x4dc2d18059099e 0x2b1a02cca8914e6 0x7ec01c80b3892e 0x2942d1899504fe) (w 0x15a42de85b70a9a 0xacc28e40a58ade 0x239436383130266 0x1744386897b0cb2)) (q (w 0xc0c02e807d092e 0x9fc564801103f2 0x16844bc85bb095a 0x2db4199816d129a) (w 0x2c3de86d9132a 0x2fb45858011001e 0x15342a585410aca 0x140c28080390a6a))))) (q (q (q (q (w 0x98c18b40c7814a 0x27d415584cd0af6 0x179424b868b0cb2 0xe42dd858b060e) (w 0x25e4256899509ca 0x4c56487bd129a 0x2d5c58589b30016 0x154c281800f0022)) (q (w 0x2c13f80b28017 0x140c01c899516da 0x31c2b681fb014a 0x2c27785c88017) (w 0x2be2005c67b018e 0x164005401187e2 0x20243e287708017 0x42052c039103a))) (q (q (w 0x2c5dd83eb0d76 0x14a41d48aa28017 0x31e18387d68023 0x32e2bd82ab0d15) (w 0x1132063c00b018d 0x132c45b8335016a 0x16dc2dd84e504fe 0x162c207868b13ea)) (q (w 0x2104116857b0afe 0x31c3f7868b0556 0x3de01c800b00b2 0x211c07b86dd1009) (w 0xba411f40f78016 0x2f845be80a31516 0x165c13e85830b0a 0x28e00580c71286)))) (q (q (q (w 0x28c42384ad01ed 0x2c4208511096e 0x270442140a380b2 0x271a063c00b0146) (w 0x7845ac8503156e 0x31c2d185c905a6 0x150401c88191366 0x31e00580a31086)) (q (w 0x12e44a1893713ad 0x28c4218541018e 0x2c40c84970cb2 0x230202cc03900b2) (w 0x2fec40c40a392c2 0x3de103855e818f 0x2304059896111f5 0x45e0a7874c81f3))) (q (q (w 0x19120afc2070d85 0x1bf4386416394ea 0x59c0b5852082db 0x6ce01c86408307) (w 0x20dbc9171181 0x280c46042398606 0x9d627d856e84a7 0x16f213bc4d30b6d)) (q (w 0x230213ec5b708b2 0x234446042958d96 0xab61f284a48533 0x129a159c2450bd1) (w 0xe424b42e787b6 0xbc62bb847085d7 0xc262c585350e09 0x12ea18dc26306a9)))))) (q (q (q (q (q (w 0xdc4129431f8f06 0xd061748a3284a7 0x11c214bc2970fd5 0x23bc40d438186e2) (w 0x10433343918072 0x25454c808d085e 0x4cc00b869f11e6 0x39c46281390bea)) (q (w 0x2561f4819906ae 0x26821abca851041 0xaf401f8017037e 0x4e42fa88c50266) (w 0x4521d7c70d123a 0xf54338411580c6 0xb640d943b187b2 0x80c2e741b3861e))) (q (q (w 0xf5618a831303fa 0x21144db83710229 0x1c321ecc73510ea 0xa5429043f18072) (w 0x20541438800852b 0xe4059878887fb 0xe461c888068807 0x107e42980f51021)) (q (w 0x10860bf854d1319 0x20ca217c22d118d 0x113619183270a36 0x21c40c589390ff9) (w 0x11b616a82ce88b3 0x204c14386c3172a 0x1e6c17e8303104e 0xf8439b86710286)))) (q (q (q (w 0x1f1c435883707ca 0x1d6c22984570ffa 0x2ba226ec87f08b6 0x19f448283330756) (w 0xf2c1e68b4d067e 0x11ec54b88c68757 0xec029804f0442 0xeac47089050cfa)) (q (w 0x7fc3ad81f9037a 0x20dc33188b103f6 0xc0c409807310d6 0x209c143830b0f36) (w 0x11640c3887f09ce 0x62417e8039098a 0x1c21d5c3070ffa 0x1ff443f828709ba))) (q (q (w 0x209c01c83070756 0x22c43ad43ab85fa 0x1bc09e83d10192 0x2154070862288b3) (w 0x2e5224dc95b0936 0x126c5c885e705aa 0x2384482867d0076 0xe43e3886b106e)) (q (w 0xc1c3fe82fd104e 0xc2c3cd83031026 0xcd414c89748937 0x1d6c24d8299879a) (w 0x7fc03983ab1162 0x1ff41438663040a 0x21fc2738039060e 0x12a224dc2fd104e))))) (q (q (q (q (w 0xf4414c44dd87ee 0xe403983ab0936 0x21fc26e886105fa 0xa1c26e886108b2) (w 0x209c18387fd10fe 0x1734238429985fa 0x1f6442a86a101ea 0xda429380b50712)) (q (w 0xbc4fb86df0976 0x21fc143829910e2 0xbf4413803900e6 0xc0c40983070ffa) (w 0xa662a9830b0f36 0xb1c4a8840f08e1 0x215445080f50c1e 0x1b7c1b489ef016a))) (q (q (w 0xc0c409807313ee 0x23821d5c30b0f36 0x3d45104459919a 0xdf457d449b9142) (w 0xda42a9849b10aa 0x13761e6833f0796 0x1c342e8895111ca 0x154c14c83ab08b2)) (q (w 0x204c17e803900e6 0xa66185879b0606 0x2d340f185250399 0x15b41a4846503f2) (w 0x1bc1e583cd0ade 0x21ec1fc821303c7 0x1cc18383030532 0xeae24d88548533)))) (q (q (q (w 0x1f9222cc2990001 0x254447284dd1576 0x21842ec870d0ba2 0xf341a488130952) (w 0x1b0c18387fc88cb 0x262c41382070fca 0x116439b846510fe 0x17240f0852a88b3)) (q (w 0x2c640a9886088cb 0x172429a855f07b6 0x190436d82d312e2 0xc3c01c8847092e) (w 0xc1c5c887fc89bb 0x224c09987e501e2 0x6ac22c85e700ba 0x14d42af855d07a2))) (q (q (w 0xb4c16b82d50b92 0x2cc32086db11ca 0x21ac41b84970ba2 0x204c34b879b0f8e) (w 0x116626e830f0072 0x22da26ec2851859 0xb5415885e71722 0x3c43bd84dd0626)) (q (w 0x1f1c435883701ce 0x125c32c86970f36 0x5da26ec30f0072 0x17ac15d84fb85aa) (w 0x2fc06080650442 0x17dc47288c50266 0x140e18780390ba2 0x20dc14c884709ba)))))))) (q (q (q (q (q (q (q (w 0x1a5c3cd87c710d6 0x1f9439b83070ffa 0x1164102820703fe 0x1cc0f142999026) (w 0x78e1fc83070426 0x222cca9311e9 0x78e14c887b03c6 0xa0c16b84f50265)) (q (w 0x190447280c10502 0xe42e888930166 0x2f9443f44dd861e 0x1b7a282c27f050e) (w 0x1094516450b816a 0x38423c813d08f6 0x2d447a813310aa 0x1e6c2e8889311ca))) (q (q (w 0x149618780390d2e 0x2e4415d82d50bcd 0x13445eb452d825a 0x88429688c5116e) (w 0xc3c01c85d10bee 0x7f416b86408443 0x125c32c8bd50442 0x17c030830f0072)) (q (w 0x157628283168a5b 0x21ac41b852d0a49 0x1ff434b879b0f8e 0x1cdc4098001060e) (w 0x38456841e383c6 0x14b616987828a4b 0x28741898bcb10fd 0x1e0c25c82d30a0a)))) (q (q (q (w 0x15044e389b309ca 0xc3c01c81f303ee 0x29b20f9c3070ffa 0x139407089c71482) (w 0x162c21e85af08f2 0x183434b879b1382 0xeac32e88ad0cb2 0x1e6c2828a7310fe)) (q (w 0x1ff418780390d2e 0xda44d984b9060e 0x1a6430685410a5e 0x1e8457441f78cb2) (w 0x14bc0fb83330752 0x7de4d984b90a82 0x2c842ca84f903b1 0x7ec2ae41d98a82))) (q (q (w 0xeae1878039138e 0x7e443f81fb1361 0x7dc1d584d509ee 0xe44d984b903b2) (w 0x76618387fd061e 0x287425c81270021 0x49e5e285950a82 0x49c43f82871799)) (q (w 0x271c272878305a6 0xc3c01c81d903da 0x7cc18387fd108e 0x291423c412790f6) (w 0x49e093800083b3 0x21540f9c41b0729 0x21ac41b850301ea 0x211c34b879b0f8e))))) (q (q (q (q (w 0x21520fbc3310ffa 0x94c28f80e1165a 0x75c0e881db057a 0x1c3436385d10bee) (w 0x69c56a826c84a7 0x211c12981f70342 0x191c24b865910ee 0x1ff418780390ba2)) (q (w 0x194033822083ef 0xc5c26e82d70506 0xe424b8659062a 0x75c1d742bd861e) (w 0x2fc15e850302ea 0xe42e888e50262 0x7dc15e4175861e 0x1a5c3cd88470ffa))) (q (q (w 0x7de41b886b0f8e 0x2394520819f0e6d 0x7ec18780390ba2 0x1f1c34b879b057a) (w 0x22ea1d5c83710d6 0x3d442a847b0752 0xaf40fd83ab01c2 0x21ac3e386970f36)) (q (w 0xdc424d43ab906e 0xc4a24dc6970f36 0x6840d38269055e 0x21fa26ac30f0072) (w 0x137613f8287146a 0x289c0ba836d14e1 0x242d7845309da 0xb5438686c70df6)))) (q (q (q (w 0xc4c16985c70b16 0xc3c01c84970cb2 0x101415181608013 0x28d42d1856f12f2) (w 0x171c004887f0a02 0xc4c1698971174a 0xe5458b887109ba 0x12ec0f4825310c2)) (q (w 0x2c8c29a84970cb2 0x7dc199849b10aa 0xaf40fd887b0756 0x1e6c3f283070ffa) (w 0x20dc43587c70d2e 0x174447281390d3e 0x49c43b830f0072 0x204c0f188470532))) (q (q (w 0x49e2a08acc8013 0x26004898b104d 0x25020bac389178d 0x2f44ad41e38132) (w 0x94e60582e683ef 0x32a14cc1570e55 0x260442d40cb895a 0x28e051856085cf)) (q (w 0x10aa1b6c7e110a1 0x13cc42f43ab887a 0xe3425d4405936e 0xfc224dc6bd13ee) (w 0x1e6c3ca897f1692 0xf3c1d483cc89bb 0x1ce03983cc89e7 0x208c41080cb104d)))))) (q (q (q (q (q (w 0x84c2b740cb8072 0x141620d84788a07 0x7ce4f983f703e5 0x1622aec3b30015) (w 0xcc451c4059815e 0xab62ec82ac8ac7 0x2a822a8c96d0aa1 0x175c303456592da)) (q (w 0x16d60b3861a8b07 0x1c22dfc5db0cc5 0x59c34e40718bba 0xc3c01c83148b9b) (w 0x174e2e989328b9f 0x1c8a2ebc5d91289 0x27143c241438286 0x27a45f984a88bb3))) (q (q (w 0x1776470806e8bb7 0xeee44883bb0795 0x121e24484870cdd 0x4522f2c2ed1609) (w 0xecc425821901ea 0x13423d41158e5a 0x301c2b440498092 0x22542a180110ada)) (q (w 0x1d3c05e87f0809b 0x1d1c14988148ad3 0x20ec07a88048bd3 0x3d41c045ff8f1a) (w 0x1d440fb88088c07 0x181e3c8884b0fe6 0x183e46b8c150265 0x20f442e81151011)))) (q (q (q (w 0x7dc3a641158f22 0x186e1ee83e88c27 0x1e2440088a11035 0x188e09c86410bea) (w 0x342322c20701f1 0x1c4c42f8863113a 0x19362ec879c81a3 0x21f21fec3fd0fd1)) (q (w 0x193e3fd8825050e 0x198e3ca8b350f39 0x252333c14d0eb1 0x1341624095890a) (w 0xffc1ae8408809b 0x10262b5856f0a96 0x201233ec5d710f9 0x7ac54646138c26))) (q (q (w 0xc741de41eb973e 0x184c3f7431d8a36 0x1c6a309c78d1076 0x2002344c799040e) (w 0x206c40c872511ce 0xed234cc7890072 0x1674441459f8b3e 0x12a4223835d0666)) (q (w 0x14a45f685328d3b 0x1ac61fa8b4c8d43 0x1aee41283db1031 0x1622364c3db1021) (w 0x11e41f9809902e6 0x108c015838f0896 0x7442da43f391b2 0xaee15d82b90086))))) (q (q (q (q (w 0x16263af82d90bf1 0xcfc2678c4f0df1 0x1fe44d888788bf3 0x2cd441446cd9046) (w 0x1bec05988251042 0x175236ac039092e 0x2d9c3b346d992d6 0xbb440386dd81d2)) (q (w 0x1b862cb8a1a85db 0x1ba63b682d91031 0x137a375c1530e55 0x1c8a26fc541154a) (w 0x2fd43f846ef82a6 0x1c161078b9c8dfb 0xdc446086cb0a35 0x1c4601c881b1046))) (q (q (w 0x180207bc3df01ed 0x132a1a7c633069e 0xbec3b44601980a 0x1c4e14582930eca) (w 0x19f6424867d10c5 0x1332389c7130e75 0x11920d1c1ab0346 0xeb451b41ab8a92)) (q (w 0x9643d84465943a 0x9665cf89430dc2 0x1c6e40784ad1019 0x200239bc9dd0ff1) (w 0x2394450875b8606 0x1fac05e80390ba2 0xf44485477b8e92 0x1e0622d8039094e)))) (q (q (q (w 0x2f43238b530eb5 0x1c941b98abe8eb7 0x1aec440838914c2 0xf442728781104a) (w 0x1acc38084a70b66 0xe43bd881b0eb6 0xc43f5882908b6 0x248a359c0010e92)) (q (w 0x9b2380c0c50192 0x7ac12c475b8062 0x6e60dc836484b3 0x33c1a4838d046d) (w 0x1dee581881c86cb 0x1dd23c0c0f508e1 0x1e7e3aa879b829e 0x6ca3dec14f0ea9))) (q (q (w 0x133c61847c7840e 0xe345a6852e8f9f 0x1f860c08a068faf 0x208a3fec1570e31) (w 0x2562409c733040e 0x2c2c3e8482789ee 0x13cc1994837961a 0x15b40f781ca908f)) (q (w 0x2e5c1bf85430a8a 0xafc52f41cb87d6 0x161421389a683df 0x228215fc5970e12) (w 0xafc5cf437f817a 0x15161a48846857f 0x111a384c2c7083a 0x2bfc3df427784ee))))))) (q (q (q (q (q (w 0x20f2423c16702d6 0x1e7236cc85d0db2 0x13423f3c7e70616 0x18609a813100c2) (w 0x220c2c18509e9 0xa2c49a40098606 0x1ad227ac0bd1156 0x234238417582ea)) (q (w 0x4e434f80ef118a 0x2600487e48d6b 0x9aa1d2c3a511d5 0x191c05e88c50562) (w 0x14c22e47e58ba2 0x29a422a4855879e 0x6d60da859a88ab 0x231432182b1116d))) (q (q (w 0x1f4a2cdc30f0072 0x1da23e9c2fb060e 0xda4518486181d6 0x11e4207847b10d7) (w 0x8a4209857e90e3 0x1b4436985df0cd2 0x2d2a114c53f09e2 0x54c38b44138ae6)) (q (w 0x14fe1fa801089e3 0x12a40f4841d03dd 0xcbc2fc41ef93d2 0x1b4e1a4834e8bf3) (w 0x6dc4e7487787ea 0x26c13c823e836f 0x10744e6844b0d3a 0x12a40f483fb0b0e)))) (q (q (q (w 0x1cec10a874684f3 0xc7407480f50a6a 0x1d5c2568371012e 0x12e4004874f058a) (w 0x1d541e8833104f2 0x101c38b873d00c6 0x7a44f4874d0952 0x85420d810a842b)) (q (w 0x1d341e8873d00c6 0x12a4203871713d2 0xcbc4f8410b83d2 0x297a10ac1e913d2) (w 0xc760f489e9065e 0x160c28d81d50451 0xcdc19c8489007e 0x23dc45482ab0d96))) (q (q (w 0x1a2c46081b70f92 0xdc425682950ba2 0x121c37a8b408453 0x1f2411482ab066e) (w 0xc74207868b036e 0x1d3c1628757095a 0x1cec01c8749042a 0x1c5c08581410292)) (q (w 0x12a43a683d1080e 0x7a4198842d13d2 0x1d2c39f87550972 0x9e400485530ea6) (w 0x61c3ad87448217 0x113c27180b501a6 0x12ec2e883350c8e 0x34e01c8511036e))))) (q (q (q (q (w 0x284c4e0813b0b49 0x2d52069c0d30eae 0x1d5c5098b3b0e0a 0x57403188f70002) (w 0x7a453980d30e7a 0x42c43b874d04f2 0x1d02041c0830072 0x1594225802b0132)) (q (w 0x7a41fd841b0a0a 0x49c3ab40d38952 0x1cf436e8063012e 0x1d340aa814905f2) (w 0x101c38b874f10ee 0x20c08580d30952 0x101c38b83d10e9e 0x1cea041c0d30952))) (q (q (w 0x51c0a087170f8e 0x1d1c3a480830eb2 0x57c38b4097860a 0x190c4df8b3481a7) (w 0x1d2401c80830eb2 0x54c073873a8217 0xc445298560824f 0x85649c803082bf)) (q (w 0x1d62085c75d0216 0x1d2401c808302be 0x1c5c093893082bf 0xc5449c82070e8a) (w 0x9fc2de84e502be 0x1cf43a480830eb2 0x125c36d8659012e 0x81c27840978072)))) (q (w 0x1d643e280b30e76 0x49e3a480390106 0x196409380970429 0x1d1c0048039092e) (w 0x93c259012f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,174),(2,14794586003383372562438),(4,1982578),(5,1121528812259508302),(7,98967590600843),(8,8707921672962785812686),(9,1053922586415644778),(17,8892371089404626256054),(19,127007485714570),(21,1720455),(22,75264524642109965081100456),(23,9150675063626660593871),(24,1116998272919207993),(25,1585329197751664719),(26,1013396787307986972),(28,1572993),(35,14352080331592878678034),(36,14698012811),(37,74960116142588953339854878),(38,8892389113699881304244),(42,1085464278830661662),(43,1121530463070601422),(44,16712081486),(48,963203791195364248658964037649),(53,936862535235281035),(54,8560325134194445836313),(55,114363102011527),(56,4464621025927824416824),(57,936862535235526801),(58,1504317179809054734),(60,1342130966025822218),(62,932341339932188702),(64,1896078671618916402),(65,132506251886616),(68,8080619762471717273746),(72,16711614645),(73,1121530463808798926),(74,2596396046595079620666413895901213),(75,8929237547157181104152),(79,133605830647955),(80,120410684883144),(81,576522881690370096),(82,96722330575308749361905720),(84,2292159902540304564310505339240477),(85,2951834876848101343246),(86,16711647413),(87,16712081601),(88,3357676757270472679438),(89,70373106712624),(97,14462490561363849658374),(99,9150512907648506642489),(101,73148646198845036336513074),(102,16376537261),(103,127007485673606),(104,7626800101776549316084055187292256),(105,45944494352646818671026200),(106,15839142061),(108,1116992773347090489),(109,116009685147786),(113,123615100178952994481725446),(114,1012654900665982928595003260938),(123,111225898279994890541080593),(124,38690090848689662831632432),(125,57491443542417847953778846112267059206),(126,1825580289944514897476308764278790),(127,132506923475142),(131,1085491218139840528),(132,1121528809910419486),(133,113648177642251181836001304),(134,4564002721971301302157651260923935),(135,12765561280206010277919),(136,1121528812326690992),(138,4746638510286148794878871739301968),(139,1013423176392753176),(140,1094503367010066638),(143,1094503917571096746),(144,123615100291544634567647238),(147,9187491964189114826776),(151,576477796478664718),(152,157232243359766),(153,157232243359758),(154,157232243326990),(155,136905372786857),(156,3506304),(158,13892763783),(161,837756952133451792),(168,127558852616358),(177,170976138706966),(182,576524531696025650),(183,94018043199622),(184,98416089710726),(185,124804368777350),(186,8670987648569691291822),(187,14905419600110310195234),(188,92918531571846),(189,95117554827398),(190,99515601338502),(193,199018785882147),(194,29231460130434678541798080343250570124468320149510),(198,1324087979945549830),(199,1324114368224616454),(201,16309305557),(203,127008761045127),(204,70375254491224),(205,1035927981128999046),(206,1035927981531652230),(207,132504909906065),(209,1612345298024603689),(210,1338782651207984607975840436797446),(213,15772434605),(216,9150566911255912357917),(217,35738087718941),(218,127006882013353),(219,4722848418062922276934),(220,128102769434758),(225,1342104577746755594),(226,819754099772031030),(229,8892389103253648261258),(230,1053944578930204810),(236,66196289601305253487263882),(239,98967926169768),(241,14698078355),(243,1121528813870252205),(244,16175079636),(245,16712097965),(247,133606837895393),(249,8634089656822779183249),(251,4722776342875020189721),(256,1094501717742616780),(261,277328793864097631546246447120),(267,8892168412026620747834),(268,8265123242997524987979),(272,1115127105272572548936901141727481802067623942),(277,132506252378321),(281,2596448045215476163395107301294146),(282,133605830860978),(283,932356186829086859),(284,187),(285,13355924648406880313355),(286,1058460275534569670),(287,837769598330101906),(293,8670924592677014536362),(296,126034796609696959604080660),(297,7140022254965532536647327966421050),(299,8966135553747634798738),(300,2040051),(302,127007687368839),(303,103915124400186),(312,1666395641519423511),(313,136904768413877),(314,1085494517749383337),(315,1121530463137849554),(316,16309428449),(317,13289054375),(318,9187523489386238115992),(330,576519582752784426),(331,911196412064140109638250856502),(332,1013429773194182672),(334,133606502006965),(336,16711852201),(339,1116998273120780461),(340,1116998273120780440),(341,3449203),(342,1585329197751697425),(345,2312442301262406305528384630046738),(349,6368939089060312379133258705018920),(350,2028436574841048498591740620718111),(351,1121529913046155446),(353,136904701190297),(355,15503868111),(356,297137347494716231541116469282),(358,1121528264315805900),(359,123616834470152191827386402),(360,134156593733841),(368,247606446115881701997610811420),(370,38688024574643932124889113),(371,8634112177563386011744),(373,3383488),(374,8043618172539943247899),(375,16174817453),(376,104576326593708772664172570),(377,7084400999203316408384),(383,15503794326),(388,7627097208897392872371151748735037),(397,59822521210098784730594229708680224808),(399,133057082056892),(405,1085497817022742734),(406,9150670557277851328681),(413,1468216364308684806),(414,1468229558448218118),(416,16174768301),(417,1085481323139809415),(423,127007553347782),(426,891425031574052344718489354278),(427,886434588447054839993682411584),(434,1058472919918043270),(437,576504185093308433),(438,916146359274931756155043266610),(441,14698496147),(444,12175328513094859710474),(445,12175328519691929477130),(447,10551947470167238500377),(448,12765628834200420999194),(456,96722109214379864847237176),(458,1053962723422486732),(460,123709286867094),(464,1639371844329496620),(466,269902968788146322503121567778),(469,1103514964244193426),(471,1427393350175690777636576004053539818154704914),(472,123314603015258981840576578),(474,16376045725),(476,1504246261309063238),(477,1067469673812541582),(478,1504246261309063182),(479,1504246261309030414),(480,1504245711217672206),(484,927827844632526872),(490,7870367246532081557997141132328977),(492,4868357723079779336619114633617434),(500,70375254491216),(502,8265082710607321956496),(504,3408064),(505,16309379291),(510,9150449853955188408377),(511,132505379938449),(512,8855419053355559501905),(513,864777993632219166),(514,1080987069696835665),(516,72846340929954487597588656),(518,1058459725644046478),(521,1117021914432864371),(523,1522266157712302098),(524,1522279351851835410),(527,8855419042361449373723),(528,1117025214175510701),(532,133605360902291),(535,4722884429266077171738),(539,931043344366741608341088698420),(540,132502963200081),(550,199027308986435),(552,13208332681419164295238),(554,136129065463146919049809389030130734678022),(556,576510784042164238),(558,8634058125027579117706),(559,297135835857880420980431011864),(562,1121528813870227632),(565,1558296054712647754),(566,1012669107979486760398422941730),(567,1558296054712582170),(568,1558295504352788506),(574,120410080493651),(575,129207784661197),(581,123314123386407213708361757),(582,13490135175),(584,12765583798204147130397),(585,1585333595798102089),(586,10551974491763392094230),(587,3383424),(588,1094498968359354550),(589,8929264576999940276363),(592,13208413748962376736809),(593,1585337444088905816),(594,1585337444088905808),(595,1585337444088873040),(599,194620672491619),(600,194621209395299),(601,1085494517279613073),(603,15705358563),(604,16242229475),(605,16242262243),(615,132505379938511),(616,117570471193471488694116358),(618,792375319292005981896594251817),(622,599233709660938560761948946462),(623,8966203116540755804329),(628,13577312604388663763017),(631,132505111339181),(633,113813212414094),(634,4464359791307088150553),(637,1000285777286429109445917474850),(641,1085495067505189009),(642,14698586266),(643,9187559539075454533801),(645,15503843351),(646,9150670557827942711496),(647,1085496717980680366),(650,15839223981),(652,500915750973232424705161973518060919259202),(658,129207314800667),(662,16175161405),(664,911193692718559914615343013959),(669,1751932143837470730),(670,32947139713123221101887532),(671,72846488553454371031695569),(674,1040448076048302222),(680,128657559011467),(682,13288923274),(686,136905372590272),(689,133606770819285),(692,8043600154838469697559),(696,1504253408134668358),(705,1441218405574451217),(708,777474102996887604790609461278),(713,1675405039931916340),(714,132506923376816),(716,8855364983771751915550),(717,2398342472750273388566),(719,16308936861),(722,1117027414004105366),(730,32040223802813787805122570),(732,1121530463808970936),(735,4169432579004432842800),(736,1720343),(742,2271899778879121177442568313651206),(743,175926223011888),(744,3539072),(745,544997684231733304),(746,12765628834750780792858),(747,62128917250127),(748,7084369466306188484638),(749,133606368092367),(750,116562125267079),(751,14351864145614343323654),(752,1116976274834137143),(753,14499438098204019736582),(754,8043618171432042995739),(755,14315123789751604543522),(756,9150422813657874776121),(757,14942159955973048975366),(758,15089733908562725388294),(759,15089887040847405711394),(760,3449143),(761,8855274888140710928435),(762,3514655),(763,3547451),(764,132505044328587),(766,193138594659002634868287946758),(767,8043708259925788049435),(768,7261360160768999016160686343028808),(769,104576031409769848825667615),(770,120410617798861),(771,554663030920027897868583960672),(772,134156593750204),(773,133605831123130),(774,3383583),(775,10552519497145680912398),(777,539804123671144490682270351438),(778,8855301932278463569979),(779,1228871),(780,14499591230488700059682),(781,576514084792033297),(782,14794739135668052885538),(783,14499591248083033849922),(784,3187043),(785,539799892430667736590252900374),(786,3186983),(789,120410215104712),(790,8966135548799832473746),(793,13960339591),(795,133605831172274),(796,9150670557278186627245),(797,3187015),(798,3383607),(800,70373106745392),(801,70373106745400),(802,38690090848689662831632401),(803,3547447),(804,3383611),(805,576493741612089370),(806,9150449851754554531870),(807,9150666030035837517881),(808,34458075586179676921987090),(810,247606446115877198397983440924),(811,711649014735487006),(813,1085484072322023622),(815,10067009607),(816,616564261504849560192244039702),(817,7626800098751578003513517774667806),(818,3219787),(819,1080970023978008600),(820,14647165200672710262850),(821,3285353),(822,1630361895557636173),(823,14942313105852063088706),(824,15052993570294320398402),(825,3318099),(827,1035908187906162790),(828,313091682872998208164800610350533086134406),(829,2039989),(830,9150666047629634240600),(831,66526963794000),(833,3383631),(834,1085462078800461854),(835,3514703),(836,8855148803290908991518),(837,3440768),(839,3187027),(841,1080944184179867760),(843,159),(844,65894058092349051997651008),(845,1292583126337929242),(847,3514715),(848,1058470170803470504),(850,247616118703174372530829410332),(852,1116972981198831736),(854,8523413684433464967302),(855,3514721),(856,1085491219147350155),(857,5030619471559233034823523358998559),(858,576510785048797203),(861,8855365002463449587776),(862,127008761307302),(863,1013409982387240976),(864,15101173963),(865,66524816007216),(867,3416427),(868,8855274878243026100282),(869,3481963),(870,792356587177400500632945508400),(871,8523413689381267292294),(873,15503851727),(874,74962256289195864613126192),(876,579423645832091459789945266202),(879,15503843478),(880,16712097961),(881,576511335945879578),(882,3383667),(883,3416435),(884,7600923335263932358715),(885,1013429773462618128),(886,30226244894692669781499910),(887,1013412181276311568),(892,132505044336841),(894,8043618185727237677083),(895,11437499272096421175334),(896,864775251229229120),(897,29922832695026112912244742),(898,1085496718316134569),(899,8634058098081557733406),(900,1094501716937212046),(901,576524531696156754),(902,3408000),(903,576527279736946744),(904,70730204092622452745166912),(905,702645112874147868),(906,116562125750422),(909,8634112156672665083962),(911,15638012054),(923,8634112154473641828406),(945,1053962173465305238),(957,864770849491124248),(960,12765556771658043711519),(961,16175161532),(973,1035951619621830684),(975,1035951616198672408),(976,1121528814205984976),(978,819735405792378934),(980,837749804301860922),(982,16711614569),(984,1121529909959033000),(986,981864992377716826),(988,120410818969754),(990,1035951619890266136),(992,792729753094307879),(994,11806492703664504242205),(998,1085496717980852429),(999,614091105900292572029103235270),(1000,1121528813870399654),(1001,1499200),(1003,1062978718636040331),(1004,8782716688778993169534749866450966),(1005,132502963167313),(1006,8634058074443668545626),(1007,16711852216),(1008,1080969475833340048),(1009,7018293135022669957784852675117087),(1010,38687876996188294187573273),(1011,16643981342),(1022,1013395688333213712),(1033,8633940996796946661425),(1043,136905507086567),(1051,9187564043223227007144),(1059,1630431714076123171),(1066,8634058125027579355278),(1072,7084252335878412132379),(1077,7505387883296789250697935456788507),(1080,7505387888133931411227947395670043),(1090,1121529913650503862),(1091,124523824041332732282282032),(1093,12322934001327489499206),(1095,196819561537571),(1097,70370824732686),(1098,129207784546474),(1100,2629919),(1101,1288061931101593622),(1103,9150666047626010296409),(1104,1288079525166702614),(1105,708176663915671796788658708502),(1106,6420237140058287759494),(1108,3547457),(1109,1288059732078313497),(1110,3449209),(1111,3088705),(1113,8264979067335235330075),(1114,1094503917638443206),(1115,576491542320398358),(1116,38689205292379182997913622),(1118,8486484160886587252763),(1119,130306826453197),(1120,3473536),(1121,100957333674368742474727496),(1122,70370824765462),(1123,576493191252230170),(1124,15503376519),(1125,70375254458448),(1126,136905305669845),(1127,576510782163099662),(1128,3481959),(1129,4722884455657577693222),(1130,129207314825423),(1132,16309248202),(1133,7600896314770914394139),(1135,8855274911783164182555),(1136,116562259992721),(1137,954876934080757899),(1138,3547423),(1140,8855419025868775497821),(1142,10551803352778528759833),(1144,66526963761232),(1145,576514084724908058),(1148,12322934001327489499150),(1150,576493741612023834),(1151,11437526296992653131814),(1152,14027399318),(1153,72846340956976084891861126),(1156,2629947),(1157,132506923630800),(1158,136905506832562),(1159,132506923581642),(1160,16174686377),(1161,13577312604388730871887),(1162,2892097),(1163,3481935),(1166,3416379),(1169,864771402066083904),(1170,1008886590141939808),(1171,576504185093275665),(1172,8634112159971199967296),(1173,120410416455834),(1174,123709286916303),(1175,16710967353),(1176,4722884429816101527578),(1180,183),(1181,856725237389638869256136818714),(1182,9150593972441799458873),(1183,14315123807345938333762),(1185,16712097976),(1188,127558852821199),(1189,1400652473420890154),(1190,136905506963634),(1191,1094504467595583658),(1192,3416411),(1194,136905372737720),(1195,114363102470286),(1196,16712098024),(1197,576510784042164246),(1199,1080959577744744497),(1201,19949416044135956002979846),(1204,62871780463815627174445190),(1207,8486340029205837258813),(1210,13208413754460270542886),(1211,10552375365460568563734),(1213,837768498281513018),(1214,8633787858466026315806),(1217,810742502202261534),(1220,10551974509357457203214),(1221,193),(1223,8486340030308973068315),(1224,16712040629),(1225,1080987070167130256),(1226,864790096045736000),(1227,3039543),(1228,113813010628743),(1229,1121530463741853896),(1230,113812742193233),(1231,1933373),(1233,9150639008432972570679),(1234,1094503917571063974),(1236,1117025214175502509),(1237,1058466322848465038),(1238,1288072926217814033),(1239,72846488503903778604712080),(1241,132506923581610),(1242,129207784300717),(1244,1933429),(1245,9150566928848098377817),(1246,1998909),(1248,16376537323),(1249,8264979100320718872634),(1251,132506923630768),(1252,13651108582383788974135),(1253,111830102944390724457275474),(1254,1482931),(1255,12322906976431257542726),(1256,16308682899),(1257,1540213),(1260,1933493),(1261,11585073225236054728730),(1263,1540205),(1264,892989),(1265,1085497268072161425),(1266,1630437212708159562),(1268,16175079631),(1269,16711852220),(1270,2028466290842674116885172300431366),(1273,123709286916241),(1274,3449191),(1275,127007486197902),(1276,129207314391179),(1277,116562125750471),(1278,13577348635934797389872),(1279,14094131347),(1280,15772237997),(1282,15638208713),(1284,6973707016264723087498),(1286,12064621012759039246370),(1287,7084401006900703273116),(1289,16175161525),(1290,16309248150),(1291,129207314784410),(1292,1058466322915647686),(1293,16712106153),(1294,1121528814205984944),(1295,1504246261308645390),(1298,9150670554528199868616),(1300,127007620407462),(1301,1999021),(1303,1080987619922919581),(1304,7505387856700126030729720984199195),(1305,16174776493),(1306,1121528812528042168),(1307,1121528813870252208),(1309,128108608643282),(1311,136904701657289),(1312,1288072926217846801),(1313,12987084341976249262157),(1314,7785453852792479875210),(1315,127007687565462),(1316,73148498570860252624437448),(1317,129207784562893),(1318,1121523315976298665),(1320,1622039),(1321,1843281),(1322,133606435250389),(1323,289712427268387664956875931682),(1324,30225285546889652440727562),(1325,65889888668765151050661916),(1326,1080992019109970070),(1327,126457931743432),(1328,1058466322915647630),(1329,1288061931101593614),(1330,1044936279223894046),(1331,1585329197751697487),(1335,16308953235),(1337,136905372786901),(1339,68008497531913405362946182),(1340,1058466322915647623),(1341,932356186828890247),(1342,1117024664621293736),(1343,15906644173),(1344,133605831123122),(1345,289712427268365160154757873716),(1346,13208413754460270772294),(1347,136904701657257),(1348,136905574195431),(1350,16712098028),(1351,5829855740962542395422),(1353,2351232),(1354,133604958249113),(1356,12765561280205473407007),(1357,128108541395150),(1358,133055538389193),(1359,120410281820299),(1362,16309387477),(1364,11584848044704326213661),(1365,837756402579759239),(1367,15772262588),(1368,8855364996965891448886),(1369,8634058125577939419334),(1370,134156526633164),(1372,66526359593016),(1374,6715317436811363737627),(1376,7084198304778652606528),(1377,14698496027),(1378,13208386729564038815782),(1381,1013430326843285711),(1383,1080987615895617552),(1384,129207314800794),(1387,14697521179),(1389,1666466560019808338),(1390,1085494518957637836),(1391,130305752514731),(1393,1765440743427858438),(1394,1228883),(1395,12765628834200420605963),(1396,136355684122836),(1398,1094504467595583690),(1399,901329760518984575619112189995),(1400,1098983874678390940),(1401,1116991675178483832),(1404,136905037021384),(1405,1121528264047296712),(1407,13355924648408021327914),(1411,94904698711896048877920306),(1412,111838108835827811588194388),(1413,124806650757288),(1414,98967590600871),(1415,1058459725174284427),(1417,133055538430150),(1418,1085494518957547718),(1419,132506655146185),(1421,1013415479542808592),(1422,133056410894537),(1423,1085496717980950733),(1424,132506990485703),(1425,132506990485680),(1426,15503401095),(1427,679959),(1428,1666466566462398514),(1431,12885426230),(1432,136355684163789),(1437,15772000413),(1438,13651113095329265180691),(1439,16309248135),(1441,1116979029519302672),(1443,1121528264315732168),(1447,247604330274300416515931127814),(1448,916146357061322467309896744990),(1449,11437499272096421175318),(1451,98967590625448),(1452,927840490828922958),(1453,16174915772),(1454,132505379864764),(1457,1008905284121591904),(1462,1035926881885814886),(1463,16309248154),(1464,15101141191),(1467,94018513068170),(1471,1058470171944280203),(1472,1324114368224616471),(1473,8670956117324985655441),(1474,114363102445583),(1475,252569993078367505851036745734),(1476,1914089222441812010),(1477,129207314800787),(1478,299611716231621605807499042822),(1480,117570471175457090184601610),(1481,1085497267669303441),(1482,436884902009831455),(1485,792729752825872427),(1486,1085496718316142761),(1487,16712097980),(1488,153824247165813226898073070772647151149090),(1489,792729752825061391),(1490,16174653597),(1491,112443752355270242096021554),(1492,10884029392041627942946),(1493,1121530463808463001),(1494,16175161461),(1496,11843327642267988451354),(1497,13872496542763753201720),(1498,16644497528),(1499,1824007332746125330),(1502,503637843795665278203456558679590902759458),(1503,549957784193497929607120731413282958934050),(1504,1121528264315805896),(1505,16309199036),(1506,132506923434160),(1511,132506923581613),(1512,1121528264047468751),(1513,9150404801458388541468),(1514,11806492703664235683857),(1516,14955417426364607916704153666395979791),(1517,1121528813870096557),(1518,1008892638462214160),(1520,16711590041),(1521,9150404794861318774800),(1522,136905372786872),(1523,1062978719373934731),(1524,8855419025868774957083),(1531,8080601732130087682126),(1532,16616688715104353277841031299877453839),(1534,74960116241692341310070841),(1535,8486484144393913065499),(1536,1080962878159519856),(1537,8043645193034236928064),(1540,7626800101776549144912080545464376),(1541,9150422813660022513722),(1544,8265123232005697019962),(1545,8560244127685135614088),(1547,8670987639219748421766),(1548,581655),(1549,981871590654828571),(1550,986404880519848090),(1551,1035914235689615384),(1552,1269907),(1553,16309198998),(1556,1080950232500273168),(1557,203417369329699),(1559,1085496712611577990),(1561,981871040697942032),(1562,7084401006901038776476),(1563,109412029908202684592807978),(1579,1094498418536603798)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34a0afca550ac5 0xc1c3a2815f13e6 0x1d6404b87490952 0x1d0c093875d0106) (w 0x1d5437d810a8107 0x8e417581270106 0x18c50f89ac8107 0x34e4c58082812f)) (q (w 0x24fa085c9a50011 0x22093c4810906 0x18dc004415f973e 0x10bc56b816c842b) (w 0x18c3f74229845a 0x18c42442c58e42 0x96400442eb8e72 0xbe605e80d284b3))) (q (q (w 0x2213cc2790011 0x243400441198232 0x1f9c073877c860b 0xe64c58038862b) (w 0xe42e8431d9526 0x121e0a9877c87f7 0xce43348451036d 0xa540e189630c5e)) (q (w 0xe434589f506e2 0xdae01c836a8387 0xbe2228c13f0ef9 0x27440044489829e) (w 0x159601c889289e3 0x100e3c486890805 0x185432045878c9a 0x174601c8811104a)))) (q (q (q (w 0x2092051c0390145 0x2a14406435786ae 0xa0415d462f9022 0x2215dc1a7045a) (w 0x2a3c3ce4637929e 0x108e21180088d13 0x222c2c5850011 0x15cc25d44b5896a)) (q (w 0x16062c080088977 0x10aa18bc039062d 0xe4253442b8ae6 0x128e01c84a2894f) (w 0x222cbc5970011 0xe42d8459d8b3a 0x16ce01c85b28b63 0x16ba2d6c0390b59))) (q (q (w 0x107400445af8072 0x109e2138008883b 0x156a2afc0390abd 0xe4252455b8072) (w 0xc4e01c8312894b 0x12e22b0c0390ac1 0xe40cc44b98ae6 0x1a7601c88b68333)) (q (w 0x22e236eca8d0011 0x2a9400446f58072 0x158e2b180088e83 0x2c4a3a1c57315d1) (w 0x64c004474b8ae6 0x1d3e45a80088327 0x2224bc039092d 0xe4345475b952a))))) (q (q (q (q (w 0x1c3601c870c8d17 0x230209cc0390271 0xe446347c78072 0x21de54080088f93) (w 0x2243dc0391189 0x15cc58e487f95da 0x220e53780089103 0x2cc2444c5731539)) (q (w 0x10a4004488d8ae6 0x95e12b80088853 0x234a448c0391195 0xe438548938072) (w 0x225e4a680088e17 0xfa244ecb3f0011 0x182c00443e98072 0x8d611a80088c17))) (q (q (w 0x192a316c62d0011 0x2dbc004464b8072 0x190601c8640914f 0x22458c9430011) (w 0xe421b4885910a 0x47e08f8008886f 0x23ca025c0390095 0xe447e48b58072)) (q (w 0x22e601c8bd4916f 0x302245dc039124d 0xe449848c18072 0x8ce01c8232918b) (w 0x1692017c573005d 0xe438745a58ae6 0x231e01c895a8e1f 0x22465cc570011)))) (q (q (q (w 0xe4172409f813e 0x126624c800885cb 0x1f62469c8d90011 0x80400447d98072) (w 0x1b8e01c86e28403 0x290a086c0390219 0xe405948d78072 0x23662b98a488167)) (q (w 0x1f1246ec9590011 0xe421747c58072 0xebe01c83ae885f 0x94a0fbc03903ed) (w 0xe407c42538072 0xf5601c83d481f3 0xa52467c039119d 0xe404a42958072))) (q (q (w 0xc7e2b9831e812b 0x22097c039025d 0x15cc06545db8bb6 0x13762b984dc8197) (w 0x126a0b6c03902d9 0x15cc1d5449b8ae6 0x7ae0f580088757 0x222b9c7b10011)) (q (w 0x137c00443f387e6 0x167e2cf800889bf 0x1912321c0390c85 0xe407b46458072) (w 0x198e01c866281ef 0x188a22cc03908b1 0x1b8400446238072 0x184e01c86128dc3)))))) (q (q (q (q (q (w 0x1b32303c0390c0d 0xafc00446cd8072 0x1ec65e18008857f 0x186a36cc0390db1) (w 0x1c24004461b8072 0x239e50a80088e13 0x612475cc230011 0x209c00441858072)) (q (w 0x1f9601c87e4904f 0x2235ac0390d69 0xe40db41ef83de 0xe601c8228836f) (w 0x173a004c29d0011 0x179c16b82b703a2 0x22a4141828104ca 0x185440842298bee))) (q (q (w 0xade10380b2853b 0x190a0d8c1b110c5 0x8b434e48ef85a6 0x1f1c2568b8891e7) (w 0x23de207860291eb 0x23ee40788931019 0x2b1247ec4970db5 0xf8c5d0490589ce)) (q (w 0x1fac11680ca920f 0x20242eb8804921b 0x65427049199022 0x175c3fd4195869a) (w 0x247e16986409237 0xc2490c9e10abd 0x21ea0a4c1450292 0xfcc1ca492781c2)))) (q (q (q (w 0x24c646984230752 0x1fea088c2130221 0x1c84059820713d2 0x5543f5803102a6) (w 0x190436d89209267 0x1fac1e88207092e 0x54c0aa84a90e42 0xf4404b49218ff6)) (q (w 0x17d434389358952 0x1e144f487ef0272 0x24840a981410e42 0x183434180969243) (w 0x139427b82968d07 0x24ce0a78932852f 0x1f1a49bc4970cb1 0xfb4469494191a2))) (q (q (w 0x13bc11584cf07fe 0x1d042e481e51646 0x98c2bd43ed8a9a 0x203c38d8ac50c86) (w 0xaac4fa880d1002 0x38423e49438d16 0x8b4462857d08fb 0x162c27783a91286)) (q (w 0x1394177868b0556 0x12e44d9850115f2 0x17241698bdb03c2 0x28ac1f683410a9a) (w 0x15342e481e50ad6 0x20041fe86428683 0x13be4778a328753 0xa1c5e980e70fcd))))) (q (q (q (q (w 0xb4c13088c509de 0xfb41a08a3305ea 0x1406143831289df 0xc2c02a80e71189) (w 0xbbc27787690002 0x28cc0f282f505a6 0xbbc13083a907da 0xd0451982e905a6)) (q (w 0x2874106802c80ab 0x2c8458a417f82fe 0x37e0dc80de85d3 0x3ac3e282d91761) (w 0x21443bb8823101e 0x1b1418d8ba68373 0xa0c30e85ef0de6 0x267c321431b8502))) (q (q (w 0x202c3d383418636 0x27d42a681cf0aa6 0xea611c868b0556 0x15341d485150e35) (w 0xea625c8bcf0b4e 0x15341d485151001 0x190c40043a985de 0x14541fe82d307db)) (q (w 0x2032277c54d1466 0x98427783a90a2a 0x23121d4c2ef0a9a 0x2ffc3ba882105b2) (w 0x26cc3ee831a89df 0x3ac0b381bd109a 0x1f144ed82b9050e 0x12e40e7855305b2)))) (q (q (q (w 0xfec2fb88a9045a 0x13bc34582ab13ea 0x1545d282ef0752 0x17142c5890c8d8b) (w 0x23140de82d31366 0x1b1440d80eb085e 0x154177854d04c2 0x1dda2e2c3a90972)) (q (w 0x26cc143831b095a 0x28cc16981e10c86 0x17143b087690ee6 0x1a2c4fa82ab09de) (w 0x73c2a984b90752 0x73e02a82ef174a 0x19045e981fb1439 0x24f405241e18c86))) (q (q (w 0xa1c430881a814b 0xc54515858b0b5e 0x7944ed856b09ca 0x153451982d317b6) (w 0xfec2fb81cf174a 0xbbc02a868b115a 0x5fc5ed831e862b 0x26e42d7431f8a9a)) (q (w 0x2004189865d115a 0x15ac272881507fa 0x16bc45783128753 0x79418a83a889df) (w 0xc7c519851505a6 0xbbc2a68261039e 0xc5614384ee839f 0x300c18a81b103c1))))))) (q (q (q (q (q (q (w 0x2e9402a826107d2 0xf442b584e505de 0x6c62a684210ada 0x6c443183151039) (w 0xbbc2a6856b09ca 0x153406a81cf03d6 0x3542c580cc81ab 0x794115856c819b)) (q (w 0x3342a687410b92 0x3362a6899f039e 0x3561358b8104d1 0x1fa43f884590f09) (w 0x95c04f88a68363 0x1e9404c88e6813f 0x234c23c8051113a 0xba419940518846))) (q (q (w 0x12d458f85410e82 0x7862a086dc839f 0x7963f7891b0fe5 0x20da0f5c2ab0d15) (w 0x8345f28a8904b6 0x4dc13e4257841e 0x96e1e8855a826f 0xfa2134c915062d)) (q (w 0xa6c2de427d920e 0x17e4471865a8537 0xbbe07a869a85d3 0xc7e24d8a290e11) (w 0x21ea177c2ef1141 0x2e142b243a985da 0x212c17788088843 0x26cc2b985088937)))) (q (q (q (w 0x5f4199803706ce 0x5bc0bc817302f6 0x1b4c035823d01ae 0x24e404e88e10bba) (w 0x304a01bc41d088a 0x14cc44a8509078a 0x5bc0bc8173185e 0x8f603b800080d7)) (q (w 0x1ab2035c41d00d6 0x92a1b2c365096a 0x25a4452838d06c6 0x231c3d4424b80fe) (w 0x1f403b87b50606 0x1aa1b1c09d016a 0x107404e83630496 0x11140648365006e))) (q (q (w 0xd8446e406b9272 0xe3429783ad0666 0x107403f8969114a 0x5e40bd85728497) (w 0x274035824b00ee 0x1ae0648037088a 0x274035823d02f9 0x8e43d4406b8192)) (q (w 0xe3432b87b5118e 0x2d4064806b079e 0x170a035c445013a 0xd8e2c0824b8a46) (w 0x8fc2c2858b0da9 0xc40fc81fb0fc2 0x8d412a8008847f 0x2b7c0f681bb16ae))))) (q (q (q (q (w 0xaa41b189b5047e 0x18cc26788dd05fa 0x42c0108037083a 0xccc1b083cf0052) (w 0x1074222802509e6 0x35c00083030c66 0x2604e893900d6 0x35c31989c11325)) (q (w 0x1d2c04e83ab1272 0x1f2010c4450012 0x25a401bc05d0aca 0x3244e08993079a) (w 0x2741d580b50042 0x8622280090e96 0x1b6c02e899d0ab5 0x125c2b2853509ce))) (q (q (w 0x2334349852b0d52 0x33c5b681731382 0x195c0bc817b02fa 0xeac05a80c916ee) (w 0x1114004874b013a 0x233412586bc80d7 0x212c4dd88908377 0x8fe3598788846b)) (q (w 0xc44638b530f09 0x2d418182fd1816 0x22441fd86470002 0x8e424d4235846a) (w 0xda40dd82350f22 0x941e883f9079e 0x2d403580d700de 0x2741d58939081e)))) (q (q (q (w 0x8422280090e96 0x11140108b0f01b6 0x8602489aa8013 0x840b781730a65) (w 0x244d58389004a 0x195a004c445013a 0x2d402e8025026a 0x17d41e78021813a)) (q (w 0x2024c4450272 0x1262228049046e 0xf4123808f0349 0x21ec385857f1462) (w 0x1fe439b80150aca 0xaac3d187ed0f4a 0x1ae38686c70d16 0x258c037c3031005))) (q (q (w 0x696290851b03aa 0x3f42f6848b0559 0x20cc399887510ba 0x5a4117822d034a) (w 0x1aac385857f0986 0x1b1c34582ab092e 0x9fc2cd40fd8e1a 0xc0c2de8823101e)) (q (w 0x1d5c22d887905fa 0x1c6c0368b5282d3 0x5a425687550606 0xf407e82e7094e) (w 0x54064856510f6 0x191c24b86ab016a 0xf625d86bd07f6 0x5ec17e821d03f1)))))) (q (q (q (q (q (w 0x1ac01e816f02f2 0x41e683d106c2 0x2d409c85f50042 0x1184222809d081e) (w 0xdf4199835106d2 0xe2c06d86bd0836 0x24e400484bb0092 0x133c210403d8846)) (q (w 0x106c22280b5007a 0x17d401083cc807b 0x111401e88e10272 0x86024838b0836) (w 0xf6385858b1569 0x1e54012897d0686 0x36c35e80210cae 0x1241be838b0666))) (q (q (w 0x103c211841b0976 0x1172010c009013a 0x111404e8657004a 0x1d7a024c0090042) (w 0xda42358485029a 0x1e7433185d9079e 0x12dc3c7840f112e 0x4e434f84970df6)) (q (w 0xbf4326406b8f32 0x9ac13f80011162 0x2d4035806d843e 0xfec3238791088a) (w 0x35c00480210f0a 0x27449c8049000e 0x2d4036858480d7 0x12dc035858b0f0a)))) (q (q (q (w 0x2449c83fb0c8e 0x8b411c878680d7 0x8f4035897d0afe 0x1a2c155840f0092) (w 0x2449c87850f2a 0x1c3436389e48093 0x1b603e800080d7 0x25f40358369079e)) (q (w 0x195a035c7970756 0x107417484cf0c66 0x2743ca804900d6 0x1260108009088a) (w 0x36c0138a290a89 0x11a013c445069e 0x23c0938243056a 0x11c4235826d04de))) (q (q (w 0xfec14a869f0c8e 0xd844a484ab0272 0x15140c3836906a2 0x1e4c207831f13ee) (w 0x10743c787910f16 0x2d420e802700da 0x24e43c28021013a 0x11141a780090f2e)) (q (w 0x2d1c01740278092 0xb4419884bb1112 0x1d2c1d584bb09b2 0x274024834f004e) (w 0x9e0108009088a 0x11e3f882ef0fd1 0x12625d82d109b1 0x215c40d82870b35))))) (q (q (q (q (w 0x1f641fd406b85de 0x11c03583fd1002 0x2eac1b482fd008f 0xc0c03b823710aa) (w 0x1554024819d0336 0x1263a583311566 0xa418186cf0339 0x1244c9814b0752)) (q (w 0x2d401480d71566 0xeac0138939081e 0xcc400484bb013a 0x12601084450e96) (w 0x11c2db85671335 0x7e417e8ab306d2 0x403b823710aa 0x2224013840f016a))) (q (q (w 0x1d2c198809d0756 0x12435e8021088a 0x1ae49c80090976 0x12b4345822d0101) (w 0x4e00986770f52 0x1ac1cb8a7b0f4a 0x1d2c198809d081e 0x12435e8021088a)) (q (w 0x8e449c80090976 0xbf412c80468093 0x411b885506d2 0x8e4207856500ba) (w 0x9c0048021016a 0x12649c84450092 0x2d42b2805d08b9 0x9c0048021088a)))) (q (q (q (w 0x2d401b40098092 0x2b2c1e64021813a 0x8401bc45d004f 0x35a010c009088a) (w 0x8401b802514ee 0x242228939013a 0x1fc18187a88043 0x1ed41b481570162)) (q (w 0x11142078a19078e 0x195c49c80d700ba 0x2740048021004a 0xdc1e28532806f) (w 0x274012816f02e6 0x2ff43ec40258042 0x266c1fd80011246 0x5f406787a502b2))) (q (q (w 0x195c0b7817902f6 0x24e404e80b501ae 0x24b421e83ef07ea 0x11140128009079a) (w 0x171c1698622806f 0xc0c17e81f903f6 0x8b44a58b528093 0x24cc09482d307da)) (q (w 0x16c17e815d0062 0x266c02481bd038e 0x10fc1f783f507ee 0xc0c496841d087a) (w 0xa942dd8a7c8093 0xbf40fc87e1036a 0x12427086bd0a4e 0xf3c4d583030236)))))))) (q (q (q (q (q (q (q (w 0x10f41fa83f709e6 0x32400083cd125a 0x36c0108025006e 0x111449c809d016a) (w 0xc0c02340218012 0x56406e85bb0b0e 0xfdc49683f5087a 0x9c1e6836900a6)) (q (w 0x35c0008077046e 0x11140048021000e 0x27420780b51272 0xbf43ea40098276) (w 0xb1c00486de8043 0xee421c844c804b 0x4e438686870d8e 0x9e28883230642))) (q (q (w 0x14d436187a11071 0x1b1c1dc844d07a2 0xc8409c870d0d0e 0x8440b85110646) (w 0x94415802703f6 0x150412b8a1c8043 0xde2968500804f 0x13941698bad0629)) (q (w 0x11e2a0856b0f06 0x11c0f689c90c6d 0x20e401b86590dca 0x150417e8817004e) (w 0xc9419383031006 0x2722010c0211066 0x1e02013c325064e 0x9a023c3250646)))) (q (q (q (w 0x843ea402783d6 0x12621188d48043 0x18c1e885030e4d 0x12441583c10772) (w 0x4e434f8047105a 0xc8c19087c7122e 0xc0c401830b0f16 0x2504265405389ca)) (q (w 0x20c4193832100a6 0x14e03780270042 0x1f5202dc0271005 0x1eb4265405380a6) (w 0xa1c41c868b13ea 0x8441883270642 0xfec454831704fe 0x132c272856b03f6))) (q (q (w 0x14d4190868b13ea 0xc9c3e386cb0a36 0x8441880531066 0x84440b406b8646) (w 0x139429a856b00d6 0x27d436584cb0a36 0xc8c190868b0f8e 0x20c40298833064e)) (q (w 0x1f52010c7d50042 0x16e02d80538606 0x132c41c84e511b9 0xc8434589f5150a) (w 0x20d44188027064e 0x9e02988030042 0xbf440b899f0a01 0x1b7441c40538faa))))) (q (q (q (q (w 0x1b2c226853500a6 0x14e1fd87c71152 0x9a035c1eb0afd 0x5043b5406d804a) (w 0x11c238878b01d6 0x20b2023c3250646 0x4e434f8047013e 0x16c1818803096a)) (q (w 0x20bc13087d5004e 0xc84036882b1116 0x1a1c01088350646 0x8602d80530272) (w 0x8601083070fd9 0x1f52013c32f03d1 0xe0c0ec40218042 0x42c01488c8808f))) (q (q (w 0x225450283328053 0x42c18181f50c16 0xa425a86ad0e9e 0xa413d810a8053) (w 0x14e5b883328053 0x16e01484b5112a 0xb041e18a2f05ed 0x171c4e684a90632)) (q (w 0x21dc4d985490b3a 0x12d431b811f00b6 0x1674578405b8052 0x102c199815302b6) (w 0xd2425489cd06ba 0x151c2a0805b0596 0x21dc029405b8052 0xa425a854700b6)))) (q (q (q (w 0x12a449680108053 0x4625a80290e82 0xa603280f30265 0x14e01080b701c9) (w 0x15b202dc9f30951 0x197c2bf406d87fe 0x226418b406f8996 0x13e4270407d8266)) (q (w 0xd3446480db148a 0xf4c252402b8056 0x11ec1b9811280ff 0x22420d89f28103) (w 0xcca006c00d0952 0x109c0b7409d8326 0x32613482ac8163 0x1214067c02104f9))) (q (q (w 0x35e0ff820505c2 0x8424184811505 0x39617f833281bb 0xe1c22588c90161) (w 0x39444a854710fe 0xc2058c4b50326 0x16b2072c30f02ae 0x3ae27584cb06a6)) (q (w 0x49a079c1470e45 0x17d41eb80291722 0x8409c88910332 0x49c1a981b681fb) (w 0x132085c021093e 0x58c135404d9426 0x47e38f81508237 0x190a094c4ff0329)))))) (q (q (q (q (q (w 0x298a09dc825053a 0x89c0e881a717f2 0x22dc09d85d10bea 0x1f0c09c887b0c96) (w 0x1de4408879910d2 0x11e209dc021053a 0x237c09d41479842 0x51e2128146829b)) (q (w 0x1f120a8c4ad10e9 0x314278415b850a 0x107c3f282e482c7 0x1fec14282391022) (w 0x5543ac88251272 0x1a5c3cc8147029e 0x107c116811a82ab 0x2fa443d41699022))) (q (q (w 0x51c34b879902aa 0x5e60ab82f882df 0x40ac83030275 0x51c0aa8be9010e) (w 0x1a5c3cc816f05f2 0x21c17d814c8277 0x4ec3fd83010d2e 0x21ea09dc16302aa)) (q (w 0x2bfa0acc7fb05f2 0x5620b1c37115de 0x1e645f4813b1272 0x4ee34b8155028e) (w 0x128c123835901b9 0x22b435585b10b66 0x1bd408d86110c1a 0x17c1f340dd8262)))) (q (q (q (w 0x19a45c8868d0052 0x5560108481024e 0x21f406e84270b81 0x51c429813b10be) (w 0x1fec34b879910d2 0x66442f40dd9106 0xa2c33341598276 0x56447480dd0c9e)) (q (w 0x1fec09d885f028e 0x112a06ec88310fa 0x37444f8159818a 0xc1206ec4270276) (w 0x374213844b0136 0x1601080048137 0x17b206ec0210bd5 0x8428c413b8042))) (q (q (w 0x5f601086a482df 0x19ba0cac0210cd1 0x8449f41998042 0x67601086708337) (w 0x177a0d2c0210c3d 0x842f141b58042 0x48601081208377 0x2e42071c02101c5)) (q (w 0x8426841d98042 0x7d6010853c83db 0x2f62108c0210915 0x84119421d8042) (w 0x2a601080a8843f 0xeba119c0210b99 0x8411042358042 0x8de01082bc8443))))) (q (q (q (q (w 0xec211ec02108bd 0x8404a42478042 0x92e01085fc812b 0x61212ac021120d) (w 0x8403041858042 0x70e01081c280c3 0x1152093c021024d 0x249c45340218042)) (q (w 0x1dc3494257816a 0x9b608e85e484d3 0x157213dc12b05d9 0x39c45b40af815e) (w 0x276433c85c884fb 0xc0c23a841b0776 0x24e402782fd020a 0x1dc003838b13ee))) (q (q (w 0x200446287ea800f 0xc4c1038be280ef 0xa2e1fd88a90c82 0x41c5800708f5) (w 0x1c5c58c16800f 0xa961b9800702e6 0x2b12154c1b50335 0x1f5c0e542ad9282)) (q (w 0x8ea0e5c3eb0a86 0x894128423b86ea 0xb541478591014e 0x189c0dd81a50c32) (w 0x4fc3ac40a7831a 0x7640da87990172 0x204414e82d50bce 0x2e618787c310d2)))) (q (q (q (w 0x4fe325826510f5 0xb5c46882ab0635 0x1f1c34580b3095a 0x21a443a86c30c82) (w 0x2f40b442258f86 0xfc2da4251850a 0x10bc22c82d704cb 0xa04141822d0c96)) (q (w 0x70426a8220857b 0x10bc22c86590c8e 0x894160c49707f6 0x21d43e1886910de) (w 0x21141608236858f 0x1f0c43482c7004a 0xb5c32142c190ea 0x5a406088530582))) (q (q (w 0x2042160c811083e 0x30a2165c41f118a 0x4cc09881d900be 0x179c20f831d0f86) (w 0xb4614e88690f86 0xb443ac825102bd 0x29720afc2d3104a 0x179a168c8dd0dc2)) (q (w 0xe2415242e5836a 0x7245f342a594f2 0xba62f987fa8393 0x221c13f84e514c9) (w 0xbb624b80b30146 0xcc124835b0591 0x196435585cf062e 0xb2601f824a8493))))))) (q (q (q (q (q (q (w 0x1402177c22d09e9 0x49a17dc9db1212 0x115c15442fd83b2 0x12941ce80410822) (w 0x4cc54c84910946 0x12142fa869f0d5e 0x6741bb813a8603 0x22d42378017082a)) (q (w 0x3a4467887b0dc6 0x672074c1390d3e 0xe7c1f44303859e 0x4e434383d3077a) (w 0x86e10d8274860b 0x3ee099806701f5 0x15842af81dd0491 0xa34127831284eb))) (q (q (w 0x3d4400428d8b26 0x55407d430b9036 0x49a07dc87b0266 0xef400d8353036a) (w 0xa407784670772 0x30e0dd80c282ab 0x76407e84530335 0xc3e09c85f50052)) (q (w 0xf4c1eb83db01f5 0x3ee09c869f0bea 0xb5416b81a10415 0xc4e28086c311fe) (w 0x108c47380c50111 0x10940818476818b 0xc5660d88c48207 0x111a18cc2050bcd)))) (q (q (q (w 0x17bc0ce431d8012 0xc8613f85bc863f 0xc8e43d8b270dc5 0xc9606e863100f1) (w 0x10bc462803f05b6 0x298c07380c1017e 0x235c18742db892a 0xc9e24b86ab118e)) (q (w 0x120c0aa830f10f5 0x115c33f85f50d0e 0x210c2eb83db0272 0xcbe43a88670f7e) (w 0x1c3a1a1c0670241 0x12ba1a4c8910fb6 0xb8458486ff0992 0x66435c82110906))) (q (q (w 0xd360bb85ef0ce6 0xd34111827104d5 0x1efc4e985af0352 0x1b9c24b86fb10ce) (w 0x115c1fd86470e1a 0x9c60eb82d308a6 0x13942ac856f10e9 0x274c1e881fb0b5e)) (q (w 0x190c169827107d2 0x9844c588230d9a 0x169c24b86fb0cb2 0x6400d889284e3) (w 0x10c02282948033 0x10e11f881c8037 0x13211fc2d70b9d 0x374314434f896a))))) (q (q (q (q (w 0xd76459884a86b3 0x2d4c15dc3110575 0x194078812e86c3 0xa240c786270376) (w 0x191c1168b5304de 0x1c43cc412f87f6 0x63e3c4879d0c9a 0x1c8a137c3e31121)) (q (w 0x2a43af42898296 0x1b6109806c8153 0x3521b1c8bb0e49 0x2543f843659752) (w 0x1fd43d187e90eca 0xfa41db846e812b 0x1dcc189877c86cf 0x3044242822d0ec2))) (q (q (w 0x191c45483671806 0xb6417d437587f6 0x201c40d88570ede 0xc1c052809506ea) (w 0x17d445481331482 0x4e41fd800112a2 0xdd613d855307e2 0x1dda04ac0950fe5)) (q (w 0x120424284190c06 0x141b386911822 0x211c0998029014a 0x254436385f51152) (w 0x4e41fd80c1017e 0x25413d887b07e2 0xe2e05a80b0870f 0x14021c6c27b10f6)))) (q (q (q (w 0x215c3b788a905b2 0xe1c1fd88071036 0x24e41ba8095071a 0x114c03382a8812b) (w 0x7ec18783490aca 0xff440a80b30926 0x1bf446b880b0f4e 0xd7418580f501de)) (q (w 0x4e42fa80290d5e 0x2e944ec8b0a81df 0xaa62a0804d0e0a 0x20543f48493061d) (w 0x4e435788d71016 0x3f40ec810a86eb 0xa443687ff10f2 0x112a1c3c1390bea))) (q (q (w 0x219a1c6c7f911ee 0xe5e36884bd02c6 0x124c1c681d9061e 0x235c1b38375070e) (w 0x17d409980290d5e 0x211c43d80b50272 0x1fcc1168312861f 0x216440e880910c6)) (q (w 0x29041548847061e 0x25441d9855301de 0x4e42fa83f10d8e 0xc1c1fd86471152) (w 0xf7404b4095812a 0x215c3f8822d0626 0x213442588071036 0x154c18380950f66)))))) (q (q (q (q (q (w 0x22a409c86870bea 0x25600083fb0c8e 0x6d2154c3751011 0x1fe40cd83710d6a) (w 0x4e42fa80290fea 0xc9c0ec8396861f 0xe1c2408493061e 0x211c35788d706ce)) (q (w 0x4cc033887b0052 0x2d721bac1390bea 0x140425982d30f62 0x207443187f30e5a) (w 0x21ec52082a906ea 0x25442a9830701de 0xfec45481390bea 0xd3c1f886c7108e))) (q (q (w 0xd3e00083b3012a 0x1ec4227834516b9 0x14042cd82d3016a 0xfec45487f1050e) (w 0x206c42b88071272 0x1fa204ac095069e 0xe5e01b834f860e 0x53c17c88bb0ddd)) (q (w 0xe7e0ab8722873b 0x9ec4bb8a4105f2 0x17d418387e9073a 0xe7604a80010272) (w 0xea63ff817905d5 0x150416282131725 0x53c3b943ad806e 0x8b417c8aa90626)))) (q (q (q (w 0x154c1d68847071a 0x2d418380630766 0x5e434c43ad8002 0xc1c1d483ad0fd6) (w 0x254436386470002 0xfc41fd8659123a 0x4ac24b88c708b2 0xe761ce80950766)) (q (w 0x1d940ab80d90f89 0xe7413c43ad858a 0x53c2b44279812a 0x1fc4143859b0722) (w 0xfec4548001060e 0x9e4403881b10ae 0x53c3b44095812a 0xe7628588c684f3))) (q (q (w 0x1fba1d7c39f0e8d 0x9440c8849006e 0x24e41fd88a9012a 0x6840e082208763) (w 0x10bc37f80c105ae 0x231c22c82fb0d86 0x212442187ef018e 0x20fc3d788050bfe)) (q (w 0xfec323812b1032 0x24e41d88025076f 0xb5c27d43b1812a 0x6d406e83d50b06) (w 0x24041a280228777 0xb4c05a87b116ba 0x1fbc06386430b36 0x201440c83b11272))))) (q (q (q (q (w 0x20ea011c025012a 0x8e04a8023004a 0x190c34e822301ad 0x204422986c30552) (w 0x20543f483fd1012 0x202c3d38919100a 0x8140ec85e6812b 0x231c16b82d5007e)) (q (w 0x192c3e4823708b2 0x1f2c3ff887d045a 0x3f21d8c0f510da 0x5a4193c32708ae) (w 0x1fec3e188690c9e 0x27b20b4c0230762 0x244c25f85a9167a 0x6dc4458c2b03ea))) (q (q (w 0x113c2258335081e 0x1b9c03380b503fe 0x114c07c86870db6 0x116446383e908ae) (w 0x175c09c849707e2 0x8c1d8816907b6 0x32402f82fc82d3 0x52c394820700fa)) (q (w 0x46c3a686e908ae 0x8b417782fb00e2 0x1ebc42487ef018e 0x3d40b48845107e) (w 0x1f60118939012a 0x194064c2050441 0xb5c06084590d86 0x217c11682fb0236)))) (q (q (q (w 0x24f43db885910c6 0x3d403e883d0fe6 0x1f649c8023012a 0x81c4dd8c330721) (w 0x1b0c2eb82871152 0x214c42587f107f6 0x24e403e883b10ae 0x54c4bb407d8046)) (q (w 0x17d4391815705f2 0xff44088139056e 0x53c30a40958fd2 0x1fec12882fb0eb2) (w 0x1f449c809501ea 0xb5c06441698046 0xa2c38e872f0d86 0x24841d640c9858a))) (q (q (w 0x3240ab82f905fb 0x231c454806500ce 0x5a41b583fb08b2 0x24e404a80f50762) (w 0x1ba20b4c02300fa 0x1fbc17d82ef022e 0x25407a81691092 0x25603e80231272)) (q (w 0x2d4c15b82990ad1 0x191c49c87f1050e 0x201c42b885307f6 0x1f6011807d012a) (w 0x25610383e5110d 0x1ce203ec02500f9 0x1c44044117890e 0x1dea0b4c81507fa))))))))) (q (q (q (q (q (q (q (q (w 0x23943f5837f064e 0xfec46389390d32 0x207c3d5812b1032 0x206a14cc8011036) (w 0x20a414c8801073a 0x231a03ec07d0533 0x24e43fd837f864e 0x1f0c408884510be)) (q (w 0x8c43e885310d2 0xf0656782f8873b 0x116446387fb00c6 0x2044429839d1272) (w 0x15821cec023108a 0x672124c3db0492 0x91406b43c588da 0x1b0c321869d08a6))) (q (q (w 0x1e9c40585d70552 0xff440487e9102a 0x1f2c1c58386878f 0xc3c301832e870f) (w 0x2c42258847081e 0x299c21a83870926 0x19c07a85d7116a 0x1aac46380b508b2)) (q (w 0x2c609c869f092e 0x76416b82d50631 0x24f43f986430166 0x1b1c05887b710b2) (w 0x116446383f100ca 0x1f41ce8939078e 0x2b9c12540b18046 0x2fc328869f1086)))) (q (q (q (w 0x4e415b80170716 0x20fc22c88c7116a 0x115c22988050f5e 0x20f43f780c700e2) (w 0x4ac05885ff1092 0x2c603e839d1272 0x113c52d83350ae1 0x115c22980b505b2)) (q (w 0xfa42cd86430d0e 0xa1c40381390bae 0x212c3f88401061f 0x24e4058883b10ae) (w 0xd62011c39d0046 0xacc34e80d50182 0xdc40ff82050d6a 0xff440786c30a02))) (q (q (w 0x22a440588150fd2 0xfec47280290c8e 0x2c61f886c7108e 0x1062159c1790ff1) (w 0xc66218813b0d2a 0xdc430185d50d6a 0x19c1d480c90566 0x3d422c88c706d6)) (q (w 0x239401488470162 0x1b1c09c869f07f6 0x1bac1c840b187e2 0x215c3f88287056e) (w 0xe7449c83fb1152 0x55c39440c98046 0x2c40638613056e 0x8c00889390192))))) (q (q (q (q (w 0x1f4262812b073a 0x1ec1344011804a 0x4600882988047 0xccc4e0843d08f1) (w 0x2ff203dc88d0b2a 0x1c1410680b31426 0x15044d781fb1272 0x25a03ec001111a)) (q (w 0xfec09c88e50d0e 0x2efc4cb80d48163 0x27e43d240c98c52 0x836464844b084a) (w 0x284c10b8b9d12f5 0x24e400887e900aa 0x1c14579421780fa 0x1563ff80550002))) (q (q (w 0x271c0e28a3b1369 0xbec00082130e0a 0xb4c23c80e100aa 0x270450985c9087a) (w 0x22342a089e30666 0x27e4023847a80ab 0x1f402a8216808f 0x2eda02ac0111272)) (q (w 0x15f413580c9011a 0x244c2d4834d048a 0x1b9c0ff820503ea 0x115c22986db0c8e) (w 0xfc433f86c30c86 0x202c0b4849707f6 0x20241ed88150f4e 0x131449c83fd0fd2)))) (q (q (q (w 0x2014288801108c2 0x92203ec0551022 0xb5432140c98db6 0x17dc37382bb177a) (w 0xfec1f881ff040a 0x1ffc43e822d046e 0x1aa10bc86d0f96 0x5409086b9095e)) (q (w 0x11e44fc840f0d26 0x144409580e111be 0x1a4a00ac1470f86 0x18543ac89f9164a) (w 0x1fec00a82fb05de 0x85c008814705d2 0x186200ac4c50a22 0x16d433a80390f46))) (q (q (w 0x15c40328067067a 0x1f1416a817d060a 0x12fc2d585a90c86 0x7fc10281f51226) (w 0x3e432c86db0d0e 0x125c09c845708a6 0x541ed85d707d2 0x11842628939042e)) (q (w 0x1f402a80110a22 0x47c5fb8046802b 0x61c05a876d1192 0x192437f8b531552) (w 0x2c22023c22d0c7a 0x35431f86e713a6 0x1884312868f095e 0x81416982d50bce)))))) (q (q (q (q (q (w 0x196418b850103fe 0x8b40388453008e 0x418387ef018e 0x211441f87af1092) (w 0x144423084c5002a 0x5603e80550022 0xb5c16a820506c9 0x8b42808237008f)) (q (w 0x191c49c87f3127a 0x20f424b83fb0cb2 0x217c3db885910c6 0x131402a807d002a) (w 0x11fc0c98200802b 0x5402ac011096a 0x1940338220802b 0x8dc2b281ff040a))) (q (q (w 0x196411f80c880d7 0x56012801480fb 0x106c064c5410e85 0x248a08fc01108ea) (w 0xac2258201884a 0xe3c3e980430e02 0x44095811f0706 0xae00881cf002a)) (q (w 0x1c0422588c90401 0x1fac16d876913f2 0x116c2fa87490fa6 0x144400885d70272) (w 0x207441488010f56 0x5440c802b104a 0x37a00ac02500aa 0x2aac2b582a70132)))) (q (q (q (w 0x283c0ae82f70112 0x110420384790246 0x284c2e484a9087a 0x542a080c91382) (w 0xae49c812b0022 0x10e42482171029 0x104c1c780db1451 0x141423d84790732)) (q (w 0xdac39140998952 0x36070812b001a 0x204089847313fd 0x4ac0868099001a) (w 0x5440288110fd2 0x3649c802b0022 0xb6414580e50c85 0x1ff206dc7650ff6))) (q (q (w 0xbbc16c80d306d6 0x20a069c0db05f6 0x37e490814f05de 0x34c3f786e905f5) (w 0x3404c80e101be 0xac0218011002a 0x3626285111272 0x152015c22f0439)) (q (w 0x1d22006c025001a 0xbbc1b580439636 0x54414809901c2 0x3440087eb0022) (w 0x3b4033812e802b 0x20643e980148133 0x360128055001a 0x202440883db0cfd))))) (q (q (q (q (w 0x1d9200ac805102a 0x30ac3be876d0132 0x103c24a887b0aca 0x17d42278447016a) (w 0x15634582ab0272 0xe5456e841b0021 0x3425d8011111a 0x11e454f80a08133)) (q (w 0x8b455440a1820a 0x34e40a87ff0efa 0x1aa2058c3dd0161 0x113c21283450142) (w 0x1ac05a81970896 0x1ffc43e800101a6 0x21b43e58849102a 0x37e1fd85f70976))) (q (q (w 0x39610882dd059d 0x1c8c072814b0ecd 0x94c04a86c30a02 0x20443f480150926) (w 0x202c3d388051012 0x3b624b86ab0cb2 0xb5c16a81a106c9 0xba436185010dfe)) (q (w 0x1f0c43487fb0c9e 0x1a2c2f884970cb2 0x90425f8302821b 0x14d42a7800f1226) (w 0x30ac19987430322 0x13c207841b03f2 0x174040847b08ea 0x222c1df857106d2)))) (q (q (q (w 0x4ac02a8335068a 0x4e434386db098a 0x10d41ed868b0556 0x7ec24b86ab14ce) (w 0x14c42b8404f8bae 0x13044894055874e 0x4740be4113897e 0x299c21a8461009e)) (q (w 0x1b6c08985d70d56 0x221c0008055092e 0x442498a6707b6 0x125c36d86ab0976) (w 0x3408681390d0e 0x8b4023404f898a 0x31c3f78b95062e 0x1964027883f0f5e))) (q (q (w 0x43434585f1092e 0x11c280404f898a 0x24f4361822d008f 0x13c3db88590fe6) (w 0x17c406f80ed021a 0x24e424b868b0cb2 0x3400884c50132 0x226c03281d8809f)) (q (w 0x37e0be819b14c6 0x175c533845300aa 0x1f4c3f58099104a 0x12ec00884610926) (w 0x20a4400881f0f56 0x1b6c3558819103a 0x4e434385f5092e 0xae2027c00d009e))))))) (q (q (q (q (q (q (w 0x9402740ed837e 0xb6409f87c4809f 0x43624b865901ce 0x108c19589310ad9) (w 0x8dc091c1fb023f 0x44424886d0f96 0x24e43ff8815009e 0x4fe05a88e6825f)) (q (w 0x2124097887d00d6 0x1f2c436804f0022 0x4be49c87ff102a 0x5762118257148d) (w 0x222097c025025d 0x852044c12b028e 0x10a42a8817102e6 0x97404481718846))) (q (q (w 0x13c00680110846 0x6460cf83948113 0x48e02881230d85 0x48a0e7c0c10269) (w 0x44027812f0112 0x3160b880c48247 0x20440b4889d1816 0x13c00680110256)) (q (w 0x166a0b8c1230112 0x1441438201827e 0x4bc027801102e2 0x12ac11d412f8112) (w 0xb540bb809f01ba 0x81406080bf0d8e 0x1ac1f8864303fe 0x1fcc49e885f046e)))) (q (q (q (w 0x20243db8859107a 0x44091812f10ba 0x94044804f001a 0xc3410981908247) (w 0x15941a1887a825f 0x30405f813a82e3 0x19b406f413b82e2 0x20942eb8a6708a6)) (q (w 0x2c42558725025e 0x1eac230809f0846 0x1fac4118801103e 0xfc436381390bea) (w 0x1aac40c84930256 0x20a4008804f092e 0x48c044881d001a 0x224027815c8113))) (q (q (w 0x434162404f8022 0x3645e98a6302ae 0x4e432185f507fa 0x2012044c939009e) (w 0x159443d87a70056 0xbe408e88f30d3a 0xae490814f0062 0x1c8c2548a7f03e5)) (q (w 0x125c36d880501ee 0xb4c2e48535053a 0x13c00680990112 0x5e438c40318022) (w 0x1d843b9806b0247 0x1ba416c80db01ee 0xa742e485350062 0x125c36d808905a6))))) (q (q (q (q (w 0xac02789390132 0x24e4027801108c2 0x1d941d68a628057 0x3408c81e88063) (w 0x226008802b009e 0xadc02dc05b0e45 0x13c49c83fd1022 0xadc091859a8133)) (q (w 0xc40868bd30ef2 0x4e42fa84970cb2 0xa2c18882368063 0xa1c0ab886d0f96) (w 0x80406380d90c9e 0x158c04c80311242 0x440158939009e 0x8d2008c00d0112))) (q (q (w 0x10a015c2430116 0xc607388ed1482 0x53c0a982f906c5 0x200402780310ed2) (w 0x4e42fa87eb1032 0x9e2008c0111272 0x27a400840438062 0x4425d802f009e)) (q (w 0x13c00685db001a 0x1f8c40440118022 0x212a017c807100a 0x24e43f4404f8db2) (w 0x1fbc37e83748113 0x22449c87f10fe6 0x4e41f8869f0d8e 0x154c00884b9009a)))) (q (q (q (w 0x36e16c827c8133 0xb4c23c80e1116d 0x3244e085c9087a 0x143c4d981bd069e) (w 0x26400884b90a82 0xa4415a82348193 0xb4c29a8b9511ea 0x89c2c585c70b86)) (q (w 0x103c2bf85790462 0x1e8c3fc8737072a 0x1fdc3f987f50ffe 0x1a2c15580891272) (w 0x4404c888d0192 0x32649b80368133 0xe207bc099102a 0x6f407b89c10b16))) (q (q (w 0x4425c89b3009a 0x1dcc1bf40398132 0x43437481670ede 0x29406989db085e) (w 0x1964130827b005e 0x17dc09c869f092e 0x74432a402f87f6 0x140461b84a10d3a)) (q (w 0x203438d82a90d86 0x201440a880f07fa 0x984403880b0f4e 0x1a2c4fa84970cb2) (w 0x47400883f10d8e 0x3d41ba402f805e 0x37a052c1390d3e 0x1634031861b060a)))))) (q (q (q (q (q (w 0x213c1b683130926 0x2943d9884d10ae 0x125c355865904c2 0xaac2f881390bea) (w 0x20ea052c22d0d16 0x290418940df876e 0xd743db885910c6 0xbc11680df014a)) (q (w 0x17d424b865904c2 0x1b1c34585f10272 0x1fa052c01107e2 0x5dc2f781990422) (w 0x9142bd407f85ba 0x1fc07bc2e10b1e 0x2ae425081d708a6 0x1c6c36185010926))) (q (q (w 0x205440483fd101a 0x98440587a7100a 0x27d424b86ab0cb2 0x21ca08cc68b0556) (w 0x190c28089a3095a 0x15f42c585c705a6 0x19641ca840f0afe 0x8b434582ab092e)) (q (w 0xe4052888d0232 0xe62a980110132 0x143419983c301fd 0x150448783891112) (w 0xe400884b90f9a 0x304407487668133 0x201c40487a71016 0x3a408e80f681d3)))) (q (q (q (w 0x75c1a4845308ae 0x1b0c250850103f6 0x202c49c87e907fa 0x203440788090f4e) (w 0x20541fd88a90e36 0x26434582ab13ea 0x1be431540e98022 0x146c07fc36901ef)) (q (w 0x140416985c90a6a 0x3a444689390fd2 0xfec1f888a90d8e 0x4440a880f0e36) (w 0x8ca074c0990072 0x5c14a851b0d6a 0x8f208cc8c708b2 0x10b4265802106b6))) (q (q (w 0xf4426783351122 0xda41bb83cb079e 0x5c4fa86c70232 0x1a2c1f888b500ba) (w 0x3d422c88c7095a 0x1f2c42b887310f2 0x48e2a9801110da 0x146c54c83a70231)) (q (w 0x634312819a825f 0x224c265858309d6 0x133c19a872d085a 0xdbc1e583cf07f2) (w 0x27d4363812f06d2 0x1a7c454805d002e 0x1164463868b07e2 0x218c42d813907f6))))) (q (q (q (q (w 0xb9c425885d10b2 0x118c4e5412f8aa6 0xcd433f88f10996 0xda41e583cf07a2) (w 0x27d415586c70232 0x17434583f1116a 0x1bf43fc87370362 0x48c49c87f70fe2)) (q (w 0x154c008812b025e 0x46607480990072 0x174097cb9b0001 0x3d422c815d885e) (w 0x12b42d4806e82f3 0x9c40bc884f06da 0x2d447f8349030e 0x17c44fa82ab03f6))) (q (q (w 0x8b434586c30b36 0xe40088123050e 0x48e07481190132 0x196411085830495) (w 0x6405f81bf0382 0x1164463842f092e 0x1edc42c886310b6 0x48c425835d10ba)) (q (w 0xe41d980110232 0x1ffa08cc0e90132 0x2ed40df85350682 0x1b1c07f82950a36) (w 0x1a2c1f889f50556 0x1f2c4398879095a 0x22342a9801110da 0x5e649c87f88247)))) (q (q (q (w 0x1cdc224840f1461 0x17409a80b51272 0x14142678c1d079a 0xaac09c85f501c2) (w 0x27642d241358d16 0x1cdc28d85350b86 0x4d443d80b51272 0x3fe44680ff02f2)) (q (w 0x146c28f81c10e05 0x2fc29a80f706d2 0x740d085c904e2 0xb5416b8ab90b36) (w 0x140414388ff05a6 0x1b1c07f822d0d86 0x1a2c1f886590be2 0x48c4468011092e))) (q (q (w 0xe404c80e90232 0x3fe207886a81ef 0x209ac0e110e1 0x1bfc0e681fb0f82) (w 0x1fcc49e80cd0d86 0x4d4099805d1272 0x17d42f882ab0d8e 0x217409c868b07e2)) (q (w 0x1c09180f705ce 0xe404c80e90232 0x163c06b40398022 0x1b0c28088c108a6) (w 0x2663f483fd02d2 0x125c32c86fb1272 0x20544048811100e 0xe4008880b0f4e)))))))) (q (q (q (q (q (q (w 0x3de49c87fe81d3 0x124c22983db02dd 0x1fd40f287fb14ce 0x418387f70fde) (w 0x1b6c355803901ee 0x212208cc011092e 0x179a091c8570762 0x17fc20f81ed0226)) (q (w 0x2e8c21741798256 0x740d081790266 0xb5416b818702ca 0x140447f81fb0b36) (w 0x409186c3050e 0xe408c8261045a 0x17d424b86db0cb2 0x46634585f10272))) (q (q (w 0x163c0e884d50b69 0x1fcc068842f0d86 0x20f40148001060e 0x212c1ae885910c6) (w 0x1bec32c80390232 0x17c409c85f5092e 0xc9208cc0110d16 0x231405f803f05ae)) (q (w 0x5c49c87ff085e 0x215c45180f508b2 0x4e42fa812b0f96 0x15d4075860082f3) (w 0x11c43e484810aee 0x1bec020803f1532 0x27d409c869f092e 0x19941bc40eb8d16)))) (q (q (q (w 0x92c03486b50bf6 0x22d404a801701d6 0x1fec2738459118e 0x1fd43d187f10dfa) (w 0x3ae00884970fee 0x3d40f6884d0bcd 0x6340ae8132831b 0x61c0b2801d0342)) (q (w 0x7ec2cd82d505ae 0x1b0c143850111fe 0x5e449c80eb045a 0x4e42fa84970cb2) (w 0x761d9868b0be2 0x163c0ff820504c9 0x1fcc06886c3085e 0x218c42f84591272))) (q (q (w 0x74425835d10b2 0x4424b86fb0232 0x7607485110072 0x7640f680650265) (w 0x30432182d50bce 0x1ac15d81ff040a 0x418387ff046e 0x20543e5886d1092)) (q (w 0x17dc09c85f510fa 0xc1c3ff40e987f6 0x14cc56181bd085e 0x205407481750712) (w 0x5ba074c5110972 0x175c36d845308ae 0xf6c4058497002a 0x3a42888811100a))))) (q (q (q (q (w 0x444068039003a 0x1c8c1e88b8281d7 0x125c36d80950ab6 0x5d41c485290a6a) (w 0x204440684e701d6 0xe400e80e90972 0x3c405c40eb8022 0xb5c06081891482)) (q (w 0x14042cd86ff0626 0x24e43fd864f05d2 0x21143e1886910de 0x4e42fa84970cb2) (w 0x576008868b0be2 0x81406082d5170d 0x1ac28088ff03fe 0x1eec3fb822d0d86))) (q (q (w 0x125c32c884110ca 0x5ba0bcc68b0be2 0x175c533849308a6 0x5ba0c8c11307b6) (w 0x114c22b80cf04aa 0x1b0c280807105aa 0x64441f87ef018e 0xc1c0bc84e7111e)) (q (w 0x3a4288815d0002 0x1aac32c8039003a 0x1a2c4fa84970db6 0x1a4a0aec01101d6) (w 0x1c0a380231332 0xc1c0ba40238712 0x149421741f38972 0xf4415242018fee)))) (q (q (q (w 0x80427382118ab6 0x14d40de802303e6 0x5d41c485290a66 0x3ac24b86db02ba) (w 0xe400e80e90972 0x91c2ad40238022 0xb4c2e582cf0a6a 0x14042c5858f0b1a)) (q (w 0xc1c3f980d10d86 0x21643db883d0002 0x74074885b09ce 0x1b6c32c803910be) (w 0x4401184970df6 0x14a429a821081a3 0x139c36d80d10712 0x8c42d885f092e))) (q (q (w 0xe400884b901d2 0x48c40a401d803a 0x7401787e88047 0xe405287fa805f) (w 0x7640b840a5803a 0xce40cd819d014e 0x81411d84cb0cda 0x139c256816503fe)) (q (w 0x5e448280f908a6 0x44c1ed85d714ce 0x124c0178119014a 0x1aac49c80df0046) (w 0x1a2c4fa84970db6 0xe400e83f10d8e 0x26440340238022 0x202c3d388151022)))))) (q (q (w 0xbe24b86fb0cb2 0x70412588b90441 0x30405f842f037e 0x228c3ff80f508b2) (w 0x21b43e5885710f2 0x17d424b86590256 0xb043fd40998272 0x1ad412540a58c9e)) (q (w 0x11741e7803b06d2 0xcd4068c05d0766 0x1cdc0d88a850032 0x1fe43fb87a30fe2) (w 0x25434589f50256 0x24e40178099014a 0x7424b80230766 0xcc0390022))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,174),(2,1805962143481282566),(3,14698537099),(4,14161666199),(5,1121528812259508302),(6,9150643533478849101855),(7,98967590600843),(8,1117019714067316767),(9,4746653355892999837050313785360439),(10,74962256262181968128213050),(12,41210611668883502464667047817160081439),(13,58830448975883),(14,614089292142457114226613297183),(16,16617317561419300461217300369379508230),(17,41210611668887733926716393375081701407),(18,1892559),(19,16175079625),(20,1288079526508879883),(21,145657469609199644183546207444986459537431),(22,75264524642109965081100456),(23,2765619113909890048842795656366764328539922490),(24,5801326277693410377701280404725789),(25,1585329197751664719),(26,1013396787307986972),(27,11807001703885046292535),(28,614091105531186536170375356447),(30,8855491109851293827154),(33,5801326277696140563380932876623903),(35,29233489526839273614888700171184993228694682476578),(36,129207314800754),(37,9150404802557900193822),(38,1085496717980942542),(39,70730425570698803507068954),(40,120408737988662),(41,15089589791725851959306),(42,7464753747913861870062463093432397),(43,1121530463070601422),(44,16712081486),(45,1013426476873629712),(48,117578587760863920896786449),(53,2292159897099179113822144528900118),(54,1085497266796880017),(55,916183833466578105988018880562),(56,4464621025927824416824),(57,936862535235526801),(58,1504317179809054734),(59,58035302350015978734583834),(60,1342130966025822218),(61,74962293205216857603391603),(62,68457675951880885720917222854052151330),(63,3925067284006751415210772735297976618002432029),(64,8080583733674698309770),(65,123707944271896),(68,12482723894),(72,16711614645),(73,1121530463808798926),(74,15200662114420499423249),(75,12323713114717175406609),(76,2765610945138471131923913849423437484056338463),(77,1080944732324888602),(78,124258505785458),(79,1017933924792713330),(80,120409946300555),(81,62129386946608),(82,337599989572068150378776379803617251041311),(83,312047499297970129331924029042210458677167662586478598),(84,26255417252454933753500846672138485790),(85,2951834876848101343246),(86,16711647413),(87,16712081615),(88,53331615801361),(89,4362534960),(92,326701979066793750471126912718056376582150),(97,16321753051493542756696070),(98,70730240959116493882179698),(99,9150512907648506642489),(100,1085496710933258295),(101,70730646814484620961644594),(102,16174653495),(103,2292159902540341538863445581373474),(104,38884340954569406796267695812338900998),(105,6369290690027875991286394055565343),(106,93702598165047054264844328),(107,153824247165830558965059153868589258645538),(108,1116992773347090489),(109,292766414190927901),(110,1823976541990764550),(113,15089589791726120427526),(114,18777373921610779675102397038678261789),(118,11585037196439035723821),(119,337600155522743527456743788526830918819867),(121,1013412181410529296),(123,16643981366),(125,19109680920556404512522981911174570010),(126,2028481148239097785172451578339351),(127,7505387885717887552917912582316059),(129,120410080518291),(131,1085491218139840528),(132,1121528809910419486),(133,960673812940915499691307376719),(134,292766415063343133),(135,12765561280206010277919),(136,9187564030580252598417),(137,1657386792058101839),(138,4746638510286148794878871739301968),(139,1117016410699300880),(141,2066283061724846440470),(143,1085487920545398898),(144,15089702383366206349318),(147,14315123814493904920648),(148,136904701190279),(151,96768164479019),(152,157232243359766),(153,157232243359758),(154,916185044938048404438043287579),(155,75264524646616314158694552),(156,428),(157,123615579906902096089440266),(158,13892763783),(159,14697775127),(161,837756952133451792),(163,1794195),(164,1117016414861123641),(166,594269254159224484082668666898),(168,8855491060922825105507),(170,3724613747799689189566023328769629919654436891),(172,14094114963),(173,11806208973589176360985),(175,2776769484514664250376527209779171211555962911),(177,901329760518984575620118863948),(180,5030592236878516465516953960194106),(182,63779392602162),(183,61146942257474661218891842470466420808),(184,15089792469102850465814),(185,124804368777350),(187,14905419600110310195234),(188,38219483505841432139273648503186219039),(189,95117554827398),(190,30226576990133590396829724),(191,75264524664630714949877933),(193,199018785882147),(194,435578046327251259143184955956175504089094),(198,4421711386238358975924283461820422),(199,614090802119094960405026111518),(200,911230258850787000569763209295),(201,15168348274),(202,1787984033285242952),(203,127008761045127),(204,1824012830304206920),(205,1747451636638908488),(206,1837523629186318408),(207,132504909906065),(209,1612345298024603689),(210,1769969634775760968),(213,15772434605),(217,35738087718941),(218,1751918947952836614),(219,481935193277063238),(220,4746623647146921537925904060579895),(221,1769933346462318598),(225,1193230081073897613502191620003070664092303370),(226,819754099772031030),(228,1062978719373975691),(229,1085496716705767610),(230,1053944578930204810),(231,1288059732078215175),(236,14351814606019314769930),(239,98967926169768),(240,136905372819570),(241,14698078355),(242,8855446074959027961910),(243,1121528813870252205),(244,16175079636),(245,371),(246,14351832620417824284678),(247,132506588029042),(250,4021867640762111950892),(251,409860005374976025),(261,277328793864097631546246447120),(262,71032915284509902316421174),(268,8265123242997524987979),(269,1085494517749325969),(270,1825612476385536330874805383479311),(271,36574212409954727766007896),(272,136123747942639491146247041674447245361158),(274,4868357695575536308215592518082608),(276,71952335094392443547660377490425331735),(277,132506252378321),(282,17780452833154253255857309269266481170),(283,247611886540355916106073128991),(284,187),(285,13355924648407215857675),(286,36271464338120168576712728),(291,15053052125886106181711),(293,23575307942155871548686342),(296,4868318102952823195203302232154137),(300,2039922),(301,1657439569421631592),(303,103915124400186),(306,32040223802813787805122575),(310,981886975428763675),(311,62128917250121),(312,579392512634829883031310237751),(313,136904768413877),(314,4594454426482128090202614201080816715860148258),(315,1121530463137849554),(317,981886983817388059),(324,837755852621824016),(326,112441907680863969713070105),(330,58830449360938),(331,7464543298711831151550780046180406),(333,136904768413849),(334,8855301948774091194429),(336,16711852201),(341,3449203),(342,517972787999858726),(347,62126769504273),(349,6368961373795884011951493940174897),(350,19109802622441666067871925993744883738),(351,1121520564512931954),(352,39881586497192807100286871427202080799),(353,136904701190297),(354,7600878292668978028559),(355,21925134060230659347520827065118335169569914830854),(356,23575640055607891937320966),(357,594277112176858300195380060191),(358,1121528264315805900),(359,123616834470152191827386402),(360,1121528264046854258),(368,247606446115881701997610811420),(370,247603725516224686323537100806),(371,8634112177563386011744),(373,9150512881256066441231),(374,47756739275831659442077726),(376,104576326593708772664172570),(377,7084400999203316408384),(380,1013393482733314071),(382,53174150426113624603456307681909006351),(383,15503794326),(384,39187862002565851698234421603996778570503388545030),(386,53331616178190),(388,7627097208897392872371151748735037),(389,8043645209524696244251),(391,296757130960411705244610188353828473462815),(394,65892287042749350055206967),(395,175926222979120),(396,34457817327232103433191430),(397,33801217360022313011377338762068873468206637219874),(398,13893157015),(399,247613398103517349159771635746),(400,16712007737),(401,50583642038298),(402,32038157726939636452900870),(403,20106601917395091343323788918999212055),(406,9150670557277851328681),(413,1468216364308684806),(426,891425031574052344718489354278),(427,886437612163876186140134916160),(430,8265123232001669980187),(432,52178486666293329288804682820804288534),(434,51509653890049997393332488773183012898),(435,104575662479396922064060431),(438,916146359274931756155043266610),(441,14698496147),(442,4036905872940675771275072670609112505864413210),(445,12175328519691929477130),(447,2454419179369517986245579702026271),(448,12765628834200420999194),(454,7018293133813522750213142809591839),(459,792354471594082637732783857722),(463,1013412181007876112),(464,1639371844329496620),(466,269902968788146322503121567778),(469,1103501769634365555),(471,1013412174632255504),(474,16376045725),(476,1504246261309063238),(477,53171574250566331846787305714336481286),(478,1504246261309063182),(480,72543850716144316696420368),(482,18777373889419200718949147717979742242),(484,927827844632526872),(492,4868357723079779336619114633617434),(500,6510313552),(502,864793387063525432),(504,3408064),(505,15772377202),(509,432),(510,9150449853955188408377),(511,132505379938449),(512,8855419053355559501905),(513,8855301933380122640414),(514,1080987069696835665),(516,72846340929954487597588656),(518,1058459725644046478),(523,1522266157712302098),(527,8855419042361449373723),(531,14161174642),(533,981901281160478835),(535,517946396431958042),(539,113652751966364216383176756),(552,1116980129030930460),(556,50031738740750),(562,1121528813870227632),(568,1558295504352788506),(574,120410079911963),(575,129207784661197),(580,1013396231512383511),(582,13490135175),(585,1585333595798102089),(587,413),(588,1017928976990388338),(592,13208413748962376736809),(600,194621209395299),(603,15705358563),(604,15436898419),(605,15705333875),(615,132505379938511),(618,792375319292005981896594251817),(622,579425458704447166655320440862),(623,8892389113149185663090),(628,13577312604388663763017),(632,10067533938),(640,1441218405574606903),(642,14698586266),(643,9187559539075454533801),(646,9150670557827942711496),(647,1085496717980680366),(662,16175161405),(669,1751932143837470730),(671,72846488553454371031695569),(685,1657386792527921232),(686,136905372590272),(687,1657386792527724592),(688,1657386792259289136),(690,2080555022),(692,8043600154838469697559),(696,1504253408134668358),(707,74962256118053584034201630),(708,777474102996887604790609461278),(714,132506923376816),(715,16712114290),(716,8855364983771751915550),(717,2398342472750273388566),(718,16443416690),(719,12147990642),(727,1693419988130267192),(732,1121530463808970936),(735,4169432579004432842800),(745,544997684231733304),(746,12765628834750780792858),(747,62128917250127),(748,7084369466306188484638),(749,128657961640050),(752,1116976274834137143),(755,14315123789751604543522),(756,9150422813657874776121),(759,15089887040847405711394),(760,3449143),(762,3514655),(763,3547451),(769,104576031409769848825667615),(770,120410617798861),(771,67707889516604968001536096),(772,134156593750204),(775,10552519497145680912398),(778,8855301932278463569979),(779,1228871),(780,14499591230488700059682),(782,14794739135668052885538),(784,3187043),(790,8338874179505261527154),(791,886437612163849164542370693178),(796,9150670557278186627245),(797,3187015),(800,4362567728),(801,4362567736),(802,4464621021529241034769),(803,3547447),(805,32989308665882),(806,9150449851754554531870),(807,9150666030035837517881),(816,616564261504849560192244039702),(821,3285353),(822,1630361895557636173),(829,2039989),(830,9150666047629634240600),(831,66526963794000),(833,1860030631870980113),(834,1085462078800461854),(835,3514703),(836,9150296712870456139806),(837,420),(839,3187027),(841,1080944184179867760),(843,159),(844,65894058092349051997651008),(846,30790016974870),(847,3514715),(848,1058470170803470504),(856,1085491219147350155),(858,50032745373715),(861,8855365002463449587776),(863,1013409982387240976),(864,15101173963),(865,66524816007216),(867,3416427),(868,8855274878243026100282),(870,96723216208178772049739824),(883,3416435),(886,30226244894692669781499910),(894,8043618185727237677083),(895,11437499272096421175334),(898,1085496718316134569),(899,8634058098081557733406),(901,63779392733266),(902,416),(904,70730204092622452745166912),(905,702645112874147868),(906,116562125750422),(909,8634112156672665083962),(911,15638012054),(923,8634112154473641828406),(928,15839436914),(929,136355281272947),(933,119860996128883),(941,117108525703282),(945,1053962173465305238),(961,16175161532),(973,1035951619621830684),(975,1035951616198672408),(978,819735405792378934),(980,837749804301860922),(984,14295728242),(986,981864992377716826),(988,120410818969754),(990,1035951619890266136),(994,1441187618846343197),(995,424),(996,32438948806682),(999,614091105900292572029103235270),(1000,1121528813870399654),(1004,1072108970797933207916078424086),(1007,16711852216),(1010,2250768520160596975641),(1011,16643981342),(1022,1013395688333213712),(1033,8633940996796946661425),(1043,136905372786802),(1051,9187564043223227007144),(1059,1630431714076123171),(1085,2080587798),(1088,127008224387187),(1090,1121525515335155826),(1092,119860660609139),(1093,12322934001327489499206),(1095,196819561537571),(1096,6510280784),(1097,517972787932479526),(1098,129207784546474),(1101,1288061931101593622),(1102,14697947250),(1104,1288079525166702614),(1107,14698102898),(1109,1288059732078313497),(1114,53332421484570),(1115,32989308600346),(1117,43432789852177),(1118,8486484160886587252763),(1119,130306826453197),(1120,931005871798895159290219675704),(1121,100957333674368742474727496),(1122,517946946456313882),(1123,50031738740758),(1125,1013424829016227954),(1126,136905305669845),(1131,1585320401255915597),(1132,69521278363136448215449715),(1133,7600896314770914394139),(1136,116562259992721),(1138,3547423),(1141,14295416946),(1143,12684107832),(1144,66526963761232),(1146,517973337956999210),(1148,12322934001327489499150),(1149,70730646787462470421659686),(1150,369),(1151,11437526296992653131814),(1153,72846340956976084891861126),(1154,108203325485551235583762470),(1157,132506923630800),(1158,579425458704555253046377447483),(1160,16174686377),(1161,13577312604388730871887),(1163,3481935),(1164,8855446074959296397370),(1166,3416379),(1167,12684107824),(1168,123707273224246),(1170,1008886590141939808),(1172,8634112159971199967296),(1173,120410416455834),(1175,16710967353),(1178,12323713194431768420369),(1180,183),(1181,856725237389638869256136818714),(1182,9150593972441799458873),(1194,136905372737720),(1195,114363102470286),(1199,1080959577744744497),(1207,8486340029205837258813),(1210,13208413754460270542886),(1213,837768498281513018),(1214,8633787858466026315806),(1217,810742502202261534),(1220,10551974509357457203214),(1221,193),(1223,8486340030308973068315),(1224,16712040629),(1226,864790096045736000),(1229,1121530463741853896),(1233,9150639008432972570679),(1236,1117025214175502509),(1239,72846488503903778604712080),(1241,132506923581610),(1242,129207784300717),(1246,1998909),(1248,16376537323),(1249,8264979100320718872634),(1251,132506923630768),(1255,12322906976431257542726),(1257,1540213),(1260,1933493),(1261,11585073225236054728730),(1263,1540205),(1268,16175079631),(1269,16711852220),(1270,2028466290842674116885172300431366),(1274,3449191),(1276,129207314391179),(1277,116562125750471),(1278,13577348635934797389872),(1280,15772237997),(1284,6973707016264723087498),(1286,12064621012759039246370),(1291,129207314784410),(1292,1058466322915647686),(1293,16712106153),(1298,9150670554528199868616),(1300,127007620407462),(1301,1999021),(1304,7505387856700126030729720984199195),(1306,1121528812528042168),(1307,1121528813870252208),(1311,136904701657289),(1312,1288072926217846801),(1317,129207784562893),(1318,1121523315976298665),(1320,1622039),(1321,1843281),(1323,289712427268387664956875931682),(1324,30225285546889652440727562),(1327,126457931743432),(1328,1058466322915647630),(1329,1288061931101593614),(1331,1585329197751697487),(1337,136905372786901),(1346,13208413754460270772294),(1347,136904701657257),(1356,12765561280205473407007),(1357,128108541395150),(1359,120410281820299),(1364,11584848044704326213661),(1367,15772262588),(1368,8855364996965891448886),(1370,134156526633164),(1372,66526359593016),(1374,6715317436811363737627),(1376,7084198304778652606528),(1377,14698496027),(1384,129207314800794),(1389,1666466560019808338),(1393,1765440743427858438),(1394,1228883),(1395,12765628834200420605963),(1404,136905037021384),(1405,1121528264047296712),(1411,94904698711896048877920306),(1412,111838108835827811588194388),(1413,124806650757288),(1414,98967590600871),(1419,132506655146185),(1423,1085496717980950733),(1428,1666466566462398514),(1431,12885426230),(1437,15772000413),(1441,1116979029519302672),(1443,1121528264315732168),(1447,247604330274300416515931127814),(1448,916146357061322467309896744990),(1449,11437499272096421175318),(1451,98967590625448),(1452,927840490828922958),(1453,16174915772),(1457,1008905284121591904),(1471,1058470171944280203),(1478,299611716231621605807499042822),(1482,436884902009831455),(1491,112443752355270242096021554),(1497,13872496542763753201720),(1504,1121528264315805896),(1506,132506923434160),(1512,1121528264047468751),(1513,9150404801458388541468),(1518,1008892638462214160),(1520,16711590041),(1522,136905372786872),(1536,1080962878159519856),(1541,9150422813660022513722),(1548,581655),(1551,1035914235689615384),(1557,203417369329699),(1562,7084401006901038776476),(1563,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10bc09981c10495 0x30405f8271031a 0x81403882d502ca 0x140447f826b03fe) (w 0x6411686c3050e 0xbc04c80a5012a 0x196401183b31272 0x17c409c85f5092e)) (q (w 0x4401c801d0d16 0x6d4208819a8033 0x180c19b866d0d6a 0x20f402782190476) (w 0x217442581390d3e 0xada011c8590f6e 0x40688307127a 0x241419a801f0046))) (q (q (w 0x216c42f8a8508b2 0x217440487b710c6 0x64173884b06ba 0xfc4363868b13ea) (w 0x660088039003a 0x114c0ff807f02f9 0x19b436185010942 0x543f489190926)) (q (w 0x2044406871b100a 0x202c3d38815101e 0x27d424b86ab0cb2 0x4ec35340158d16) (w 0x43411d866d091e 0x1ffc2568a67086a 0x21e443e88490cfa 0x125c35587cb10e6)))) (q (q (q (w 0x30416b80b88047 0x166c32184a10476 0x21d432787fb095a 0x1a2c4fa884510de) (w 0xbe00883f10d8e 0x7fc102801f014d 0x28c542823b0cda 0x241424983db14ce)) (q (w 0x1fe43f787f50e6e 0x223c36384970d56 0x13e34589f509ce 0x2d413884ad00dd) (w 0xa1c135807180e2 0x5e4273804f045a 0x24e400a8023005e 0x1a2c15589f50be2))) (q (q (w 0xe400e83f10d8e 0x5600c84610022 0x7fc1278a0d0675 0x14044608457003e) (w 0x18bc48284a10d86 0x1c6c3f483fd02d2 0x20544078811101a 0x1bec32c880b0f4e)) (q (w 0x8e34589f5092e 0x103c23a837d1569 0x8b42bd857f0b16 0x21cc43c87ff095a) (w 0x11a017c68b0556 0x1fdc11686c3050e 0x196443788650f76 0x11e34585f1092e))))) (q (q (q (q (w 0x1a4c2cd80b50279 0x1c0a3864f0ff6 0x115c33686ec809f 0x2384448867f085a) (w 0x203fc3b307a2 0xcd400f807f00e6 0x1c8439b8905150a 0xfc436387f90fea)) (q (w 0x27d40238497012a 0x166a039c0110d16 0x1cc116828700e2 0xbc023804f09ce) (w 0x541d989390046 0x7434582ab13ea 0x5600c80110072 0x4d45428c1910f5))) (q (q (w 0x2024431885b10be 0x6400a82e710ba 0xfc44fa82ab0d8e 0x4401c801d0d16) (w 0xbac03a8848802b 0x1df40a989e90952 0xda409c80db0d0e 0x15044d98529037a)) (q (w 0xe8414a40198972 0x1bdc5d382af0a3a 0xb5416b85ef0dae 0x215a00ec68b0556) (w 0x8d407080f508f2 0x15ec2078231044e 0xaac3e5886d0e16 0x76c28e40238d16)))) (q (q (q (w 0x684156402f837e 0x2cc00e81a90073 0x362027c4ad0c86 0x13c49c80d3029e) (w 0xfec1f885f70d8e 0x542a9801910f2 0x4443987cb10da 0x294c2af4019902a)) (q (w 0xb4c18885c90a6a 0x190415d80f680e3 0x1b6c40a886d00e2 0x14441fd85f7092e) (w 0xadc3e2811680e3 0x125c32c881500e2 0x5c02080dc80e3 0xabc43d8133052a))) (q (q (w 0x1bdc5d382310562 0xb5416b85ef02ee 0x1a2c15581390bea 0xda456188568083) (w 0x10ec11a8a31021e 0x2e9c14682310aea 0xb3c0ab86f70eba 0x8c103824d0e72)) (q (w 0x21b40d180410c82 0x1a7c24b86590f96 0x1a2c15589f50272 0x8140204023895a) (w 0x12b401186430166 0xfc4363807110f2 0x21cc40a801910fa 0x54008886d0f96)))))) (q (q (q (q (q (w 0x125c32c83968033 0x2f1403d853e8047 0x190445b81fb01c2 0xb4c4d981bd0a82) (w 0x12e428780230f06 0x4ca011c0150022 0x2dc0c280dd00be 0x179c10580610176)) (q (w 0xbe45a9406182ee 0x8e011801880e3 0x183c07087b903d1 0x1ce0a780631482) (w 0x1c8c03989e91009 0x1d609c85f502ae 0x1f6446d86b10399 0xbe4455820b1176))) (q (q (w 0xb7418387e90942 0xfec2a9812b0ece 0x1a2c4fa81390bea 0x75c3a387a71016) (w 0x1a7203fc5e90166 0x128417c82e1048a 0x1fc08e83070fd2 0x202c34589f51352)) (q (w 0x75c38d880d0f4e 0xb4c03a85e90166 0x24e41fe40758002 0x5400c80750c86) (w 0x1d1203ac0110046 0x27a43b6407f860e 0x53c0ab871900e6 0x4e42fa807f00e7)))) (q (q (q (w 0x5414382930002 0xe203fc2d905a6 0x1dcc39d806109da 0xe63bb87750ec2) (w 0xe404cc3071241 0x125c32c855300e2 0x1a2c2f881390bea 0x4e42fa80730166)) (q (w 0xb5416b807f0002 0x6400a82d305b2 0x8e03a80110046 0x5da01cc30717a5) (w 0x8c406e83070fea 0x59c0e8803f002e 0x36c44d8a631552 0x17dc09c85f50072))) (q (q (w 0x1404320800107f6 0xa4414784970cb2 0x26400a40398c86 0x8c28080390002) (w 0x6424b865900ea 0x15840ee83a48047 0xa3c148831113fa 0x274c460403989ce)) (q (w 0x1d6169803900e7 0x202c24b86fb0db6 0x6401188110f4e 0x1fe2888011101a) (w 0x19042f48207073d 0x14e45a740998c86 0xa3c148831113fa 0x202c24b86db050e))))) (q (q (q (q (w 0x7c03980990f4e 0x203c38d89050c5e 0x204404c82d300fe 0x8c00c8015101a) (w 0x1a2c4fa84970df6 0xe43aa40738022 0xa4c3ac87530e7e 0x1d843b9803880ff)) (q (w 0x1fc3cd814f053a 0x54c39840398a22 0x21bc3ba82b700ff 0x1d642768060814b) (w 0x2ecc2d787c310d2 0x196405285c70b16 0x4e42fa84970df6 0xb5c16a82d905a6))) (q (q (w 0xadc3fe40a58166 0x294053c14f053a 0x125c36d82d90072 0x36c1328a628073) (w 0x96a052c1390bea 0x54c38940b78a6a 0x81c0ff8717014a 0xa4c14787590ea6)) (q (w 0x81c3fe40bb8522 0x8c419240d18ef2 0x59c0e8803f002e 0x36c44d8a631552) (w 0xfec2fb81390bea 0x34c0a780d081a7 0xe432186410176 0x4401180190a22)))) (q (q (q (w 0x2b8a01cc073002a 0x186454280bb803e 0x1dcc256890501b3 0xa744b787770ec2) (w 0xa44143868b13ea 0xb641498083029e 0x132a06fc2d705aa 0x241425686190176)) (q (w 0x1d843b984e7040a 0x2ee14e896f0eee 0x54c39a820300c1 0x1863e188690eb2) (w 0x162c25480b70b95 0xadc03f84e71766 0x196403880bb00c2 0x17d424b86fb0db6))) (q (q (w 0x1a2c4fa85f10272 0xb5c16a82d905a6 0x37c05380df0166 0xbc06c406185b2) (w 0x1cfc3aa84ad120a 0x1c63ab87590ea6 0x8d40c3890510c9 0x8c400081f9029a)) (q (w 0x34c0b381bd00ba 0x39c06d8a631552 0x4e42fa812b01a2 0xfec2fb868b13ea) (w 0x7ec3218291051e 0xa44038814f0c82 0x1904280828f0526 0x1cc01c80610c86))))))) (q (q (q (q (q (q (w 0x19640118019002a 0x1b1c34589f5092e 0xbca00ac01107e2 0x39c03d8769041e) (w 0xb4c45b80e10616 0x26cc31c81bd0f06 0x5440084b90a1e 0x11ec18540198022)) (q (w 0x89c11a402381c2 0xe643d864b0116 0xc2c01180ff08f1 0x274c065406181c2) (w 0x208c41088f5055e 0x200416989df05a6 0x1c600a80190022 0x1a2c15580611001))) (q (q (w 0x1da030c3f10d8e 0x1c403080739272 0x4400c89291046 0x116440d4019802a) (w 0x1c61e68a1900ba 0x23c42ad83a71719 0x7c03883d10cfe 0x207c1ab84cd066a)) (q (w 0x2084414882509ce 0x1a2c4fa84970db6 0xc2a00fc819103a 0x65203bc0e115a2) (w 0x206c31a8a990902 0xf2c530820906d2 0x68403b813300ba 0xf94038833512ea)))) (q (q (q (w 0x156c0eb83d107c2 0x200440f84e913fa 0xbc43e4407b89ce 0xe240de881b0616) (w 0x2004294852b06d2 0x1ca03fc1390d3e 0x1fc29a807b00ee 0x20740c88819003e)) (q (w 0x20a441288010972 0x125c36d86ab1042 0x27d409c869f0bea 0x144400880190d16) (w 0xbe43f54073802a 0x43928157060e 0x17d443d8133010a 0x2b0440c40778272))) (q (q (w 0x8c3b4838902a6 0x156c03b830b01ce 0x2094273880113fa 0x125c36d88211052) (w 0x5403980110032 0x170c21e87428047 0x1ce070830b08f2 0xb4c45b81bd0a55)) (q (w 0x8c29a807313be 0x4400a88010972 0x23d40fd812e8047 0x68c2d7407393fa) (w 0x170c169858b0072 0x17403985350b92 0x13340c380610266 0x27d401189291046))))) (q (q (q (q (w 0x139c36d86fb0bea 0x209424b81390d16 0x200440f87ab0032 0x4400a88211052) (w 0x196401b8088802b 0xa246054019892e 0x6420f821f012a 0x203440a880b04f6)) (q (w 0xcb426f4019892e 0x107c03a80988047 0x167c59d897b0046 0x9ec28880191012) (w 0x203440a87a71016 0x6624b86fb0db6 0x201c402893901dd 0x243b14023893a))) (q (q (w 0x2d6c3d884990666 0x24e43f4850105a6 0x196440a80150046 0x2600884b7092e) (w 0x8e1ed815514cd 0x1404460824f01ad 0x24e43f483fd0d86 0x2420f821f08a6)) (q (w 0x203440a87a71016 0x125c37d8659100e 0x2600880150032 0xb4c2e483090b8d) (w 0x7bc20f80990033 0x1b6c37d80091012 0x4440a880d092e 0x24e437e4009802a)))) (q (q (q (w 0x6340c488fe80e7 0x75c16a82b10182 0x1b0c14385010b36 0x125c32c80f50f66) (w 0x213c039868b0be2 0x4400480f510ae 0x1ce00a88a68013 0x1ca03ac4cf0799)) (q (w 0x1d1a004c00901c2 0x240c22740738296 0x2d6c199848d0e3e 0x7ec169874711d6) (w 0x1fa43618501017a 0x125c32c8001060e 0x295a03bc87b016a 0x230410281ff049e))) (q (q (w 0xff436183ed0ba6 0x1dc40889390fd2 0x2400a84970df6 0x203440a87a71016) (w 0x81c2df40778022 0x255c199407b87ca 0x1bdc21b407f91c2 0xcfc51240858bde)) (q (w 0x64c26787cf0113 0x1504036408b896e 0x212400082eb06ea 0x1d6c09c869f08b2) (w 0x154c42b81f70eba 0x4343be848910c6 0x26649c887b0ffe 0x26403a84cf0111)))))) (q (q (q (q (q (w 0x1df43ad845900ba 0x215c0fb875d021a 0x88203ac9390ffe 0x8dc032820503fe) (w 0x17c0ec82288113 0x26643d83fb056e 0x1d7403a887d1686 0x4340fb86c70efa)) (q (w 0x24e43ff83f108b2 0x4443687cb10ae 0x1d603b8009002a 0x216c3aa81570e61) (w 0x2de1af850c814f 0xc34162859d00d9 0x4ac2a080371382 0xccc38f8408806f))) (q (q (w 0xb4c5ad844f0177 0x1964361850103f6 0x2ea065c49d092e 0xb4c5ad844f03d2) (w 0x1964361850103f6 0xe043f740bb892e 0x2ec068c7f10ff2 0x12dc0c9862d081e)) (q (w 0x125c32c84f1006e 0x17d409980b50d3e 0x5449c887b0272 0x23ac19940378022) (w 0x22c22781cb067e 0x17e02f83ba8117 0x2de2a080b71215 0x21ec05a808b006d)))) (q (q (q (w 0x1fea01bc0150022 0x1f0c4348853064e 0x1fdc1bf884e8177 0x2ec0c881130f76) (w 0x36624b86db0d56 0x2cc22984570789 0x1ebc10f88b50c86 0x210441d80c7107e)) (q (w 0x31e43d80d9108a 0x3663fd83c110bd 0x29a06fc2fd0fe5 0x1b6c52080d90032) (w 0x2f409c85f50df6 0x125c32c850110f6 0x211400c884081b3 0x196406f850101b2))) (q (q (w 0x4cc24b86fb0db6 0xc3a00cc1390bea 0x1a7c05d860307b6 0x2b9c11040bb8272) (w 0x20ec41f87af040a 0x14040eb80bb108a 0x18b420780d10d86 0x1a7c24b865909e2)) (q (w 0x17d40998017016a 0x144425b887b0272 0x4449c8019018e 0x1dc03a8037002a) (w 0x232c25440198012 0xec02f824a8177 0x1fec04d8693017e 0x5c1d987c310d2))))) (q (q (q (q (w 0x1034475807e80bf 0x27203fc0b50e62 0x1fc54284ab1496 0xcd419f805f012a) (w 0x125c32c844f027a 0x4cc02e868b13ea 0x21ec05a81390bea 0x2d409e805e80ff)) (q (w 0x2f460f877480bf 0x26e3fb8731021a 0x1a401d8ae70f69 0x109c35b85fb0962) (w 0x112c0cc81a5081e 0x12f410f845308ae 0xcd41cd809b150a 0x4f43b1844f0666))) (q (q (w 0x27d409c869f0766 0x25405a80170d16 0x12dc0c9805f092e 0x1d401b801500fe) (w 0x196443d801900ee 0x4e42fa8133092e 0xee00480111272 0x1fdc05e8099014d)) (q (w 0x4cc43d88650f76 0x1fca034c1390bea 0xfc3e4407f8176 0x2fc04c82670496) (w 0x25d454284bd00fe 0x2d41d9844f066a 0x17c273888f002e 0x196409c85f50266)))) (q (q (q (w 0x1a2c4fa887b092e 0x125c32c805f00d2 0x4e42fa813310f6 0xdc00c89390076) (w 0x1dc00480150022 0x4fc43d401980ea 0x2600c8009002a 0x87200cc06d0001)) (q (w 0xde34e8565011e 0x1eac40c837f165d 0x2d4045403b903e 0x20a440d803b118e) (w 0x4400a80091002 0x1c400c86988077 0x20743a0822b016e 0x5409585410076))) (q (q (w 0x6600480111002 0xc1c3f5804305f1 0x231c09c80010bea 0x10e40d88011032) (w 0x12c41918621024d 0x64410f801f08ae 0x20a4400881f002a 0x1444185881b1042)) (q (w 0x125c36d86ab104a 0x2440e80110032 0x2d405d80428033 0x64400881b118e) (w 0x76200cc009002a 0x66c3f5840f15ce 0x115c22989390932 0x22d401d8825043e)))))))) (q (q (q (q (q (q (q (w 0x20a440f87ab002a 0x208c25b830b1042 0x1a7c400881b118e 0x4400480190272) (w 0x1940468318803f 0x1eac40c893b0baa 0x116400b88230616 0x1a7c400881b118e)) (q (w 0x7c40e85db0272 0x2600480150032 0x66004801507e5 0x240008307013d) (w 0x4400c84b7002a 0xca41d1816e8013 0x7ec2968640802b 0x2427b8019938e))) (q (q (w 0xee5398332803f 0x2c340bf829b02c1 0x11942a581ad1322 0x13dc0958a3f0076) (w 0x7c25d80090fa2 0x84c139802c8087 0x79c51b821b106e 0x29cc1ff402d89ee)) (q (w 0x7c25d8043005a 0x7e00488270012 0x16ec13f88ef0b8d 0x6ac5ab402d8012) (w 0x1d2c2a384d30a56 0xb42d185a10666 0xb600484ff09fa 0x9fc32182d3155d)))) (q (q (q (w 0x16842de88810666 0xb6004802d0b6e 0x1c843f786830db5 0xf644294043852e) (w 0x6dc394405f883e 0x158410388130e56 0xcd4036c4970db6 0x16ec2d084e50e96)) (q (w 0x88402140718012 0x2ac0328067060e 0x1cbc38e837101ea 0x204c391872b0e52) (w 0x1ec4af820503fe 0x1394038827f0b7e 0x1ca2021c05f0012 0x1a1c409872b139e))) (q (q (w 0xcd409c80b3056e 0x16dc2d0827f0e96 0x45402f80430b7a 0x7c202812b005a) (w 0x21a407d402d8012 0x100420f88450f86 0x7dc1e4876c8087 0xf6c402805f821a)) (q (w 0x2ac2021c4010086 0x7c01680431272 0x116400b80888087 0x24e4038c7f300d6) (w 0x216441e884b10be 0x7c02188090f6e 0x300459d82c08087 0x2f84161829d0622))))) (q (q (q (q (w 0x9443ac88c5046e 0x20443e188690ff6 0x1d6004841f108a 0x55409880bd00e5) (w 0xfa42fa86871386 0x201c3f489190272 0x123a039c80b0f4e 0x4b403bc6a7060a)) (q (w 0xfa4035813b086a 0x3d43d9884d1122 0x1ee13686fd01e2 0x1fe44ec81c716ad) (w 0x30ac30181f90112 0x113c29a840f09ae 0x2d40fd855b0896 0x1a7c155805d00ce))) (q (q (w 0x116446380a30db6 0x139424b81390d16 0x23f4089405d89fe 0x15a202ec05d00ff) (w 0x434035876f0296 0x1fc02e87b30fe2 0x1ca02ec93900e6 0x21c1d540739272)) (q (w 0x8405a80c30896 0x19c2078c2b0112 0x2d4099844b00ca 0x224443d85f50556) (w 0x1ec03f81390d16 0x1684199839b00e6 0x1d4440805d0b6e 0x2401680431272)))) (q (q (q (w 0x17c3f74021803e 0x24e4010883b100a 0x1c44254021805a 0x20243db8859107a) (w 0xb4010830c805b 0x7c49c812b00ea 0x861028316803f 0x82016c6c91009)) (q (w 0x19c0e740218506 0x2400f82588087 0x75429d86d080bb 0x235c014851b02c6) (w 0x1aac2fa82950d8e 0x125c09c837107e2 0x17e402871b101e 0x13c0d1801d0071))) (q (q (w 0xfc425689f50d8e 0x20fc3d788430d16 0x7600485a71082 0x132033c4ad0081) (w 0xd4446c40718972 0x2f4225823d119a 0x299c21a887b016a 0x1fa448c802311ae)) (q (w 0x1e9c40388051022 0x125c35585a71016 0x1ce09c86870bea 0xb5416b84d502bd) (w 0x1fec1658237085e 0x125c32c87c310d2 0x1d6004868b0be2 0x30ac043835113d9)))))) (q (q (q (q (q (w 0x103c21588d90772 0x2334227844b066a 0x120403a83db00fe 0x4e434f868706ce) (w 0x3d4038868b0556 0x116400b80b50012 0xfc1724075918e 0x10bc05f82d505ae)) (q (w 0x1ebc3f7802113b6 0x5c03a883f108a 0x1964463845901ea 0x1c41fd85f7092e) (w 0x22403d813280eb 0x20ec3f888530086 0x17d43d9884d0802 0x1cc03a807b8272))) (q (q (w 0x24e402e800900e2 0x201a038c00904b2 0x3f202fc55300be 0x2e9c03c84bd0216) (w 0xb5416b86f70c62 0x2fc09d81d901ba 0xd9c116842f13b6 0x741c68029108e)) (q (w 0x231c22c80b5002e 0x1a7c2fa85a701ea 0x17dc34582ab0272 0x241f886c707f6) (w 0x24a00ec05f0aa6 0xdb42bf858b081e 0x1fc4428822d095a 0xaac02f801d109e)))) (q (q (q (w 0x22200ec0090d16 0x276c16b82c700fe 0x4e434f838d108e 0x2d407a83fb0bee) (w 0xa622c88c7002e 0x210c010806713b5 0x20fc42287af0fde 0x169c07a80291082)) (q (w 0xfec2fb84970cb2 0x1b1c00e807300f6 0x24e402e800907e2 0x12dc15f401d80e2) (w 0x1740048071003a 0x2f743b8401d9272 0x181c22c810d00c6 0x202441e884b0fe6))) (q (q (w 0x760958939003a 0x2b42e4854f16b1 0x1760828a9e8053 0xea01bc03710f5) (w 0x1f4458b81f108ca 0x13dc18680190976 0x2a6a00cc0090256 0xcca01dc5bd146a)) (q (w 0xb4c4f583ff0222 0x67c01d827f0c86 0x1c8c000803b8426 0x26ba02fc8050162) (w 0xc6a031c54108fe 0x19e256804f005e 0x8dc0fd80630e66 0x1c84398872f0e3a))))) (q (q (q (q (w 0x27d425c85530162 0xec02c868b0556 0x1b1c02f80010b4e 0x7449c801907e2) (w 0x9d432040198012 0x198201dc4970db6 0x111c05a8187081e 0x13f41a282ff09c2)) (q (w 0x286c12f8c3480bf 0x16844f585490b76 0x2822031c33315f2 0x285c55781c906e6) (w 0x17c03185470706 0x18a038c4ab0976 0xe143d4406388fe 0x1ce23c847b084a))) (q (q (w 0x189c111828101a9 0x2fc0ec81bb0bce 0x384099887b00ca 0x28fc0318b4700e6) (w 0xec0ff8071032e 0x17c400080210086 0x4e434586590bea 0x1fa4408802d092e)) (q (w 0x169c40587a7100a 0x4ac00e80191272 0x30d201dc009098a 0x110c2a485bb024a) (w 0x16844f585050836 0x28fc038c33315f2 0x4a4585407388fe 0x2cec0f1807582e6)))) (q (q (q (w 0x34c3b2820d13f2 0x1e633d84bb0a22 0xb4c17a8abd0071 0x7145a3854f0b92) (w 0x1cc5268a3f0ff2 0x814000867b00f2 0x1fd43d187fb00fa 0x125c26285a70fde)) (q (w 0x103c13b40398012 0x12ac2bd857f0b16 0x1de402e869280f3 0x484099405d828e) (w 0x4e42fa80430112 0xc20b8c2a80f7 0x1a8c353807b0d1e 0x175c5338435091e))) (q (q (w 0x2d1c1cd805d00fe 0x1aac2308197147e 0x8b403c810d092e 0xe000868b0556) (w 0x2d645a382f50051 0xed2014ca4d147e 0x1db400080290b46 0x8b403c80730006)) (q (w 0x1a2c1558039021a 0x7400c89390076 0x131c58440038012 0x7d42b886951226) (w 0xb5416b817d059e 0x162c32180b30f8a 0x141c50d835104fe 0x26d423f81c50666))))))) (q (q (q (q (q (q (w 0x196425c84610a22 0xaac09c86870db6 0x1e8c3fa87f70d16 0x1fec533867b119a) (w 0x2b6a014c4970d56 0x297c01cc99b081e 0x8f402981708077 0x8ec01d8351033a)) (q (w 0xa43fc87370cda 0x1fec5338001086a 0x1fd43f487a303ca 0x125c35585a70fde) (w 0xda014c68b0556 0x2cc3a380e5017a 0x141c13f82a30c86 0x26d423f835112f6))) (q (q (w 0x1e9c405846100c6 0x1aac4088a670cf6 0x22aa01bc009092e 0x6740be823d01c6) (w 0x1c6c336803b06a2 0x421a8037101e 0x2464408804314ce 0x169c40587a7100a)) (q (w 0x17d424b86ab08c2 0xa434582ab0272 0xc25c83f10d8e 0x2400e89390032) (w 0xd841a38a50806f 0x21a40a382370d26 0xfec2fb868b0be2 0x10d4182817c8077)))) (q (q (q (w 0x1fc2eb8a670112 0x125c35584610076 0x4e42fa8043021a 0x24bc266403b86a2) (w 0x5940b587bb0dfe 0x14e34589f50be2 0x2dfc23f803b00e1 0x1da01dc5110012)) (q (w 0x299c044807b086a 0x125c355807f0bae 0x4e42fa8043021a 0x17603382248087) (w 0x10c437886910ea 0x11842d380010076 0x1b1c34582ab13ea 0xee00484b907e2))) (q (q (w 0xa8c32187e50e99 0x19ec5ac850704fe 0x4343b68b3b08fe 0x2ad445f85c28087) (w 0x15ec2bf858b081e 0x10c42184ad00cf 0x8b4029803b1082 0xaac00c8029006e)) (q (w 0x741f886c70d16 0x2400184b91272 0xa621287a48007 0xde004800304b1) (w 0x15fc2bd8433082d 0x1a445d382e30602 0x130c12786530de2 0x7042bd81d9000a))))) (q (q (q (q (w 0x10bc25681d302ce 0x1a2c15588c5045a 0x21ec06080bf0272 0xf8400a83e8800b) (w 0xfc0e98324802b 0x231421780bf02ce 0x115c1374017802e 0x5e00b81328077)) (q (w 0x5203bc61711f5 0x23e200ac4970db6 0x1160328133008a 0x8c47c830506f5) (w 0x11424b86ab025a 0x8e09c85f50d0e 0xccc19f831d0e29 0x1ee605891880cb))) (q (q (w 0x15a03fc42502b1 0x15ec2bf858b081e 0x1e54116897d010f 0x22634582ab0f0e) (w 0x1c1c085863b1185 0x1e4c09c86870f1e 0x1a2444e80c48117 0x162c5a8408f8bae)) (q (w 0x2224012899b0f2a 0x1ba049c68b0556 0x25f41168b53016a 0xaac4fa83fb0c8e) (w 0x2dfc000406f8d16 0x2760cb80008137 0x204fc1c90001 0x93c0bb40018e0a)))) (q (q (q (w 0x140400a819903fe 0x115c18b80210b5e 0x174c32c86fb08a6 0x1e243c9877f092e) (w 0x19343cc84e71316 0x1e443ce879504c2 0x56288898b0012 0x243c480c90f39)) (q (w 0x1a5c00a80a39316 0x2540a18c0a802b 0x7fc16a8084812b 0x1b0c32186fb040a) (w 0xd2042c287092e 0x29e201803585b2 0x324055c7890c86 0x54130864d0f12))) (q (q (w 0x2b64c580090f0e 0x2b2058c20701e5 0x5043be40ad8d2e 0x52424b86590f8a) (w 0x20a440a801504c2 0x2b44c580090f3a 0x292c4668064802b 0x2d416840ad8972)) (q (w 0x2b4024881b1142 0x262c1fd88e51002 0x8c00b4049802a 0x1145a9813b0d02) (w 0x12440c82590bae 0x207c3d588010a22 0x191c4728825103a 0x262c09c868707f6)))))) (q (q (q (q (q (w 0x141c4ca4023802a 0x1260d58a4b0122 0x262c02484b904b1 0x2ca454d4049802a) (w 0x8b405bc5bd0b76 0x8c13f804904b2 0xfc437387891002 0x52011c0151316)) (q (w 0x5412c8049815a 0x1e1c00188088177 0x1d42062c98b0187 0x51c05e8925091a) (w 0x216442f807100d6 0xc23f809b0086 0x14c25c898b003a 0x2ca450d4043802a))) (q (q (w 0x19ec05a89830896 0x1e642cc82ed06c2 0x144402187930f22 0x262c1f886e7123a) (w 0x6ac00a83fb0c8e 0x2ec062822d0972 0x1a5c00a82590046 0x10e4448afa8047)) (q (w 0x15ea029c27f016d 0x25a04dc4c3097a 0x1e1c02d809787be 0x16da02dc811100a) (w 0x5b42c5899b0e3e 0x2d4c05a844b081e 0x16c11680b704fe 0x23940118697119a)))) (q (q (q (w 0x4e434383fb0c8e 0x12400a868b0556 0xa140a287468047 0x2ee34b87868093) (w 0x8e00a802304b1 0x3042f381ed002d 0x2cc2cd81d705aa 0x26c1fd88e5172a)) (q (w 0x5e116868b0556 0x25e0a980970e49 0x1c8c3a38285056d 0x52063c153029e) (w 0x1661d9802300b2 0x202440080190f0d 0x168c30440199316 0xae448881df05a6))) (q (q (w 0x26cc57c81bd0b2a 0x17dc064cb1f0a82 0x6411684b907f6 0x1340118059002a) (w 0x1a5c02c80230972 0x6600a802303c2 0x1e22064c0c90099 0x9c03140d18d2e)) (q (w 0x8c25c898b009a 0x6600a801900b2 0x17dc00c822d0191 0x12e402c801507f6) (w 0x5143aa40198046 0x5400c81e0804f 0x63c3c840158046 0x8e01280148033))))) (q (q (q (q (w 0x5a403d86450285 0x20444c58801102a 0x343c38809005a 0x52c3af402d9316) (w 0x6420182d90d12 0x17643c887890096 0x5400682610f3a 0x98401686971316)) (q (w 0x12a011c0150046 0x17643c38789014e 0x262c00682610f3a 0x2c4361400d802a) (w 0x8c34b800c805b 0x6840b28364801b 0x2cc37f82d705aa 0x26c1fd86470c86))) (q (q (w 0x8e116868b0556 0x3634b80a30019 0x344c580730029 0x2f45f08748809b) (w 0x34026830b0236 0x1664c58801045a 0x265402c827f0121 0x344c58a870356)) (q (w 0x7ac03c4059802a 0x20041168015001a 0x262c3c480591316 0x18e011878680b3) (w 0x544c580250005 0x164262806300f3 0x2444c14063802a 0x6ac031827f00f2)))) (q (q (q (w 0x1640068015150e 0x262c02f807080c7 0x1d202fc015001a 0x276404081031402) (w 0x17c2a38383013e 0x1c6255800d002a 0x9400f407580c6 0x28aa03cc0151316)) (q (w 0x1ee44083330b42 0x162040c2a10665 0x8a048c07500f2 0x13145f0873d050a) (w 0x13fc1908022813f 0x2cec05440a3898a 0x1dfc04f80a31616 0x1e1c3c787990f26))) (q (q (w 0x16403180750122 0x13202cc00d002a 0x1e440e404d80e2 0x1643c8804d1316) (w 0x44c88836809b 0x3402680cd0a82 0x12ac02f4001802a 0x54006898b00e6)) (q (w 0x1664408080809b 0x1ca000c6970001 0xf0c254405f9316 0x2c3435084e30726) (w 0x3e543867b001e 0x22544ec8a8716ad 0x6ac02f800f0a8e 0x16845148332801f))))))))) (q (q (q (q (q (q (q (w 0x16f450d84a9035e 0x40417b405f89fe 0x17c50b8aaf00e2 0x19ec007898b1616) (w 0x17e00680150002 0x17c50083830099 0x17e33d8b0a809b 0x54006804d00b1)) (q (w 0x262c321869880b3 0x940a085bd04fe 0x54c16984ff009a 0x1640c08aaf05ee) (w 0x34000800f00be 0x1ec007c98b002a 0x13600a800d009a 0x3c02686c11401))) (q (q (w 0x11f42bf40018002 0x1a2c155822d085e 0x262c0618800801f 0xb0c14f8836809b) (w 0x11409d405997ca 0x4e434383fb11ca 0x262c0248800808b 0x12405880b28093)) (q (w 0x54442800c8093 0x1ba000c00104c2 0x1e1c326879909ce 0x262c004879d0f2a) (w 0x222006c00104c2 0xc7200ac00d0002 0x111a02fc13d0696 0x18e30282cd13f6)))) (q (q (q (w 0x420784250025 0x34000805f00c6 0x1840024013800e 0x208440e88231252) (w 0x19a002c0011316 0x54002800305ce 0x8b434582ab1316 0x4e0098001009a)) (q (w 0x10441f680d70165 0x15ec38582630446 0x266c19a858b1126 0x10c44483310e96) (w 0x202c3d3868b0556 0x4407871b101a 0x201c408898b1002 0x10e009800d1012))) (q (q (w 0x5c42880f50579 0xaac116809b0f7e 0x162c4cd40618d16 0xaac11684ad0af6) (w 0x304164406f8d16 0x26242178099017e 0x1bc42788bd1142 0x8b404d83fb11ca)) (q (w 0x84030868b0556 0x1c600084970cb2 0x60c3d98469085d 0x18403881671856) (w 0xaac24b86590042 0x438686c70d16 0x13c18888c480c3 0x21bc43a8225083e))))) (q (q (q (q (w 0x26c38686c70f86 0x434582ab045a 0x216c037885c80e3 0x1c41d9888900c2) (w 0x24c2d38001000a 0x10c1168013001a 0x74002400d8002 0x34026898b002a)) (q (w 0x21ca006c6970026 0xb541724013808e 0x5940c5808d03fe 0x1bfc5a980b30c86) (w 0x8b404d83fb0c8e 0x1964010868b0556 0x1744374015892e 0x1c3436389f50f86))) (q (q (w 0x1a2c155822d0136 0x24ac207803c8087 0x99c03b403d88f2 0x11e000887b016a) (w 0x19c01e80e10176 0x434582ab0e36 0x24466805a807b 0xfec472898b0f0e)) (q (w 0xf402481390d0e 0x20444c58801001a 0x1e5c5e88008807b 0x1a5c00680011316) (w 0x1a40a7898e80bb 0x1e54142875510de 0x1a5c02e84ad0046 0x24a4006849d04c2)))) (q (q (q (w 0xbe2030c0011316 0x1ac3bb88130296 0x1e5c421810d046e 0x263c14287bc80d7) (w 0x12b4011879500d2 0x26c24e826100d6 0x5ac34582ab045a 0x1a6000898b1252)) (q (w 0x1dda037c15110dd 0x1d52038c75702b6 0x1c42568023050a 0x1bc03481450282) (w 0x262c033892900c2 0x1a2c15584970cb2 0xf4116800d0002 0xa14086879e807b))) (q (q (w 0x4a030c0230f2a 0x984256802300a6 0x14e34582ab045a 0x15ec2c588891335) (w 0x11c063827a80cf 0x1a2c155800900ce 0x262c40080010e36 0x1243c340479022)) (q (w 0x262c400803d008e 0x172a023c00d1022 0xfc1de8557123e 0x10cc20a858b0386) (w 0x4e4343857f0af6 0x14d461b868b0556 0xdc428d85370a72 0x91a024c70d0d8e)))))) (q (q (q (q (q (w 0x175423883bd0862 0x29642f7801b007e 0x146c29c80490446 0x11c4028c3706e2) (w 0x1b1c09c869f0d0e 0x203440587a70e1a 0xf4403880f0e36 0x125c32c88110042)) (q (w 0x6e4c588010002 0x1e2449480670011 0x434582ab1316 0x1e3c0a98588807f) (w 0x9844c580090b0e 0x18402e84ad00ce 0xfec2fb8697007e 0xf4006868b0556))) (q (q (w 0xc7a01fc01b045a 0x2a14250858f066e 0x103c21980571052 0x15fc2c585390a6e) (w 0x208c494890d0e22 0x1eac41088251032 0x8b404d89f504c2 0x21d2023c68b0556)) (q (w 0x2aa024c7bf00d6 0x9844c580090c9a 0x15ec207858b00ae 0x26c02480530afe) (w 0x11c34582ab045a 0x3401e801b007e 0x204a024c98b0002 0x268c36681b902a6)))) (q (q (q (w 0x125c32c82611316 0x9fc0dc40538002 0x44c580b70282 0x1a2c155822d00a6) (w 0xd4c11d833a80a7 0x2a142e980150316 0x1bcc5d38287120a 0x27d42f3861d0c76)) (q (w 0x8404d870d0d8e 0x12b42bf84970cb2 0xb54116868b0556 0x30dc3d7401585ae) (w 0x1f9a010c1670f66 0x15e24b86590a02 0x9840098021002a 0x21a009c70d0d8e))) (q (q (w 0x8b434582ab095a 0x8c1428026802b 0x11c0298013002a 0x3401e801b007e) (w 0x124095898b0002 0x2d4c0c580b8801b 0xa1c28088ff0476 0x10c037802f0942)) (q (w 0x21bc43a8225108a 0x19644c58047001a 0x27d41fd8647092e 0x438686c70d16) (w 0xfc00d822d007a 0x144c007881a801b 0x222c0db83690a2e 0x1b6c1ad83531226))))) (q (q (q (q (w 0x209409c8687092e 0x67402280d0801f 0x299c21a8055001e 0x9440c86bb0066) (w 0x1aac40f87ab103a 0x4e434384970db6 0xc43b4400f904a 0xfec47280d1012e)) (q (w 0x9440c81390d0e 0x3425d8825001e 0x44c588231002 0x262c00880ba801f) (w 0x940264013801a 0x16a00ac697001a 0x9434b80011782 0xfec47284bb147e))) (q (q (w 0x3400081390d0e 0x1142009c0150026 0x15c2f0864d05b2 0xa1c130898b0022) (w 0x2d8a008c4c50046 0x19ec03f80a102f6 0xc08687510ee2 0x56142898b003e)) (q (w 0x244c03e8311160d 0x162c2bd87990db6 0x1e343cb87910b76 0xc8427280150efe) (w 0x125c51f809d004a 0x1a2c15583fb0bee 0x8c143827f045a 0x425d8a87098a)))) (q (q (q (w 0x3400780130022 0x1b430a40158d2e 0x11d42238315066a 0x162c272816d081e) (w 0x55c0a786c107a2 0xccc25485bb0b7a 0x8b425d8a3f0106 0x44c580250fbe)) (q (w 0x9fc0088015050a 0x131400780130046 0x1e1a006c697001a 0x2440a8169012a) (w 0x125c404898b1002 0x190c13f85ba801f 0x26f42cb898b1002 0x984408800f0b2e))) (q (q (w 0xb43c3400f801a 0x262c4008009102a 0x3c408800d04b2 0x1e4c2738084801f) (w 0x1e243ca879d0efe 0x3c4c580090d2e 0x1a5c3cc4013801a 0x262c00980158012)) (q (w 0x33c047808a8027 0xb54059878d0b32 0x1e4c01d802508a6 0x12c326879d0efe) (w 0x1e243c887970032 0x262c004800f0002 0x341308013098a 0x262c00a40138d2e))))))) (q (q (q (q (q (q (w 0x3412c40138026 0x2406840138026 0x3412c80159316 0x161c01a804a8033) (w 0x3c4c580090d2e 0x96400982610032 0x2405d400d801a 0x274c26e400f9316)) (q (w 0x402b801105a6 0x8b400a898b0012 0x1a72007c697001e 0x1c1c05a851f055e) (w 0x1943c6811f0196 0x2d6c3af85350eb6 0xb6434481fb0b92 0x2ae405986c705a6))) (q (q (w 0x1e74130870d0096 0x1e1c3c8864d0f2e 0x262c004800104c2 0x1a5c007800d002a) (w 0xb4c3d881e88023 0x544c580090096 0x341308011001e 0x9401b400f8d2e)) (q (w 0x20244c588010f0e 0x157406240118d2e 0x3c006898b1002 0x98425b82bf0d2e) (w 0x46008800f0002 0x33400286970211 0x160068011001e 0x624027801710b9)))) (q (q (q (w 0x191c37f802302ca 0x26c38686c707f6 0x4e34582ab045a 0xaec00182370015) (w 0x17dc4c587bf10ba 0xaac116809b07f6 0x33434280130d16 0x154c00785a70022)) (q (w 0xc6a005c001001a 0x17dc256804101da 0x8b404d89f507f6 0x56141868b0556) (w 0x262c42d855d0005 0x3c2d380cd0d0a 0xd5200bc005001a 0x2e9c0b286f30cd6))) (q (q (w 0x2c00b84ad002a 0x1a1400982810506 0x169c06685530002 0x3434582ab13ea) (w 0x14008822d001e 0x98425b82bf0d2e 0x16e2002c00f0002 0x61c2d186ff04fe)) (q (w 0x12ec54384db106e 0x1441384f7019a 0x441fd86470002 0x7a2002c00f001a) (w 0x2e32182d313d6 0x3c002898b1002 0xb7c3b34011801a 0x1d1c0fe814f0c82))))) (q (q (q (q (w 0x44142831b075e 0x202c400871b101a 0x154c000898b0f4e 0x27d400285a7001a) (w 0x46007868b0556 0x262c4948ae50afd 0x8b434582ab0002 0xfec3238b53016a)) (q (w 0x14006800b0022 0x2554006400b801e 0x3c005827f000a 0x413084b7057e) (w 0x16409b4001801e 0x9844c5800109ee 0x6007800d019a 0x1600089390f09))) (q (q (w 0x2e34b898b0012 0xa4031400d815a 0x34000800700be 0xe422540078016) (w 0x1fc446380b51112 0xaac39b87e9000e 0x1e14006800b0d16 0x96449c86970002)) (q (w 0x292003c0250016 0x190c0e882050486 0xb6406d86410c96 0x2bc004400b81ce) (w 0x4003898b0f0a 0x1fca003c9390d2e 0x24e43f587850006 0x2600380011316)))) (q (q (q (w 0x1fac3c280510039 0x44c580091272 0x1afa004c697000e 0x1d9416c8641040e) (w 0x814015400d9242 0x6cc43d864b0c86 0x1d9400580e705b2 0x1fd43fd89210f0a)) (q (w 0x262c3f587e90f46 0x2e49c80090002 0x1fac3f4800d0ff5 0x2c00480011316) (w 0x262c59740099272 0xc028400b8002 0x262c49c801d0fe6 0xe00580070002))) (q (q (w 0x69c1218a410415 0x190432588e503a2 0xb641fd80db0c86 0x1fd43f7876501ce) (w 0x1c00087e90f46 0x1c92005c0090aa6 0x239440c8153126a 0x1c3e3891707f6)) (q (w 0x2904083400d9316 0x24006876901ce 0x239440c88010006 0x1e4c5800707f6) (w 0xc00089210015 0x1a5c0028939000e 0x472 0x0)))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h55 h59 h61 h80 h95 h97 h107 h108 h110 h114 h125 h126
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4050,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1198,Z2054,Z3417⟩,⟨Z348,Z1395,Z2330,Z3670⟩,⟨Z648,(R u127 (R u95 Z1592 95) 127),Z2690,Z3864⟩,⟨(R u82 Z907 82),Z1882,Z2946,Z3962⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4073,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1236,Z2096,Z3495⟩,⟨(R u65 Z450 65),Z1438,Z2456,Z3741⟩,⟨(R Z695 u16 16),(R u34 (R u1 Z1663 1) 34),(R (R Z2726 u55 55) u61 61),Z3901⟩,⟨(R u18 Z971 18),(R u34 Z1911 34),(R u126 Z3003 126),(R Z3982 u23 23)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4108,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1288,(R u98 Z2163 98),Z3575⟩,⟨Z529,(R u95 Z1474 95),(R u34 (R u18 Z2560 18) 34),Z3797⟩,⟨(R u80 Z807 80),Z1778,(R u126 Z2781 126),Z3921⟩,⟨Z1043,(R Z1984 u55 55),(R u126 Z3221 126),Z4008⟩⟩,⟨⟨⟨Z305,Z4138,Z305,Z305⟩,Z1341,Z2276,Z3618⟩,⟨Z618,(R Z1525 u62 62),(R (R Z2645 u119 119) u123 123),Z3830⟩,⟨(R u80 Z828 80),(R u98 Z1837 98),(R Z2884 u55 55),Z3941⟩,⟨(R u82 Z1107 82),Z2025,Z3318,(R Z4029 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4056,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1203 u23 23),Z2059,Z3447⟩,⟨(R u1 Z415 1),Z1403,Z2338,Z3688⟩,⟨Z657,(R u127 (R u95 Z1598 95) 127),(R Z2695 u114 114),Z3880⟩,⟨Z926,Z1892,(R (R Z2964 u123 123) u125 125),Z3966⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4077,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1245,Z2109,Z3505⟩,⟨(R Z483 u2 2),Z1443,(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3756⟩,⟨(R Z722 u110 110),(R u34 Z1719 34),(R (R Z2747 u119 119) u125 125),Z3906⟩,⟨(R u18 Z983 18),(R u98 Z1932 98),Z3085,Z3986⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4112,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1299 18),(R (R (R u107 Z2218 107) u108 108) u111 111),Z3589⟩,⟨(R u107 Z547 107),Z1481,Z2598,Z3805⟩,⟨(R u80 Z813 80),(R u107 Z1789 107),(R u126 Z2788 126),Z3925⟩,⟨Z1065,(R Z2006 u111 111),(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128),Z4012⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4145,(R Z323 u23 23),(R Z323 u23 23)⟩,(R (R Z1363 u31 31) u59 59),Z2294,Z3633⟩,⟨Z622,(R u126 Z1535 126),Z2653,Z3837⟩,⟨(R u18 (R u1 Z838 1) 18),Z1852,(R (R Z2906 u119 119) u128 128),Z3946⟩,⟨(R u82 Z1119 82),Z2039,Z3324,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4061,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1217,Z2070,Z3463⟩,⟨(R u1 Z426 1),Z1412,(R u63 Z2385 63),Z3703⟩,⟨Z664,Z1617,Z2700,Z3884⟩,⟨Z950,(R Z1899 u97 97),Z2981,Z3972⟩⟩,⟨⟨⟨Z159,Z4091,Z159,Z159⟩,Z1254,(R u34 Z2122 34),Z3524⟩,⟨(R Z509 u66 66),Z1453,Z2512,Z3763⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1739 98),(R Z2751 u125 125),Z3912⟩,⟨(R u82 Z1000 82),(R Z1955 u110 110),(R Z3094 u59 59),Z3994⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4128,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1311,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3596⟩,⟨(R u107 Z556 107),(R Z1498 u125 125),(R (R Z2620 u55 55) u59 59),Z3810⟩,⟨(R u80 Z817 80),Z1799,(R Z2802 u114 114),Z3931⟩,⟨(R u18 Z1077 18),Z2011,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4018 u23 23)⟩⟩,⟨⟨⟨Z335,Z4155,Z335,Z335⟩,(R u95 Z1368 95),(R Z2302 u61 61),Z3641⟩,⟨Z632,(R u126 Z1542 126),Z2670,Z3842⟩,⟨(R u82 (R u65 Z864 65) 82),Z1866,(R Z2911 u128 128),Z3952⟩,⟨(R u95 Z1160 95),Z2043,Z3333,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4067,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1226,(R Z2088 u43 43),Z3488⟩,⟨(R u65 Z443 65),Z1429,(R u63 Z2398 63),Z3733⟩,⟨Z669,(R u95 (R u80 Z1635 80) 95),Z2719,Z3896⟩,⟨Z964,(R Z1904 u97 97),Z2994,Z3977⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4099,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1268,(R u34 Z2132 34),Z3559⟩,⟨Z515,(R (R Z1469 u31 31) u61 61),(R (R Z2538 u97 97) u114 114),Z3774⟩,⟨(R u95 (R u80 Z753 80) 95),Z1765,Z2757,Z3916⟩,⟨(R u82 Z1012 82),(R Z1979 u55 55),(R (R Z3119 u123 123) u128 128),Z4000⟩⟩,⟨⟨⟨Z293,Z4133,Z293,Z293⟩,(R u82 Z1325 82),Z2241,Z3614⟩,⟨Z581,Z1503,(R (R Z2641 u119 119) u123 123),Z3823⟩,⟨(R u80 Z822 80),(R u34 Z1811 34),Z2878,Z3936⟩,⟨(R u18 Z1088 18),Z2017,(R u63 Z3272 63),(R Z4024 u23 23)⟩⟩,⟨⟨⟨Z344,Z4160,Z344,Z344⟩,(R u95 Z1379 95),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3651⟩,⟨Z638,(R u127 (R u95 Z1583 95) 127),Z2679,Z3854⟩,⟨(R u82 Z901 82),Z1875,(R (R Z2933 u59 59) u61 61),Z3957⟩,⟨(R Z1178 u119 119),Z2047,Z3341,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4051,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1199,Z2055,Z3424⟩,⟨Z353,Z1399,Z2331,Z3680⟩,⟨Z651,(R u127 (R u95 Z1594 95) 127),Z2691,Z3866⟩,⟨(R u82 Z910 82),Z1886,(R (R Z2959 u123 123) u125 125),(R Z3963 u23 23)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4074,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1239,(R u107 Z2102 107),Z3496⟩,⟨(R u65 Z452 65),Z1440,(R Z2458 u16 16),Z3742⟩,⟨(R u80 Z700 80),(R u34 (R u1 Z1666 1) 34),Z2732,Z3902⟩,⟨(R u18 Z972 18),(R u34 Z1916 34),(R u126 Z3004 126),Z3983⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4109,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1290 18),(R (R Z2166 u108 108) u110 110),Z3577⟩,⟨(R Z536 u43 43),(R u95 Z1475 95),(R u34 (R u18 Z2561 18) 34),Z3799⟩,⟨(R u80 Z808 80),Z1779,Z2782,(R Z3922 u23 23)⟩,⟨(R Z1044 u23 23),Z1985,(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),Z4009⟩⟩,⟨⟨⟨Z309,Z4139,Z309,Z309⟩,Z1343,Z2281,Z3619⟩,⟨Z619,(R Z1526 u62 62),(R (R Z2646 u119 119) u123 123),Z3832⟩,⟨(R u80 Z829 80),(R u98 Z1838 98),Z2897,(R Z3943 u23 23)⟩,⟨(R u82 Z1109 82),Z2028,Z3319,(R Z4030 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4057,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1205 u23 23),Z2060,Z3458⟩,⟨(R u1 Z420 1),Z1404,Z2342,Z3690⟩,⟨Z659,(R u127 (R u95 Z1599 95) 127),(R Z2696 u114 114),Z3881⟩,⟨Z937,Z1893,Z2965,Z3967⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4079,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1247,(R Z2115 u97 97),Z3517⟩,⟨Z486,Z1445,Z2488,Z3758⟩,⟨Z724,(R u34 (R Z1729 u2 2) 34),(R (R Z2748 u119 119) u125 125),Z3908⟩,⟨(R u18 Z985 18),(R u98 Z1937 98),Z3091,Z3987⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4124,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1302 18),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3591⟩,⟨(R u107 Z548 107),(R u95 Z1484 95),(R (R Z2615 u55 55) u59 59),Z3806⟩,⟨(R u80 Z814 80),(R u107 Z1790 107),(R u126 Z2793 126),Z3926⟩,⟨Z1070,(R (R Z2008 u111 111) u119 119),(R u126 (R (R Z3228 u110 110) u125 125) 126),Z4013⟩⟩,⟨⟨⟨Z330,Z4147,Z330,Z330⟩,(R (R Z1364 u31 31) u59 59),(R Z2297 u61 61),Z3635⟩,⟨Z628,(R u126 Z1536 126),Z2655,Z3839⟩,⟨(R u18 (R u1 Z840 1) 18),Z1854,(R (R Z2907 u119 119) u128 128),Z3947⟩,⟨(R u82 Z1120 82),Z2040,Z3325,Z4035⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4062,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1218,Z2074,Z3464⟩,⟨(R u65 Z437 65),Z1413,(R u63 Z2390 63),Z3704⟩,⟨Z665,(R (R Z1629 u16 16) u31 31),Z2706,Z3885⟩,⟨Z952,(R Z1900 u97 97),(R Z2990 u62 62),Z3973⟩⟩,⟨⟨⟨Z174,Z4093,Z174,Z174⟩,Z1256,(R u34 Z2125 34),Z3546⟩,⟨(R Z510 u66 66),Z1455,Z2513,Z3764⟩,⟨(R (R Z748 u16 16) u31 31),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2752 u119 119) u125 125),Z3913⟩,⟨(R u82 Z1007 82),Z1958,(R Z3096 u59 59),Z3997⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4129,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1316 82),Z2235,Z3598⟩,⟨(R u107 Z557 107),Z1500,Z2623,Z3813⟩,⟨(R u80 Z818 80),(R u34 Z1801 34),Z2859,Z3932⟩,⟨(R u18 Z1081 18),Z2013,(R u63 Z3269 63),(R Z4019 u23 23)⟩⟩,⟨⟨⟨Z336,Z4156,Z336,Z336⟩,(R u95 Z1372 95),Z2320,Z3642⟩,⟨Z633,(R u126 Z1545 126),Z2671,Z3847⟩,⟨(R u82 (R u65 Z866 65) 82),Z1867,Z2912,Z3953⟩,⟨(R u95 Z1163 95),Z2044,Z3335,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4069,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1227,(R u107 Z2091 107),Z3489⟩,⟨(R u65 Z446 65),Z1430,(R u63 Z2402 63),Z3735⟩,⟨Z670,(R u95 (R u80 Z1638 80) 95),(R (R Z2721 u55 55) u61 61),Z3897⟩,⟨Z967,Z1905,Z2995,Z3978⟩⟩,⟨⟨⟨Z194,Z4104,Z194,Z194⟩,Z1277,(R u34 Z2134 34),Z3564⟩,⟨Z517,(R (R Z1470 u31 31) u61 61),(R (R Z2539 u97 97) u114 114),Z3784⟩,⟨(R u95 (R u80 Z756 80) 95),(R Z1768 u43 43),Z2763,Z3918⟩,⟨Z1021,Z1980,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4005⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4135,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1329 82),Z2242,Z3615⟩,⟨(R Z590 u16 16),Z1508,(R (R Z2642 u119 119) u123 123),Z3826⟩,⟨(R u80 Z823 80),(R u34 Z1813 34),(R Z2880 u55 55),Z3937⟩,⟨(R u18 Z1089 18),Z2019,(R u63 Z3273 63),(R Z4025 u23 23)⟩⟩,⟨⟨⟨Z345,Z4162,Z345,Z345⟩,(R u95 Z1384 95),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3661⟩,⟨Z639,(R u127 (R u95 Z1586 95) 127),Z2680,Z3858⟩,⟨(R u82 Z902 82),Z1877,(R (R Z2934 u59 59) u61 61),Z3958⟩,⟨Z1182,Z2051,Z3384,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4053,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1200,Z2056,Z3432⟩,⟨Z363,Z1400,Z2333,Z3684⟩,⟨Z653,(R u127 (R u95 Z1595 95) 127),Z2692,Z3868⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1887,(R (R Z2960 u123 123) u125 125),Z3964⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4075,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1241,(R u107 Z2103 107),Z3498⟩,⟨Z455,Z1441,(R Z2459 u16 16),Z3745⟩,⟨Z703,(R u34 (R u1 Z1668 1) 34),Z2736,Z3903⟩,⟨(R u18 Z974 18),(R u34 Z1917 34),(R Z3015 u114 114),Z3984⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4110,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1293 18),(R u107 Z2211 107),Z3578⟩,⟨(R u107 Z542 107),(R u95 Z1476 95),Z2594,Z3800⟩,⟨(R u80 Z810 80),(R u107 Z1780 107),Z2783,Z3923⟩,⟨(R Z1046 u23 23),Z1988,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4010⟩⟩,⟨⟨⟨Z315,Z4141,Z315,Z315⟩,Z1344,Z2283,Z3620⟩,⟨Z620,(R u126 Z1530 126),Z2647,Z3833⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1841 98),Z2898,Z3944⟩,⟨(R u82 Z1113 82),Z2031,Z3321,(R Z4031 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4059,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1212,Z2063,Z3460⟩,⟨(R u1 Z421 1),Z1406,Z2344,Z3691⟩,⟨Z660,(R u95 Z1600 95),(R Z2697 u114 114),Z3882⟩,⟨(R Z938 u23 23),Z1894,Z2968,Z3969⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4083,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1248,Z2117,Z3519⟩,⟨Z492,Z1446,Z2499,Z3760⟩,⟨Z735,(R u98 Z1735 98),(R Z2749 u119 119),Z3909⟩,⟨(R u82 Z997 82),(R u98 Z1943 98),(R Z3092 u59 59),Z3988⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4125,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1303 18),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3593⟩,⟨(R u107 Z551 107),(R u95 Z1485 95),(R (R Z2616 u55 55) u59 59),Z3808⟩,⟨(R u80 Z815 80),(R u107 Z1792 107),(R u126 Z2794 126),Z3928⟩,⟨Z1074,(R (R Z2009 u111 111) u119 119),(R (R u126 (R Z3229 u110 110) 126) u128 128),Z4014⟩⟩,⟨⟨⟨Z331,Z4149,Z331,Z331⟩,(R (R Z1366 u31 31) u59 59),(R Z2299 u61 61),Z3637⟩,⟨Z630,(R u126 Z1539 126),Z2656,Z3840⟩,⟨(R u82 (R u65 Z859 65) 82),Z1855,(R (R Z2909 u119 119) u128 128),Z3949⟩,⟨(R u95 Z1157 95),Z2041,Z3327,Z4036⟩⟩⟩,⟨⟨⟨⟨Z88,Z4063,Z88,Z88⟩,Z1223,Z2083,Z3465⟩,⟨(R u65 Z440 65),Z1424,(R u63 Z2392 63),Z3706⟩,⟨Z667,(R (R Z1630 u16 16) u31 31),Z2707,Z3886⟩,⟨Z953,(R Z1901 u97 97),(R Z2991 u62 62),Z3975⟩⟩,⟨⟨⟨Z175,Z4095,Z175,Z175⟩,Z1259,(R u34 Z2128 34),Z3547⟩,⟨Z512,Z1464,Z2525,Z3765⟩,⟨(R (R Z749 u16 16) u31 31),Z1746,Z2753,Z3914⟩,⟨(R u82 Z1009 82),Z1959,Z3112,Z3998⟩⟩,⟨⟨⟨Z244,Z4130,Z244,Z244⟩,(R u82 Z1319 82),Z2236,Z3602⟩,⟨(R u107 Z558 107),Z1501,Z2624,Z3816⟩,⟨(R u80 Z819 80),(R u34 Z1802 34),Z2871,Z3934⟩,⟨(R u18 Z1083 18),Z2014,(R u63 Z3270 63),(R Z4020 u23 23)⟩⟩,⟨⟨⟨Z341,Z4158,Z341,Z341⟩,(R u95 Z1373 95),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3644⟩,⟨Z634,(R u126 Z1546 126),Z2673,Z3848⟩,⟨(R u18 Z894 18),Z1868,Z2922,Z3955⟩,⟨(R u95 Z1166 95),Z2045,Z3337,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4070,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1234,(R u107 Z2093 107),Z3491⟩,⟨(R u65 Z447 65),Z1433,Z2435,Z3737⟩,⟨Z671,(R u95 (R u80 Z1640 80) 95),(R (R Z2722 u55 55) u61 61),Z3898⟩,⟨Z969,(R u34 Z1906 34),(R u126 Z2997 126),Z3979⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4105,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1280,(R u98 Z2151 98),Z3572⟩,⟨Z518,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3787⟩,⟨(R u95 Z767 95),(R Z1770 u43 43),(R Z2778 u62 62),Z3919⟩,⟨Z1023,(R Z1982 u55 55),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4006⟩⟩,⟨⟨⟨Z300,Z4136,Z300,Z300⟩,(R u82 Z1332 82),Z2243,Z3616⟩,⟨(R u80 Z597 80),Z1512,(R Z2643 u119 119),Z3828⟩,⟨(R u80 Z824 80),(R u98 Z1826 98),(R Z2881 u55 55),Z3938⟩,⟨(R u18 Z1094 18),Z2020,(R u63 Z3274 63),(R Z4026 u23 23)⟩⟩,⟨⟨⟨Z346,Z4163,Z346,Z346⟩,(R Z1391 u123 123),(R (R Z2327 u110 110) u125 125),Z3663⟩,⟨Z643,(R u127 (R u95 Z1588 95) 127),Z2681,Z3860⟩,⟨(R u82 Z903 82),Z1880,(R (R Z2935 u59 59) u61 61),Z3959⟩,⟨Z1196,Z2052,Z3385,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4055,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1202,Z2057,Z3445⟩,⟨Z406,Z1401,Z2336,Z3686⟩,⟨Z654,(R u127 (R u95 Z1597 95) 127),Z2693,Z3875⟩,⟨Z917,Z1888,(R (R Z2961 u123 123) u125 125),Z3965⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4076,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1242,(R u107 Z2106 107),Z3500⟩,⟨Z469,Z1442,(R Z2460 u16 16),Z3749⟩,⟨(R u80 Z709 80),(R u34 (R u1 Z1669 1) 34),Z2745,Z3904⟩,⟨(R u18 Z981 18),(R u34 Z1922 34),Z3071,Z3985⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4111,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1297 18),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3579⟩,⟨(R u107 Z545 107),Z1478,Z2597,Z3803⟩,⟨(R u80 Z812 80),(R u107 Z1781 107),(R u126 Z2787 126),Z3924⟩,⟨Z1053,(R (R Z2005 u111 111) u119 119),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128),Z4011⟩⟩,⟨⟨⟨Z318,Z4143,Z318,Z318⟩,Z1355,Z2285,Z3632⟩,⟨Z621,(R u126 Z1533 126),Z2652,Z3835⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1850 u108 108),Z2904,Z3945⟩,⟨(R u82 Z1115 82),Z2034,Z3323,(R Z4032 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4060,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1215,Z2064,Z3462⟩,⟨(R u1 Z423 1),Z1407,(R Z2354 u62 62),Z3697⟩,⟨Z663,Z1606,(R Z2699 u114 114),Z3883⟩,⟨(R Z940 u23 23),Z1898,Z2969,Z3971⟩⟩,⟨⟨⟨Z139,Z4085,Z139,Z139⟩,Z1251,(R u34 Z2119 34),Z3521⟩,⟨Z498,Z1452,Z2511,Z3762⟩,⟨(R Z746 u16 16),(R u98 Z1736 98),(R (R Z2750 u119 119) u125 125),Z3910⟩,⟨(R u82 Z998 82),(R u98 Z1944 98),(R Z3093 u59 59),Z3993⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4127,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1306 18),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3594⟩,⟨(R u107 Z554 107),(R u95 Z1487 95),(R (R Z2619 u55 55) u59 59),Z3809⟩,⟨(R u80 Z816 80),(R Z1795 u97 97),(R u126 Z2799 126),Z3930⟩,⟨Z1076,(R (R Z2010 u111 111) u119 119),(R u63 Z3235 63),(R Z4017 u23 23)⟩⟩,⟨⟨⟨Z333,Z4154,Z333,Z333⟩,(R (R Z1367 u31 31) u59 59),(R Z2300 u61 61),Z3639⟩,⟨Z631,(R u126 Z1541 126),Z2665,Z3841⟩,⟨(R u82 (R u65 Z862 65) 82),Z1860,(R (R Z2910 u119 119) u128 128),Z3951⟩,⟨Z1158,Z2042,Z3328,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4065,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1224,(R Z2086 u43 43),Z3467⟩,⟨(R u65 Z441 65),Z1427,(R u63 Z2396 63),Z3726⟩,⟨Z668,(R (R Z1631 u16 16) u31 31),Z2710,Z3895⟩,⟨Z962,(R Z1903 u97 97),(R u126 Z2992 126),Z3976⟩⟩,⟨⟨⟨Z185,Z4097,Z185,Z185⟩,Z1260,(R u34 Z2131 34),Z3553⟩,⟨Z513,(R Z1468 u31 31),(R (R Z2537 u97 97) u114 114),Z3773⟩,⟨(R u80 Z751 80),Z1752,Z2756,Z3915⟩,⟨(R u82 Z1011 82),Z1962,(R (R (R Z3118 u108 108) u123 123) u128 128),Z3999⟩⟩,⟨⟨⟨Z281,Z4131,Z281,Z281⟩,(R u82 Z1323 82),Z2240,Z3613⟩,⟨Z559,Z1502,Z2630,Z3817⟩,⟨(R u80 Z821 80),(R u34 Z1810 34),Z2875,Z3935⟩,⟨(R u18 Z1087 18),Z2016,(R u63 Z3271 63),(R Z4022 u23 23)⟩⟩,⟨⟨⟨Z342,Z4159,Z342,Z342⟩,Z1375,(R (R Z2324 u110 110) u111 111),Z3649⟩,⟨Z637,Z1547,Z2678,Z3849⟩,⟨(R u18 (R Z900 u2 2) 18),Z1872,Z2932,Z3956⟩,⟨(R u95 Z1169 95),Z2046,Z3339,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4071,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1235,(R u107 Z2094 107),Z3493⟩,⟨(R u65 Z449 65),Z1436,Z2446,Z3739⟩,⟨(R Z694 u16 16),(R u80 Z1644 80),(R (R Z2724 u55 55) u61 61),(R Z3900 u23 23)⟩,⟨Z970,(R u34 Z1910 34),(R u126 Z2998 126),(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4106,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1282,(R u98 Z2152 98),Z3574⟩,⟨Z524,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3789⟩,⟨(R u80 Z804 80),(R u107 Z1777 107),(R Z2779 u62 62),Z3920⟩,⟨Z1032,(R Z1983 u55 55),(R (R Z3123 u108 108) u128 128),Z4007⟩⟩,⟨⟨⟨Z302,Z4137,Z302,Z302⟩,(R u82 Z1334 82),(R Z2247 u43 43),Z3617⟩,⟨(R Z615 u108 108),Z1514,(R Z2644 u123 123),Z3829⟩,⟨(R u80 Z827 80),(R u98 Z1828 98),(R Z2883 u55 55),Z3940⟩,⟨(R u82 Z1103 82),Z2021,Z3317,(R Z4028 u23 23)⟩⟩,⟨⟨⟨Z347,Z4165,Z347,Z347⟩,Z1394,(R (R Z2328 u111 111) u125 125),Z3665⟩,⟨Z645,(R u127 (R u95 Z1589 95) 127),Z2682,Z3861⟩,⟨(R u82 Z906 82),Z1881,(R (R Z2938 u59 59) u61 61),Z3961⟩,⟨Z1197,Z2053,Z3390,Z4048⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
