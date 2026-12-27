import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s1868427 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 105563317338136) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12684992683) (lf 1504246261309063238) (lf 16175194287)) (node (node (lf 11745222795) (lf 133052584837166) (lf 11745222795) (lf 11745222795)) (lf 7852171315) (lf 14832804051) (lf 2039929)) (node (node (lf 10330573011789929414664) (lf 131955220676686) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 33539064504349) (lf 68725718605853) (lf 3522863)) (node (lf 10773348927599370633250) (lf 127008023060679) (lf 62129454243913) (lf 3211625))) (node (node (node (lf 13355786375) (lf 105563585773596) (lf 13355786375) (lf 13355786375)) (lf 131403384971431) (lf 1712209) (lf 132507192074449)) (node (node (lf 11879456909) (lf 136351656640566) (lf 11879456909) (lf 11879456909)) (lf 31339772796951) (lf 122610110881991) (lf 2072701)) (node (node (lf 50031738724379) (lf 131956025983066) (lf 50031738724379) (lf 50031738724379)) (lf 532539) (lf 1827035) (lf 3260741)) (node (lf 127005338443943) (lf 15638012103) (lf 136904835670185) (lf 3482023))) (node (node (node (lf 900812294652559497) (lf 475171) (lf 900812294652559497) (lf 900812294652559497)) (lf 97318524526737) (lf 1080978823360118928) (lf 1666395090623021106)) (node (node (lf 12013756563) (lf 12885450816) (lf 12013756563) (lf 12013756563)) (lf 66524279136281) (lf 5973385241) (lf 3162371)) (node (node (lf 12684861595) (lf 136355146301546) (lf 12684861595) (lf 12684861595)) (lf 614467) (lf 8929260084949279064226) (lf 3490127)) (node (lf 7046832169) (lf 99740291233316286277107722) (lf 130307900334251) (lf 3506553))) (node (node (node (lf 1155085) (lf 16643981347) (lf 1155085) (lf 1155085)) (lf 8855301943827363070096) (lf 133605092925651) (lf 68727597867093)) (node (node (lf 118207768879251) (lf 14631329882) (lf 118207768879251) (lf 118207768879251)) (lf 136901614280857) (lf 1558296054712647754) (lf 3522841)) (node (lf 1581213) (lf 1876169) (lf 128108608643271) (lf 3318163)) (node (lf 96218878664843) (lf 7315497035) (lf 139104396091627) (lf 9664151568)))) (node (node (node (node (lf 1597575) (lf 119856968712216) (lf 1597575) (lf 1597575)) (lf 15906250925) (lf 122609573945547) (lf 16040911055)) (node (node (lf 13892706439) (lf 105565330604086) (lf 13892706439) (lf 13892706439)) (lf 4094074901) (lf 16443449557) (lf 1693419988130267192)) (node (node (lf 12416393367) (lf 119861129461846) (lf 12416393367) (lf 12416393367)) (lf 68723570810909) (lf 8389369885) (lf 3326259)) (node (lf 1417385) (lf 127007486173319) (lf 57731273269289) (lf 3441003))) (node (node (node (lf 11208417415) (lf 117658213859356) (lf 11208417415) (lf 11208417415)) (lf 1071953480082866342) (lf 7583965263) (lf 132506789224625)) (node (node (lf 7674638247921714299016) (lf 1597498) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11437233557518980268054) (lf 999917878962176198) (lf 1711436585662906428)) (node (node (lf 10537361547) (lf 15436914790) (lf 10537361547) (lf 10537361547)) (lf 483375) (lf 193520221225040) (lf 3342663)) (node (lf 100617059360903) (lf 15638143177) (lf 9150666052578913616040) (lf 3391859))) (node (node (node (lf 5033385995) (lf 1597603) (lf 5033385995) (lf 5033385995)) (lf 132503030849705) (lf 50033618231379) (lf 133605898215603)) (node (node (lf 15944596496403) (lf 119859653066816) (lf 15944596496403) (lf 15944596496403)) (lf 94298575369917379513745432) (lf 136903762043093) (lf 3260675)) (node (node (lf 8117414155484147122316) (lf 136355683172466) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1663171) (lf 893029) (lf 3424597)) (node (lf 12416524455) (lf 129206375243915) (lf 1071986469458690250) (lf 3391869))) (node (node (node (lf 774704907479523466) (lf 11677417518) (lf 774704907479523466) (lf 774704907479523466)) (lf 63225610002451) (lf 120410953375891) (lf 136905641320661)) (node (node (lf 118207768879239) (lf 15705071722) (lf 118207768879239) (lf 118207768879239)) (lf 7084382990303170461848) (lf 122610379350227) (lf 3178789)) (node (lf 12953297049) (lf 1026937276964864194) (lf 128108608413863) (lf 3473761)) (node (lf 783720904639398026) (lf 100344827939109294114947084) (lf 139104127639725) (lf 117657408552976)))) (node (node (node (node (lf 1335443) (lf 133051108442136) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 113813078204559) (lf 1974385)) (node (node (lf 9346855575561) (lf 117659958689846) (lf 9346855575561) (lf 9346855575561)) (lf 12148170901) (lf 1761367) (lf 136905641238713)) (node (node (lf 14564139161) (lf 128657222615126) (lf 14564139161) (lf 14564139161)) (lf 139101174472877) (lf 139103053652125) (lf 3359035)) (node (lf 1876141) (lf 8486466154191170060422) (lf 136905372803303) (lf 3178861))) (node (node (node (lf 1122313) (lf 128653330300956) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 5436448785) (lf 1085498367650955440)) (node (node (lf 3422740499) (lf 827450) (lf 3422740499) (lf 3422740499)) (lf 100617327796375) (lf 999917328870719638) (lf 139104127525053)) (node (node (lf 981870491076804746) (lf 16644874360) (lf 981870491076804746) (lf 981870491076804746)) (lf 4362575921) (lf 193520221225040) (lf 3293515)) (node (lf 6715398561535624495238) (lf 50033081294923) (lf 59930564976683) (lf 3539315))) (node (node (node (lf 11476770955) (lf 14362632278) (lf 11476770955) (lf 11476770955)) (lf 106114751766673) (lf 63227623530515) (lf 1099011914909499570)) (node (node (lf 954862087519248530) (lf 128655746220096) (lf 954862087519248530) (lf 954862087519248530)) (lf 136901614297269) (lf 136903762043033) (lf 3449251)) (node (lf 1237135) (lf 696393) (lf 1941733) (lf 3473751)) (node (lf 15637815465) (lf 129207314768011) (lf 1071985919098699946) (lf 3506557))) (node (node (node (lf 43431850270731) (lf 113261375242286) (lf 43431850270731) (lf 43431850270731)) (lf 133602945179827) (lf 8929188018558074372242) (lf 134706483601589)) (node (node (lf 118209782145171) (lf 16643981379) (lf 118209782145171) (lf 118209782145171)) (lf 4094124083) (lf 999920078253867162) (lf 3326245)) (node (lf 319523) (lf 56630687899719) (lf 1071984270166999238) (lf 3162467)) (node (lf 1053937981793255562) (lf 14832771277) (lf 132507057627309) (lf 131951059927056)))) (node (node (node (node (lf 1543626759) (lf 10940022812) (lf 1543626759) (lf 1543626759)) (lf 97318524477583) (lf 8781587041621250719886) (lf 1657386792527921200)) (node (node (lf 10035389090457605750796) (lf 126456051843126) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 16443220149) (lf 1540278906820018198) (lf 136905574121656)) (node (node (lf 32437539397651) (lf 138552827412566) (lf 32437539397651) (lf 32437539397651)) (lf 1135012671898681516) (lf 1135028616763637916) (lf 3350935)) (node (lf 56628540137479) (lf 7047028745) (lf 136904835915945) (lf 3375473))) (node (node (node (lf 756688309946753158) (lf 11677319203) (lf 756688309946753158) (lf 756688309946753158)) (lf 62125695639569) (lf 132505178595533) (lf 64329148424243)) (node (node (lf 10134659219) (lf 16107044922) (lf 10134659219) (lf 10134659219)) (lf 101167352037526) (lf 8120901719) (lf 139104060407996)) (node (node (lf 10478164998020038606868) (lf 133056342933606) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 12953559217) (lf 106994141352965631956762658) (lf 3359055)) (node (lf 1384489) (lf 58829040082955) (lf 1630361895557480490) (lf 3408249))) (node (node (node (lf 11476885643) (lf 15704809578) (lf 11476885643) (lf 11476885643)) (lf 132504104607913) (lf 63228026183699) (lf 66528306159701)) (node (node (lf 47830433718279) (lf 138551351017536) (lf 47830433718279) (lf 47830433718279)) (lf 101717107875993) (lf 1117012018962432152) (lf 3383707)) (node (lf 14966513807) (lf 1679555) (lf 1612345848116297766) (lf 3391835)) (node (lf 1400875) (lf 8634058123378647646346) (lf 62129722712109) (lf 85771570872336))) (node (node (node (lf 96216999387275) (lf 15369355310) (lf 96216999387275) (lf 96216999387275)) (lf 1089971177395601554) (lf 7852433491) (lf 9298276040563618513076)) (node (node (lf 118209782145159) (lf 119860592590926) (lf 118209782145159) (lf 118209782145159)) (lf 11584825526706189451290) (lf 1810525) (lf 3326247)) (node (lf 1368227) (lf 56630687883271) (lf 1071984270166769830) (lf 3408231)) (node (lf 7315267629) (lf 14832738445) (lf 9298240007367613317292) (lf 10939990040))))) (node (node (node (node (node (lf 1138823) (lf 13087473688) (lf 1138823) (lf 1138823)) (lf 15906218155) (lf 1504246261309063182) (lf 16040943847)) (node (node (lf 13892706443) (lf 136351119769646) (lf 13892706443) (lf 13892706443)) (lf 4094107701) (lf 16443416787) (lf 66528306077785)) (node (node (lf 10330573028832560988180) (lf 133054732320846) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 33539064438813) (lf 8389369941) (lf 3211569)) (node (lf 1384611) (lf 118210990497927) (lf 62129454243881) (lf 3309929))) (node (node (node (lf 10134610055) (lf 10469531676) (lf 10134610055) (lf 10134610055)) (lf 131403384971407) (lf 62127843434573) (lf 132507192074417)) (node (node (lf 11879456905) (lf 138550679928886) (lf 11879456905) (lf 11879456905)) (lf 3825655847) (lf 119311441649815) (lf 68727329366109)) (node (node (lf 50031738707979) (lf 136354072559706) (lf 50031738707979) (lf 50031738707979)) (lf 532535) (lf 14967038159) (lf 3293509)) (node (lf 100616656707719) (lf 13490512009) (lf 9150666052579048063144) (lf 3506545))) (node (node (node (lf 1138699) (lf 1335354) (lf 1138699) (lf 1138699)) (lf 132503030849709) (lf 1080978823360086160) (lf 134706483716307)) (node (node (lf 14161240211) (lf 13087801408) (lf 14161240211) (lf 14161240211)) (lf 66524279119897) (lf 8120901705) (lf 3187075)) (node (node (lf 14832345243) (lf 138554169589866) (lf 14832345243) (lf 14832345243)) (lf 680003) (lf 8929278099347788546210) (lf 3277139)) (node (lf 7046897705) (lf 129206509478091) (lf 130307900137643) (lf 3187075))) (node (node (node (lf 15944059559947) (lf 16644333688) (lf 15944059559947) (lf 15944059559947)) (lf 1466419) (lf 133605361361107) (lf 68727597867061)) (node (node (lf 12282175639) (lf 1876163) (lf 12282175639) (lf 12282175639)) (lf 136902151184553) (lf 1558296054712647706) (lf 3244315)) (node (lf 1253521) (lf 1745101) (lf 128108608643239) (lf 3375457)) (node (lf 129204361732267) (lf 5167996941) (lf 132507057873101) (lf 105562780467216)))) (node (node (node (node (lf 1204363) (lf 15369175064) (lf 1204363) (lf 1204363)) (lf 12684992653) (lf 114912858300559) (lf 16040911023)) (node (node (lf 13892968591) (lf 12214362166) (lf 13892968591) (lf 13892968591)) (lf 93091568025198314593337364) (lf 14564368533) (lf 1693419988130136120)) (node (node (lf 14563877015) (lf 14362124374) (lf 14563877015) (lf 14563877015)) (lf 68723570745373) (lf 139103053766869) (lf 3506485)) (node (lf 1482921) (lf 127008023044231) (lf 66528037642313) (lf 3457387))) (node (node (node (lf 13355901063) (lf 119857237147676) (lf 13355901063) (lf 13355901063)) (lf 1071953480082866318) (lf 5436465169) (lf 1085498367919587536)) (node (node (lf 1204243) (lf 13825065018) (lf 1204243) (lf 1204243)) (lf 101717107957927) (lf 999917878962176150) (lf 1711436585126035516)) (node (node (lf 14698127515) (lf 16108003440) (lf 14698127515) (lf 14698127515)) (lf 450607) (lf 23623073880) (lf 3424585)) (node (lf 127005875364007) (lf 15638012041) (lf 1925227) (lf 3424627))) (node (node (node (lf 5033517067) (lf 13825064995) (lf 5033517067) (lf 5033517067)) (lf 106114751783057) (lf 63227757764691) (lf 134156727894226)) (node (node (lf 29139004497941) (lf 12885729344) (lf 29139004497941) (lf 29139004497941)) (lf 94300641405253634983526424) (lf 119311441764505) (lf 3293443)) (node (node (lf 1269911) (lf 138555109113976) (lf 1269911) (lf 1269911)) (lf 1728707) (lf 958565) (lf 3359063)) (node (lf 11342766217) (lf 129207314800843) (lf 1071986469458690218) (lf 3416479))) (node (node (node (lf 918828892453707914) (lf 105564793733166) (lf 918828892453707914) (lf 918828892453707914)) (lf 63225878437907) (lf 133605092909203) (lf 136905641320629)) (node (node (lf 118209782161559) (lf 16107044931) (lf 118209782161559) (lf 118209782161559)) (lf 9150449853405433594024) (lf 121510733439131) (lf 3195173)) (node (lf 12953297041) (lf 1630279) (lf 131407143526599) (lf 3490145)) (node (lf 1053937981860438178) (lf 14027432139) (lf 130307900154029) (lf 119856431841296)))) (node (node (node (node (lf 1597587) (lf 136349643374616) (lf 1597587) (lf 1597587)) (lf 11142049619144025096206) (lf 131405532684431) (lf 62129722695729)) (node (node (lf 26939175854093) (lf 119858981978166) (lf 26939175854093) (lf 26939175854093)) (lf 16443154611) (lf 1540279456911474758) (lf 136905641107641)) (node (node (lf 119309428007049) (lf 131955757547606) (lf 119309428007049) (lf 119309428007049)) (lf 139101174472861) (lf 1135028616763703500) (lf 3522875)) (node (lf 1876149) (lf 8486466157489704943750) (lf 132506789404873) (lf 3244397))) (node (node (node (lf 13745036271623) (lf 131951865233436) (lf 13745036271623) (lf 13745036271623)) (lf 62126769446959) (lf 7583965257) (lf 1085497268139327664)) (node (node (lf 5570224147) (lf 1876026) (lf 5570224147) (lf 5570224147)) (lf 828762948696850582) (lf 1777753) (lf 139104597410012)) (node (node (lf 1286173) (lf 16913309820) (lf 1286173) (lf 1286173)) (lf 1441187618913452080) (lf 1859683) (lf 3342667)) (node (lf 8486285992611741450374) (lf 58829174317131) (lf 1630362445917470794) (lf 3309941))) (node (node (node (lf 10403045515) (lf 14631067738) (lf 10403045515) (lf 10403045515)) (lf 132504104607917) (lf 63228026216531) (lf 133605831098546)) (node (node (lf 1237015) (lf 131954281152576) (lf 1237015) (lf 1237015)) (lf 106115288719529) (lf 136903762026649) (lf 3482023)) (node (lf 1826967) (lf 696397) (lf 2007269) (lf 3490135)) (node (lf 12416524425) (lf 8634058124478226456770) (lf 1941613) (lf 3539325))) (node (node (node (lf 43431850270727) (lf 117659421818926) (lf 43431850270727) (lf 43431850270727)) (lf 133602945163411) (lf 8929206032956583854226) (lf 139104933028053)) (node (node (lf 12282159239) (lf 16644595832) (lf 12282159239) (lf 12282159239)) (lf 4094124075) (lf 999920078253801626) (lf 3162407)) (node (lf 352291) (lf 56630687948871) (lf 1071984270166999206) (lf 3309923)) (node (lf 1417261) (lf 15906513101) (lf 139104127393965) (lf 136349106503696)))) (node (node (node (node (lf 4764852231) (lf 95667980976156) (lf 4764852231) (lf 4764852231)) (lf 131403519221927) (lf 8781650092566125297806) (lf 1657386792527724592)) (node (node (lf 10035389090457605750792) (lf 128655075131446) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 9002857885867424759956) (lf 122610110882003) (lf 136905573990584)) (node (node (lf 50029725442067) (lf 15369715802) (lf 50029725442067) (lf 50029725442067)) (lf 1135012671898681500) (lf 1135028616360984732) (lf 3522881)) (node (lf 88858040197222780681601030) (lf 99135754527527676485877768) (lf 128108608430249) (lf 3408241))) (node (node (node (lf 900803498022609030) (lf 11678277678) (lf 900803498022609030) (lf 900803498022609030)) (lf 62126769446929) (lf 132505178595529) (lf 1666395641519816786)) (node (node (lf 12013707411) (lf 16241279034) (lf 12013707411) (lf 12013707411)) (lf 100617260679318) (lf 5973401625) (lf 1139544861982818492)) (node (node (lf 10478164998020038606860) (lf 136354877866086) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 12953526449) (lf 106994141370980030466244642) (lf 3408207)) (node (lf 3288670247) (lf 58829979639883) (lf 131407546245347) (lf 3424633))) (node (node (node (lf 13624369291) (lf 16107044899) (lf 13624369291) (lf 13624369291)) (lf 132503030800529) (lf 102157552558725185994768402) (lf 66528306159669)) (node (node (lf 47832447000599) (lf 13826023502) (lf 47832447000599) (lf 47832447000599)) (lf 136901614297257) (lf 1117012018828214424) (lf 3244303)) (node (lf 122056126677134) (lf 1745091) (lf 1612345848116068390) (lf 3440987)) (node (lf 58826892337163) (lf 8634058124478159274122) (lf 68727060930637) (lf 10939924496))) (node (node (node (lf 96216999387271) (lf 126455514972206) (lf 96216999387271) (lf 96216999387271)) (lf 1482805) (lf 5704933397) (lf 9150688575524852891828)) (node (node (lf 7896026202252887867526) (lf 15369617486) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1548349) (lf 6241869901) (lf 3162411)) (node (lf 1400995) (lf 98531217821732469624815622) (lf 1071983720075411622) (lf 3424615)) (node (lf 7315365933) (lf 15906480269) (lf 16175194347) (lf 95667712540696))))) (node (node (node (node (node (lf 1204359) (lf 113259898847256) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 1504246261309030414) (lf 16040943823)) (node (node (lf 113811198697611) (lf 138550143057966) (lf 113811198697611) (lf 113811198697611)) (lf 3825639445) (lf 14295916693) (lf 66528306077753)) (node (node (lf 10330573028832560988168) (lf 136353267253326) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 68723570860061) (lf 6241820701) (lf 3162419)) (node (lf 1417379) (lf 127008023109831) (lf 66527500755017) (lf 3342697))) (node (node (node (lf 11208351879) (lf 13087506460) (lf 11208351879) (lf 11208351879)) (lf 131403384938639) (lf 5436465225) (lf 132507057856689)) (node (node (lf 14026940553) (lf 12885426234) (lf 14026940553) (lf 14026940553)) (lf 3691405335) (lf 122609976631495) (lf 1711436585663037532)) (node (node (lf 10404224881745549475850) (lf 138553095848026) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 532527) (lf 1827031) (lf 3342661)) (node (lf 127005875314855) (lf 14564335817) (lf 8855486620552901755048) (lf 3539313))) (node (node (node (lf 1812062219) (lf 12885426211) (lf 1812062219) (lf 1812062219)) (lf 106114751783081) (lf 1080978823225868432) (lf 134706483716275)) (node (node (lf 14161436819) (lf 113262583201856) (lf 14161436819) (lf 14161436819)) (lf 66524816023577) (lf 5973286937) (lf 3195139)) (node (node (lf 14832345229) (lf 133057014022256) (lf 14832345229) (lf 14832345229)) (lf 811075) (lf 827491) (lf 3342675)) (node (lf 7046766601) (lf 129207314784459) (lf 131407411962059) (lf 3219847))) (node (node (node (lf 24740957921293) (lf 16912769148) (lf 24740957921293) (lf 24740957921293)) (lf 63225610018867) (lf 133604958691475) (lf 112434676543674628493180980)) (node (node (lf 14429659287) (lf 15435874371) (lf 14429659287) (lf 14429659287)) (lf 136902151184537) (lf 1558296054712582170) (lf 3326235)) (node (lf 1581209) (lf 1876173) (lf 131407277777095) (lf 3408225)) (node (lf 129204227498123) (lf 6241787981) (lf 132507057873069) (lf 13087408144)))) (node (node (node (node (lf 1335435) (lf 126454038577176) (lf 1335435) (lf 1335435)) (lf 15906349229) (lf 114912858267791) (lf 16040714415)) (node (node (lf 7600842263877932630150) (lf 13087719478) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 12416622771) (lf 16443482325) (lf 1693419987324829752)) (node (node (lf 12416393365) (lf 15369683030) (lf 12416393365) (lf 12416393365)) (lf 139101174472885) (lf 139103053766861) (lf 3522871)) (node (lf 1876137) (lf 7896134315035445444742) (lf 66528037642281) (lf 3506539))) (node (node (node (lf 13356032135) (lf 15369207836) (lf 13356032135) (lf 13356032135)) (lf 1071953480082833550) (lf 62127843434513) (lf 1085498367919587504)) (node (node (lf 5570207763) (lf 14362001466) (lf 5570207763) (lf 5570207763)) (lf 101717107957911) (lf 972895731106496662) (lf 139104664527037)) (node (node (lf 14698111123) (lf 16242221170) (lf 14698111123) (lf 14698111123)) (lf 1432179869768663086) (lf 23623073872) (lf 3457353)) (node (lf 127005338427527) (lf 8560262142083443769480) (lf 59930565173323) (lf 3473779))) (node (node (node (lf 9597722763) (lf 13825761358) (lf 9597722763) (lf 9597722763)) (lf 132504104607919) (lf 47834460741651) (lf 134156727894194)) (node (node (lf 46731190542357) (lf 15369502784) (lf 46731190542357) (lf 46731190542357)) (lf 106115288719541) (lf 136903762043081) (lf 3326211)) (node (lf 1269903) (lf 1859779) (lf 1876195) (lf 3408215)) (node (lf 15637749927) (lf 120410416439435) (lf 1071986469458493610) (lf 3441021))) (node (node (node (lf 918828892453732493) (lf 11677491246) (lf 918828892453732493) (lf 918828892453732493)) (lf 92484965266054652776169490) (lf 133605361344659) (lf 139104664576213)) (node (node (lf 12282159251) (lf 16107724912) (lf 12282159251) (lf 12282159251)) (lf 9150418326558640242840) (lf 122610245066907) (lf 3227941)) (node (lf 12953264273) (lf 47834058006599) (lf 131407143526567) (lf 3514795)) (node (lf 8633859947400709554314) (lf 14832738507) (lf 139104396091597) (lf 15369109520)))) (node (node (node (node (lf 873787397950750854) (lf 138548666662936) (lf 873787397950750854) (lf 873787397950750854)) (lf 97318524510375) (lf 8781650092566125297862) (lf 62129454063665)) (node (node (lf 26939175854089) (lf 12214640694) (lf 26939175854089) (lf 26939175854089)) (lf 12685090997) (lf 1540279456911474710) (lf 136904835801273)) (node (node (lf 7969822186296669536392) (lf 133055269191766) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 139100905971869) (lf 995415378645057692) (lf 3162431)) (node (lf 1026919682631073954) (lf 1646665) (lf 132506789404841) (lf 3342701))) (node (node (node (lf 22541666230281) (lf 136349911810076) (lf 22541666230281) (lf 22541666230281)) (lf 62125695688721) (lf 5436416017) (lf 1990771)) (node (node (lf 5570256915) (lf 15435874362) (lf 5570256915) (lf 5570256915)) (lf 101167352135846) (lf 5973401685) (lf 139104597409980)) (node (node (lf 10478020865789331144716) (lf 128658296356966) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 106115557171377) (lf 63229100089443) (lf 3391821)) (node (lf 8486322021408760414342) (lf 43435877294091) (lf 1630362445917470762) (lf 3252619))) (node (node (node (lf 11476787339) (lf 15435874339) (lf 11476787339) (lf 11476787339)) (lf 132503030833297) (lf 50033618214931) (lf 2007157)) (node (node (lf 47830433718291) (lf 133053792796736) (lf 47830433718291) (lf 47830433718291)) (lf 106115288719513) (lf 977398781112287384) (lf 3514795)) (node (lf 1826959) (lf 11953940565911115726914) (lf 1892455) (lf 3539287)) (node (lf 15637881001) (lf 8043708269824413548682) (lf 68727060930667) (lf 3383707))) (node (node (node (lf 43433863553039) (lf 119858445107246) (lf 43433863553039) (lf 43433863553039)) (lf 819754100241744018) (lf 1744981) (lf 139104933028021)) (node (node (lf 14429642887) (lf 16913031292) (lf 14429642887) (lf 14429642887)) (lf 4094124059) (lf 990912328639266970) (lf 3211559)) (node (lf 417827) (lf 47834057990151) (lf 8781695141208057757862) (lf 3342691)) (node (lf 4094009387) (lf 14027432077) (lf 8855504637150434525356) (lf 138548129792016)))) (node (node (node (node (lf 2617434119) (lf 100066027552796) (lf 2617434119) (lf 2617434119)) (lf 131403519221903) (lf 8781650092566125265038) (lf 1657386792259289136)) (node (node (lf 10035389090457605734408) (lf 131953610063926) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1499191) (lf 119311441748167) (lf 1121530463204868280)) (node (node (lf 32437539397643) (lf 126458467762266) (lf 32437539397643) (lf 32437539397643)) (lf 1135012671898615964) (lf 14967070935) (lf 3547567)) (node (lf 88859811084653856798556166) (lf 14027399367) (lf 136905372803273) (lf 3441009))) (node (node (node (lf 900812294115631238) (lf 12214255651) (lf 900812294115631238) (lf 900812294115631238)) (lf 91880723694654925561987088) (lf 132505178579089) (lf 1666395641519816754)) (node (node (lf 12013723795) (lf 16643981370) (lf 12013723795) (lf 12013723795)) (lf 1515577) (lf 66526426882073) (lf 1958111)) (node (node (lf 10478164998020038557708) (lf 138553901154406) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 106115490054320) (lf 133606435250403) (lf 3440975)) (node (lf 3825541159) (lf 50033081278475) (lf 131407546245323) (lf 3449251))) (node (node (node (lf 13624500363) (lf 16107462768) (lf 13624500363) (lf 13624500363)) (lf 132504104607889) (lf 102158438020455122562727954) (lf 68727329415253)) (node (node (lf 10256632912558071889926) (lf 14362001475) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 136901614297241) (lf 1794139) (lf 3522833)) (node (lf 1286297) (lf 1679561) (lf 1612345298024710182) (lf 3473755)) (node (lf 58827831894059) (lf 1679437) (lf 68727060930605) (lf 95667175669776))) (node (node (node (lf 113809185431687) (lf 128654538260526) (lf 113809185431687) (lf 113809185431687)) (lf 3825639475) (lf 102762974726248130400632852) (lf 9298262528114529304756)) (node (node (lf 1253401) (lf 126457662455886) (lf 1253401) (lf 1253401)) (lf 35738222026781) (lf 8389369947) (lf 3309867)) (node (lf 1466531) (lf 127007486189767) (lf 1908841) (lf 3457383)) (node (lf 90673421238059478307651596) (lf 8707854109071898132620) (lf 16175194343) (lf 100065759117336))))) (node (node (node (node (node (lf 1335431) (lf 117657945423896) (lf 1335431) (lf 1335431)) (lf 11879686285) (lf 1504245711217672206) (lf 16040943791)) (node (node (lf 11745222791) (lf 12214288438) (lf 11745222791) (lf 11745222791)) (lf 7852204085) (lf 14832836821) (lf 1693419988130267224)) (node (node (lf 10330573028832560971784) (lf 138552290541646) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 68723839311901) (lf 6241755165) (lf 3309875)) (node (lf 1482915) (lf 118211393151111) (lf 66527500754985) (lf 3359083))) (node (node (node (lf 13355835527) (lf 113260167282716) (lf 13355835527) (lf 13355835527)) (lf 792729753094504590) (lf 62127843434569) (lf 132507057660081)) (node (node (lf 14027202705) (lf 548922) (lf 14027202705) (lf 14027202705)) (lf 3691307031) (lf 122609976533143) (lf 1711436585663037500)) (node (node (lf 10537361555) (lf 15435874405) (lf 10537361555) (lf 10537361555)) (lf 483383) (lf 1827023) (lf 3211591)) (node (lf 127004935774343) (lf 15638077641) (lf 9150634525732254580904) (lf 3359091))) (node (node (node (lf 5033287691) (lf 12886237248) (lf 5033287691) (lf 5033287691)) (lf 97318524493969) (lf 1728595) (lf 134706483585203)) (node (node (lf 7748434236364146507923) (lf 117660629778496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 66524279021593) (lf 8120901657) (lf 3227907)) (node (node (lf 14832607389) (lf 136355548954736) (lf 14832607389) (lf 14832607389)) (lf 1630403) (lf 860261) (lf 3391829)) (node (lf 11879653543) (lf 120410282221707) (lf 129207851638955) (lf 3375485))) (node (node (node (lf 42333143965709) (lf 100067235512366) (lf 42333143965709) (lf 42333143965709)) (lf 63225878454323) (lf 133605361377491) (lf 139104933028083)) (node (node (lf 100615582834823) (lf 15436636262) (lf 100615582834823) (lf 100615582834823)) (lf 136901614182553) (lf 1558295504352788506) (lf 3522845)) (node (lf 1581201) (lf 1876181) (lf 131407277777063) (lf 3440993)) (node (lf 129204361715851) (lf 7315496973) (lf 139104127639757) (lf 113259361976336)))) (node (node (node (node (lf 1597579) (lf 131951596797976) (lf 1597579) (lf 1597579)) (lf 8707709976289488486540) (lf 122609439695047) (lf 8855513644349823500462)) (node (node (lf 1187857) (lf 113261912113206) (lf 1187857) (lf 1187857)) (lf 12685058227) (lf 16443416725) (lf 136905641238745)) (node (node (lf 12416393353) (lf 126458199326806) (lf 12416393353) (lf 12416393353)) (lf 106115557073053) (lf 139103053717661) (lf 3211577)) (node (lf 1482925) (lf 8486430125394151096454) (lf 108807751456828358694338600) (lf 3539307))) (node (node (node (lf 7305658333200028598407) (lf 126454307012636) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1071952929991475342) (lf 7583965261) (lf 1085498367919390896)) (node (node (lf 1812127763) (lf 14630469690) (lf 1812127763) (lf 1812127763)) (lf 101717107859607) (lf 999917878962077846) (lf 139104664395965)) (node (node (lf 14698111115) (lf 16643981413) (lf 14698111115) (lf 14698111115)) (lf 1581121) (lf 23623041104) (lf 3162443)) (node (lf 127005875298439) (lf 1663051) (lf 59930565173291) (lf 3506547))) (node (node (node (lf 10403029131) (lf 14362001443) (lf 10403029131) (lf 10403029131)) (lf 132503030849681) (lf 63228026200147) (lf 134156727763122)) (node (node (lf 954848893111279762) (lf 126456722931776) (lf 954848893111279762) (lf 954848893111279762)) (lf 101717107974297) (lf 119311441666201) (lf 3350935)) (node (lf 1826971) (lf 630857) (lf 1908965) (lf 3424599)) (node (lf 12416589993) (lf 129206509461643) (lf 1062978719843958954) (lf 3473789))) (node (node (node (lf 1171471) (lf 13087653934) (lf 1171471) (lf 1171471)) (lf 100617462112403) (lf 8043744303020015894674) (lf 139104664576181)) (node (node (lf 14429642899) (lf 16241942642) (lf 14429642899) (lf 14429642899)) (lf 9150449853405299277976) (lf 999920078253867210) (lf 3309861)) (node (lf 105563586494608) (lf 56630151028807) (lf 131407143297191) (lf 3539297)) (node (lf 1053936882281627786) (lf 15906480331) (lf 139104396091565) (lf 126453501706256)))) (node (node (node (node (lf 1105927) (lf 10469269532) (lf 1105927) (lf 1105927)) (lf 131403519221931) (lf 8191291231262545068174) (lf 1657386792527921232)) (node (node (lf 26939175837705) (lf 15369420854) (lf 26939175837705) (lf 26939175837705)) (lf 16443187381) (lf 1540279456911376406) (lf 136905574121688)) (node (node (lf 1269787) (lf 136353804124246) (lf 1269787) (lf 1269787)) (lf 139100905906333) (lf 1135028616763703452) (lf 3211583)) (node (lf 1368103) (lf 7047028807) (lf 136904835915977) (lf 3285391))) (node (node (node (lf 40133852274697) (lf 138548935098396) (lf 40133852274697) (lf 40133852274697)) (lf 62125695672337) (lf 7583965201) (lf 64329148555347)) (node (node (lf 5570453523) (lf 15704342586) (lf 5570453523) (lf 5570453523)) (lf 101167352135830) (lf 5973401673) (lf 139104597278908)) (node (node (lf 10478164980977407000588) (lf 131956831289446) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 12953559225) (lf 106993846205060452603936802) (lf 3457357)) (node (lf 8486322024707295297670) (lf 58829979623499) (lf 1630362445917274154) (lf 3375481))) (node (node (node (lf 13624270987) (lf 15436374118) (lf 13624270987) (lf 13624270987)) (lf 106114751733905) (lf 63227757748243) (lf 68727597867123)) (node (node (lf 30238247673863) (lf 136352327729216) (lf 30238247673863) (lf 30238247673863)) (lf 136902151184567) (lf 1117012018962530456) (lf 3547567)) (node (lf 10403111055) (lf 1646787) (lf 1612345848116297798) (lf 3359067)) (node (lf 8560118009301034123400) (lf 8634004080183119200394) (lf 62129722712141) (lf 83572547584016))) (node (node (node (lf 9961448974183116652550) (lf 11677769774) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 1089970077883973778) (lf 6241820755) (lf 139104664330421)) (node (node (lf 14429905047) (lf 117661569302606) (lf 14429905047) (lf 14429905047)) (lf 3959840795) (lf 999919527894007962) (lf 3309863)) (node (lf 811043) (lf 56630151012359) (lf 1044962122311188646) (lf 3359079)) (node (lf 4094042157) (lf 15906611405) (lf 9298226494919463764140) (lf 85772107743256)))) (node (node (node (node (lf 11208302727) (lf 10469457948) (lf 11208302727) (lf 11208302727)) (lf 96218744414351) (lf 8781650092016033906830) (lf 132507192107185)) (node (node (lf 9731956873) (lf 133053121708086) (lf 9731956873) (lf 9731956873)) (lf 3825655859) (lf 119311441748119) (lf 136904768684216)) (node (node (lf 50029725442059) (lf 128657491050586) (lf 50029725442059) (lf 50029725442059)) (lf 1135011022027194524) (lf 14967070927) (lf 3178821)) (node (lf 100617059377319) (lf 14564270279) (lf 136905372803241) (lf 3457393))) (node (node (node (lf 900812294652502150) (lf 12215148598) (lf 900812294652502150) (lf 900812294652502150)) (lf 106114751783085) (lf 941365585509941392) (lf 1666395641519685682)) (node (node (lf 14161207443) (lf 16912449594) (lf 14161207443) (lf 14161207443)) (lf 66524816023607) (lf 8120901717) (lf 1949918)) (node (node (lf 10537361549) (lf 131957099724906) (lf 10537361549) (lf 10537361549)) (lf 581699) (lf 8634112179769926238370) (lf 3457359)) (node (lf 3825606697) (lf 58829174300683) (lf 130307900334283) (lf 3473785))) (node (node (node (lf 7453250302387237781643) (lf 16241680498) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8855234388183685070992) (lf 120410953392339) (lf 68727329415221)) (node (node (lf 10268893331) (lf 14362894422) (lf 10268893331) (lf 10268893331)) (lf 136902151184565) (lf 51133398278219) (lf 3277079)) (node (lf 1286289) (lf 1745097) (lf 131407277777123) (lf 3490139)) (node (lf 90067113590792198824411146) (lf 6241755211) (lf 110016824868412175078228012) (lf 100065222246416))) (node (node (node (lf 11745239183) (lf 131953073193006) (lf 11745239183) (lf 11745239183)) (lf 4094074931) (lf 14564368595) (lf 9298276040562678857908)) (node (node (lf 13745439023113) (lf 128656685744206) (lf 13745439023113) (lf 13745439023113)) (lf 68723839311931) (lf 6241869853) (lf 3506477)) (node (lf 1859747) (lf 113812943986823) (lf 66528037642343) (lf 3506535)) (node (lf 11879686315) (lf 1695823) (lf 16175194319) (lf 10201022488))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x177a4a6c4670951 0x10a4200494f8a92 0xcfc1a2855692a3 0x5c40bb855892a7) (w 0x255e1d2836892ab 0x256620f839d0835 0x20324adc7d50eed 0x131c407495d898e)) (q (w 0x1b5c38d495f928e 0x25764ae893a8e37 0x1e724b0c7bd0f75 0x18744b1c7bb0f7a) (w 0x259e1d284da92cb 0xda24b4c53d0ae1 0xc8c433496b899e 0x1ef43b3496d864a))) (q (q (w 0x14bc4b8c7bb12df 0x1a1a4bac68b12e7 0x1f543db49778afe 0x25ee3ea876292f3) (w 0x155c4bec95b0f6d 0x1c424bfc57f12ee 0x10dc3f747118faa 0x1d843774981926e)) (q (w 0x260e1aa81810e46 0x15744c2c6d30ef9 0x26260e482b6930f 0x17224c5c2730029) (w 0x16a24c6c349069a 0xfac4ab498f839a 0x264e3ea87989323 0x1a2a4cac3fd06d1)))) (q (q (q (w 0x1b543e0499792e2 0x266e3b1852e9333 0x25944bb499d8db2 0x267e21b852e92cb) (w 0x221a074c0e9095d 0x21a24d0c3210646 0x268e19283210116 0x2696192832110d1)) (q (w 0x201c27f815d1051 0x14b425c84c71212 0x1f0c38249a78a5e 0x26a607b815a8e0b) (w 0xfa4d5c2970cfd 0xe94257401f803e 0x264c3bb49ad873a 0x258c30c49af8c2e))) (q (q (w 0x26c62ea857f0d1a 0x26ce11580570b99 0x26d635f856f095d 0x1ad24dbc28d04e9) (w 0x18aa4dcc2010406 0x6ac2b949bb8bc2 0x26fe333864e937b 0x1d924e0c5fb0d7d)) (q (w 0x14b44e1c7c90f96 0x271e30686be938b 0x237e46f88510029 0x2726433808b111d) (w 0x23d444280810029 0x1b643e349cb90ca 0x273e3b6876a939b 0x1d0239fc7a10e7d))))) (q (q (q (q (w 0x1f543ab47418eda 0x524e9c76313a3 0x1f1a429c8e110a6 0x23d400a48e193a2) (w 0x211c00a48f590ca 0x210c00a48479186 0x1b3c39248439152 0x132e265896a93ab)) (q (w 0x21aa4b5c1ab0451 0x524ebc8c50c1a 0x13ba4ecc12d025e 0x1a2a4edc3490696) (w 0x154c35949999332 0x1ef43a749dd8aa2 0x27863ea874a93bf 0x20fc00a49e38f6e))) (q (q (w 0x1b5c380483f911a 0x26664cc87528e03 0xaea4f2c9df0e79 0x14341b449e78356) (w 0x27ae4f0876293d3 0x1f224f6c52d092e 0x134434d49ef8f96 0x27ce0e6819493e3)) (q (w 0x1baa4fac1d10d31 0x27de0c0870f0f8a 0x1b5636a876b0a59 0x22144fcc23f0329) (w 0x2212432c93310ca 0x652432c865048a 0xd52428c90d10a2 0x154c35a490d8e3e)))) (q (q (q (w 0x1b3c37849338aa2 0x1d2c24b46cf8302 0x27ee39c84048de3 0x27e24fec6670d35) (w 0x19ac4f949f9848a 0x5e434d869f0aa6 0x20c040887093e7 0x5e40be82ba93ff)) (q (w 0x280e040815a9403 0x28161a3834b0961 0x27ee3b186d913f5 0x281e045852702b5) (w 0x14c2504c24d0679 0x199c3264a0b9386 0x283e29e85ca941b 0x1ce2508c12d0029))) (q (q (w 0x28563b18a138faa 0x1d343acc7cb0eb1 0x1afa50cc4e3142f 0x1dec2ad4a1b8c16) (w 0x287e3338696943b 0x1d4250ec6d11439 0x125c2ad8a21930a 0x183429386be9447)) (q (w 0x5e40be82b4944b 0x28a61a38390944f 0x27e410d828f0569 0x1ef439e49f9944e) (w 0x6ac3058578944f 0x28b60d5822e9457 0x107420d839100ba 0x2472042c0850c1a)))))) (q (q (q (q (q (w 0x20da517c93908a6 0x15ea17ec2ff05fa 0x156a17fc347069a 0x27dc1654a318afe) (w 0x20ec43780148597 0x2814500801493ef 0x236c42680149403 0x34614880d0909b)) (q (w 0x236e2a685530c95 0x169a519c1790365 0x28d6317862d074e 0x28de0cf82450459) (w 0x28e62a785530d31 0x28ee1d283a90c61 0x107c1d283eb0889 0x1b4c3cf4a3d883a))) (q (q (w 0x21cc25c88828da7 0x80410685cc947f 0xd7c1b184449483 0x29163ea87869487) (w 0xbb2523c9630d19 0x13da524c189031e 0x1eaa525c3af088e 0x1f543d34a4d8f7a)) (q (w 0x1e9a528c799149f 0x1edc34649cd939a 0x1aa436887cc94a7 0x15442fb46d18f76) (w 0x1f364f787b88bef 0x1ba452ac7c30d81 0x1a2a52bc1810002 0x293c3db4a598cb2)))) (q (q (q (w 0x1f2c3bc4a5b8c7a 0x1b0400047a98f52 0xe7451446c18d86 0x3cc07680148d87) (w 0x1b643c385b494bb 0x1b0e361841a8f0f 0x29861e68a5f883e 0xcf2531c1ff03dd)) (q (w 0x299e12c8a65863e 0x21aa534c1890316 0xda215fc867057e 0x1b5c3894a6b8876) (w 0x1c4e32b86a88daf 0x29b628483050d51 0x1502537c0d302b5 0x1f1a2a0c17f0a9a))) (q (q (w 0x25c434647118e22 0x15fc34645318a62 0x264e4c9873894e3 0x1872539c6550d65) (w 0x17843594a47948e 0x27a628589e894eb 0x1ada53bc4890cf5 0x174c5394a798526)) (q (w 0x1e843c54a7b8c76 0x804102822a94fb 0x2a0602c822e94ff 0x1ad20eec1dd0b6d) (w 0x11c2541c5d30caa 0x10ec20e44718906 0x189e31385f4950b 0x1eae3d587bd0f11))))) (q (q (q (q (w 0x18aa543c5930c55 0x123435c4a898ba6 0xd241a584f69517 0x10dc2bf8530951b) (w 0x2a3e32a868a8a63 0x2842397c7c30e5d 0x27da508c92311e6 0x186a548c0890116)) (q (w 0x17543554a938462 0x2a5e4f08798952b 0x236254cc4130d7d 0x119c27b4a9b8baa) (w 0x2a7e2ea861a953b 0x28ca550c7bd0ef5 0xe1420f49899312 0xb42584aa38c12))) (q (q (w 0x121c1b44aa58052 0x22c306841a954f 0x2aae29a89869553 0x13c24bcc9790e71) (w 0x4b40ad4aad87da 0x18bc0e885a6955f 0x17fc35f4ab18c56 0x2ad61c384b09567)) (q (w 0x1e9e36c87a70c75 0xda255bc5cd11a1 0xa5c33e4ab98902 0x1a2a55dc6970d3e) (w 0x2afe32b8abd897a 0x16ca560c201044d 0x15f434f4a7b94f6 0x1a6c0ea85a49587)))) (q (q (q (w 0x79c1174ac58d2e 0x2b260d88572958f 0x2b2e306808b083d 0x524c4c9890575) (w 0x18723fcc8030ff2 0x1f1c35548038f3a 0x295438f46d98db2 0xcc52ac3550002)) (q (w 0x41406680c9006e 0x181c29f4acd8206 0x73c0ca4acf8c16 0x60e0c1801495a3) (w 0xad2569c57d0d31 0x6ce0c582cd0366 0x20a256ac4890d65 0x14fa56bc9090242))) (q (q (w 0xe7c1c6453f8a9a 0x145c1b1851895b3 0x14663b687a28a2f 0x192a074c4cb01d1) (w 0x133434b4adb891a 0x75434d4add8b42 0x180c5074adf8d2e 0x3c407c8014941f)) (q (w 0x2ab655684f695c3 0x412571c26f056d 0x2952572c035058e 0x15e2573c3b1077a) (w 0x192a574c3a7073a 0x16c1eb4aeb8a7a 0x652576c4f109de 0x2b7c3598295041a))))))) (q (q (q (q (q (q (w 0x191c33d4aef8d36 0x1b643ab4af18526 0x195434346d989c2 0x2bce2b8864b0afa) (w 0x14a257ac2590c59 0x2be62018af7942a 0xfa57dc5d50b65 0x860e980210746)) (q (w 0x125c01fc9eb0a5d 0x2aec3358ad095fb 0x2952568c6970d3e 0x186257fc4550892) (w 0x1d5c3ea87990662 0x1d72198c4e10db2 0x16e4270878b0f42 0x17c41b446d98776))) (q (q (w 0x1a322f8ca3b0c5a 0x15fc3c5c4c712e6 0x148c1c284b09603 0x2c1627e84e49607) (w 0x2c1e02d80530835 0x138c584c9d30a55 0x18ec3b687ae9617 0x14643b54b0d8ebe)) (q (w 0x2c3e14982748a33 0x1a7c588c5e90cfd 0x2c3c0d282ab032a 0x15cc32586530526) (w 0x2b641af83a108de 0x14f435e85cb071a 0x2c4e2f285a8961f 0x2c563388669032a)))) (q (q (q (w 0xaac0ca869b1625 0x192c326847f04e2 0x2c4e0e68369162a 0x2c5e437852508dd) (w 0x194c1498b110329 0xd7c2cb8b170c96 0x15ec0e681b11626 0x21bc43c883b0ae2)) (q (w 0x2c3a588c53d0d7a 0xf441e48b110a4a 0x20ec2e885cb079e 0x14f435e886f10f2) (w 0x98c32743c98016 0x2c4650a8400961f 0xc9c4344b138a5e 0x221258cc867162f))) (q (q (w 0x26743bb4b1b8bc2 0x13f4442499d8aae 0x2c7e2f28194963b 0x1a6c56f8ac5051a) (w 0x21ac17181949643 0x15f44db86989647 0x1d4c3b6877f0aae 0x1fea592c83b092e)) (q (w 0xdcc59284d301b6 0x2c8425984c910e6 0x19a4325864f0a66 0x21ec43388791076) (w 0x2c6e58d887e964b 0x1d3e3a7896f0a55 0x19a42648b210c9d 0x2c9e214861692df))))) (q (q (q (q (w 0x25be3348aeb12dd 0x694594c5950ae5 0x19b40ca85f91657 0xf2432581e50ce2) (w 0xd8c43c883b0a7a 0x131c29541e58d7a 0x109406c8afe965b 0x14bc24b849309f6)) (q (w 0x1e843b187510a56 0x155c3bb877d0faa 0x21ac16b86990afa 0x21dc41c886d134a) (w 0x13d443a84fb86e6 0x12cc26984870ff6 0x192c32785331642 0x10c43c883b0cd2))) (q (q (w 0x149c438887310f6 0x13d658c81e50a4a 0x14ec57385850aad 0x436587610ee6) (w 0x1df61b980d901aa 0x1df4597c1650ff5 0x2c4c3b5876d0efe 0x59c3ee842b0a5e)) (q (w 0x10c43b883910da 0x2c74295477d86e6 0x1f5443f87630bc2 0x125c57e874b0852) (w 0x16ac4d2886b0efa 0x1df6439887106e6 0x1df458ec52110e9 0x18d44418475147e)))) (q (q (q (w 0x2cce0e38a329663 0x2cd63b9853b0aad 0x149429384f51661 0x13d658c81e510f6) (w 0x1fec27d89d910e9 0x193c59084b309a6 0x21bc43c883b0cd2 0x2cc60f2887b0086)) (q (w 0x139400e858515cd 0x1d5c2ae8557092e 0x1db43ea877f0e96 0x2c2c3b5876308aa) (w 0x21d440d84ff0a56 0x21b451f85210252 0xdcc08b88771072 0x11d4441887310e2))) (q (q (w 0x1af402c85d10a66 0x21c459881e510f6 0x1642e885330a4e 0x1af4292887309ea) (w 0x28fc3be41e59632 0x13d6441887b08ea 0x13d20a4c1491035 0xf2432586690a4a)) (q (w 0xf4402e85bf10ea 0x79631a81e5079e 0x1f243e587650a55 0x13f41e8c6a50793) (w 0x174410181e889eb 0xe3c256477d8d7a 0x18c2256c52315c2 0x15f421082b51666)))))) (q (q (q (q (q (w 0x1a1c29482bd10fe 0x1ee43b2868b12ee 0x13f435287c90f96 0x28fc58e887b0d7a) (w 0x19b444284ad1106 0x193c32a84890cd2 0x14f458b886704e6 0x79400a85d30efa)) (q (w 0xf52256c83b10de 0x12b443785270a42 0x1bc20f2c1e506c6 0x59c3ee44ad8faa) (w 0x21ac589842b0de3 0xdcc27d89a5077a 0x14cc58e887110e6 0x149c4388b250c96))) (q (q (w 0x2c8425984d30ff6 0x20ec334896f0c9e 0x21ec0f2800510f2 0x19b427a888489a7) (w 0x146430b44fb8caa 0x1ee6214877d8a56 0x652392c72506a9 0x21fc15c85e505a6)) (q (w 0x155c2ae857f032e 0x2c6a4b7c8791076 0x14ac29784fd0852 0x2c6e3ea876315c3) (w 0x14cc138896f0eee 0x21ac27d864b0c9e 0x20ec43a8a5d134a 0xdcc00185d310de)))) (q (q (q (w 0x1484433887110e6 0x1574153849692df 0x1db43ea877f0e96 0x2b84592c76b0ec6) (w 0x13ec325853306e6 0x21c443985d310ea 0x220c51f896f0a42 0x79426985270a4a)) (q (w 0x69c59444d390f6 0x15ca0d3c1950bf2 0x2c542b8896f805a 0x19c433681a70312) (w 0x134c1b1853d0c96 0x21e441d86bd03ca 0x79630286be834f 0x2c7c56244d3834e))) (q (q (w 0x26dc34d4ae195be 0x155c4be868c962b 0x2c7e43d887f0afe 0x1afa4d7c9af0aad) (w 0x2cc63258b298b76 0x2cde2548b338912 0x2cc259cc59f0d31 0x26ba59dc1a70cd2)) (q (w 0x1d4a59ec57f0852 0x13ec59847538eda 0x2cec51f8b3f8ba6 0x134c437838f166e) (w 0x7a2269c1a710ea 0x276259bc2750016 0x13dc4ecc83b10de 0x52269c1a709a6))))) (q (q (q (q (w 0x12ac1c780bd079e 0x16f435f4b3b8952 0x134e26981a71683 0x15fc4bb89630c2d) (w 0x21aa5a1c87b10fe 0x1c743864b4582ca 0x12a401584aa8e1b 0x21aa599cb33168f)) (q (w 0x69c59f4b49934a 0x9c20a4b3f90ea 0x20ec58a4b4b8836 0xb7434d4b158cd2) (w 0x19a43fd864f162a 0x21cc0028a3f0976 0x12cc0d384d31666 0x1f4435544d3967e))) (q (q (w 0x14ac58ac76b0eda 0x2cfe43c8ac49667 0x69c277848d1661 0x10a45a144d389a6) (w 0x2d042694b3190fe 0x96419e44d3834e 0x180c0d386be9683 0x12cc34f41a789a6)) (q (w 0x10a430b85290afa 0xb8c30284d390e2 0x2d0e4b6886b0d7e 0x2d365a3838f0951) (w 0x21c45a7c4290a59 0x1d9435f860516a3 0x195435287c90f96 0xe425a9c8850c96)))) (q (q (q (w 0x12c25a5c4151696 0xac15c4b5581ee 0x2ca45a94b57805a 0x13f42f1887f0ba6) (w 0x69c1b485e7110a 0x186a594c87910de 0x25b45914b538852 0x1df42be8699051a)) (q (w 0x21e441d8ac50966 0x149451f4b2390fe 0x2d66441857f0efa 0x1af429183910831) (w 0x1d943cd84d30723 0xc02a87c90f96 0x19fc0f486a505b6 0x21bc32585d10caa))) (q (q (w 0x20ec0ca86bd110a 0x15f43be441990f2 0x2b1416d86990966 0x21c42148b5909a7) (w 0x65420c86450a4e 0x174c41d8b1904e2 0x21fc2f583f307de 0x221427e85e310f6)) (q (w 0x21bc0d383690bce 0x2d4220ccb2910f2 0x1f243e587650a4e 0x106432786550d4a) (w 0x21fc2e984fd1652 0xda42f388850bc6 0x106643c886f034e 0xad415b80291465)))))))) (q (q (q (q (q (q (q (w 0x26be2be89ae9653 0x106443a852109dd 0x69c1b483f707de 0x2cda20cc87910de) (w 0x19fc2cc8573034a 0x194c2e88293032a 0x106429e86030c96 0xda41f785e70bd6)) (q (w 0x21bc43c883b034e 0x106621b852c834f 0x2d0a591c6471645 0x1f243e587650f36) (w 0x195433586a5032a 0x193259bc8791076 0x2cdc35f85bb1646 0x174c0f288710852))) (q (q (w 0x652591c87f034e 0x134e323827109a6 0x27cc3b284b30a51 0x1f2416d87cb056a) (w 0x195433586a5032a 0x21c421484d30c9a 0x21e441d85bb0c0a 0x134e43f81a70ba6)) (q (w 0x138c3e4c9d30a59 0x2d0e4e286aa966f 0x13f459184d30d7d 0x134e2f385eb110a) (w 0xda423f84831589 0x69c437887909a6 0x1e843b4852c89a7 0x2d4630b8b238f3e)))) (q (q (q (w 0x18144388b598852 0x179c44286bf09fa 0x134c441857f0ba6 0x124a5adc87b10fe) (w 0x10a41b98617152e 0x1e843b4852e952f 0x2d7630b879f8f3e 0x21c43028b4b0842)) (q (w 0x11844398a3f152e 0x220c2bf8b5b06d2 0x21bc43c887f09a6 0x21ec0d384470ba6) (w 0x124c58d874a89a7 0x134a58dc87106e6 0x11fc59f44d39382 0x1bc259fc1a70906))) (q (q (w 0x1df443586f1886e 0x21fc2bf84fd0662 0x1992198c5d310f6 0x14ec4bf8b1f050e) (w 0x10743b987b306d6 0x1f74391807d0ec2 0x10cc21b842f06aa 0x21dc41c886d0842)) (q (w 0xcc45ae887f10f6 0x2a5c43883cf002a 0x2cfc4418a3f0afe 0x16ac31a883b10fe) (w 0x16f41d784470ba6 0x1184439846508ea 0x21e443783ef06d2 0x14aa03ec87b034e))))) (q (q (q (q (w 0x1f543b18b21147e 0x221427e84e10eae 0x120c326807d0bc2 0xfbc1b4846108fe) (w 0x20ec26983af0b7e 0x69c223886f10f2 0x10a401f849280fb 0x1a7c29d89ae807f)) (q (w 0x6543b082e70ee6 0x1fec1aa866b0e46 0x12dc25d84b5158a 0xdcc01f84b30663) (w 0x21b430288710852 0x21e443b883b1072 0x111c2e985ab0c6a 0x119643f887b034e))) (q (q (w 0x190c2e8805903d1 0x11941fb84f31076 0x178c1f783dd0bd6 0x21e4437846306d2) (w 0x1f443a846710e6 0xfc2598ac5034e 0x11945a5887106e6 0x21fc1f783dd0bd6)) (q (w 0x119c439887b07e6 0x118c1b485e3088e 0x21bc0d3807d10ea 0x18145a5446590f2) (w 0x15fc54b887108eb 0x21fc2328883147e 0xda41f785e307e6 0x21d4233846310e6)))) (q (q (q (w 0x174c437887900fa 0x1f643d81a7088e 0xd543b887c30e3d 0x220c2bf8b5088cb) (w 0x27143528655158a 0x10a42f3888509fa 0x126c438887506d2 0x21e4291851d08c2)) (q (w 0x21ec0d385d310de 0x1f225ac87f00fa 0xcc451f44d38a4e 0x10a41b9803f0966) (w 0xf742f584d310e2 0x21dc41d883910da 0x174c2d5863510f2 0x21fc43d81a7088e))) (q (q (w 0x21c2198c4b510e6 0x15fc54b84d38a4e 0x120c5628883147e 0x21cc198836908fe) (w 0x174c4378879096a 0x1f443d81a7088e 0x73c15c433190fe 0x2b8416f8b48896b)) (q (w 0x120c23f883b0d36 0x21bc19885e306d2 0x12522dec1a710f2 0x2c6a2dfc76713be) (w 0x111c2de8a3f0a4e 0x21cc231887500fa 0xcc42f1836908c2 0x21ec0d3887910de)))))) (q (q (q (q (q (w 0xcc605f82b680fb 0x16642b981c90d3d 0xda42f581948b7b 0x1a6c321c4830cd6) (w 0x1996301853d0b7a 0x174238fc28d0329 0x15f43dc475783d2 0x1294291857110e2)) (q (w 0x1ee60d285728f67 0x26be33582710c99 0x11fc2408aef0d6d 0x27162f3866706d2) (w 0x1f454bc6030d7d 0x14f42de864295c3 0x69c259807d0c06 0x2bbe41d887910de))) (q (q (w 0x22142e9865509e9 0x21e443781a7138a 0x2c2427044f59076 0x80c2e883af1613) (w 0x1ecc23783630bf2 0x174c27a864d018a 0x1f4301853d088e 0x13f426e8ae110fe)) (q (w 0x21bc0d389c5110a 0x26da27ac83b10f2 0x21cc25d87fb05ba 0x6542f5836908c2) (w 0x1994326828d018a 0x13d42598aef0b7a 0x69c03e86030a7a 0x13d641d887910de)))) (q (q (q (w 0x1934148828f0291 0x1df432181950a12 0xdac2b8857d0b32 0x14f422385d3007e) (w 0x2714442807d0c06 0x20ec43c886f034e 0xb840ca403f8852 0x12ec2de86650ff6)) (q (w 0x17ac1fd803f0966 0x147c439836910e2 0x13b4233846309d2 0x20ec57084f510ea) (w 0x14f40d3886f10f2 0xfe43f807d0c06 0x15c42b9802d0719 0x15c44c7857a8293))) (q (q (w 0x10a42be86168523 0x1e6429388710292 0x28fc249874b0faa 0x21bc57084a510e6) (w 0x21fc0d384470ba6 0x180c01f829106d6 0xfe43c807d0a7a 0x15ea170c3d50ead)) (q (w 0xb84001838d0362 0x5242ca819504e2 0x2a5a170c6030a7a 0x120c32682e10a4e) (w 0x178c1b4846308c2 0x21e441d803f0bca 0x1f429e81a710de 0xe3c5aa8b18807f))))) (q (q (q (q (w 0x2d2203ec60510de 0x2c6407c82b905ae 0x1aca03ec07d154a 0x1f435f41a78cce) (w 0xb860f28b4c80fb 0x14b203ec52500f9 0x1d8459a44a58ec6 0x457f86cb0b02)) (q (w 0x125c1de84550032 0x1d2c4a884050926 0x1db43ea877f0e72 0xdcc294876b0ec6) (w 0x7342d244e98852 0xae427ac69f09db 0x1fec321c2dd01c6 0x21c427484b30976))) (q (q (w 0x21dc41c886d03ca 0xf742d5863510f2 0x13f4439887b10fe 0x1a7c0b284d48ccb) (w 0x21ac16b82b909da 0x20ec09789a514ba 0x21e44378369155a 0x21bc1b4866510ea)) (q (w 0x199658c807d10f2 0x1d5e33582710c9d 0x21d43d9c4e910e1 0xfc44f484b308ea) (w 0x69c56284f907da 0x21b433288850cce 0x16ac31a88771072 0x21bc1b483dd10f6)))) (q (q (q (w 0x21fc03e887310f2 0x190c4b64665807e 0x12ec3fd816510d6 0x21b427e84e90966) (w 0x21ec43c88771072 0x190e438887310fe 0xf742d586350a4e 0x1f443c886f06d2)) (q (w 0x263e3328b1d0cca 0x21c400180550721 0x173443a84e903d2 0xfc44f48a410966) (w 0x1ad456284f907da 0x263c4428667034e 0x1f443986650d7a 0x21dc41d883910da))) (q (q (w 0x21ec01f85ab0c6a 0x21e4437836907ba 0x3ac26d407d90fe 0xd521c8c4a90962) (w 0x1d841b786658e46 0x60429986ef0aae 0x198433181bf0c96 0x25dc346861d0caa)) (q (w 0x1db43e0877f0f46 0x1df429485dd0ed6 0x13ba391c4290afe 0x13e427e8875078a) (w 0x21c45a684b30e46 0x21dc41c886d03ca 0x21bc1b483dd10f6 0x1f4441887f10f2))))))) (q (q (q (q (q (q (w 0x194c149867e931f 0x275437c467f8c96 0xa8c0de819b06aa 0x1564330837106f2) (w 0x1dfc4bb868d0aae 0x14a43b5876d0f82 0x21c41e184750842 0x21b451f84fd0e46)) (q (w 0xf7443788771072 0x21cc43d88830afe 0x14cc43f886f06d2 0x21e403e86a10cfe) (w 0x28fc39142a3931e 0x13e41f8847510e2 0xa8c43a83c509de 0x21dc41c886d131e))) (q (q (w 0x21bc1b483dd10f6 0x1f4441887f10f2 0x1ef40fc88028547 0x2cc43c887bb0bbe) (w 0x1dc432a87c30d0e 0x21b4299853b0c96 0x16ac31a88771072 0x21fc214887b0afe)) (q (w 0x21ec2bf899c88eb 0x12c22efc87f0852 0x11d42ef836b01ca 0x21c45a684b309b6) (w 0x21bc1b483dd03ca 0xa8c03e888310f2 0xdcc23a85de8df3 0x28fc0f2847590e2)))) (q (q (q (w 0x21cc44183dd10f6 0x263e07e80dc9007 0xda415186f91005 0xa8e03e887910de) (w 0x134a37cc9710d0d 0x20e443684fd0e46 0x220c1ee887b10ee 0x200c29384749007)) (q (w 0x21fc1ee887b147e 0xa8c29288731106 0x21e4437836900fa 0x270403ec2a3163a) (w 0x18ac2cf81948547 0xfb41f8828f1482 0x199c0d3864f0d6a 0x149c15144758bf6))) (q (q (w 0x271650a852c9007 0x149415149d58806 0x219c34882b894bb 0x65c06982a70c96) (w 0x155c2ad84970a66 0x1db43ea877f0e96 0xa9e2be876b0ec6 0x21ac0ca875712d9)) (q (w 0x10ac3ee825d04aa 0x18bc2cf82a70a52 0xdcc43c883b0c56 0x65417382b892db) (w 0x2b443ab819709aa 0x1dfc0ff88670aba 0x14cc3b6862d164a 0x1734069876b054e))))) (q (q (q (q (w 0xfac4f685290b92 0x13f42fd896d0842 0x21bc1b48475110a 0xdcc41d8879007e) (w 0x26945a242e790e6 0x21cc17384bb0ff6 0x21ec401887114ba 0x112457342e780fa)) (q (w 0x124c2c2801d08aa 0x1d2c2ab855d0802 0x1db43ea877f0e72 0x14a44f6876b0ec6) (w 0xc4c5a4401d86e6 0x13fc442881b0d72 0x21cc51f801d09fa 0x21c42e485330a4a))) (q (q (w 0x108421c83eb07e2 0xa8c17388831562 0xfc43b883910da 0x21e4437836910f6) (w 0x1afa03ec07d0bf6 0x27ec29742e78a42 0x21d429082a288eb 0x1324170407d80fa)) (q (w 0x1ce44a842a390de 0x13a43b183b10faa 0x69c44284fd0a52 0xdcc21484b3090e) (w 0x17ec438887f158a 0x21dc41c886d0c0a 0xfc2d5863510f2 0x1d7a170c66910f6)))) (q (q (q (w 0xb8435f474b8eda 0xa8e03e82a310e6 0x2b14170c48709dd 0x21d435f85fb0b8a) (w 0x19a432588790546 0x1d5e29282a380fa 0x10a41d88af712a1 0x149c438864306e6)) (q (w 0x21e443f8ac50966 0x21cc334887b0c6a 0x7fc38f464389fa 0xa9c316869904b6) (w 0x25b4210843f0a52 0x1af432788791076 0x2d22153c87106e6 0x12ec34d87fb05ca))) (q (q (w 0x149c153871f8966 0x14a2153c4fd10f6 0x1af44b684211622 0x149c438871f06e6) (w 0x190c15385cd075e 0x19a41b1803f0b56 0x21cc15186bd00fa 0xa9e27e887b0eae)) (q (w 0x2b7c0ca83111691 0x69c35a8487051e 0x21e441d82a7110a 0x1f4334864f007e) (w 0x1722151c2a3163a 0x2d1c5a68b3b0c0a 0x13f42ed84e8854f 0x190c4e0887e8c87)))))) (q (q (q (q (q (w 0x28fc0f2887109f6 0x21b432282a710e6 0x21bc43b883b1072 0xa8c01f85ab0c6a) (w 0x19b4442848910f6 0x17ec55842a780fa 0x25fc210887f09f7 0x21cc51f8373003a)) (q (w 0x14cc0f28871169a 0x21b427e82a70ca6 0x21bc43c88771072 0xa8c441887b007e) (w 0x19b444284890caa 0x25e44bb42a780fa 0x1084589464392a2 0x190c43f85fb1562))) (q (q (w 0x2d344398a3f06e6 0x13bc1d783cb10e2 0x21bc43c82a710ea 0x21ec1518883007e) (w 0x1f424684890caa 0x1c7e2ed877c854f 0x15fc43a84fd0e46 0x171443f84ef0852)) (q (w 0x21dc41c886d0bf6 0x220c0f288710d7e 0x12cc325887b0546 0x1f424386b3110a) (w 0x177a3abc03f054e 0x192c2998883147e 0x21c443983730bf6 0x14a23afc87b0c0a)))) (q (q (q (w 0x2d343af48038852 0xa9c151886f0c0a 0xf52153c6bf0eae 0x1d5e2e585c900ba) (w 0x1d7e27e87670a55 0x15fc39184290e3d 0x1eec3de875e8e3f 0x2cf4351897e8e47)) (q (w 0x1dea351c3730e3e 0x14cc2ef471f944e 0x177e43d83730c96 0x13e427e86b31109) (w 0x21dc41c886d003a 0x1dde4bd8776803b 0x21ec316857d1339 0x108400e8b1c8ef7))) (q (q (w 0x21c451f85df1562 0x1af4441887b10f2 0x149c325853310e6 0x7601f82a3054e) (w 0x17222efc2530329 0x1a8c3218533075e 0xebc589464386e6 0x652351c6bd0b92)) (q (w 0x14cc3bd825b04aa 0x2ac4210843f0d46 0x21c41b9864310fe 0x21dc41d883910da) (w 0x28fc35e887b10f2 0x1954338866d110a 0x220c1538873003a 0xa8c01f807d06c6))))) (q (q (q (q (w 0x21fc391897684ab 0xad415f425b90f6 0x7fc0ca8af5038e 0x1a1c15e857d0c5a) (w 0x19143b687c10d16 0x14a42e685c90ed6 0x96c55884210812 0x95428f887509fa)) (q (w 0x19c43368885147e 0x21e441d801d0caa 0xa8c44182a70d7a 0xcf200ec03f00fa) (w 0x149400e407d85f6 0xdcc200401d854e 0x96e1b9895084ab 0x9cc0c485a91591))) (q (q (w 0xa8e1c4801503d2 0x1a1a153c20103d1 0x21bc0a48a3f0afa 0x2f400a46439106) (w 0x190c28e84ab168e 0x254439c87d50f6e 0x21bc41d887107aa 0xa441b5887f075e)) (q (w 0x20ec14882a310f2 0xa4602e886f10f2 0x1d9c31784210a5d 0x1eec0ca87bd03fe) (w 0x52451f86430b2a 0x21e41ea86bf0a3a 0x20ec02e829310de 0xd8c24486690522)))) (q (q (q (w 0xa8e329864b0caa 0x1a2c1c4898b057d 0x1d7c3de87bb15e6 0x194c437883b147e) (w 0xafe441864b0caa 0x18bc15f85950bbd 0x103c20485230ae2 0xa8c1e588750d7e)) (q (w 0x19b433488850522 0x21e441d83630912 0xa4c32a8a0f00ba 0x14f42e4864b0ca6) (w 0xa4600e8603007e 0x6540ff833d1691 0x21e441d85990d22 0x9cc0d842a38526))) (q (q (w 0xb425080150b7a 0xa8c2b885730292 0xa9c32586b90cfe 0x20ec507865300ba) (w 0xa441b483c307da 0x14f42e4887910de 0x1afc00e8603007e 0x15620d8c01d0c06)) (q (w 0xadc4334291832e 0xafe046815a8547 0x1a6a1e1c36b0809 0xd342a0440985ae) (w 0x7e0e5801e8943 0x14fa068c0bb01a1 0x5f413b453f82fe 0x6de0bc81b684ef))))))))) (q (q (q (q (q (q (q (q (w 0x19ea237c34b08dd 0x154c33e45418aa6 0x150e0bf85428b7b 0xe321c9c3470725) (w 0xd2c239438d868e 0x7a60bd81e888e7 0x7ba0f5c17b03d5 0x5ec0f641ef82f6)) (q (w 0xf561a483d483db 0x9e20dac1790369 0xd1c1c7427982fa 0x177e2a98678871f) (w 0x26aa13ac17d04e9 0x5ec0f846438aa6 0xf661a483d883e3 0xf5a2fac5510be9))) (q (q (w 0xd241e943d78692 0xf6e1a483da87a7 0x168a33cc3491321 0x153c2d245a38a9e) (w 0x16a62a785a88b4b 0x169a2fcc5510bf1 0x5f44db45a78a9e 0x19f628e8a9c8cf7)) (q (w 0x2a42351c5271551 0xd2c23847238106 0x1ce62a98a7688e3 0x2b2a3afc17b14c5) (w 0x5fc567476b8a4e 0x1dee1a38ad88edb 0x2c5a3ddc55315e1 0x5f415347d58656)))) (q (q (q (w 0xdee19f837a854f 0x163a1e0c3410781 0x5d4136458f8a8e 0x66e0b8819a82eb) (w 0x116a136c34308b9 0x5cc0ef445b8686 0x5c60b8819c83bf 0x14da0cec1770a71)) (q (w 0x5dc29d445d82ee 0x148e2918ab48a6f 0x2b1a29cc5510c4d 0x218c508453b8102) (w 0x6ce0c381b28c4f 0x2b9a042c00f0109 0xd0c57f43418682 0x1b2e36580008687))) (q (q (w 0x2366c6cd0001 0x1b1c00046c58d8a 0x636480008d8f 0x602364c6e90301) (w 0x1bb40c046e98dd6 0x60637781808dd7 0xa2a0fec6ff03f9 0x1c5c196428b8e16)) (q (w 0xcb638a832c8ddb 0xe6a1aac72106a9 0x1cac1cd46ef8e5a 0x1bfe39b83e88737) (w 0x11f21f4c73507d1 0x1d2423e470b8e8e 0xfa63e583e888fb 0xe6a385c7cb0e15))))) (q (q (q (q (w 0x1ef423e439b8f7a 0x1bbe3d086ee88fb 0x1b7237fc7a10dfd 0x1c7437046dd8e3a) (w 0x1b9e38e86e68dc3 0x1bca38ac7c30ee1 0x1f0c37d46f38f86 0xcb63e1832c8df7)) (q (w 0x1ba2362c7c50d89 0x1ed436346e98f8a 0x1bae3da86ea8d8f 0xd52000c7970001) (w 0x1d8439843558f2e 0x1b2e3b086ca8e2f 0x1b92332c7610cc9 0x1c6438446e58e32))) (q (q (w 0x1b3638c86cc8e13 0x520bcc1790029 0x5fc00a4187830e 0x5ee0bd801482ff) (w 0x520bec17d0029 0x215c00a4185830a 0x1c7642f80148e33 0x52390c85d0029)) (q (w 0x218c00a472b9032 0x1cc642c80148e5b 0x65200ac7db0029 0x340ca4007800e) (w 0x460088194801b 0x6720cac8490329 0xd1422e419d868a 0x14de1a2853688bb)))) (q (q (q (w 0x11720cec5450339 0x151429b445d8a8a 0x14fe1a6853e8a6f 0x1db22a1c54d0a85) (w 0x120c3dd47358a9a 0x5fe1a6817e8e6f 0x14e20cac8e30329 0x181c29d453987e6)) (q (w 0x1c6647387188a77 0x1c8238ec8ef0e39 0x2094395472191da 0x1cb6479872c8e57) (w 0x52398c8e90e61 0xcd44fc40158fca 0x21600180848e8f 0x95220ac36b0829))) (q (q (w 0x1d6439d42558776 0x6242d386308e93 0x1d8655885f70412 0xc9c43582d710cd) (w 0xc9c07b88668edb 0x1c4638886a68ee3 0x1e5e006800702f9 0x1e8623780c50c99)) (q (w 0x1ed62c285871305 0x1eee00280bf1311 0x13ca383c6cb0e0d 0x278c24a47bd878e) (w 0x279420347c38d16 0x1f2e2408ada8f8b 0x1f6e32684830ca5 0x1afa3f2ca1709cd)))))) (q (q (q (q (q (w 0x209643f88198bfa 0x21c441dc6090d7d 0x18c410485f69093 0x238427248578c56) (w 0x3cc076817e90b3 0x217e05f846e90bb 0xae2431c5330ca5 0x1c4fb48e1835e)) (q (w 0x4c2471c00d0022 0x111c43148e7800a 0x9cc07682b690c7 0x1252476c2d711d3) (w 0x195432548ef888e 0x25b61c584b091e7 0x25e631d8a4d0e79 0x25ee03983770809))) (q (q (w 0x1de23a4c74909c1 0x285c24a477993de 0x2a5c43e497f89c6 0x1f0e06d87c29317) (w 0x155c270874b0efd 0x21a24c8c3bb06e6 0x26943b647718ee2 0x1c6c199476d90d2)) (q (w 0x174c54947d38fa6 0x3cc07689f6933b 0x26de06d84949357 0x1f0a4fbc02502f1) (w 0x1b4434547c38582 0xdd41b683408da3 0x1996332878293f3 0x260a3c1c81910f5)))) (q (q (q (w 0x185a4fdc5dd0bb6 0x114c4394a118baa 0x28fe33986b2944f 0x1eea52ec6550d35) (w 0xa642a047bb818a 0x29de58684e094c7 0x298e3598a630d71 0x1382471c87911c5)) (q (w 0xdea548c4470776 0x149435f4a938036 0x149407284aa953b 0x143c28883689553) (w 0x2ac622384e08a1f 0x111c2e483af09c1 0x2ad60d8853d0c06 0x2b52563c3bb1625))) (q (q (w 0x17543524ac9890e 0xdac22384a89597 0x15c2567c95109c2 0x164e1c085fd0b26) (w 0x1d5a544c57d1511 0x14f42c94ad186ba 0x18bc1d3862c8b27 0x2b6607284ae95ab)) (q (w 0x2a4e2018a930801 0x2ad24b4c60312d1 0x21bc301853d15a2 0x14f433f4ab589ba) (w 0x125c00c840695a3 0x273c2954adb86ea 0x2b9e29e85c895c3 0x11843254aef8c06))))) (q (q (q (q (w 0x19bc3264af18cda 0xf941ef840095e7 0xf960cd855c87bf 0x100402380190d99) (w 0x9b43a28aff880a 0x2c3624984970166 0x21bc1b484630361 0xa840ba4b1190f2)) (q (w 0x18ec05b845a8543 0x11c1e0445b8c7a 0x14ba58bc4050802 0x17ec4dd4b198852) (w 0x25b607c896c9377 0x23ca3c2c6cf0f09 0xf2435448f3888e 0x2b441af81b08793))) (q (q (w 0x147435f4ad190f2 0x2c7e32b8aca9637 0x5c2590c0d10229 0xd742fc41718dee) (w 0x2b9c2e8803f0406 0x15ca2fcc6030a7a 0x14aa37bc57b0742 0x11e44bb45bf8b7e)) (q (w 0x27844b08b0d0926 0x14a43b187671426 0x1d5a592c3730852 0x1d5e29e8ae707da) (w 0x26ee1d283a91375 0x2ac2598c0c1056d 0x2ac62fc8ad1075e 0x124a568c5d30c65)))) (q (q (q (w 0x25a443d4b3586e6 0x108c2ed86169677 0x17b62f68a62967b 0x2432531c6550d31) (w 0x12ba397cb170e5e 0x19942c74b3f8706 0x264e4c9861a8ccb 0x2d0a5a2c2d70679)) (q (w 0x29ea5a1c509060a 0x13c42798447075e 0xae4146827694f7 0x3cc0d78b498576) (w 0x12bc03783c29697 0x11fc33c43c382b6 0x133426483688cf3 0x2d562cb857096a3))) (q (q (w 0x2d6e2b8839f0291 0x255e24383f112ad 0x2d7e33a82d10d31 0x2aee1af83a71575) (w 0x77a5b0c6cd0e65 0x15c25b1c6c90df6 0xa642de4b658afa 0x17a418b86b896cf)) (q (w 0x166416d869e96d3 0x2db60c585bc96d7 0x2dbe29589d309c9 0x2cd25b8c4210c61) (w 0x12740d84b7388a6 0x14f4301839f16b6 0x1df25adc86f12d2 0x1ada5bac4290baa))))))) (q (q (q (q (q (q (w 0x27445674b77841a 0x14b43b18acf9426 0xfdc1f784ee96f3 0x2df628681a696f7) (w 0x119c28e8b7b16a1 0x2dfe1f8836896f7 0x1c5c43f8429162d 0x14dc2e487730bf6)) (q (w 0x1cfc4c285570a66 0x21ec1b984930ea2 0x111c1ee83c515de 0x16ac0d8803f1622) (w 0x284201fc8750c6a 0x2dec5be47178852 0xdcc59d4a1196a2 0x119429b4b1186d6))) (q (q (w 0x11345b083c088cb 0x124c023801906a6 0x27844a88405161a 0x14a44f687631426) (w 0x17bc35a444d8852 0x1e863d0864a9677 0x10525b0c1611035 0x274424984e1075e)) (q (w 0x7442d2441593c2 0x2df62f1836896f7 0x2e061af86731589 0x26da5c1c5e90d69) (w 0x28fc1b449b78976 0x146430d4a3f93d2 0x2e1e4f08492970b 0x12c24b8c9710a55)))) (q (q (q (w 0xc344714b89888e 0xd7c28a4b8b8622 0x10562298414971b 0x192a477c0d311dd) (w 0x18aa5c7c4610cd2 0x11fc26a43ef87de 0x10e45354b918362 0x29ae23584aa8873)) (q (w 0x17844dd8ac906d1 0x2e4e07182b69377 0x2ae25cac59515e9 0xdac24b4ab987da) (w 0x2e664b8868c972f 0x14ba5cdc4b90a5d 0x10cc2c586f98df2 0x17b61b185ec973b))) (q (q (w 0xdf6304837d16a9 0x18725aac3630be9 0x10dc4cf8b9f8a32 0x2e8e22984949743) (w 0x124a265c4cb15b1 0x114c3e14ad988a6 0x285c24c47c38cae 0x98c15a4ba589c2)) (q (w 0x2ea633a869a974f 0x1a5a5d5cb8b0679 0x2d0a4abc6b312ae 0x25411e4bad886e) (w 0xdbc38184050dde 0x197432f89fb0dd2 0x7e441c886d10ee 0x25636986170c3a))))) (q (q (q (q (w 0x5840ad804d00d1 0x45c1d783fd02ce 0x127c5a88b0b09c2 0x13a40d88873088e) (w 0x13f435480951102 0x21b443b887910de 0x284c1d4832f1072 0x1d944f7876313a2)) (q (w 0x174c38b887d167a 0x14bc3b486d30c2e 0x1a6214857d0966 0x6c401f846710e5) (w 0x1aa404a803f9102 0x21d40b0881b0a12 0xbec0c481b900d2 0x180c19e887b0b4a))) (q (q (w 0x1c5c30e887d0462 0x1d9450986d313de 0x10a429787630ed2 0x15f4259832f10fe) (w 0x1a635f86950752 0x206c32ec5091665 0x175419e82fb02c2 0x18142d2887d03a2)) (q (w 0x110a32fc87f0c12 0x197c438806902ce 0xea425988850d7e 0x289c58540698d2a) (w 0x142443481210a4a 0x21ca513c1611036 0x126c43d8b3389d2 0x289c44081b1156a)))) (q (q (q (w 0xea441c886d10ee 0x21f459e876313a2 0x142430b85d30e2e 0x1da436981611036) (w 0x15f443884290a5e 0x126e2938b1d0966 0x1a6442887f00d2 0xcf4513c161063d)) (q (w 0x62c0c481d103aa 0xfa55ac3a90b52 0x1aa428b809509ba 0x169417d81470372) (w 0x8c4301833d10f6 0x10a45ba861d10fa 0x21c450986d313de 0x197c3b187690eca))) (q (q (w 0x221443f86bf0a56 0xea42be84b3065e 0x2ad403484f90d2a 0xfe442887f0936) (w 0x27ec22780cd0e15 0x1a642de865504f6 0x21cc26884c90ff6 0x20e4436887716e6)) (q (w 0x1a644084b3110a 0xa4c3ea849f0545 0xf1434c85bd09de 0x21e44378b510992) (w 0x124c225872e812b 0x21d404a887306e6 0x21ec2c1858100d2 0x12cc4368877152e)))))) (q (q (q (q (q (w 0x22142ea887d0bb6 0x10a444285091102 0x1a6424485bc80d3 0x1d940348b60812b) (w 0x18743b189e11426 0x14bc3b486d30c36 0x10a419e82310966 0x2c44226406990fe)) (q (w 0x74266887309d2 0x27ec066847d088e 0x206c28486a90612 0x16040b281610ff6) (w 0x1a6443d86550b06 0x21f4034863516b6 0x187430d85d50bb6 0x1d943b386d313de))) (q (q (w 0x21c4214852f0ed2 0x21fc41c886d10ee 0xcf411884b3110a 0x97c0c78094803b) (w 0x1a92034c33d02d6 0x79443e85d514c6 0x1424295876513de 0x221443f80691036)) (q (w 0x79443e42a38966 0x1da4369861b0baa 0x95c3ee8437133e 0x12cc442887f0546) (w 0x267a151c33d0462 0x238a1e2c437170a 0xf143ee825704a2 0x19ac0f2887d0baa)))) (q (q (q (w 0x221443f82a30d32 0xa8e19e82310966 0x7fc23ec16704bd 0x2a5c1f684a10b9e) (w 0x121c19e80690a36 0x2e42034c48716da 0x146c1ae81b108ce 0x1a40b281610a2e)) (q (w 0x174c2ea887d0d32 0x14bc3b486d30c36 0x21c400e8429090e 0x21fc19e82310546) (w 0x7601f84b3110a 0x1a64f78a630d51 0x1d92151c2990d31 0x206c284852b00d2))) (q (q (w 0x12cc17d888502c2 0xf2628483c880d3 0x126e17d81611036 0x7601f80690039) (w 0x32406b83bf0d95 0xe5c08381051626 0x19c1f440698732 0x1a603487250766)) (q (w 0x11f200ec76d0039 0x21d206bc18b031e 0x21ec29085251666 0x21b443b887116b6) (w 0x176c2d584b31072 0x149c31a86550d4a 0x1d944f780d70b7a 0x58440d85090a56))))) (q (q (q (q (w 0x12cc442887f067a 0x221424d86990912 0x35e34c86550966 0x58440d850907a1) (w 0x1a6432a84b3110a 0x21fc06b887d0baa 0x2c3c44040d7910a 0x65c22384530552)) (q (w 0x1c344f08579136e 0xdcc3b7876310f6 0x10a44f6852906d6 0x21cc43884fd01b6) (w 0x1484292852710ea 0xb5c17288670ff6 0x1af406b82bd0d26 0x12cc442887f003a))) (q (q (w 0x25dc43d401d807e 0x1d9c35f89610c06 0x5ac3ee899f01af 0x142406b852a85cb) (w 0x14ba06bc2e51036 0xefe2bf82e5973e 0x2d6c438887b0852 0x35c32b888103ca)) (q (w 0xc2c4c140d78966 0x10bc219858d0cc2 0x186c30c86a50d56 0x1da43b286d313de) (w 0x238c284827b0a56 0x95c0b582511036 0x21b443b83c50fba 0x21f212bc2311072)))) (q (q (q (w 0x8c412b85d501ae 0xf4644184b3067a 0x155a217c57f12c9 0x1b3c1b787750a6e) (w 0x21ec34681bf13f6 0x7945ad861310e2 0x20e4436887701ae 0x21f42ee88810966)) (q (w 0x27bc4b086ab0baa 0x1d8c3b2876712b6 0x198c33085090a56 0x58424d881b0cae) (w 0x220c25983d105f6 0x114414f817481af 0x1c1422e863b0c7a 0x27ec36786c90eea))) (q (q (w 0xc24182858d07a3 0x1aa434389770d16 0x1d9c52789ef12c2 0x142429587630eca) (w 0x195c5ce81611036 0x175441c886d10ee 0x103c57344518bba 0x103e35e896916b6)) (q (w 0x1f74163816d0ff5 0x1984219843713f6 0x25dc346861d0cc6 0x2584207887b0afe) (w 0x14ac3b487670da6 0x22040b0881b0a12 0x174c2ea887d08a2 0x21dc19e823104ae)))))))) (q (q (q (q (q (q (q (w 0x12cc43f883910da 0x21d43d9887284af 0x21ec29085250a4e 0x17542ed887d081e) (w 0x1d944f786ab0ba6 0x195c28488810a56 0xbec0b0849b1036 0x21b443b80d704ae)) (q (w 0x220c259887f1072 0x186c214884881af 0x21ec2ea87690da6 0xee40ef42579362) (w 0x67457d83b98b6a 0x1b3c38a86fb0e4a 0x21f418583050d92 0x21ec4fd8a970d56))) (q (q (w 0x162c32b86630cc2 0x1a34345857f0b1a 0x1d9c52289ef12c2 0x142429587630eca) (w 0x21b443b81611036 0x103e15e84b31072 0x27ec30d842909a5 0x16342c586630cc2)) (q (w 0x1b4c4b0868d0d16 0x21b443b87690ece 0x184c34644339072 0x1a443e447d8d56) (w 0x149c2fc86ed10e2 0x8f403386ff075e 0x1b3c0c087030e4a 0x18540fb83050dd2)))) (q (q (q (w 0x22044fd84330d56 0x195c331866110f6 0x1a2c2bf858d0b16 0x1b844f789610d1a) (w 0x1dbc3b487650ece 0x58440d85090a56 0xaf420781110ff6 0xfc00e888301ae)) (q (w 0x21fc41c886d10ee 0x76259832f110a 0xfe331866113f5 0xc142c6858b07a1) (w 0x1a1c4bb830b0612 0x1aa458f86a50d16 0x27bc3b18a4f0cae 0x1a63b389610eca))) (q (q (w 0x35e32b84510d49 0xf462c682c70d19 0xebc2fc83b910f9 0xee611e80670dfe) (w 0x1f7421b8ac30c39 0x14ac3b486d302ce 0x2c72207c33d0462 0x220443d8a971562)) (q (w 0x103c44180d70afe 0xf1430e85d510fa 0x8c40b387dd086e 0x1d8c4e8887f067a) (w 0x1d944f787690da6 0x103e442801d0a56 0x2a5c438836f10f5 0x484271445183ca))))) (q (q (q (q (w 0x1144290887509a7 0x1bbc22382c1065a 0x162c01b81b10d1a 0x10dc01f86c9072a) (w 0x59c3fd87dd07a2 0x35c331888102ca 0x177443e869b1106 0x1aac40d86550baa)) (q (w 0x103c17d81610936 0x1d9c4e889ef12c2 0x14ac3b187690eca 0x21fc41c886d10ee) (w 0x35e442801d065e 0x1872207c4bb10e5 0x1da434f86d30afa 0x59c3ee84370a5a))) (q (q (w 0xc2435444518462 0x186c2c6868313f6 0x1d9436989ef0c3a 0x1f7421b852d0ed2) (w 0x1fec0b4816d1036 0x220c25f84c3098e 0x21dc19e823108a2 0x1aa2228c83910da)) (q (w 0x1bc4296449b94ba 0xbec24d87d1139e 0x131c597445188a2 0x21fc06b84511106) (w 0x2d8200ec885003a 0x221400e80d78a12 0x2a5c12b887c803b 0x1a342bf887b0866)))) (q (q (q (w 0x11f212bc76712c2 0x1d9c12b89ef12c2 0x6741dc44338eca 0x1dd439287030df6) (w 0x1b3c37486c910f6 0x15fc2c586150cc2 0x1a2c44081c10c26 0xc1403483090d1a)) (q (w 0x206c522896103ee 0x1d8c3b4876704ae 0x21dc295843302c2 0x221443f883910da) (w 0x1db444182bd065e 0x70644280d7003a 0x704263876d1105 0x7600e81650ff6))) (q (q (w 0x2fe01480bf02f1 0x267a0e0c1670fbd 0x4ac44941f78ec6 0xc143554257903a) (w 0x142427e82568773 0x44006883e84af 0x10ac3ef4433912e 0x11f627f8b0a88a3)) (q (w 0x2d92219c0070865 0x11fc325449b8a66 0x1ec11644ef8912 0x173e299857080f7) (w 0x56a2fcc2430455 0x11ba06fc12d01be 0x114c50c461588fe 0x1d7c117465f95b2)))))) (q (q (q (q (q (w 0x7bc1144683845a 0x1bbe045841c8ddb 0x294a37dc47f10bd 0xfac1ec46ff93c2) (w 0x1cbe2158b128e0b 0x1d7e1b987c516e5 0x1ece22987e516e5 0x1f162738a170925)) (q (w 0x13623f2ca150805 0x2c3226bc4d706be 0x13664f08a1304aa 0xdc297839b0ecd) (w 0x10ce44b84329093 0x217e346897d0ab5 0x2596162886f8afe 0x20724bec1cd0369))) (q (q (w 0x26c60b0852d0a12 0x114250bc1a10451 0x286643389c900fe 0x294e44e842d0fbd) (w 0xf5c208840b0759 0x13c44f4850d09ee 0x44c0e980408817 0x44e4f484f08083)) (q (w 0x74e21b8a0b1529 0x1574208c7a90c75 0x12a405f84ae8f53 0x6241218a34817f) (w 0x29761f5843e9417 0x5f2557c0ef155d 0x12045bf4ab1817a 0x9d255ac4f709e6)))) (q (q (q (w 0x2b0e329864b0526 0x1c163b587050839 0x12ba573c33b02dd 0x1dac33cc41d0cf2) (w 0xe3a1c3c3870a46 0x12c42558b0f873e 0x2c7e23386529623 0x119c32582930ca5)) (q (w 0x2cbc13a8652965f 0x180435f4b2f88ce 0x5160a2806c9667 0x8ba59ec1ab0571) (w 0x1daa5adc17b02f2 0xe1a5b6c3470692 0xe1e306808b01ea 0x9da573c11115cd))) (q (q (w 0x2dfe15d82b9059a 0x7245c8c277056d 0x2e765a48a330316 0x1adc35a83f70a29) (w 0x2ec611a87e0975f 0x1ad25d9ca391261 0x19e45814bb58526 0x295a33cc3851546)) (q (w 0x12ba1a2c3450a8a 0x14fa2a2c3a90742 0xb825dbc6bf0bf6 0x1abc5b345c58b8a) (w 0x16e452586409773 0x12ac0138b0e9777 0x945a44bbd8962 0x196c4c14bbf973a))))) (q (q (q (q (w 0x15ea5e0c6590cb7 0x12aa5e1c025004e 0x199c3254bc589b6 0x3cc07688de978f) (w 0xc00580fa9793 0x2f365e4815a9797 0xcf435a82090be9 0xad40798ab0979f)) (q (w 0x1f343534bd18572 0x2f4e29f864c8f9b 0xdfe2ff837f1509 0x118e1b484630225) (w 0x29960c481c714c9 0xad40798a330316 0x10ec5144a85856e 0x2df651d8b7c8877))) (q (q (w 0x295a5eac3a11451 0x4e252bc06300ca 0x9d25ebc11b0192 0x179e2f386b5051e) (w 0xda41d4867b0d31 0x192c06285e70696 0x179e27786670c9a 0x3142f3819304e9)) (q (w 0x179e333864d0c96 0x3142f3867b0d35 0x179e333864d0c96 0x1f9a5ecc3730809) (w 0x10b430e4bdb8852 0x2d762148b5c97bb 0x1f9621487e50a5d 0x2f7e2fd85e50b95)))) (q (q (q (w 0x1cf2072c0e505d1 0x28761b9825b143a 0xebc2e9899312a1 0x264e21485d10b96) (w 0x13fc5f0c7c909c9 0x77c36586fc97c7 0x34003871c83bf 0x8fc00346fd925a)) (q (w 0x8fc3cb4be5848a 0x8040f74be7848a 0x34003884297d3 0xc9c4214beb9166) (w 0xc9c4494bed907e 0x182c0da4bef915e 0x8a25f8c22b044e 0x34003817b02f2))) (q (q (w 0x273c3d74bf3832a 0x2fde25c8b0a97eb 0x2bb635e860d15d9 0x8ac114805313ed) (w 0x2fe62298b0a93ef 0x11ca5f9c01117e5 0x2a525fdc4eb0902 0x1f4e18385010fa6)) (q (w 0x1ae435a848d0a81 0xeec42c8a9497fb 0x296e52d868890b3 0x211a3e6c7cd0d11) (w 0x2334003800d0022 0x180412189f697ff 0x6a407382ba9803 0x17542bf87cc81cf))))))) (q (q (q (q (q (w 0x300e3008a0a8f9b 0x301632687db0c85 0x21c4234c0791aa 0x302e30082289813) (w 0x303643583291149 0x18b431883f30bed 0x222419388a4981f 0x2f8a609c2dd1823)) (q (w 0x304260ac3bb0856 0x80c51a4c1782ca 0x234c1218c0b0c02 0x293c3db86890afe) (w 0x235432b85350c7a 0x233415e826304e6 0xb641678bff119e 0x59460b82dd11ae))) (q (q (w 0x2294194886b0576 0x30660b28c1701c6 0x302260dc0c10575 0x21c0bd4c098102) (w 0x180411681e1183b 0x269a605c2431816 0x14843f188c50856 0x56c0b185250a4e)) (q (w 0x308625c88c6983f 0x10ac2964c238a4a 0x20845d687e2984b 0x234c2ea815d02c6) (w 0x2294194886b1816 0x4445544bad9186 0x2ffc60c8bac984f 0x59460b82cf05b2)))) (q (q (q (w 0x1a841558c04975b 0x59432b88d50d02 0xbac1468c049833 0x1a8432b88d51832) (w 0x7242d5853f02ca 0x1eca175c681175a 0x2dca60cc8d50776 0x232434588d513c6)) (q (w 0x308c60288c7118a 0xaf429285270a42 0x1ea24f1c68102ca 0x29da3d4c37308a6) (w 0x2c3c5544a7789fa 0x29dc22384b1154a 0x233c29a87a9118e 0x1ea61dd83ff032e))) (q (q (w 0x1f8c53bc1211829 0x2c3e0ae81631042 0x38c34087a9180d 0x2eb460b82ab13c6) (w 0x233c2d5853f05d6 0x1a2a3d4c6a102ca 0x231c25c897192e2 0x4444108aa90a02)) (q (w 0x301e0b282bd02ba 0x30a6012808b1465 0x161c21883091305 0x1f1c344852d0d52) (w 0x130c25f89610ec6 0x138c585875b13a2 0x1404614815b022e 0x301c41087e3088e))))) (q (q (q (w 0x1ea4462815d02c6 0x211446588c1057a 0xb3c5ff81f301c6 0x305c15589e30392) (w 0x16ac29f82eb175a 0xc263508165119e 0x211c19481a910d5 0x37c0ad812f114a)) (q (w 0x30841e440df81c6 0x2084063830508d2 0x4b40ae810d114a 0x37c0128a331812) (w 0xaac4f183091192 0x1a841758c1701c6 0x16ac29f8165119e 0x235a175cbad0392))) (q (q (w 0x59417583099826 0x10c60b28c1285d7 0x12fe60881ab1819 0x161e17584c382ca) (w 0x1ea621583bb13a9 0x278e462808b1819 0x16c415d826305f1 0xc9c1828b431112)) (w 0xebc20d8421114a 0x1d8c36b89d1160a 0x56c08b86090ede 0x2c16462852713c6)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(14,1135039060446134318),(15,109962371203209),(16,109413823348873),(31,20771641895413477735266988153133924386),(32,977391082718494857),(52,480499473734255572127530993747382554083357),(61,8781442908838572466311),(62,106115221553213),(66,549710062648836114465542234251),(74,76171514204269013099806900),(95,67103352950434546278785162),(104,116560246309013),(107,869290393983492142),(111,549711573215706717858292678720),(114,64986847187276621310918807),(115,824256600088977543),(116,564567761230140812156959137927),(137,626466576841461225469494444186),(162,995407679378817165),(164,589329584920792352575284904130),(184,14905428604010761609222),(186,11289668611578937106450),(188,873790146729820294),(189,873792345753075846),(190,873796743799586950),(191,124804368777350),(192,14905419600110310195234),(193,873791246241448070),(194,873793445264703622),(195,873797843311214726),(202,107214464712872),(205,10846928735012546469894),(206,194621209362531),(211,1139547611231781084),(216,8966176081197418266670),(217,69520355895311878990446726),(218,1035927981128999046),(219,1035927981531652230),(224,106115086336016),(233,37783101309053563637825553),(238,13355929156954310008879),(239,1338782648789837784812605715595270),(242,15772401871),(244,95669055742090),(245,128654538801323),(246,1053937981860438154),(247,128654404575370),(248,128654538793098),(251,226506979344401),(254,129359047465727611898249228),(298,100949254004974105169363023),(299,819740352721952822),(301,12322934004626561294410),(310,12470512453668838203410),(314,100067639189650),(315,133052988022930),(316,133053122240658),(325,129359342613637189834522644),(328,1612380482799722594),(336,92484965279565451658190866),(337,1121523863249158325),(339,851278747542053002),(351,549707643542579569924284432518),(357,2434136757675242939008448914014232),(368,8191340776356742578378),(370,508963938403745840),(371,1949915),(373,8486335523958486294592),(382,1134992872366907451),(383,130857387450534),(388,864792843549343808),(406,1751935443311968302),(408,950360688727310483),(416,2028466290842674116885172300431366),(417,2028466291749516060052333485178886),(418,245127845437653925773738852358),(426,14794739153262386675778),(445,12027736550504451858438),(446,1121523315976560841),(447,8892330556458223648903),(451,8412715214940224741511),(454,963883583378350214),(455,1035941177416278150),(456,614085362801592058547415859383),(457,1035945575865442438),(461,127243279833567804797796360),(476,14020088505352482938909),(479,4464621029226359423024),(480,12175328519691929477130),(481,827011049595584433986684452943),(482,508966137426739217),(484,563013731001794589),(488,13872496541112807530521),(489,1053962173398221003),(490,981897982156300426),(491,1053955576194228362),(492,1053962173263995018),(493,1053962173398212746),(495,1504253408134668358),(498,7261830577983853547571568783458310),(500,126034501605920164077453324),(503,8892402627796627202251),(516,1121530462130938039),(517,23112604143303054480751305330374115465133273727112),(519,963865983741968409),(520,1616856045618741330),(522,68626223045590200259018752761619218519),(524,193521630543889),(535,36574286196931021798768688),(536,136901614051392),(537,819754099772031030),(540,8892357580805304344770),(541,72846267097940547285344390),(550,155187536811551627434387122315335140130850),(552,819734302455095350),(557,916177787583101432530488442964),(558,194620672491619),(561,5132051337499928370875327552438426),(562,282282369181081207639739269186),(567,981902380739747986),(568,1103514963975757970),(569,1089990970819895442),(570,396360752975888398),(574,409875950105501722),(589,1071983718195601507),(592,16242229475),(594,27649605712),(598,1860035030454681622),(602,824256049930616982),(607,127006479278144),(609,127004801441856),(613,68916963040788673359003801),(617,12765561280206010277917),(619,136354006220952),(620,4605259070036403376382635194481843891018940450),(628,10414459302383239685801159340225358626141002809378),(630,8855486620552901755047),(631,133605831155925),(634,616566683599825468032359530663),(637,614091105974102072920221810888),(647,9335079443521531822237),(651,138553297944732),(652,3023201),(657,968389382498336903),(664,36574175471424535953604625),(667,194621209395299),(668,1067481768574460076),(669,129204361674891),(671,15705358563),(672,1117027414004367540),(673,133056612294850),(674,1049460773398061206),(707,6826047492531333980224),(711,13282196222757367775272),(713,8966203116541158547657),(721,1117024664621465768),(722,1080992019110232232),(723,1117020816129196200),(724,1117024664621220008),(734,1135041812513849524),(735,414379550068850710),(738,591806371546135859858295660754),(743,1071984270166769763),(751,1135043461982863540),(755,9335174031210683580598),(758,9335169527061703000269),(760,4888650044064862643525923624059053),(762,1080994218401956012),(763,1135037413930401964),(764,8892402596458196713614),(778,981904030141407378),(787,9150283194377475915866),(801,1135043461982617785),(813,164716107881897288528960144286022665306146),(814,563009332955283485),(815,34760011924706101771681818),(818,2434149150677748508063339809095720),(828,589329282578638970627046949006),(829,101717040849042),(830,1094495120404332698),(831,76171477315282266889027794),(833,8781704117616959930506),(849,114363102478511),(864,14351864145614343323654),(865,4827783005190447963257553183424646),(866,14499438098204019736582),(867,14647012050793696149510),(868,14315123789751604543522),(869,14942159955973048975366),(870,15089733908562725388294),(871,15089887040847405711394),(872,37783396497491139636985912),(873,3481969),(874,28790456400),(875,3547451),(876,32342381650910976496230442),(878,3547409),(880,3547417),(882,3350811),(883,3547421),(884,14499591230488700059682),(885,14647165183078376472610),(886,71939720136026685193896074),(887,8781650092566125265071),(888,869290393178087470),(889,3186983),(891,1071983720075436198),(892,544999333566283856),(893,981904030141407383),(894,8929034874177625145458),(895,1544801199621603384),(896,3547439),(898,4827792908710909820250141418963082),(899,11326598117525976858630),(900,3350835),(901,126034796753829742013726740),(902,3547447),(904,1418702609883955260),(905,14020088512500852293692),(906,3187043),(907,13577366650333239771215),(908,1035908187906162790),(909,3547457),(910,1089951383434608754),(911,2941263),(912,1080944184179867760),(913,113809252540462),(914,15052993570294320398402),(917,702641815480746012),(918,1116972981198831736),(919,396360202884530193),(920,1053922586415644778),(922,131406874820783),(923,136355885244595),(924,1117027414004408500),(927,3481935),(928,3514703),(931,72241730306570348957933743),(932,1508756458811572298),(933,3514715),(935,23019094104),(937,3514711),(939,4929214864481350121460823431430338),(940,3416411),(943,284757342233196325944452268046),(944,41875712501565594266667604023073931464),(949,113813011087535),(950,136901614223406),(952,118209178165294),(955,2941281),(956,3121511),(957,977398780709625990),(958,4169450606598894059600),(961,1085489567664750638),(962,13318999609771288756258),(963,1860046026913366058),(965,544992734885642265),(971,68915929865480813025755282),(975,24763891792),(976,9003105606939157643476),(979,1860050425496748114),(980,3948017612972642934798),(981,3039595),(985,284757342233196325944452268058),(986,20106703344301110340738612848971055138),(988,8781695141208057634985),(989,1035943925054292115),(990,8191345281055344246923),(993,309521584070549424160954048537),(994,27506309415048039130251290),(996,23287529552),(997,133605831188693),(998,309521584107542001946609549368),(1001,309519165923762277076787658781),(1002,1425463),(1005,133605831123122),(1010,508955141706694670),(1020,684627416971264024),(1025,1585329197416120399),(1036,16175128798),(1042,1040453571391127598),(1053,15503966415),(1055,819735405792378934),(1057,80273610948666),(1059,864771402066083904),(1060,31435318297265438485323793),(1062,927821796849270862),(1064,963869287847886934),(1065,981864992377716826),(1067,76171219038350535755956428),(1068,309519165923766794971609792538),(1070,124806851911818),(1071,36573843430029008950460454),(1073,133602608963667),(1074,9298028306845622304814),(1079,36574175471422335722389542),(1133,16309330130),(1135,963850593868234838),(1136,1040432681274491015),(1137,810743601982406702),(1139,981870491076739207),(1140,133603012305043),(1142,1121529910831538323),(1143,1540347081171599447),(1145,133605830336595),(1146,1134987379708313724),(1158,14315123807345938333762),(1177,16980418748),(1190,8966117539351138853062),(1191,13429788191944845393964),(1192,1504264403250921542),(1193,196819561537603),(1194,196819561537571),(1195,626472924513747514806054297794),(1196,8781650092016033931406),(1197,3383655),(1198,1117019161626460249),(1199,1117024659184681049),(1200,3449209),(1201,3088753),(1202,299615645461891774238419107865),(1203,1117012018828288152),(1204,1094503917638443206),(1205,8781690611216795689130),(1206,8523395679382683443335),(1207,8781695141208057766023),(1208,544999332760977464),(1209,25300762704),(1210,544999332492476472),(1211,13872496542763753201752),(1212,1508769654561849426),(1213,12322888955985366491143),(1214,1049465169229701254),(1215,27808651554922487624187926),(1216,1080990364070625361),(1217,2028448957264014187371642338213922),(1218,3481959),(1219,1914086473058533414),(1220,8486326530506415587462),(1221,1040453571391078446),(1222,130857723322563),(1223,10257078785413855985670),(1224,2170475350252355925755882562535503),(1225,589330491430437365697076576304),(1226,4787213233618450788608549353701516),(1227,1589837196700614712),(1228,1544801200426909752),(1229,27649572944),(1230,1657454966879428688),(1231,193521630511121),(1232,1491009),(1233,13892706369),(1234,1425473),(1235,1585386929964130384),(1236,999917327058419854),(1237,824254399454986286),(1238,999917328803635350),(1239,1121529913046130869),(1240,12987377122683554234422),(1241,71939794188715908004135051),(1242,8523395679932774670486),(1243,1540278906819895321),(1244,139104596893867),(1245,76473450479740094625972418),(1246,8781695141208057634991),(1247,1139547611231568050),(1248,16175161566),(1249,3121505),(1250,22482223184),(1251,14899863727),(1252,819733752497750062),(1253,9297816617319285096494),(1254,3121523),(1255,3514721),(1256,3383643),(1257,2892123),(1258,414375151485403150),(1259,1076465869292830766),(1260,986383986308726830),(1261,122060556427459),(1262,16980418780),(1263,3449175),(1264,3383639),(1265,105562713473088),(1266,2810191),(1267,1040432131183337622),(1268,9335079443522806939842),(1269,2892119),(1270,3394597274163891191830),(1271,3416445),(1272,1121530462063755417),(1273,9187573042176412975271),(1274,1121530459983323305),(1275,71938244396500788295458962),(1276,2028466291749552967052931537059858),(1277,20771479616325677961960456857401491490),(1278,1139547611231617208),(1279,78624410157102),(1280,67103315912804819283296390),(1281,999895334879674507),(1282,122060220686486),(1283,113811198787734),(1284,1085473625686343855),(1285,614091106047893552814687117485),(1286,1139547611231699122),(1287,1094504467595583658),(1288,626472924476817990714052501698),(1289,3383631),(1290,2892111),(1291,8781690607368437842089),(1292,819733752699076654),(1293,15503966383),(1294,34155991790799201449361446),(1295,1139547611231748312),(1296,2941271),(1297,31435871735624143372337174),(1298,1695919),(1299,1135013221654495404),(1300,1035945575462789254),(1301,1044962120432017583),(1302,8781690611216728539278),(1303,8929260079443331440723),(1304,13208413754460270542886),(1305,1035923583082487942),(1306,614091106047893552814687125672),(1307,8781519474430888452238),(1308,16711983288),(1309,1085498366644265136),(1310,594283158134581366046397169806),(1311,626472924218563573681246240962),(1312,1071985917487980717),(1313,131955691233424),(1314,3383659),(1315,36574175475925936020848688),(1316,1116994424628682904),(1317,999919524134936651),(1318,3449203),(1319,3383667),(1320,3039601),(1321,8855256889683039871030),(1322,2028448957264014187361744988487686),(1323,16616688715103144019930474951534026758),(1324,13872496542212319518776),(1325,36574286205938771480215602),(1326,941365585442832528),(1327,589328980125787104889837568134),(1328,4827783005190632462226232624373894),(1329,136904768422005),(1330,76169447907695388718850204),(1331,623994624701735413707848360092),(1332,9298244486775031799964),(1333,8966117537701803770003),(1334,1711436585662636061),(1335,122056126611479),(1336,13872496541113814548536),(1337,139104060407925),(1338,1139544862318485724),(1339,3948013102774603718673),(1340,1139531664621740211),(1341,61484137663793644405439341881795108962),(1342,3481963),(1343,1071960626908471438),(1344,8781438400290404548747),(1345,139100838338669),(1346,623991300155731475127288053916),(1347,8892402629997193986249),(1348,1085498366039531625),(1349,1139545411738575036),(1350,122060489121946),(1351,1693488158186602552),(1352,12766097217358431739983),(1353,827042477460455760500823244872),(1354,14020088508102268911676),(1355,15772475614),(1356,122059683848335),(1357,9298023766407791861824),(1358,1949911),(1359,13577366650333239574576),(1360,3449191),(1361,8523395679382482272398),(1362,999917328870465671),(1363,8412710712439907877058),(1364,118761685926041),(1365,15680250435441051353126),(1366,999919527894032538),(1367,999919528229101710),(1368,873796744135131270),(1369,16175055055),(1370,564567761377737284944198647962),(1371,71939794040105916057862208),(1372,8412710709141305884866),(1373,76171514204266814009647305),(1374,13872496542762007986201),(1375,113643639274792352479641625),(1376,6973661989615506342030),(1377,1094498968359321746),(1378,75264635363109006095352008),(1379,3948013107723815739462),(1380,139104060383445),(1381,14020088509751939129436),(1382,3122240455364105195389349438561857214248787978),(1383,8377184876975509462031282068906058),(1384,1085495067505197165),(1385,136905573728361),(1386,1085498367919333552),(1387,8043744272225300602907),(1388,12618090910408166268998),(1389,103375480398456633684475911),(1390,1121530462063894697),(1391,136905573990569),(1392,28790456408),(1393,828762948898046099),(1394,84629271881429188815798289),(1395,977382835844513936),(1396,1071983718934585510),(1397,1099011915513651410),(1398,591806069056413023421511254191),(1399,1094504467595583690),(1400,1139544311555875029),(1401,1139544311555596466),(1402,8892402629997260972201),(1403,184174372388944),(1404,3394597270315533418510),(1405,13356005721448725102666),(1406,396364601333694486),(1407,8296332496021207130562548075782162),(1408,4464621029225822355481),(1409,1040449725517127830),(1410,480517087445377085189608914273875647791133),(1411,8781650092566124912779),(1412,414381199403401290),(1413,414381199403401242),(1414,3813882065134267505692918882532686877061300258),(1415,58034084527123948718522427),(1416,69521425950599287017750662),(1417,396360752975921222),(1418,1589839395187032124),(1419,827043686533867342118183862342),(1420,193521630511183),(1421,15973703895),(1422,122607224176686),(1423,1094498968963571890),(1424,534854176828931903333271257224),(1425,24763924560),(1426,164715609380841480036808396924593428250658),(1427,1657386792527921231),(1428,8486331036855090659496),(1429,8892402627248079167657),(1430,193522167414809),(1431,8966135553749580955794),(1432,828762947153215635),(1433,16175055023),(1434,12618036865563303231567),(1435,414381199000731674),(1436,1121530463808585897),(1437,1139544862318100653),(1438,1040432681274695830),(1439,8191327264457543041159),(1440,1085473625686343849),(1441,563009332418404381),(1442,1121502422705299632),(1443,999917878962176135),(1444,1089971726278901906),(1445,1089998115698786439),(1446,569519521424225367597751271618),(1447,193521630543951),(1448,9187505488733838868674),(1449,1657386792527716400),(1450,1080994218402029740),(1451,109413756493959),(1452,508966138500841551),(1453,71938244391981243870298246),(1454,508966138500808783),(1455,1139547610493149365),(1456,106114549399580),(1457,2028384577127457100133599765872650),(1458,1071983720075411561),(1459,1135041812513849533),(1460,1139539913106366621),(1461,1121523315305275561),(1462,13893132463),(1463,414381199403335706),(1464,1085498367650693201),(1465,103367400792108542938767439),(1466,37783101309060160976257103),(1467,1139544862049927341),(1468,4503229787091574301223221572788298),(1469,1080992019110232241),(1470,4888650045576278222003587914416304),(1471,8929093427019960729746),(1472,76473745650164372365574357),(1473,1139544861915447469),(1474,1589832798117167152),(1475,1860035030454779974),(1476,999917328065019987),(1477,9334921799940642766894),(1478,995415378108162204),(1479,1121529913046393045),(1480,8929052894624253919378),(1481,101167352135833),(1482,8892402629997193863337),(1483,1540340479873966102),(1484,544992735691210808),(1485,193522167373904),(1486,73148498413213370851410054),(1487,1589832797848731696),(1488,508963938403483665),(1489,12618090910408166268950),(1490,27808651550416138681237526),(1491,101167352037427),(1492,1139547609419415733),(1493,76471679362596847324823598),(1495,9335151499467107565724),(1496,648580472641036335),(1497,15369437304),(1498,1139540460714762419),(1499,132506588045534),(1500,1103514964445528253),(1501,61484137587040452839942435935596462122),(1502,69521425950599287017750671),(1503,73148498413213370851410063),(1504,20106946762926914808466907235166257186),(1505,1071983720074961031),(1506,614085362801592058547415482518),(1507,1139547611231699154),(1508,963870935705796694),(1509,963870386017198219),(1510,67103279019318870619013206),(1511,626471413208890021335142990008),(1512,873799495061913738),(1513,1099011915446534322),(1514,1049465171377447046),(1515,85837127803408787347546131),(1516,12322888959833724805134),(1517,927820695659487248),(1518,13577312602188029493265),(1519,1085496717980573866),(1520,414381198866464794),(1521,409871551522119706),(1522,8412584591307564245127),(1523,564559297937638673671957897362),(1524,128655545426058),(1525,810742502202163258),(1526,100065357152390),(1527,14631223386),(1528,55012618834602977764950150),(1529,71939498793112749145948328),(1530,3039585),(1531,4464526447037047783450),(1532,4243165518152600313882),(1533,1089992620019769490),(1534,9335169527061367193780),(1535,864790096045736000),(1536,72844938756707061037490322),(1537,74962293209726508034547885),(1538,9298276039463032791218),(1540,864787345521631296),(1541,8892204438074592379026),(1542,12886327360),(1543,76171219038350535755694252),(1544,12886392896),(1545,1121501872747913280),(1546,3948013102772590428177),(1547,12215066688),(1548,40213041360087907880691802991793537050),(1549,824250001677009043),(1550,7158124924552139104394),(1551,871567821778535523647801466944),(1552,963875881494454336),(1553,1004408278140788800),(1554,193520221151249),(1555,118211594363033)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1868427,get4 s1868427 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1868427 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149c58386831819 0xe240174bad8c12 0x2324096812f108e 0x2eb4210852d160a) (w 0x231429389e302b6 0x1a0a1c4c5090b56 0x2294194886b0c16 0x45c60a88c9025e)) (q (w 0x2c3c45249e38b56 0x278c0ad85211192 0x20840b187e30712 0x9cc2a149e382ba) (w 0x182c604857b0576 0xc9c194888910d6 0xdac4528b059186 0x284c4f1806f080a))) (q (q (w 0xe24215852d0ec6 0x43c41087e30a12 0x5940ae81630212 0xbae2c382eb0b56) (w 0x265a1c4c6f70719 0x161e0ad8c1f1846 0x1a2a4cbc1651819 0x284c4b083c31842)) (q (w 0x10ac29687630ece 0x278e0b282bd0222 0x1a2c21586d50f81 0xaf428489e31846) (w 0x1fc3f1808b118a 0x20824f1c165132e 0x278e0b289e302ba 0x284c20189f90809)))) (q (q (q (w 0x10ac27e85290ec6 0x148461188c71192 0x2eb642288cb0a4a 0x130c603c53d0af5) (w 0x231c1b58373119e 0x1d8c50983c3080a 0x2084284842b0a5a 0x23545d6815d0222)) (q (w 0x181c4f186570cc2 0x231403782eb11a2 0x1f8c60480ab0116 0xc240b2899700fe) (w 0x14f42b9430982ca 0x11541a044c38986 0xdcc2c284010926 0x15f426188cf12f6))) (q (q (w 0x195c330868d11aa 0x10c446b85871846 0x1d9c50989e112c2 0x10ac280852d0ec6) (w 0x231446488210fc6 0x14840ae8163118e 0xc240ad85250a4e 0x181c42288cb057a)) (q (w 0x59417588d1132e 0xc9c16788888613 0x73c218c8a517fe 0x594117822d03c6) (w 0x142427244c38c0e 0x4b43a588211192 0x1564423877f024e 0x15fc29983af00b6))))) (q (q (q (q (w 0x82446985cb0b9a 0xb3c0d48bff0486 0x45c17588d10c0e 0x12fc46781c9032e) (w 0x265c10a81650612 0x161e0b288d71822 0x10c60b281e30861 0x149c46383731189)) (q (w 0x304c2c349e38a4a 0x130c0e484310456 0x59417588d10c0e 0xbae184814d132e) (w 0xbac184c0e31821 0x59418442eb82ca 0x211c061864e8613 0x307c344805b0caa))) (q (q (w 0x1dfc4ad89cf0f6e 0x15fc29984a10ab2 0x82446985cb0b9a 0x2ffc46b88cf0486) (w 0xb740d482ab0356 0x8ac1848c17059e 0x130c0cb81c90862 0xc263038165057a)) (q (w 0xf5434583ed14e5 0x258435f85211846 0x231421684030e7a 0x25ac50544c3875e) (w 0x173426188d30486 0x2ffc46b84310bd2 0xaf416782dd05b2 0x181c17588d9119a)))) (q (q (q (w 0x1f8c045808100de 0xc260b2830900fe 0x10c60e781c90451 0x30340b283091821) (w 0x13fc591430982ca 0x231458788c88987 0x229435f85270a42 0x161e0b2830911a2)) (q (w 0x1d724cbc45317ed 0x2a2c2a04987930e 0xfdc30085f49417 0x26e435b86b503da) (w 0x13ac5bb86b283db 0x12e44b947378e6e 0x2aa432a88c70d12 0x2d2415d87370c96))) (q (q (w 0x2324216812d01be 0x444587814d0fc6 0xbac46c82bd02c6 0x275c35e830911a2) (w 0x2ffc461873501c6 0x234c2bf82cf05b2 0x21ac30588cf0c02 0xb7446b85870652)) (q (w 0x59445283271112 0xaec062840a81bf 0x20460482251192 0x56c088810f161e) (w 0x182c30085a301be 0x275c16e82d901c6 0xc9c194888910d6 0x23442c386bd114a)))))) (q (q (q (q (q (w 0x230c17588d90612 0x22d206fc165119a 0xdac1b9857d1456 0x284c4b084050d1a) (w 0x12e429787630ece 0x2aa4455842b115a 0x444037808b0fc2 0x22f415e815b02c6)) (q (w 0x37c4d2832105ba 0x8bc0f18682821f 0x100c52c89f88223 0x1d9c5098961080a) (w 0x1f84215852f0ec6 0x12e4088806f00fe 0x148445688ab115e 0x43c35e85250a4e))) (q (q (w 0x22f44d288bb0022 0x31445988b11082 0x37c19082bd04e6 0x2c16c82dd059e) (w 0x37a087c2bb0156 0x13fc3d442eb934a 0x22b425c8b348613 0x27bc38988bb08d6)) (q (w 0x14b43b1876513c2 0x111c19083070a12 0x12e41b98b868817 0x11ac4d388ad0ec6) (w 0x300a236c44708da 0x17a42e545878bde 0x14d445b860703c6 0x18743cc895b0ab2)))) (q (q (q (w 0x161c45c857f0476 0x22fc23684a11176 0x22f4459842b0816 0x56a205c321116a) (w 0x31a236c5271346 0x43440f87e10816 0x11b4455815d02c6 0x11d2063c0df0642)) (q (w 0x31c008410d8856 0xaac17581ab1166 0x37c190810f032e 0x31e16c82dd059e) (w 0x12e427f85311171 0x22b4457881f0486 0x1494290815d0456 0x58c0ad87e10d7a))) (q (q (w 0x442087c08103c2 0x21c175c15b0d7a 0x28b2205c8430352 0x43c0ad88b50d7a) (w 0x2fac205808103c2 0x37c19082bd117a 0x31c16c82dd059e 0x1f7a063c0df134a)) (q (w 0x181c35f410f8f52 0x221a236c89b0817 0x37c1908323018e 0x72411340c78212) (w 0x268406f4109839e 0x177e50585de8e6f 0x25ce21584371201 0x268e27e84ff106d))))) (q (q (q (q (w 0x13e432a86bb117d 0xccc2968689060e 0x1e7438d89cf12c2 0x10dc30e87a50f46) (w 0x22d43f0881f0afe 0x9040ae88bd1172 0x182c11882050412 0x6a4600822f044e)) (q (w 0xc8415e80050012 0x1cdc16e80c701be 0x207c60a88ae8d77 0x1e7645b88ab0fc2) (w 0x1e723d2c117025e 0x1e944218117025a 0x18340ae81630f3b 0x2c8c30e47a58c0e))) (q (q (w 0x22bc2bf843709fe 0x22e445a87e1103e 0xc84093812d117a 0x207c26188ae93f3) (w 0x10dc094812f0c3a 0x22d43f088430afe 0x27e419088bd1172 0x90c12081ab0987)) (q (w 0x1e94115822f0462 0x31c06f83210d76 0x31c0a6873705ba 0x27e64b68bbc8d77) (w 0x1aee06f86bb1349 0x2fac505c8b30021 0x37c19086bb14e7 0x1aee39b82d9059e)))) (q (q (q (w 0x1d8a545c32114e5 0x14bc40f850509b2 0x1f841b98531085a 0x22d445584b902ba) (w 0x182c306863502c6 0x302c1168b491172 0x78c0d48087116e 0x210445e89a5115a)) (q (w 0xaf40028009114e 0x2a2c0ff80e30642 0x1cdc16782dd05b2 0x1942587c6bb01be) (w 0x1d9c45d8961151e 0x6ac29589970a7e 0x1e9408884b909fe 0x22b445e8117057a))) (q (q (w 0xb6454589a503c6 0x30439b82cf05ba 0x22bc093881f0186 0x1645878843025a) (w 0x37c19080c70d76 0x1e9410f82ba8f4b 0xc844d288430182 0x31c39b805901c6)) (q (w 0x87e58786bb01be 0x57461384670261 0xb3c00280e704ee 0x28040618c2681cf) (w 0x87c29289a501ce 0x1cdc07186bb00b2 0x2622063c0df018e 0x280406081f1152e))))))) (q (q (q (q (q (q (w 0x2a7206fc52501ee 0x3dc15d80e78442 0x3dc50080c101be 0x88435f40df8a4a) (w 0x87e1278ae683e3 0xb4445e89651172 0xc843ff88b51416 0x7240cb8127018e)) (q (w 0xaec0d5836b0966 0x30c25884ab0182 0x12aa35dc0f70a4a 0x21bc469421f843e) (w 0x2ffc16888d7043e 0x49c15e86bb119e 0x12ac25981c9032e 0x6ac06184b106d6))) (q (q (w 0x3dc19d80c10576 0x9040b7421f8a4a 0x8ac19d821f0d77 0x31c0d5838f0c1a) (w 0xe7c06082bb024e 0x280406184b10956 0x37e29280f701be 0x87e4cf8bdb0a5d)) (q (w 0x1afa39bc2350789 0x37c2b7c9890ade 0x30c25880c10576 0x53407b85251402) (w 0x269425f898881bf 0x1cd432647a581ee 0x282e259847c932f 0x2a2e4648821088e)))) (q (q (q (w 0x235c547c2d117fd 0x11f405484c70482 0x841c7839d02de 0x20844648a8b095e) (w 0x4a408b80c71002 0x37c029812f009e 0x6ac58884470392 0x149407b82ab0f4a)) (q (w 0x9041688bea9517 0x5bc26380a9117a 0x207c06387ff08fa 0x12bc010838f073a) (w 0x4a40058117018e 0x111c0e48053009e 0xaac3d281ab1622 0xc84457852501ee))) (q (q (w 0x282c06f812f1516 0x2a2c190881f115e 0x4a408b8b11088e 0x149407b80df025e) (w 0x8615587a50356 0x2c1c4fb80a702dd 0x31c3d280210c1a 0x4a402c800b140a)) (q (w 0xaac29280f701be 0x30041c289888043 0xd8c521800d087e 0x29e02c800b06ce) (w 0x28cc1c7860d0455 0x1e964d684af136a 0x26b43d2847f09b5 0x26b62bf8b5c8f4b))))) (q (q (q (q (w 0x20d44178833104e 0x24844d6891c9417 0x282c23e892311f2 0x45c0d58c01135b) (w 0x21d423e881a9417 0x262454b879d0652 0x3410785d31416 0x11fc20b84db06c2)) (q (w 0x45c50284b3093a 0x4bc02781290016 0x7243d284470556 0x3dc029805900b6) (w 0x11f220bc0c70a4a 0x22bc45e8a8b898e 0x2b9e19487ff103e 0x149407b89b51311))) (q (q (w 0x15fc2148904961f 0x26143b1855b0a5a 0x2c8e271875d13a2 0x2dde41a84c70fed) (w 0x2022591c4ff1645 0x2c8c5c3c923098e 0x25744af8b2396ee 0x3410785d31416)) (q (w 0x1a8c300838f06c2 0xdac58781ab0456 0x111c3d28417095e 0x2c08b8a05018e) (w 0x13c094805b00b2 0xaac0e48197025e 0x59c19d82cd05ae 0x37c0298021066e)))) (q (q (q (w 0x2c4220bc52501ee 0x3dc29281ab0d46 0x136c053856f0f4b 0x105c25584b1073e) (w 0x8416b82cd02ce 0x281406381c90556 0x149407b80df00b6 0x1f7460a887c8043)) (q (w 0x29e43a881b10e2 0x45c54b879d0652 0x15be4d28c0c882f 0x21d440d8a8b0ff5) (w 0x2c442238ae71106 0x4a408b80c7082e 0x15bc0b382d7025e 0x105e29280f701be))) (q (q (w 0xedc33086630f69 0x1394345868d117e 0x22e44e889610bde 0x14ac29887630ece) (w 0x131c27f81f3041e 0x1f8445e8beb116e 0x1ffc40f88af116a 0xaf445388b11082)) (q (w 0x10845a143b7818e 0x17fc2f78b07110a 0x131c2e9853110fe 0x1f7443d820f09fe) (w 0x220c43a881b0ff6 0x7941db832911c6 0x59c19b84171546 0x15bc16b82d30676)))))) (q (q (q (q (q (w 0x16408b80c7057a 0x4bc027812900b6 0x37c005852500a6 0x3dc01082bb051a) (w 0xcec35d8bfe809f 0x1ad43e988be876f 0x22dc45c82050412 0xc8440f88af17d6)) (q (w 0x8c45888647076e 0x89c30586010c1a 0x13c084853b045e 0x8415d8b49051a) (w 0x14c02c8129025e 0x31c15e80df0016 0x2c02010c0f70a4a 0x89435f404f885a))) (q (q (w 0x2ef406282bb00a7 0xede2a285a681bf 0x37a20bc12108f9 0x26a404580f71436) (w 0x26a40408a010a4a 0x37e29280f70042 0x206c3fd84c7082d 0x105e194888310ea)) (q (w 0x22f4298c4c70219 0x19863ff88ab0fc2 0x5f42338083082e 0x111c03780c504ee) (w 0x1f7429889fe8cc7 0x198419488830ff6 0x198c4c48385011a 0x281425584af06d6)))) (q (q (q (w 0xe1603780f70a4a 0x2c0c2348447082d 0x196a298c3290e46 0x22041e883b314b2) (w 0xe5c233887f10fa 0x1a2c20b85ef0bd2 0x111c44284030d1a 0x12c45a18a1312c2)) (q (w 0xdac2e987630ece 0x10ac086820f0a5e 0x234438804d00aa 0x21b443b806f057a) (w 0x1fec40d88831072 0x7cc19487dd018e 0x198e21b8b008cb7 0x104c31886bb90fe))) (q (q (w 0x21ec06284b1081a 0x1c8c2988989076e 0x220c3fd87dd0cb6 0x31c15e832911c6) (w 0xb3416b80f70a4a 0x1034258441385a6 0x17fc5008631018a 0x103607b85250106)) (q (w 0x119c45b8309115d 0x345df820f0bca 0x2ef4005804d00aa 0x22e4206808d1156) (w 0x26241db88b50cc6 0x22cc03780f70a4a 0x1982026c8bd0fc2 0x83e2588b0306d6))))) (q (q (q (q (w 0x22fa206c5fd1475 0xf4432a803f0d6a 0x1d9c2e989610d16 0x103445c899f0e6e) (w 0x83c23f84db072a 0x1f8440f88bd009a 0x22c442087ff10d2 0xe142598413114e)) (q (w 0xb4c19d8167066e 0x15bc0b082d7059a 0x844d4806f01be 0x3dc29280c7057a) (w 0x15142fe85a88043 0x19242bb857b03aa 0x6bc4b6838b0576 0x1407b85251696))) (q (q (w 0x6a414682ba809b 0x37e063856f05de 0x14bc32b87a70ec5 0x17bc2158535117e) (w 0x18cc45588b71176 0x259c2ff85fb08ce 0x111c23f85f10262 0x9455280bf02b6)) (q (w 0xc2928a05005a 0x22f426388b3000a 0x1d43d4420f8ffe 0x22ac27f88b7070b) (w 0x1afc55988af0bf6 0x1d4086438b88ce 0x148c25888ab06d6 0x2dfc60588690716)))) (q (q (q (w 0x131c33188b9041e 0x59c40f8beb0fc2 0x37c0b082cd0676 0x149450282bd076e) (w 0x31c3ff800501ee 0x8402688b5117a 0x8b430381ee841f 0x7242b78087044e)) (q (w 0xc0c482d3039e 0x12241c184da8717 0x119c32584ab0962 0x56c11681310e6a) (w 0xc2928a05010e 0x119c20b440d800a 0xebc1704413888e 0x10ac58984db0262))) (q (q (w 0x21c41b5838302b6 0x12ac29184b113f2 0x1fec3ee84c70826 0x59c194840d1106) (w 0x31c10781610676 0x37c5bf80030a4a 0x8400280f70716 0x1f7435d887a85c3)) (q (w 0x2d0a206c8830ff6 0x174c43888850856 0x1ce4319837f0d6e 0x206c3ee840d09d6) (w 0x259c19484170826 0xcec0b3833709b6 0x111c23f820f02c2 0x9455280bf02b6)))))))) (q (q (q (q (q (q (q (w 0xb3417081a9005a 0xaf402683b701be 0x3dc2928a05018e 0x136010838b0006) (w 0x12bc01784cd0081 0x80c2218994805f 0x2e3c0f783db0322 0x180430387350c1a)) (q (w 0x2652020c227045a 0x181c39a8b8f07b6 0x110c0c882090222 0x2ffa107c04104c2) (w 0x83a170cbeb0642 0x50c095813f0706 0xc502816f005e 0x105e292808702b6))) (q (q (w 0x133625586930c95 0x119c098815f082d 0x4441c38735099a 0x56c17081911816) (w 0x15bc0d480871692 0xe2c02682d705a2 0x28140108003000a 0x8629280c701ee)) (q (w 0x57c10781cf0081 0x4c40a1813f02c2 0xc043838302b6 0xcec17440418a4a) (w 0x56c02c8109044e 0x12bc0208bed0102 0x18344cb82970d26 0x19ec29280c70c02)))) (q (q (q (w 0x2a040ad40418042 0x2704130404d8102 0x4c40e7833b02be 0x56c0888683045a) (w 0x1040268bed010e 0x193a020c0210a4a 0x10423384ab0d26 0x106010867b0a4a)) (q (w 0x74a026c9a11821 0x20743ef830504ae 0xc9c44e889b1146 0x17543c387628213) (w 0x22fc45d899f0a6a 0x22d43f088b9116e 0x89c0ec81ed0212 0x4ac19d8167066e))) (q (q (w 0x2c445de800302b6 0x182c010804d0a4a 0x4fe30686070c02 0x83e043808117d9) (w 0x12cc349849d027d 0x2fec35c85bc827f 0x4fc2558ac508be 0x181c0f782030322)) (q (w 0xb7c35f860b0c02 0x13419d8227066e 0x56c0978bed0706 0xbc0108525041e) (w 0x58402c817b0262 0x56c19d8167044e 0x83c02685250082 0xc9c219402f8042))))) (q (q (q (q (w 0x3d4017404197d6 0x89c0f08bed0012 0xb8c1078041047e 0xbe010804d05be) (w 0x30c305860d1621 0x14292815b0222 0x223a09fc0ef0016 0x1f82087c89b021e)) (q (w 0xc9c45588b70f52 0x13fc40f410f821e 0xc9c27f881c84af 0x1afa130c10f04ae) (w 0xbc292813f0446 0x10cc19388b28447 0x58413042e18022 0x181c5de846917de))) (q (q (w 0x22c03f82290c16 0x8fc09f822300de 0x149401780ef05c2 0x8402682df05c6) (w 0x4fe1b5810c805f 0x88e25584b10966 0x2fbc09084ff166d 0x2864111844708d2)) (q (w 0x1342928161103a 0xc9c4e4806f01de 0x2fc403f87df04c3 0xba61938211000a) (w 0x2d4408485f30d69 0x59c19b84b30d26 0x181c0ad84af02c2 0x8ac014802d0c02)))) (q (q (q (w 0x1494174820f17e2 0x8fc4468897005e 0xb7c17183270866 0x14940f88021009a) (w 0x78c3ce4109805e 0x2fc40ad860b0cf2 0x1407782e1036a 0x77a0f8c8b30a4a)) (q (w 0x2bec320804b04d2 0x17545228a4f0b6a 0x267c29a88bf0ec6 0x12cc34988bb0d6e) (w 0x4c4257846709d6 0x8440ad8c011172 0xcdc4438841114e 0x5c00181f30fc2))) (q (q (w 0x111c0d688b5005a 0x22dc2928bf1154a 0x104073822b0c0e 0xb8c16f816703e2) (w 0xcec01788a902c2 0xa40848021009a 0xbc17180e717e2 0x39e010804d0676)) (q (w 0x2b3429982a50c81 0x12741de83b10ae2 0xf0c20184b30d2a 0x1d8c3708a13149e) (w 0x22ec27f852d0ede 0x111c234846b17de 0x6d4455842b0446 0x83c1128151029a)))))) (q (q (q (q (q (w 0x39c03780870116 0x5840b3881f0fc2 0x1341718525057a 0x210445888a7005e) (w 0x42444380c70ffe 0xca4443402f8042 0x8401787d50eda 0x39e3058b10805f)) (q (w 0x2272084c5e10c59 0x182c30088990cc6 0x1340b387df153a 0xbc450832910ce) (w 0x8419380c70ffa 0x1dd40ce41df857a 0xeec20041f18d9e 0x9a61dd84028447))) (q (q (w 0x180445a86631171 0x1ffc15e8a9d0c16 0x1f5401788bd018e 0xbe01081df110e) (w 0x77c01781670fc1 0x52017c021009a 0x77e043807f0102 0xe1e27b8aad07ad)) (q (w 0xf0e5228a4f1775 0x111c2dc87ab0c81 0x13e427984f1075e 0x14d41e187630a5a) (w 0x3d4043815a8787 0x280220bc52507af 0x256c2ae449d81ee 0x13f43d444cd8ec6)))) (q (q (q (w 0x2082275c8c911b2 0x15e2291c8c908fa 0x9c0ad45318c06 0xafe55882be8be3) (w 0x17c629280f50be1 0xd741b184731789 0x196e3a484068be7 0x268c41585091249)) (q (w 0x250460a87f28cc3 0x14fa33cc905106a 0x1f0a349c5fb0bfa 0x199c35a4695897a) (w 0x1c8e3a78ba28d77 0x1d261de83b10685 0x6523a7c3f70be9 0xdcc0864787848a))) (q (q (w 0x20cc60a89008f4f 0x1ad43a786b68f57 0x1ed626383c48e9f 0xa601180290459) (w 0xae415a8ab10d7a 0xfc44f485148f87 0x2f7a3e9c48d0a1e 0x9bc00884a103c6)) (q (w 0xea4276496d84e6 0x13d24cac6990d36 0x26542de848906be 0x11041ae844289eb) (w 0x8b402a81ee8883 0x7240c484310887 0x15fc30c41c9839e 0x268e32284a08b7b))))) (q (q (q (q (w 0x272624989e50801 0x2c613e80b10541 0x1ae2150c5fd150d 0x169a3e9c6b50fa6) (w 0x27e631786330bfa 0x155a4ffc3bb09c9 0x2d4430a44118822 0x282e2cc85728c2b)) (q (w 0x28ee2b981d10459 0x260a52cc4f90d71 0x106a540c037006a 0x17fc31843cb8796) (w 0xc6c0c7831c8837 0xc762298ba48637 0x12f645e84bd0ffd 0x228c3d189cf1361))) (q (q (w 0x10cc21b86750c3a 0x914126823f113a 0x26c60b387df0462 0xddc4c2819b0ab1) (w 0x29dc22d84110f5a 0x1d0c37984470a6a 0x24344478b4d1136 0xf74306860706aa)) (q (w 0x22641b4889f0d7e 0x16642d08b810cce 0x10cc18f81b90b3e 0x2254445888d112e) (w 0x149440e832910ce 0xa6434f857d0caa 0xc9c448802f0d36 0xc01680be86ab)))) (q (q (q (w 0xba41078bf1044e 0xcf41aa81890402 0x1a6c34f857d1362 0x1304448802f0a4a) (w 0x59c3ef84bb098a 0xc8444484b302c2 0xc9c1948867111a 0x2fc26388a0817f)) (q (w 0x1a7a05fc3270ffa 0x12ec40942e985ae 0x131c40343558972 0x1046237865286ef) (w 0x191c22dc0c504ed 0x216446844c18526 0x275c4698501060a 0x300446488d90c0e))) (q (q (w 0x4bc33386bf022e 0x5e413b815b03c2 0xc8446183291812 0x25e412a46478526) (w 0x23123a1c53508a6 0x4bc0bc48598ed6 0x111c3294889825a 0x200425d88c6911b)) (q (w 0x131c46b49798642 0x12ac15b84c10d36 0x25e407b80210a4a 0x2fc19084b31002) (w 0xd541bb891692f3 0x134a543c2d71363 0x20d427f84370f92 0x2a2e0a786be8f93))))))) (q (q (q (q (q (q (w 0xdac22381971645 0x8425784ab0572 0x25744af867906ee 0x250a1bbc4b306aa) (w 0x27bc27286a90776 0x2d3c3b1876513a2 0x201425d88f68cf3 0x1fc43d5893e92bb)) (q (w 0xc44330895d0cf2 0xd5c19e879705f6 0x86c06082930956 0x195426084ed033e) (w 0x102417482b9056e 0x52c1bb82d71472 0x45c259816102ce 0x1804303860d0d7a))) (q (q (w 0xa4c15a43778c16 0x2fc1bb8a8a8cf3 0x130415b437792f2 0xb5c20487ab8956) (w 0x131c25d89231212 0xddc404814b029e 0xdde4bc80bf0966 0x245a551ca0111bd)) (q (w 0x6a415c802f05ae 0x53c096812f1546 0x131c25d8aa38296 0xb5c1aa880695cf) (w 0x1fe40d482b9005e 0x2b9c0a5812d025e 0x28b63058a2c86ab 0xdda573c21b0d7d)))) (q (q (q (w 0xd564bc80bf06aa 0xcf21bbc9cd0d4d 0x2d324e6c6bf0436 0x15621d0c4a90742) (w 0x5e2587c7ad130a 0x12ac15c808108d2 0x8450289a9082e 0x1562010c52101ee)) (q (w 0x12ec40847798ef2 0x203450e880e9023 0x2d0a407c4bb12ba 0x244c4b98a1d8baa) (w 0x20a43f489111232 0x82c02f83af101e 0xa640bc800d0622 0x2a340ad833d01da))) (q (q (w 0x1804112821b0442 0x6a435f860d0c0e 0x5840cb819f0356 0x15f4204852102ce) (w 0x844d88a3905d2 0x25e425980bf06aa 0x199c334851a901f 0x130413b84f1155a)) (q (w 0xae415a80ed0526 0x10242908161101e 0x25e41aa80211362 0x26c416b84b3017e) (w 0x25e405f84b30042 0xbc543402186aa 0x2040628a00901f 0x26a420b84ab056e))))) (q (q (q (q (w 0xae220bc0f70a4a 0xc7a029c15b00a6 0x2f9a543c3391582 0xcf4122823f032a) (w 0xa4c13b8667150e 0x14fc3294ac18562 0x11bc19e8a7f0c0e 0x2c8e4f98669047e)) (q (w 0x18045048a7f17e5 0x2cde51c84f5049a 0x202440683730639 0x198440884bb12ba) (w 0x2b5c4b98be29013 0x202448488290fd2 0x1b420e805f075e 0xd5c1ae8abb02f2))) (q (q (w 0xcf4276821b042a 0x2cdc0c782991412 0xba45ea819f01a6 0xad40d58b2301e6) (w 0x5440b08a391582 0x10240b3805301da 0x203c1aa84171362 0x12cc4bc8021017e)) (q (w 0xc4400681788043 0x86c276833d06ae 0x8433a86bf0c02 0x2b0415a819f0356) (w 0x14c07680f302a2 0xba42048a3902c2 0xd5440784171362 0x8625980bf12f2)))) (q (q (q (w 0x14e11f83110679 0xa4c33382770022 0x8fc53f833c9013 0xa4c4048b3713e6) (w 0x28dc15c82b70356 0x8435e815502a6 0x105c4d88a390812 0x25e405f84b3101e)) (q (w 0x154114402186aa 0xad405e827680ab 0x1bc11343558572 0x3dc29287aa9013) (w 0x220c439876d0812 0x15bc3fd84c70976 0xca425980bf0042 0x2fe0b2856e8043))) (q (q (w 0x308c25c84cb118d 0xeac1d1869f11ae 0x67c0d4803d06ba 0x230c46684b30572) (w 0x308446b43a381c6 0x12142478aa90d36 0x5741d1811501a2 0x38c15b84b302c6)) (q (w 0x2fc0b280c7009a 0x26ca010c0210642 0x15411640d183ce 0x1a642448b7c80ab) (w 0x8b21d1c69f181e 0x2562242c1d1039a 0x2f821ecc35d07b2 0x1dac20e83af0842)))))) (q (q (q (q (q (w 0x123e293860d0116 0x2bf2265c59f181d 0x74c48047ab86e6 0x203e47f89070fce) (w 0x1fa448c81d31225 0x261c27341d39222 0x1a5a408c3bb0a6a 0x154c1b3854f09aa)) (q (w 0x288424c48c386c2 0x23fe29a84530aba 0x151c19f836d0cc9 0x199633b8368867f) (w 0xd7433bc36309a9 0x150e1a6854292bb 0x14e239ac34d0e69 0x127c37d45398412))) (q (q (w 0x25e62468bb88df7 0x2532276c54f09d9 0x3dc5e4494d8a3a 0x26a629289a8930f) (w 0x2e524d9c34b1571 0x149455749f38bfa 0x1e5e00887969443 0x161a50bc60b142d)) (q (w 0x17ec08445878322 0x10617080408213 0xd12170c9a91799 0x1af4073417782ee) (w 0xd161a5861481cf 0x3a2068c60701a1 0x236c33f40e98012 0x19fe1b38b808c2b)))) (q (q (q (w 0x2ad2554c0051695 0x28e44ca4aaf951a 0x2ad63038aec932b 0xcfa265c1890995) (w 0x15244fd433f86e6 0xfe2a4803e93f7 0x21222a4c5270e09 0x1741ea4705886a)) (q (w 0x1e5a1eac5c90b96 0x18340734797832a 0x1d5e301875681cf 0x1c122a4c08b0a91) (w 0x1d420244c5898a 0x1c1a382c3730856 0x36414081750092 0x18ec27184e1015e))) (q (q (w 0x14d42298ba30c82 0x5d60d48b488093 0xa0656c86571331 0x89a383c0210a5d) (w 0x1d8c383484997d2 0x2ae6229847c9333 0x10121a0c4490681 0xf9255dc07306ea)) (q (w 0x25a4576c8990b12 0xe341cd85370afa 0xdc1b686f50ee6 0xd0436286cb072a) (w 0x139422983bd113e 0x13fc090889b1616 0x222c010832914ee 0x256c4e88895107a))))) (q (q (q (q (w 0x58440e81650ffa 0x12441ff87070ece 0x1340b387df1576 0x144cc8a13064e) (w 0x1bc53743418156 0x2c8e0868afd14df 0x219c44c860b05cd 0x2c8c1b983270652)) (q (w 0xd045f78521025a 0xc9c02681670fbe 0x2a5c34143418042 0x182c5f68b4b835a) (w 0xdcc0ad8899025e 0x8424a849301a6 0xd04107899913c2 0x1484193832910ce))) (q (q (w 0x219c3058b4a96fb 0x2d2e29083270652 0x172411c85e11139 0x228c25086c9013a) (w 0x18d4144830301fe 0x9b409d81371686 0xd4c1ef83e107c6 0x219c2d58607162e)) (q (w 0x5943fe88950652 0x58440e81670fbe 0x1c1c3b786e70dba 0x10041d784dd009a) (w 0x284c57f87450e66 0xc9c445883d1332 0x6f40e1855a81ff 0x24418086c9020e)))) (q (q (q (w 0x33409b813900ca 0x226c1d9890d0a0a 0x100403886c101fe 0x22641b9810d15fa) (w 0x45c0978bed1696 0x225441e888b0042 0x20740b287fd12b6 0x1dbc37386e102c2)) (q (w 0x59c3ef8abb0e0e 0x83c4cc8a13009a 0xc9c19488670682 0x2d2c44c406596fa) (w 0x56c1b980fb1796 0x59401080651646 0x1340b387df0922 0xca44338341041e))) (q (q (w 0x2262032c521064e 0x35424b83731436 0x219c010852100ca 0x1ff44cc89e10652) (w 0x196193804d02ca 0x2c2c048c74909c9 0x224c07dc4ff0242 0x225441e802100ca)) (q (w 0x2aec0b0881d13a2 0xc9c02681670fbe 0xe32032c9991426 0x3fe4b4853d12de) (w 0x227c29b860715da 0x219c53b8ad91136 0x20744ad89e10652 0xe5424883ff02c2))))))))) (q (q (q (q (q (q (q (q (w 0x1c1c3b3839b0afa 0x1bd457f8775006e 0x2aec08680710d8a 0x266450981670fbe) (w 0x2bf406a883d1116 0x1ff4010806506da 0x6f6193804d02ca 0x22642c4853507c9)) (q (w 0x2c8c0978bed1696 0x2fbc5868b170a42 0x1b1439986f5037a 0xe6c03880d515fe) (w 0xdc1b6810d15fa 0x83c032834f06a2 0x219c0108abb0682 0x284c41e888b0652))) (q (q (w 0x1ff44cc895b13c2 0xc9c0b387df02ca 0x19602687070ece 0x18c431683f3087d) (w 0x160444e8601049a 0xffc1b7839b0afa 0x29b445141bd872a 0x2a74448426d8cea)) (q (w 0x2264144c60b00ca 0x5943fe8037037a 0x59c38387670fbe 0xca44338021009a) (w 0x182c54e4037864e 0xc9c1948867037b 0x219c130820e8607 0x1340b387df0652)))) (q (q (q (w 0x7ec4c14261864e 0x4dc09a85050a0e 0x219a09ac1190192 0x4de19383290512) (w 0x228434c865504d9 0x15f409b88990afe 0x91444e80410c3a 0x219c118824d047e)) (q (w 0x1b4c0b0881d0652 0x1c1c3b289ef0ed2 0x194448802f009a 0x2a941134137864e) (w 0x276c223818303de 0x29ec31d8a21025e 0x226c53b853517de 0x1afc020889f0c0e))) (q (q (w 0x228c02986670d5e 0x1a6432a82990792 0x842be857f1142 0x293c522832910ce) (w 0x20740b387df1332 0xcf417d852502c2 0x984026802f026e 0x9b619380651122)) (q (w 0x18ec1b5814b1711 0x14d45f7855714f6 0x227c303889b14ee 0x219c33386af0d7e) (w 0x293c522895b0652 0x20740b387df1332 0x4dc19e852502c2 0x22840328891005e))))) (q (q (q (q (w 0xc9c02680210df2 0x29dc4f48bee8513 0x7bc359889b001e 0x265424282270c0e) (w 0x22841448add0d32 0x1f7c44b80210df2 0x9840b0881d02ce 0x219c02980411132)) (q (w 0x4dc19e830d0652 0x1340328891005e 0x295c09d4289864e 0xf0c13e82f704d6) (w 0x19f4069889f159a 0x16402e8bef02b6 0x13e453b85d70086 0x1acc44d81d903de))) (q (q (w 0x12140e68607044e 0x225441e888b0042 0x58440e81650ffa 0x1c1c3b786e70dc2) (w 0x1f7c4bd82fb0a4a 0x174c4cc8a1302ce 0xca443380530082 0xbc09b833d061a)) (q (w 0xc9c02680651122 0x227c5108b2e84d7 0x1f7c53b853517de 0x1340b0881d02ce) (w 0x15642368533064e 0xb0c36486f30336 0x9ac34c88a1009e 0xca443382890caa)))) (q (q (q (w 0x1ff44ad8895107a 0x1844292802f02ca 0x25ec032889104c2 0x8e411b89991426) (w 0x1c1c3b486d317ba 0x2d742e981670fbe 0xc9c026889904da 0x2654116419b8042)) (q (w 0xfc44d88a10c0e 0x14243548b750caa 0x2d7411c819b1146 0x8444c826d17ba) (w 0x20f4445832910ce 0x58440e81670fbe 0x1d944f787690da6 0xcf417d80370e0e))) (q (q (w 0x1844026802f026e 0xc9c032889104c2 0xc9c03288910606 0xdc599889c806f) (w 0x219c03288910a4a 0x2fe201bc3270652 0x4de27f80658242 0x223a032c02100c9)) (q (w 0xca44338037144a 0xc4734037864e 0x2272130c15b0337 0x92c12687df086e) (w 0x9b6306822d04d7 0x9f6125824d14a5 0x180444e842d0381 0x9b4447827d045a)))))) (q (q (q (q (q (w 0xc9c1948867009a 0x59c22841c1806e 0x9b601b8327009a 0x9f6016856912f9) (w 0x22740b384370fbd 0x107413e804d0c62 0x108419488670c1a 0x9b44478527006e)) (q (w 0x13413581c1064e 0xdc193832910ce 0xc9c19480371432 0x7062158870806f) (w 0x9ae30085ff0fba 0x9b63e0850915c1 0x21c413ec5271565 0xca40b387dd0856))) (q (q (w 0x67c04086ec8513 0xc3419e42f7946e 0xbdc5f98303859a 0x1fd217bc5ef0bc2) (w 0x209a1a0c9070856 0x19721a8c7d90856 0xd041a8839b860a 0x80c0f743c38042)) (q (w 0x8ac2e1805d07bf 0x1afa1f1c08b0d46 0xf8c1e143e582aa 0x153c2e9828905ee) (w 0x58413586310c5e 0x108401b832902ce 0xa26010839a84d7 0xbde114805507bd)))) (q (q (q (w 0x2fca1cdc2cd0679 0x211a1e1c2d3059a 0x7a1efc00f0026 0x2a41d5801f82c6) (w 0x1fc11581ef00a2 0x17bc462842b0fc6 0x18bc31883e305ee 0x15bc30084210642)) (q (w 0xd7400f43f384d6 0x7bc02885f70152 0xbdc03f822b0406 0x7c21587e2803f) (w 0x108431783e3118a 0xc841f9856f0c02 0xbde4e0801f84d6 0x1aa1f1c3730ab5))) (q (q (w 0x169c1d580a902be 0x8ac24281ab03ce 0x10ac3f1807f045a 0x18bc46285e50bc6) (w 0xdc19082f70a4e 0x9ac2b786010842 0x3b4571406b803e 0x6a40f388468153)) (q (w 0xbde604822d0456 0xadc0d5819f12d9 0x3b4005801317a2 0x15bc3008b7087e7) (w 0x1794547441d84d6 0x1ac2cf862f07e6 0x180400f82f7083a 0x108413588cd0ade))))) (q (q (q (q (w 0x232200fc0370642 0x233c29089e30502 0x23642e085730d7e 0xb6c084862d11ae) (w 0x231c5ff88d503aa 0xaf4017828d04e6 0x8a45e882bb03c6 0x15bc30083210042)) (q (w 0xdc076800b0026 0x15743ba853680d7 0x27844ad8aff16e6 0x14a44f687631426) (w 0x4243488a3484d7 0x13f446c85e114ea 0x2314464826b09f2 0x84293852113c6))) (q (q (w 0x23344608845003e 0x67c0cb85ab0c02 0x15bc01b81ab119e 0x1afc190802f118e) (w 0xada140c56f0c02 0x6ac0cf828112da 0x15bc19088cd00d6 0x1ae01b80ed0156)) (q (w 0x2324140c3bb0ebd 0x1bc04588c5070e 0x23121f9c8d102b6 0xa06037808b0502) (w 0x1dfc462874104a9 0x15f45ea85590a92 0x2324467849111a2 0x2c00285350c5a)))) (q (q (q (w 0x1804116819711a2 0x1a44326441d919e 0x9cc06382ef0c5a 0x22240ad445191d2) (w 0x235420e846d8a42 0x14fc0c7820308a2 0x8ac0d5819f03de 0x180400f8321045a)) (q (w 0x2c00980050ade 0x1076035803701da 0x1484228c12d070d 0x234400582811192) (w 0x277c249844700d6 0x7c03784050e7a 0x107404588c506e6 0xa0601083210ade))) (q (q (w 0x23542b4c2730ca5 0x277c24984470502 0x14fc1b984050e7a 0x7c01b8021119e) (w 0x22c462806f00d6 0xa06190856f083a 0xe3413985430ded 0xa040d58b050576)) (q (w 0xc84248841d0116 0x3b4002856f0c02 0x2c42035c06b006e 0x3040d5815b0116) (w 0x149415b8bd1018a 0x3b403588c7005e 0xc8400280130016 0x2322035c56f006e))))))) (q (q (q (q (q (q (w 0x840ad8521158e 0xb9c46442818642 0x1d4439f8255083b 0xdcc14080d3092e) (w 0xbdc468801f0042 0x26a446381ab119e 0x8b40d4884700b2 0x302401b86010456)) (q (w 0x1626190856f00d6 0x10ee351843b0ed5 0x26a421d85891189 0x6a4423805900ba) (w 0x3024116822b0356 0xc842b7860100d6 0x19dc21f406b806e 0x54c35f45898d36))) (q (q (w 0x24722e0c6010b4f 0x24d43f7882f14ee 0xcf414782b68b87 0x18c22f1c3c317e6) (w 0xd841b2854f087e 0x7842e081670bc6 0x180401b8a370456 0x15441ea45c180d6)) (q (w 0x7bc2f1854d06ca 0x29fc5a28a348bc7 0x28dc11581910406 0x1796300822d0356) (w 0x178e29081530bc5 0x34c07687ab0e31 0x17942f1815b05c2 0x28dc0d581a90b82)))) (q (q (q (w 0x84300822d0456 0x1706035801f006e 0xd0c44083950361 0x2aec1d883bd088e) (w 0x29c2728b0b00ca 0x48427f8a1313a2 0x21d43ee881b0ec6 0x14840b381610a5e)) (q (w 0x21dc41c802102b6 0xdc4d4832910e6 0x48427f80908363 0x2c8c1b987828123) (w 0x6c40a981670fba 0x8419485c110e6 0xdc4d4806b003e 0x18bc56a85888763))) (q (q (w 0x209c14485d3146a 0x5940b38161120e 0x2fcc19e830d0532 0x28dc2f281ab0786) (w 0x21c447d8601045a 0xdc19489a90762 0x2a45f943b180d6 0x178c4e045898786)) (q (w 0x7bc01b806b0c02 0x31458845c180b2 0x178e01782b71402 0x8ac51b85e50b81) (w 0xec403580370c02 0x22141558baa8b83 0x16b44408b430ca6 0x15740d184470a6a))))) (q (q (q (q (w 0xdcc4ec8b130926 0x17ec43d887d014e 0x45c01b85fd0d26 0x1ac0b3881b10e2) (w 0x14bc3b1895b13c2 0x65c194801f0042 0xb4c16688e28347 0x17de06082768bcb)) (q (w 0x35457f84790e49 0x25d434685850766 0x220c5898afd0926 0x21f415e82d706e6) (w 0x17ec0d182b910f6 0x27844b08a8b0bfa 0x1fec3b187671426 0x840b2814b0a5e))) (q (q (w 0x20e4035801f006e 0x21cc438886d10ee 0x119c55241a38652 0x111c588458593b2) (w 0x13fc5858003152e 0x161443a8131014e 0xae4060828f04ee 0x68c01782b7067a)) (q (w 0x206c0b3814f0296 0x45c03580370042 0xec42e081610652 0x28ca0d1c27d00d6) (w 0x18b213ec277000a 0x24f21d8c54f0aa2 0x68a2c2c90706e6 0x54415c45c187ca)))) (q (q (q (w 0x15c33e82768cef 0xdcc04688730016 0x434012828f10ea 0x1f7415c82b70612) (w 0xcf40b3814d02a2 0x21ec0d1806f0042 0x21c42fd887d0bfa 0x1ac0b0881b0bfe)) (q (w 0xca42e08601006e 0x21d44ec838680af 0x2efc5b980050016 0x111c069864b1102) (w 0x1a2c24984970caa 0x101439e896113be 0xb5c439888306e6 0x21c402b82bd005e))) (q (q (w 0x1a4c2fd85ff10f6 0x170435e85fd0c02 0x8419481a300de 0x7e035801f006e) (w 0xae202bc38f095d 0xf244e5406b8046 0x23b400e8a7f010e 0xca4099831f0636)) (q (w 0xbec00f80370042 0x68e14c86670caa 0x29fc04380810e55 0x23b40b0801d063e) (w 0x176c23b84648613 0x236435386a90baa 0x124c2ad855d0b02 0x1cf44f789df1542)))))) (q (q (q (q (q (w 0x231c1b984050e76 0x6ac216802f119e 0x23143f188e9032e 0x22c03f8c090452) (w 0xc6453f820100de 0x2304469856f1196 0x199c14c81a30612 0xc8401083290caa)) (q (w 0xbec31a801f006e 0x1fc08687e28347 0xb6c5ff8a7f00de 0xc84010869916be) (w 0x13a2184c56f006e 0x13943be83e10776 0x10a4010812109fe 0x12144748c0888cb))) (q (q (w 0xc5c18a8bf303aa 0xc242be84651042 0x21140d1863513c6 0x7c46988cd1182) (w 0x149446388cb0ade 0x14844648527118a 0xc2619080370d7e 0x80416882db0021)) (q (w 0x8a402a8bd11812 0x23340d582ff045a 0x124c26f8528862b 0x1cfc4ef876312a2) (w 0xc243ae875b13a2 0x2314464842913c6 0x14942938521118e 0x7c46980210d7e)))) (q (q (q (w 0xdc2b78315119e 0xf8427443098642 0x254412a86ab08cb 0x1d8c3b28a1313de) (w 0xdcc21484fd0a52 0x1d944f78a9489bf 0x10a4294844d09d3 0xebc22389c8889b)) (q (w 0x113427c84f309e2 0x137c46485210256 0x211431a802106e6 0x10a419088cb1182) (w 0xa3c53f8796889b 0xae415b8c09033e 0xdc01780f711d2 0x137e2b78321119a))) (q (q (w 0xb4405482f717a5 0x22c53f8319051e 0x137c463844d118a 0x233c184831b11b2) (w 0xc84469856f062a 0x68c17d8037003e 0xc560d589948613 0xc6618a86770459)) (q (w 0x1afc226c1530571 0xc6400e8b8b039a 0x68c18482d70d32 0x68e01b801f0652) (w 0x211c33581e117fd 0x8ac0cf81a9062a 0xc264748c09045a 0x278c21b82811189))))) (q (q (q (q (w 0x57c0ad87e30a4e 0xc841448821024e 0xc8446788d90baa 0x78c0f088d1108e) (w 0xb445ff88d30456 0x6a40d5866705b6 0x2d142b78309055e 0xdc190801f0346)) (q (w 0x137e50981f68633 0x1f8c1b9842d080a 0x1bc045807f118a 0x840d588cf0632) (w 0xc2401788c711a6 0x7c0d18b450ade 0xaea18cc321006e 0x30242e0c0ed04e6))) (q (q (w 0x14cc328467d845a 0x124c2ae86ed888e 0x101439e89df1542 0x23143f18373085a) (w 0x84037808b00fe 0x2f4a379c56f0642 0xc64379822b03c6 0xb6c4638bff0556)) (q (w 0x234c184802f05a2 0x6ac4678197003e 0x68c5a2856f0cfa 0x6120d1c321006e) (w 0x9c41398bff03c2 0x2dcc20e418587be 0xdcc202873d13be 0x6ac01788cf118e)))) (q (q (q (w 0x1bc01082bb056e 0x10b401b8c0901da 0x22c462807f0fc6 0x2342184c3210ade) (w 0x2ffc0f189b909d6 0x1bc114835505b6 0x1fc3f1808b118a 0x68c46a830904de)) (q (w 0x15bc604801f11a6 0xc8435f8521006e 0xc6415583148633 0x2354184856f006e) (w 0x7c19088d30346 0x10144f28ad88633 0x278c463841d9192 0xc8401085250a42))) (q (q (w 0x1bce3a188d089d7 0x6ac46784eb0d7d 0x1fc3f1842d00de 0x235401b808b118a) (w 0x1bd6190856f11a6 0x15cc46784eb07e5 0x231c5ff81e30a86 0xd5401782db0d22)) (q (w 0x20403780210452 0x1fc3f1842d01da 0xdc137808b118a 0x235418480c50182) (w 0x302400f88d30346 0xc2618c83210ade 0xc2218cc3731645 0xc260d1801f0dea)))))))) (q (q (w 0x56c15b82930bed 0x840698afc8bef 0x2ffa37ac321118e 0xadc46882d103c6) (w 0x232406084531022 0x45c02c8889108e 0xf7c0cf819702b6 0x6ac46783730352)) (q (w 0x1c1e190856f006e 0xbdc3a88aab11a1 0x1c1c06980ed092e 0x68c46a802106e6) (w 0x6ac46781970456 0x15bc01b8309045a 0x7078642 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(14,1135039060446134318),(15,16174678075),(16,729147),(20,1071953480082710663),(23,1761465),(27,1491003),(31,2535600817311215543840439949131810),(32,100067639132328),(36,2268352339660451890939053325606752926706107784534572679193),(38,1573046),(39,36574175471417386980286481),(41,1139516820946280621),(42,1071953480082833547),(43,569519521424225365398324953222),(50,4243165518152532975645),(52,480499473734255572127530993747382554083357),(53,828762947891355783),(61,8781442908838572466311),(62,106115221553213),(66,549710062648836114465542234251),(72,470967413014440845468985085879665553547270),(74,76171514204269013099806900),(83,579421832443569236417880375322),(84,101167352160403),(88,1378133375638200343),(95,1425561),(99,1515673),(104,1062978716488294539),(107,869290393983492142),(111,74960485199097860952604807),(114,64986847187276621310918807),(115,8818512056613516525702),(116,68916963040788673358667911),(125,470967413014443322557989476254844526501894),(127,601710798849976560801864597704),(132,1139543212648366256),(134,396360202615660558),(135,70729761325748478248968206),(136,8781438404139433443466),(137,626466576841461225469494444186),(154,25942869589361757876199195588723330678209330176012),(155,4243161012903638163485),(159,896264709660090382),(162,995407679378817165),(164,589329584920792352575284904130),(184,14905428604010761609222),(186,8929048386624566739079),(187,29922832695026112912244742),(188,873790146729820294),(189,873792345753075846),(190,873796743799586950),(191,124804368777350),(192,14905419600110310195234),(193,873791246241448070),(194,4929100957977402469016370397888576),(195,873797843311214726),(202,107214464712872),(205,119857237680263),(206,194621209362531),(209,1121529913851379771),(211,1139547611231781084),(216,4178654275801363690148331268988987),(217,69520355895311878990446726),(218,1035927981128999046),(219,1035927981531652230),(222,15503909039),(224,927837186186133521),(228,1071985366591201449),(233,5111761502069134231854943094620220),(238,13355929156954310008879),(239,96217066496016),(242,15772401871),(244,95669055742090),(245,128654538801323),(246,76473561178222231981219978),(247,128654404575370),(248,282281160255261575416230772770),(251,226506979344401),(254,129359047465727611898249228),(263,100067303374991),(271,1585380328196677720),(273,12322906976431257542726),(298,100949254004974105169363023),(299,85768148836410),(301,12322934004626561294410),(304,8191336239217782145159),(308,12322906976431257542670),(309,9683596960933988940616079948426499355720015953938),(310,207266331164701),(314,100067639189650),(315,133052988022930),(316,133053122240658),(318,73148498399705322359160999),(320,3894603974773178211317214637244475),(324,68726724976669),(325,129359342613637189834522644),(328,1612380482799722594),(336,1085497268072218825),(337,1121523863249158325),(339,851278747542053002),(351,4503205021946363380188458440016006),(357,2434136757675242939008448914014232),(368,8191178612130775646294),(370,508963938403745840),(371,1949915),(372,1121523865061171383),(373,52896887929271740504588426),(379,589330490176117350121042231360),(382,1134992872366907451),(383,130857387450534),(385,1139516820879220912),(388,9187550510983599480891),(394,75264635363083714307678375),(396,549691924887189649063938744337),(397,138551351550108),(398,34760011924705551143452694),(406,1751935443311968302),(408,950360688727310483),(415,297137346941367964621597106216),(416,1135020365459718225),(417,2028466291749516060052333485178886),(418,75264044968212307621019794),(424,927827294809628700),(426,1089972277175812262),(443,1670904189016703036),(445,12027736550504451858438),(446,1121523315976560841),(447,8892330556458223648903),(450,3948017612972643180561),(451,70730351788228314701971594),(452,589329282504815960586850713734),(453,101717107875975),(454,963883583378350214),(455,1035941177416278150),(456,614085362801592058547415859383),(457,1035945575865442438),(461,869298094457921712),(464,576949579732942313738684973250),(465,343046002966324822253793276812472977064108),(472,132507124932784),(475,74961998034795331998515350),(476,14020088505352482938909),(479,4464621029226359423024),(480,12175328519691929477130),(481,589328374592835523715018383532),(482,508966137426739217),(484,563013731001794589),(485,71939757236704607144108174),(488,13872496541112807530521),(489,1053962173398221003),(490,71939794188743398680805580),(491,999917326521548935),(492,589330189051624733917454647434),(493,1053962173398212746),(495,107215269707840),(497,13208337187767973437478),(498,1949839),(500,126034501605920164077453324),(503,8892402627796627202251),(505,21376937114550585313187759944340540941690898931776),(516,1121530462130938039),(517,15772401839),(518,614090803521011477914552041518),(519,963865983741968409),(520,73450582451812419820208274),(521,614091709662140511956793229371),(522,68626223045590200259018752761619218519),(523,7969961814929763066010),(524,193521630543889),(525,1085495067505451184),(526,36225357392535667271112925564587474958),(535,36574286196931021798768688),(536,1071958427885191337),(537,819754099772031030),(540,8892357580805304344770),(541,72846267097939447437975686),(544,131955422773392),(545,71939720136026685193937062),(550,122607896027302),(552,70730351788228314701914250),(557,133055068405939),(558,194620672491619),(561,5132051337499928370875327552438426),(562,85315250638578701190904843461950751336918160096378914),(566,8080547694431781896326),(567,981902380739747986),(568,1103514963975757970),(569,1089990970819895442),(570,396360752975888398),(574,409875950105501722),(578,1071984816164249742),(583,7637843855455415918618),(589,1071983718195601507),(590,8191322743262038540422),(592,16242229475),(594,27649605712),(598,1860035030454681622),(602,824256049930616982),(606,1116976276444995642),(607,127006479278144),(608,16443400371),(609,614090803520925905122914476080),(610,468414498118770705),(613,76171514199768713148104873),(614,1589827299887857702),(617,12765561280206010277917),(619,136354006220952),(620,4605259070036403376382635194481843891018940450),(623,184175781675025),(628,13023964328121953124412),(629,552179290203836156505978527758),(630,1080992019110232231),(631,133605831155925),(634,5111783787408652626005323712725159),(637,614091105974102072920221810888),(647,9335079443521531822237),(651,138553297944732),(652,3023201),(657,65893541421331520374177818),(664,1058473471284658342),(667,194621209395299),(668,130307833077937),(669,129204361674891),(671,15705358563),(672,1117027414004367540),(673,16242262243),(674,1049460773398061206),(676,71939720325195463474405514),(692,1094498968359329939),(695,1573038),(706,9298194954321929101383),(707,9335169526511208620205),(708,4827778044664434791771388410921107),(711,13282196222757367775272),(713,8966203116541158547657),(721,1117024664621465768),(722,1080992019110232232),(723,1949847),(724,1117024664621220008),(734,13577348635934797389872),(735,414379550068850710),(736,133602945056915),(737,579425459663668866681252995131),(738,591806371546135859858295660754),(743,1071984270166769763),(751,9150688575525389566132),(753,569519521387291332206520254598),(754,7121276478999942758446),(755,9335174031210683580598),(758,9335169527061703000269),(760,118210855911559),(761,5030636811788055126606656084033682),(762,1080994218401956012),(763,74055635675427997001891982),(764,8892402596458196713614),(778,9298276039463033012434),(787,9150283194377475915866),(801,1135043461982617785),(803,22747351374451643594556527230664372142857750274077),(813,27808651527896491276943374),(814,563009332955283485),(815,34760011924706101771681818),(816,138553096110173),(817,4464621029224211488785),(818,76473598022154291630325941),(827,101167352037519),(828,1103483076057931942),(829,101717040849042),(830,601710797263335863841914667072),(831,9335174029561080512725),(833,8781704117616959930506),(841,16175194339),(842,37783396492986990186651673),(849,114363102478511),(861,1139547611231781052),(864,14351864145614343323654),(865,4827783005190447963257553183424646),(866,14499438098204019736582),(867,14647012050793696149510),(868,14315123789751604543522),(869,14942159955973048975366),(870,15089733908562725388294),(871,15089887040847405711394),(872,37783396497491139636985912),(873,3481969),(874,28790456400),(875,3547451),(876,32342381650910976496230442),(878,3547409),(880,3547417),(882,3350811),(883,3547421),(884,14499591230488700059682),(885,14647165183078376472610),(886,1099011911687364691),(887,8781650092566125265071),(888,869290393178087470),(889,38883813386589539935119053335200129088),(890,7896071237694640406587),(891,1071983720075436198),(892,544999333566283856),(893,119861331779735),(894,8929034874177625145458),(895,1544801199621603384),(896,3547439),(898,12322888959833657434129),(899,616566078841605603954017296443),(900,3350835),(901,126034796753829742013726740),(902,3547447),(904,1418702609883955260),(905,14020088512500852293692),(906,3187043),(907,13577366650333239771215),(908,1035908187906162790),(909,3547457),(910,1089951383434608754),(911,2941263),(912,1080944184179867760),(913,4243165518152600313878),(914,15052993570294320398402),(917,702641815480746012),(918,1116972981198831736),(919,396360202884530193),(920,1053922586415644778),(922,16040878255),(923,508966137426731025),(924,1117027414004408500),(927,3481935),(928,3514703),(931,72241730306570348957933743),(932,2028466291749516073564784185065478),(933,3514715),(935,9335151511563211866284),(937,3514711),(939,601710194387062244390360170690),(940,3416411),(944,41875712501565594266667604023073931464),(950,136901614223406),(952,118209178165294),(955,2941281),(956,1715928639545819174),(957,977398780709625990),(962,13318999609771288756258),(963,7195099482442733838508),(965,544992734885642265),(971,1026919683100868776),(974,70729761208660938741301306),(975,24763891792),(976,9003105606939157643476),(978,532377693172998648643257163910),(979,3800425643785433784334),(980,3948017612972642934798),(981,3800425643785501401110),(985,284757342233196325944452268058),(986,4464621031972453687313),(988,8781695141208057634985),(989,1035943925054292115),(990,8191345281055344246923),(993,552179897212756986745675104394),(994,27506309415048039130251290),(996,614065412020241121369246883857),(997,133605831188693),(998,309521584107542001946609549368),(1001,76473265980763713637466300),(1002,1425463),(1005,133605831123122),(1010,508955141706694670),(1020,684627416971264024),(1025,1585329197416120399),(1028,792729753094504463),(1031,5111761502068839083949763741728828),(1032,2332742054721546701969483549163546),(1036,16175128798),(1042,1040453571391127598),(1053,15503966415),(1055,819735405792378934),(1057,80273610948666),(1059,864771402066083904),(1060,70729134109445421756694666),(1062,927821796849270862),(1064,963869287847886934),(1065,981864992377716826),(1067,76171219038350535755956428),(1068,7453376424069739167808),(1070,124806851911818),(1071,36573843430029008950460454),(1073,133602608963667),(1074,9298028306845622304814),(1079,36574175471422335722389542),(1092,986394982230483078),(1094,133605830836307),(1121,136904567341208),(1133,16309330130),(1135,963850593868234838),(1136,1040432681274491015),(1137,810743601982406702),(1140,133603012305043),(1143,1540347081171599447),(1145,133605830336595),(1146,1134987379708313724),(1151,284758551601751309140934049814),(1158,14315123807345938333762),(1177,16980418748),(1190,1094495120471548102),(1191,13429788191944845393964),(1192,1504264403250921542),(1193,196819561537603),(1194,196819561537571),(1195,626472924513747514806054297794),(1196,8781650092016033931406),(1197,3383655),(1198,119311374590104),(1199,1117024659184681049),(1200,3449209),(1201,3088753),(1202,299615645461891774238419107865),(1203,1117012018828288152),(1204,1094503917638443206),(1205,8781690611216795689130),(1208,544999332760977464),(1209,131955220422673),(1210,544999332492476472),(1211,13872496542763753201752),(1212,134706416558269),(1213,12322888955985366491143),(1214,1049465169229701254),(1215,27808651554922487624187926),(1216,1080990364070625361),(1217,2028448957264014187371642338213922),(1218,3481959),(1219,100615448510550),(1220,8486326530506415587462),(1221,1040453571391078446),(1222,130857723322563),(1223,10257078785413855985670),(1224,2170475350252355925755882562535503),(1225,589330491430437365697076576304),(1226,9187577558973266985127),(1227,9003105614084372316335),(1229,27649572944),(1230,1657454966879428688),(1231,193521630511121),(1232,1491009),(1233,134705611301043),(1234,1425473),(1235,1585386929964130384),(1236,118209782169742),(1237,824254399454986286),(1238,41210936217155580590124869242357170202),(1239,1121529913046130869),(1240,136353804386393),(1241,1026942225236975816),(1242,8523395679932774670486),(1243,1540278906819895321),(1244,139104596893867),(1245,76473450479740094625972418),(1246,8781695141208057634991),(1247,1139547611231568050),(1248,16175161566),(1249,3121505),(1250,22482223184),(1251,14899863727),(1252,26599578134329822517215302),(1254,8191223666821565898919),(1255,3514721),(1256,3383643),(1257,2892123),(1258,414375151485403150),(1259,1076465869292830766),(1260,986383986308726830),(1261,122060556427459),(1262,16980418780),(1263,3449175),(1264,3383639),(1265,1004408276932681792),(1267,1040432131183337622),(1268,9335079443522806939842),(1269,2892119),(1270,3394597274163891191830),(1271,3416445),(1272,1121530462063755417),(1273,1085497268072095913),(1274,1121530459983323305),(1275,71938244396500788295458962),(1276,74962293209714411527602344),(1277,2535581007851665260734022372622370),(1278,1139547611231617208),(1279,12765628834750780792858),(1280,67103315912804819283296390),(1281,999895334879674507),(1282,122060220686486),(1283,113811198787734),(1284,1085473625686343855),(1285,9187550532427431878822),(1286,1139547611231699122),(1287,1094504467595583658),(1288,626472924476817990714052501698),(1289,3383631),(1290,2892111),(1291,1040428282691272873),(1293,15503966383),(1294,4612194984014522048541),(1295,1139547611231748312),(1297,31435871735624143372337174),(1298,1695919),(1299,1135013221654495404),(1300,1035945575462789254),(1301,1044962120432017583),(1302,1040432130981970062),(1303,8929260079443331440723),(1304,13208413754460270542886),(1305,1035923583082487942),(1306,614091106047893552814687125672),(1307,8781519474430888452238),(1308,16711983288),(1309,71939609680742224103784590),(1310,594283158134581366046397169806),(1311,626472924218563573681246240962),(1312,1071985917487980717),(1313,131955691233424),(1314,3383659),(1315,36574175475925936020848688),(1316,1116994424628682904),(1317,999919524134936651),(1318,3449203),(1319,3383667),(1320,3039601),(1322,2028448957264014187361744988487686),(1323,16616688715103144019930474951534026758),(1324,139104060145757),(1325,36574286205938771480215602),(1326,941365585442832528),(1327,589328980125787104889837568134),(1328,4827783005190632462226232624373894),(1329,136904768422005),(1330,76169447907695388718850204),(1331,623994624701735413707848360092),(1332,9298244486775031799964),(1333,8966117537701803770003),(1335,122056125636623),(1336,13872496541113814548536),(1337,98967590600762),(1339,3948013102774603718673),(1340,1139531664621740211),(1341,61484137663793644405439341881795108962),(1342,3481963),(1343,1071960626908471438),(1344,16617053857904990317674203731435069449),(1345,139100838338669),(1346,623991300155731475127288053916),(1347,623980117444308068420384161934),(1348,1085498366039531625),(1349,1949851),(1350,122060489121946),(1352,12766097217358431739983),(1353,827042477460455760500823244872),(1354,14020088508102268911676),(1355,15772475614),(1356,122059683848335),(1357,9298023766407791861824),(1358,1949911),(1359,13577366650333239574576),(1361,66195809891368348681175126),(1363,8412710712439907877058),(1364,133056410607751),(1366,999919527894032538),(1367,68916963058805820916039834),(1368,873796744135131270),(1369,16175055055),(1370,72241435275770306198257839),(1371,71939794040105916057862208),(1372,4243161012903637917722),(1373,12322816898391328563207),(1374,13872496542762007986201),(1375,113643639274792352479641625),(1376,2776776291823557941356247600200231720301248654),(1377,1094498968359321746),(1378,75264635363109006095352008),(1379,3948013107723815739462),(1380,139104060383445),(1381,14020088509751939129436),(1382,3122240455364105195389349438561857214248787978),(1383,8377184876975509462031282068906058),(1384,1085495067505197165),(1385,136905573728361),(1387,8043744272225300602907),(1388,12618090910408166268998),(1389,103375480398456633684475911),(1390,1121530462063894697),(1391,136905573990569),(1394,84629271881429188815798289),(1395,122057670385831),(1396,1071983718934585510),(1397,1099011915513651410),(1399,1094504467595583690),(1400,1139544311555875029),(1401,1139544311555596466),(1402,8892402629997260972201),(1403,184174372388944),(1404,3394597270315533418510),(1405,13356005721448725102666),(1406,396364601333694486),(1408,4464621029225822355481),(1409,1040449725517127830),(1411,8781650092566124912779),(1412,414381199403401290),(1413,414381199403401242),(1414,3813882065134267505692918882532686877061300258),(1415,1670892643272114214),(1416,69521425950599287017750662),(1417,396360752975921222),(1418,1589839395187032124),(1420,193521630511183),(1421,15973703895),(1422,122607224176686),(1423,1094498968963571890),(1424,534854176828931903333271257224),(1425,549691924333782819404666945553),(1426,164715609380841480036808396924593428250658),(1427,1657386792527921231),(1428,8486331036855090659496),(1429,8892402627248079167657),(1430,193522167414809),(1431,8966135553749580955794),(1432,828762947153215635),(1433,16175055023),(1434,12618036865563303231567),(1435,343046002986587411516861261776796255576206),(1436,1121530463808585897),(1437,1139544862318100653),(1438,1040432681274695830),(1439,8191327264457543041159),(1440,1085473625686343849),(1441,563009332418404381),(1442,1121502422705299632),(1443,999917878962176135),(1444,1089971726278901906),(1446,569519521424225367597751271618),(1447,193521630543951),(1448,9187505488733838868674),(1449,1657386792527716400),(1450,1080994218402029740),(1451,109413756493959),(1452,508966138500841551),(1453,71938244391981243870298246),(1454,508966138500808783),(1455,1139547610493149365),(1456,106114549399580),(1457,2028384577127457100133599765872650),(1458,1071983720075411561),(1459,1135041812513849533),(1460,1139539913106366621),(1461,1121523315305275561),(1462,13893132463),(1463,414381199403335706),(1465,103367400792108542938767439),(1466,37783101309060160976257103),(1467,1116978479696125980),(1468,4503229787091574301223221572788298),(1469,1080992019110232241),(1473,1139544861915447469),(1474,1589832798117167152),(1475,1117012564556595289),(1477,9334921799940642766894),(1478,995415378108162204),(1480,8929052894624253919378),(1481,101167352135833),(1483,1540340479873966102),(1484,544992735691210808),(1485,193522167373904),(1486,73148498413213370851410054),(1487,1589832797848731696),(1488,508963938403483665),(1489,12618090910408166268950),(1490,27808651550416138681237526),(1491,101167352037427),(1492,1139547609419415733),(1495,9335151499467107565724),(1496,648580472641036335),(1497,15369437304),(1498,1139540460714762419),(1499,132506588045534),(1502,69521425950599287017750671),(1504,20106946762926914808466907235166257186),(1505,1071983720074961031),(1507,1139547611231699154),(1511,626471413208890021335142990008),(1512,873799495061913738),(1515,85837127803408787347546131),(1516,12322888959833724805134),(1518,13577312602188029493265),(1521,409871551522119706),(1522,8412584591307564245127),(1525,810742502202163258),(1527,14631223386),(1529,71939498793112749145948328),(1530,3039585),(1534,9335169527061367193780),(1535,864790096045736000),(1538,9298276039463032791218),(1539,8966189605742276296870),(1540,864787345521631296),(1541,8892204438074592379026),(1543,76171219038350535755694252),(1546,3948013102772590428177),(1548,40213041360087907880691802991793537050),(1549,824250001677009043),(1550,7158124924552139104394),(1554,193520221151249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1868427 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3dc4d480590bc5 0xc841ff8707118e 0x8b40d481ab0456 0x1c1e2b780370612) (w 0x78c2a483d91451 0xadc01782d117fe 0x16444488470182 0xf7c0cf81ab02b6)) (q (w 0xc842b780370352 0x211c02e8a5e8e87 0x23143a180ed01ee 0x6ac11583210e0e) (w 0xdc184822d0352 0x2d7c00847078ade 0x13f417b81e311b2 0x156c29488d10afa))) (q (q (w 0x27244c287630776 0x10a4229875113c2 0x231c46288c915b2 0x1494293852113c6) (w 0x6ac0cf88cf0e0e 0xc24116822b032e 0x2334469856f11aa 0x7c01b83210042)) (q (w 0x28dc00842f78346 0x2c14782a70402 0x21c421681b0854f 0x8ac43f87dd0613) (w 0xadc1478277054e 0x59c293814f02a6 0x1afc00f80370652 0x1a045d98b450346)))) (q (q (q (w 0xf9417b803705ae 0xb5c11286768347 0x181443e42a7806e 0x2c31e82bf0a6a) (w 0x199c13b88810026 0x21ec4ca8a4f0caa 0x9413181a50ec6 0xadc5c5830d133e)) (q (w 0x54400e87dd0572 0xa9c43f8167029a 0xb5c35e80210652 0x13fc03242a7806e) (w 0x2204439887500cb 0x5e217bc3291036 0x2cdc188800d032a 0x13c417b860b033e))) (q (q (w 0x3dc0a580ed08e2 0xd542fb897901e6 0xdc16b8bb30d7a 0x11c614c81610d02) (w 0x14bc10f89730fe1 0x20a41e489188cef 0x19dc3b189e1092a 0x3dc1588653088e)) (q (w 0x1c1e01b802101a6 0x250c1a082551249 0x1aa40e9880f127a 0x27bc3b18a130cc2) (w 0x276a0e9c6770eca 0x74c44483590a36 0x56c15b84c101ce 0x183439a81a90e0e))))) (q (q (q (q (w 0x74543860b0c0e 0xa6423886670cd2 0x1af401083290caa 0xa9c17d803705ae) (w 0x13520e9c16102ce 0x62c07b835509de 0x1cd418a85a50572 0xa9e34c83a90c16)) (q (w 0x3dc2e98ac909a9 0x73436982b90c2e 0x267c21b8b8b0ed2 0xa9c43f87dd003a) (w 0x102434c857d0752 0xca40b2816703a6 0x2d1401b82d70042 0x74e0d18037003e))) (q (q (w 0xc6c46486671831 0xf7c08b81411112 0x1af411281a902b6 0x181c468860b119e) (w 0x3041f988d48283 0x302404082730637 0x13045ff8201044e 0x50415c82bb05b6)) (q (w 0x182c46786070d7a 0x6a407341418532 0xbc15b82b90982 0xdc0108141118e) (w 0xca40e989d70ade 0xae20a0c1a30642 0x114c40843f3862a 0x45c44488d51192)))) (q (q (q (w 0xaac0ad83df0c9a 0xdc0cb82250352 0x181c46887350d7a 0x233c01788c706e6) (w 0xca44eb856f0c16 0x31418d44718642 0xc6e604808104e6 0x80423882bb044e)) (q (w 0xb4416d88c717fe 0x840a083f3005e 0x181c35e8037003e 0x68c2b7860b119e) (w 0x23220a0c32103a6 0xc141dd88210256 0x1b5c53e82f90b6e 0x111c24987550ea2))) (q (q (w 0x9dc46c864b0baa 0x45c06081d91372 0x98c18d815b044e 0x231c5ff82bb06e6) (w 0xbc16882db08e2 0x1af401b802107e6 0xca44eb801f11a6 0x234430588cf0e6a)) (q (w 0x74c0d1856f0c0e 0x1c4417c44718642 0x19a62148ac68a37 0xc14410812b1192) (w 0x1aec46c85d50a36 0x3040ec820304ee 0xc6c0ad8227022e 0x98c4638bff06e6)))))) (q (q (q (q (q (w 0xaec01782d105b6 0x1af401b80210572 0xca44eb801f11a6 0x181c468860b119e) (w 0xc840e981a30ade 0x50623886550282 0x5f432381291041 0x233414987970182)) (q (w 0xdc0d483df033e 0x235228dc3210ade 0xdcc3d987c5111a 0x146c15b802f118e) (w 0x45c44488c90776 0x8940d4815b07be 0xdc01084710282 0x1cd419489d70d7a))) (q (q (w 0x181c468860b119e 0xc840e981a30ade 0x13cc27c852a8283 0xeec19080211192) (w 0x1d8c0a5825b075e 0x125c3a889e10e7e 0x34c07b88c706e6 0x181c46788d10282)) (q (w 0x234c2b789d70c16 0xca40d186bd03a6 0x7c01b83210042 0x155c29a8b248283) (w 0x13e42498751130a 0x8427b84f3088e 0x15fc35e88c1108a 0xebc30588cf06e6)))) (q (q (q (w 0x181c46883bb1192 0xc8419489d70ade 0x2f441c580de8347 0x211c00481a901e6) (w 0x68c0e9c12f025a 0x235c01b83bb1192 0x181c468832913ae 0x74a0d1c3210ade)) (q (w 0x74e2b780370642 0x25dc3db8a1304b5 0x2354223864b0caa 0x74c46487b30f8a) (w 0x1cd446b8021022e 0x15bc30588cf06e6 0x68c190832913ae 0x1d4439f825a8717))) (q (q (w 0xdcc01080d3092e 0x275c2b7860b119e 0xaea238c3210652 0x11c40ad82250636) (w 0xdc01081a30716 0x182c46786070d7a 0x148a0d1c3210ade 0x45c0e98129088e)) (q (w 0x6a40ad85e301ce 0xbc07b82b9044a 0x182c30681a3118e 0x15bc01b80210d7a) (w 0x16450040e78642 0xae406081a913ee 0xbc2928a05056e 0x1641ef817c8347))))) (q (q (q (q (w 0x3024116822b0352 0x10844d342258182 0xdac1b988c50dde 0x1f044ad89cf0ab6) (w 0x233c2bf868d0f6e 0xadc0cb84bf057a 0x235c01081d30576 0x39c0d188c7044a)) (q (w 0x15bc0a0801f11a6 0x20020e9c321006e 0x31c21488cf1602 0xadc46284bf057a) (w 0x235c0e985270576 0x7c46980e7044a 0xc8401b856f0282 0x89602c89f683a7))) (q (q (w 0x3cc07683df108e 0x39c2b7803703a6 0x50400f832111a6 0xdac1b9885883a7) (w 0x174467857f1446 0x8b411581970356 0x3b44638c09108e 0x8406980f301ee)) (q (w 0x39c46b856f006e 0x50400f832111a6 0x14bc3bb855a8637 0x233c214857f06e6) (w 0x8b446381970356 0x235c01b80211352 0x50400f88d301ce 0x74c18d8a07118a)))) (q (q (q (w 0x10121c5c3210ade 0x15fc1b9855b0e3e 0xc840cb81ab119e 0x28aa25fc56f006e) (w 0xbbc46781d5027e 0x2354063828d09d6 0x12fc33e87c30576 0xdc0108525118e)) (q (w 0x1bc0a080e711ae 0x10b460480130102 0x23141c5807f0fc6 0x15bc0e9831b140e) (w 0x4fe00f832111a6 0x171c1b584f70839 0x7540e485731456 0xa3406288c705de))) (q (q (w 0xaec46a80c7005e 0xdc010867d0572 0x1f8c2168c0900de 0x281c462838b00fe) (w 0x8a409f81d30636 0x7c19088d301ce 0x231a20ec56f0282 0x8446785e30632)) (q (w 0x281c462842d006e 0x107225fc3210ade 0x1f8c09f84bf0356 0xe2c03f80870102) (w 0x234c2b781d30636 0x4fe00f80370642 0x74e2b986f70b51 0x78c2a182731839))))))) (q (q (q (q (q (q (w 0xb4c0e9854d0786 0x50400f82b90576 0x8a401b82ff027e 0xc6e305822d00aa) (w 0x8c1c5c0ed02f5 0x8b411480550636 0xc6e01b860b05fe 0x1fca1f2c3e50459)) (q (w 0x107648289170f4e 0x19dc3b3896114e2 0x1bc0a0801f0042 0x13cc4f4893c897f) (w 0xebc48e865709d7 0x10dc3f2806512ea 0x23f4487882f0026 0x24ec38c87ef1272))) (q (q (w 0x50401084bf1252 0x53409f816100de 0x3dc18c8912897f 0x10ac01b80210296) (w 0x31400584508633 0x248418c82bb1692 0x59c41987f114ee 0x1af409f803702c2)) (q (w 0xc6c49b860d1202 0x7c1f28607127e 0x136423c849288a3 0xbc345891306e6) (w 0xae44f08961057a 0x10ac18c87630ece 0x840b387f10cee 0x23ac42d813f006e)))) (q (q (q (w 0x7c4808141128e 0x24dc49f84510c6a 0x181c35e831b003e 0x125a228c3e50c1a) (w 0x146e1b9857f0dfe 0x261c426872d0e32 0xdc01080d301e6 0x1cb402780148a47)) (q (w 0x13e38c884d0ff2 0x1a343e089cf043d 0xd40c0421f8afe 0xbe40668301020e) (w 0x1b8436b84d90d96 0x1dbc3b1807101aa 0x10dc33b841d15fa 0x1fcc4a0883506e6))) (q (q (w 0x23c44978813122e 0x7c010821f10c2 0x198c3f340358282 0x50401a8905100a) (w 0xbe4182893c806b 0x1dbc32a86d703da 0x20bc21b867712ea 0x7cc01a893b0fde)) (q (w 0x89c08b81d903de 0x13c00b808702b6 0x7c0108b490c6a 0x181c35e831b0282) (w 0x5940b084510c1a 0xcdc01782bd02ce 0xf9415d8263027e 0xeb425f4017806e))))) (q (q (q (q (w 0x3041c9803902b6 0xaec00b800504e6 0x183422084510d7a 0x168c15e816707ca) (w 0xc6c00f803705a6 0x4fc0b2802f09ae 0x3b429140178282 0x50401b82bd002e)) (q (w 0x11441f2860d0636 0xcf40a88848802f 0x4fc01b80170572 0x2c8a00bc3e50c0e) (w 0x1fb447d8373086e 0xd63cb88511252 0x1b045ae85d90d91 0x244408c857f0586))) (q (q (w 0x242c4038829122e 0x25ec3d5884f11ba 0x23cc24a404f8042 0x241447b857f0df2) (w 0x284c4f082f9009e 0x25cc3b787630dae 0x50400f80210cee 0x7b621487aa809f)) (q (w 0x8402787e70fd2 0x111c27c85be809f 0x170c25fc4f709e6 0x148e01088fd121e) (w 0x87c21487ab122d 0x87c5388904843f 0x87e33b876712c2 0xbec01a81b9009d)))) (q (q (q (w 0xcf4131828f04ee 0x148c10f82bd056a 0x1740ad89a901a6 0x89c0ec805903c2) (w 0x5c00580430102 0x11440b0816502ce 0x50400f80370042 0x181c35e831b027e)) (q (w 0x5e1f287350c1a 0x244a01ac0a90021 0x1faa027c90117b2 0x281c295812d09fe) (w 0x5e43bf80ed139e 0x8ac1b5805d0ab6 0x18345b686ef0d46 0x1f642bf85270116))) (q (q (w 0x10a421b87f30fce 0x50400f80211302 0x5c0d581a9032e 0x4fc0b38161006e) (w 0xf0c474421f8842 0xf6403281e3128a 0x4b451489131242 0x1c840768a070346)) (q (w 0x1bbc351822b00ba 0x25cc293808b0c1a 0x87c49588330fe2 0x6ac0d4801f0842) (w 0x59c0b08037002e 0xebc361421f827e 0x248427f8be3091e 0x281c08b81a3025a)))))) (q (q (q (q (q (w 0x3b4293808b0c1a 0x244c1b9826a8637 0x2f8c22383af0f4a 0x29dc090847d09fe) (w 0x216c0d481970042 0xdc0d5893711d6 0x178c037804e84d7 0x2484290812d02b6)) (q (w 0xc6c220890104d6 0x6a400580ab01da 0xdc00b81ab126e 0x59c3f881611066) (w 0x4fc29787631426 0x13e10f8021003e 0x222418dc31902b5 0x1e9448943c38a42))) (q (q (w 0x9ac22383af08aa 0x2484090847d17c6 0x8422089010786 0xdc0d589370352) (w 0x26a451443c38fe2 0x17402c841f12b2 0x149c306822b07cb 0x1c8400780810786)) (q (w 0x6a400f8833009e 0x58401b80170356 0x13e10f813f02ce 0x16221f2c52707c9) (w 0x28a41b083d903c6 0x68c096813f033e 0xf940bc80ed02b6 0x22c3068b6d0456)))) (q (q (q (w 0x5c0d481ab0a4e 0xd842c443d9806e 0x15241f5844503c6 0x4b452f83d90dde) (w 0x5e4076815b0346 0x18345b6822b07ca 0x67c00f85270116 0xdc00b81ab0352)) (q (w 0x178a1ecc13f02ce 0x3b400584518a4a 0x4b459188fc8a93 0x28c43f78a2f0a42) (w 0x1d8c4ad89e10926 0x195c1e445898a5e 0x13ac2d4c021060a 0x56c0378403075e))) (q (q (w 0x19448e8521025a 0x4c49488fd1272 0x1d8c509803701da 0x1aca275c0210a5e) (w 0x16a447c890713d2 0x23ec48185d300ca 0x15fc1b986550c2e 0x4c2c484eb12ee)) (q (w 0x1d9c4b087690da6 0x2c8a275c0210a5e 0x2dcc49186270a42 0x24143f9894906e6) (w 0xeb400584eb1276 0x7c2d184410726 0x135c0cf81670072 0x1524297876313c2))))) (q (q (q (q (w 0x59402783d90352 0x65c01b81ab027e 0x87c0108141002e 0x124c431855c89d7) (w 0x8449d890506e6 0xb9c07d891c8b13 0x23f43f789971576 0x15fc2c5865510aa)) (q (w 0x162434689750a8e 0x13ac4748273057a 0x2784509801302ce 0x25843b1895b13a2) (w 0x13c1ec852f0ece 0x65c01b81ab027e 0x87c0108141002e 0x100c1da894e81f7))) (q (q (w 0x245403887950a6a 0xfc47481770d9e 0x185c15e82c303f2 0xdbc4bd85590c3a) (w 0x25dc2bf8a311602 0x23dc48b87e907a2 0x23744858807121e 0x1b4c4b080fb109e)) (q (w 0x1da43b38a1312b6 0x2ac2a4852f0ec6 0x6a40cb81410042 0x59401b80170356) (w 0x13c10f813f02ce 0xf9c09a40fb87b2 0x10c32c86cb0e4a 0xed62a588df122a)))) (q (q (q (w 0x20423988891351 0x2c4425785e308fe 0x6a429280f7140a 0x25ec1da44eb8356) (w 0xb2427588f706de 0x1ba4381870f047a 0x6fc14381810d9e 0x185c346836b03f2)) (q (w 0x28c44a989550c3a 0x284c4ad86d312c2 0x1da43b3854b0dce 0x14bc37c876f0ec6) (w 0xc9c19080210652 0x15fc01b81a9032e 0x222430385c2847b 0x20407b89a90346))) (q (q (w 0x1c6448788fd001e 0xdc00b81ab0352 0xf6409f816702c2 0x111c3e489228593) (w 0x2c444d48aa3064f 0x1fcc040852501ee 0xb2411e872d122e 0x5c0d581a90282)) (q (w 0x4fc0b38161006e 0x3ec1ec804f043e 0x34c2368922847b 0x3c04087ab00ca) (w 0x24ec39689051292 0xdc0d581a90042 0x1b2c06a8494876b 0x21340c086370086)))))))) (q (q (q (q (q (q (q (w 0x6fc14388051206 0xdcc1bc854b03f2 0x185c346895312aa 0x28c44bb85590c3a) (w 0x1d8c4ad89e10afe 0x1d9c4b087690da6 0x56c477811288db 0x247449e85211112)) (q (w 0x3c04080650b52 0x11b449487191272 0x84297876313c2 0xdc0d581a9032e) (w 0x135c1d683b50227 0x168c11e84910726 0x6a401c81410356 0xdc00b819f02ca))) (q (q (w 0xf64220804f043e 0x3ec09f801f02ce 0x27a43e587a0847b 0x2134483800f0d66) (w 0x6fc2e9803f11f6 0xdc41b986550a66 0x156430e86170d1a 0x28c44bb895312aa)) (q (w 0x4020dfc4910afe 0x32409a80d5012e 0xa1c0fc81810d96 0x1be430e86170d1a) (w 0x1b4c3b786e70dc2 0x1d9c4b083d10ed2 0x134a1dac0210a5e 0x1ef2048c4ff0122)))) (q (q (q (w 0x118e007846313d2 0xc141e4803f0511 0x14844448463127a 0x24a40108091123a) (w 0x3c42a88e5124e 0x162c1b684c48513 0x1fbc1e88abb0512 0x6fc38c880d11fa)) (q (w 0x27444ad86d312c2 0x1d8c3b487671426 0x87c0cb80210a5e 0xeb411e80fb009e) (w 0x7c2d1844109ae 0x5940b380390282 0x12441c9819f027e 0x5c0d483d90356))) (q (q (w 0x14c4a541bf806e 0x9c42d6800d1686 0x16242ae85370556 0x1b2c4f0895b0ee6) (w 0x6458980d50ec6 0x10c1b987ab0a5e 0x1cb44098905083a 0x218447889311276)) (q (w 0x5040108491037e 0x6ac0d4819f032e 0x59c0b28037002e 0x3ec1ec821f027e) (w 0xc9a0dfc23d0c6a 0x149407b8b1108ce 0xa2601b89170fe6 0x2492193c0530019))))) (q (q (q (q (w 0x247c2ea800d00a6 0x181c23e89ad1236 0x111c13881170346 0x2c4415b84671352) (w 0x84017852501ee 0x6a40cf8141003e 0x4fc0b080170356 0xdc11e83d9009e)) (q (w 0x16b420141a38102 0x1dd409a85370126 0xdbc0fc86cf02ee 0x25ec51885590c3a) (w 0x1b9c509895b0da6 0x1d8c3b482c70586 0x14bc5ae8b010ede 0x242c40388f70fd2))) (q (q (w 0x10c0d1884f11ba 0x87c0b281970042 0x8f4144857f0c6a 0x4fc0b0816707b2) (w 0xdc00b81a90356 0x3ec0df82c90282 0x261c2284093809e 0x3ec0df809311be)) (q (w 0xdc00b81ab0352 0x9c4193409387b2 0x152427588371402 0xfc29280f7056e) (w 0xdac1b9836f1052 0xb1c3b1895b1462 0x14bc37c8b5d057a 0x20bc413857f1602)))) (q (q (q (w 0x20d441188170fee 0x13c1ec8093105a 0x840b08165043e 0x67c0cb813f0282) (w 0xdc00b81ab0352 0x13e010852a802f 0xfc355830516c1 0x1a34345858d0b16)) (q (w 0x1d943b389ef12c2 0x20e443f8021009e 0x35c0a0888310da 0xca409f8017003e) (w 0x16d41e881f0809f 0x1d8c3b38a4512c2 0x41c04b813c8127 0x1b2c08e813a812f))) (q (q (w 0x32c064818114ae 0x19643924097812e 0x16dc04986cf0766 0x2aec04b82f30602) (w 0x206c43688771072 0x1b8421b897502c2 0x2914509876f0dce 0x1a342c583d10ec6)) (q (w 0x1fec4cf876712c2 0x7cc0a0888302ca 0xf1401788730bca 0xdc0b387dd0042) (w 0x7c00b887f027e 0x21c427c85d30652 0x195430486b50d6e 0x59c3ee843712ea)))))) (q (q (q (q (q (w 0x504441801f10fe 0x221419b887b0042 0x4fc1948017009e 0x54c0aa8308812f) (w 0x7c43f8527029e 0xca409f81670fba 0x34c08240fb802e 0x6940eb82b90062)) (q (w 0x1afa09dc33d1716 0x1b8443d813b012e 0x2584346857d0ede 0x59c3ee899f0ece) (w 0x7c43f81650ff6 0x3ec01081411106 0x4fc00b804f110a 0x2c044c58329006e))) (q (q (w 0x1f7421b80fb081a 0x4fc0b281670ff6 0x5c441801f10fe 0x272027c3290282) (w 0x16cc064861314ae 0xebc01885330202 0x166c27b81d70aee 0xdb42318447076a)) (q (w 0x21d455d849506d6 0x29dc43980431646 0x34c3b889ab0296 0xd5415c887110fa) (w 0x21e40d286090c06 0x3ec43688771072 0x6e418681611036 0xb0c15e833d1716)))) (q (q (q (w 0x10dc0a08883009e 0x284c3b786e10dba 0x267c3b18a4513c2 0x1fec01081670fba) (w 0x4fc00f887f02ca 0xc600b8329006e 0x10c1bc83710769 0x8406989ab15fa)) (q (w 0x206c43688771072 0x10dc0b287fb02c2 0xdc09f81670fba 0x21fc0a088830afe) (w 0x25e194801f002e 0x16bc1da811d05f1 0x28c42ac837906e2 0xae415b819704c6))) (q (q (w 0x21b443b8839012e 0xcf417d81611036 0x1dbc36b804f057a 0x15fc30b876312b6) (w 0x1b4c21b81411106 0x59c3ee899f0ed2 0x21fc0b287fb0042 0xca401b813f003e)) (q (w 0x104c4404097802e 0x15641b585350962 0x3dc15c81971462 0x13c15e809710e6) (w 0x1d8c4ad80fb02c2 0x840b387dd133e 0x15fc01b813f02ca 0x5c43f81411106))))) (q (q (q (q (w 0x1b2a04bc329003e 0x1f9409a897b00e2 0xd3c1f083e710e2 0x25c43e894f0c0a) (w 0x7e437581810f26 0x21ec2bf86170c3a 0x21b443b88390062 0x6e40b0881b0d42)) (q (w 0xb0c15e833d1716 0x10dc0a08883009e 0x1d8c509876f0dce 0x1f744cf87690da6) (w 0x5943fd802102ce 0xca409f801f10fe 0xc607d86bf002e 0x172c2e4805d03d1))) (q (q (w 0x5c018801c809f 0x5e194801f027e 0x2bbc02e81ff03d1 0x117431e8881141e) (w 0xbc414186c90e2a 0x2a7c2ee86a910fa 0x155419488771072 0x5c118861b0ba6)) (q (w 0x1afc2728b1c803f 0x21f44a7860307c2 0x149c29080a68063 0x29e41d80a6812f) (w 0x3ee0a588e113b1 0x16e4549844b0339 0x21c407d84f7075e 0x25c05386bf0c12)))) (q (q (q (w 0x1c94066870b088e 0x1fec01885ab0bae 0x1c9c3c987151036 0x1b3c0b0816502ce) (w 0xa0c37486eb0d92 0x8417a81fb05e6 0x155443688771072 0xc8443582bd006e)) (q (w 0x3344c140318652 0x206c3fd81390586 0x21dc41c816102ca 0x1cc04d40a790da) (w 0x1b04304803310e2 0x47416186c90d7e 0x206c3fd87dd0232 0x8c40b0816502ce))) (q (q (w 0x20e4190886b002e 0x3ee194886d10ee 0xeec56d834309c1 0x21cc43888750246) (w 0x3ec29285270a42 0x21ac2eb85d9014e 0x1b7443b88390642 0xca44f0876f0dce)) (q (w 0x293c4f7801f0062 0x186c2c6858b0d0a 0x5c11887690da6 0x1d8c50989d1148a) (w 0x7e01085290eca 0x114c1d78aef1101 0x206c09084d309ca 0x1484439887502c2))))))) (q (q (q (q (q (q (w 0x21f430186bf0a4a 0xca4190886b003e 0x186c2e9876313a2 0x8429487690da6) (w 0x1ad200fc0170462 0x221432a85d30672 0x1d9c4b0868b007e 0x14a43b486d30c36)) (q (w 0x20e400b82310042 0xca4190886b10da 0x7e2c6858b003e 0x99c18080cb0515) (w 0x29e3c2858e807f 0xf9c031801914a9 0x27404d80cd0192 0x29c0e28107020a))) (q (q (w 0x64080403f807e 0x47436280330136 0xa1431f8139016a 0x163c053878104ce) (w 0x8401f81c30062 0x21b443b88390462 0x220435086550aaa 0x1f740f981611036)) (q (w 0x1fec00b88e304a2 0x199c1aa81a502ca 0xdc2be8b5f0d32 0x220c3b68611003a) (w 0xc6194832110d6 0x149407b806f0bed 0xe541cc84d50136 0x9440b287dd0062)))) (q (q (q (w 0x199c1aa81a511c6 0x1a6400e848916be 0x7c441876d05d2 0x291452786d30c36) (w 0x1b843738a1313a2 0x1da43b289cf0dba 0x84294876f0ec6 0xc8443580170462)) (q (w 0x18442be80370652 0x1914359801c803f 0x2bf42e9836b0aee 0x34c3b88873078a) (w 0x71c1aa82b9056a 0x842f2825f0316 0x21ac37886110462 0x1f7401b80170642))) (q (q (w 0x35c43240318652 0x63c102820914b2 0x7c27c81670062 0xc8443580170de2) (w 0x209400fc57d0652 0xe5407f40318652 0x48404882f7012e 0x15f443b88391036)) (q (w 0x274429088750bfa 0x14944398a131576 0xc429388710856 0x7c43f825d0fba) (w 0xca400b832110d6 0xcc27f84a48067 0x21d421581611036 0xc4293852110e2))))) (q (q (q (q (w 0x7c43f825d0fba 0xca4190886b002e 0x8c4378861c803f 0xca4190886b002e) (w 0x21fc378879f003e 0xca4190886b0042 0x21c2018c819003f 0x54c0aa814f0362)) (q (w 0xc8443580310a4e 0x149c0e040338652 0x9743ee80310066 0xc844358017003e) (w 0x188c35f401f8652 0x16a444180318d32 0x195454282711102 0x8444283050792))) (q (q (w 0x238c0b0881b003e 0xdc12985e504b2 0xca4190886b002e 0xadc07981b28067) (w 0x1afc30f86b50526 0x179412c88e3003e 0x5c19c803704a6 0xcc194832110d6)) (q (w 0xfe044837e8067 0xbda031c26f0565 0x149429082b704e2 0x238c0b0803302a6) (w 0xdc12982590bca 0xca4190886b002e 0x31c16b840c8067 0xc844358037057a)))) (q (q (q (w 0x2e42044c01f0652 0x246519800501e6 0x1a643338355038e 0x15f42bf888316be) (w 0x267c3b486d30c3a 0x59c3ee84370112 0x8c401b8021003a 0x21ec190886b002e)) (q (w 0xca4019887f003e 0x2f440d48178803f 0x48427f8b6e8067 0xcc1e688c90113) (w 0x84054815f1042 0x2ffc4628b6d006e 0x5c00f82470482 0x8ba04bc3af0642))) (q (q (w 0x2c1c02e8a07055e 0x3cc06f409b8d46 0x21bc467409d806e 0x3b415d8a1b032e) (w 0xdc010809d108e 0xc8446b82bd003e 0xdc168828d0136 0x91c1208bff00fe)) (q (w 0x1bbc1b58321002e 0x2d6a04dc01f0a4e 0x25a053c0ed01e6 0x275c46286a30136) (w 0x7c19083290fc6 0x1f6404487ea812f 0xd40198161079a 0x91411f80370042)))))) (q (q (q (q (q (w 0x92c3f38b6d0fda 0xcec1d7801f002e 0x25c12587e70d46 0x7c00b84370852) (w 0xb3415940978842 0x1a6414982b68137 0x19ac18a82b48193 0x15fc4a440cd84e2)) (q (w 0x445ad40d79272 0x6545f2800d01bf 0x198a07dc23f048a 0x8421740ff8586) (w 0x40604b80170462 0x2f9400680110e31 0x291a083c245047e 0x25c00b82310042))) (q (q (w 0x233c16681068233 0xb3400841079252 0x34008872c823b 0xb3416b8931000e) (w 0x1a92091c1cf047e 0x27bc249847908ee 0x1e643cd89e109b2 0x234446c8a9f0baa)) (q (w 0x181c31a86bb06e6 0x3cc0888b4913ae 0x8419488470352 0x211404b8231006e) (w 0x5c10482051182 0x4d6190801f1812 0xabc1d78471045d 0x7c01b815b00be)))) (q (q (q (w 0x4ee190802f118e 0x843d189cf133d 0x2ffc00f82410fc6 0x5c0e7803705a2) (w 0x1954379413d8642 0x1ad42e588c51192 0x128435f85270a42 0x231c04b86bb11aa)) (q (w 0x41c1048205005e 0x2ffc0ff8c09145a 0x5c00f81cf05a2 0x2c4a09fc321006e) (w 0xf3c1d788c506e6 0x236454f88d10b9a 0x25c1188021027e 0x28b408381350412))) (q (q (w 0x2ffc00f81ff1812 0x5c0e7803705a2 0x4f4190802f118e 0x234435d8a9a827f) (w 0x4fc10d86071692 0x2ffc1048205003e 0xc840e7803705a2 0x8c404b813d0c36)) (q (w 0x52c09d413d802e 0x4f4157822f0d7a 0x30245168107026a 0x7fc01788c7003e) (w 0xdc1688bff040e 0x4d600b8321039e 0x87410d8c1b02b5 0x15ea09dc0ed0d7a))))) (q (q (q (q (w 0x4ec35f413d8712 0x4d401b8017003e 0xb445ff811102aa 0x4ec0058321039e) (w 0xdc00b801f026a 0xebc1dd8ab6827f 0x278c46288c91626 0xc8401085270a42)) (q (w 0x6ac08386bf012e 0x82409a813b027e 0x235c1688bff03fe 0xdc19081cf0246) (w 0x2cc2091c01f002e 0x29c503813581da 0x4ee5b6808b0066 0xc8400f8a251189))) (q (q (w 0x236433383f2827f 0x235424b8a9f01a6 0x284c22989df0f32 0xdcc12a89c90e7a) (w 0x8c401b83210042 0x25c308801f002e 0x130418a41418776 0xadc15c81a91622)) (q (w 0x7c01b852501ee 0x119430d41818c22 0x2784369825b15b2 0x14a43b187691426) (w 0x25c00b82310042 0xc8446588c1108a 0x27d45ff419d86e6 0xf7a0d1c0cd0cce)))) (q (q (q (w 0x79c15c8bd101e6 0x68c25041b1842a 0x208446c8b691326 0x67427c84ff09fa) (w 0x181c1b986110462 0x231c0a088d10362 0x7c2aa83ff0302 0x4fc1908037002e)) (q (w 0x28aa09fc3211192 0x1e240e889df172e 0x14cc2a185b9030a 0x841ff83bb027a) (w 0xdc0d5860b002e 0xc8446888c7003e 0xdac37a414183b2 0x2314293841f0303))) (q (q (w 0x14ec516805d0282 0x34c07980f70102 0xbfc59e82b517a2 0x4fc467860b0356) (w 0x7c01b83211192 0x506173813f812e 0x86444480ed02b5 0x14841ef8bd102f2)) (q (w 0x140048032833b 0x5120cec19d0347 0x13cc10380a107f2 0x85c23883af00be) (w 0x231c290815b002e 0x20401b812f1352 0x6740a08321003e 0xdc19088d7027e))))))))) (q (q (q (q (q (q (q (w 0x286091801f002e 0x24f449a85d50789 0x5c11880210fde 0x2b041538408827f) (w 0x1844173821b056a 0xdc0ad80e30016 0x2040978bb302c2 0x5c0508521003e)) (q (w 0x183453041418246 0x28ac49d87ab120a 0x1da4369861d0afa 0x245c57e852f06d6) (w 0x26a40ad80d30282 0x840018081025e 0x7c00b8231006e 0x1cb20a0c521012e))) (q (q (w 0x24c401a80330012 0xe1c0a582b8828b 0xb9c5b6821b0c0e 0x28e401a80330696) (w 0xdc2908141028a 0x284122823f0246 0x28120a0c017003e 0x2446f89870a4a)) (q (w 0x2cf42d280c8833b 0x34c27f897e8363 0x4840ce84530362 0x3340b0871d0e56) (w 0x241ab819510a6 0x51451c80350066 0x48c30880370042 0x7c0508245047e)))) (q (q (q (w 0x13520a2c141002e 0x38c17486990912 0x15f417241b181ee 0x25c11880210362) (w 0xdc0508123002e 0x212c1a188f88363 0x16141b983790bb6 0x6ce24a8497145e)) (q (w 0x20a456b8be31211 0x17c51e83af0366 0x28ac15a82150436 0x1a645af839f0526) (w 0x186c2a3857d05d2 0x1da44f086d30c3a 0x8c4010852f0ec6 0x2040218141012e))) (q (q (w 0x184406680f701a6 0xd740368395006e 0x340b0824b0362 0x48c12281451472) (w 0x28400b801f047e 0xcfa036c1530296 0x2b3430e89050386 0xf8437086d3091e)) (q (w 0x2f8c3b7876906d6 0x2bf41e2812109fe 0x1f2441a8449133e 0x248c409891702c2) (w 0x2184478892f0fe6 0x34c07180f700da 0x25c11880370042 0x7c00b80a10496))))) (q (q (q (q (w 0x1b60a280430282 0x1e942558a4312cd 0x2f8c48b83af0a4a 0x20d422384530242) (w 0x18440b081650f92 0x1fcc15c8003012e 0x25240a089230496 0x8fc498800d04e2)) (q (w 0x7c0508245028a 0xdc03682b7002e 0xa4c00640cd8246 0xadc0668a39062a) (w 0x9140a2806d0572 0xdc09180a1047e 0x1b6308801f002e 0x243c41780651239))) (q (q (w 0x1b4c30e857f01ae 0x5c11889a70ed2 0x14940368681012e 0x9c435f80658a42) (w 0x2cf415c82b70436 0x5c01b82cd02c2 0x1acc43240a1803e 0x273c29484f909fa)) (q (w 0xb9c30e891b0f46 0xae4494821b0afe 0xdc0108329167a 0x154c03680970462) (w 0x8fc050800d0aa2 0xcec00f8017048a 0x15343cb40a1802e 0x182c0d582bb0ae6)))) (q (q (q (w 0x4642be857f020e 0x1b401b8321057a 0x5c00f8245047e 0x56c0b08064819b) (w 0xcc10c88e9026a 0x6540668b3d0572 0x7c122823f006e 0x5940894065802e)) (q (w 0xd5c5b6819d0e56 0xadc01981a904e2 0xb3405481610572 0x25c01b80a100ca) (w 0x233a032c01f00da 0xc840108b3d077e 0x7c00b8231006e 0x2860368065012e))) (q (q (w 0x15fc15d81ab119d 0x73c1778119051a 0x19405082bd018e 0x7c00b80370642) (w 0x2bf2032c06d0d02 0x233c51580a186d6 0xaf408c857d0afe 0x1b406980970042)) (q (w 0x19407b88c7003e 0x74a066c321006e 0x7da06bc1850a86 0x28ac1b5849713c2) (w 0x35c12381d10fc6 0x34c30880170042 0x33415a80f7118e 0x1b434080e7045e)))))) (q (q (q (q (q (w 0x3cc423853b1812 0x7c01b806501da 0x12b43cc40cd8642 0x15fc462861d06e6) (w 0x8bc06688cf07ca 0x25c00b82310042 0x1b434080e701a6 0x3cc423801f1812)) (q (w 0x19407b88c701da 0x2352066c321006e 0x111c31b85330ca2 0x27844ad84950ab2) (w 0x15fc32a861d0f32 0x6ac15888cf0202 0x8446380cd032e 0x7c00b82310642))) (q (q (w 0x3dc069806d012e 0x169a066c03700ca 0x19400f80170436 0x8c401082e481af) (w 0x2f3a04bc097002e 0x148c09f85c3078e 0x1d1c14981610296 0x24a447e82b5001a)) (q (w 0x181c30681070e32 0x184419086bd0c16 0x3dc07980ed01a6 0x8fc125803700ca) (w 0x5c00f80cd048a 0x1b404b857f01ae 0x1352032c0650b4e 0x4f420486a31486)))) (q (q (q (w 0x9c42a186f703a6 0xad44d480e30526 0xb3402e8059167a 0x20429d800d045e) (w 0x2f92036c1ab0006 0x24ac3908033059a 0x4745e84097849a 0x914495806d012e)) (q (w 0xbfc125824d047e 0x3b40c3406d8356 0xa3416882bb013a 0x90c5ff803717a2) (w 0x7c03288d30492 0x1a8a04ec321002e 0x3362b9813d0c52 0x1a8c20f84210301))) (q (q (w 0x1644d4805d0a4e 0x1b404e8081045e 0x6ac17f801700ca 0x28aa06bc01f006e) (w 0x6ac3148ae9071a 0x16d42e982a081cf 0xe3424b875114fa 0x194469802106d6)) (q (w 0xc8401b89a9118e 0x41e1dd85b88203 0xb9c3db88c9148a 0x404515857d0d1a) (w 0x76429d88d10042 0xaf402e80cd0a66 0x231406982d111ae 0xa3415d80d701ce))))) (q (q (q (q (w 0x26a4124824317fe 0xc040822f00b2 0x234c0d582ff013a 0x7c032832100da) (w 0x9c415a8037002e 0x1644d480cd0a86 0x20429d822f00ba 0x9245ff809d0006)) (q (w 0xbfc03688d30486 0x5c01b83210356 0x215a036c065003e 0x1eaa066c62b07f6) (w 0x108412a40d78856 0x23242e888d1019a 0x15742998af305ce 0x15f43a8873f130a))) (q (q (w 0x34c511805f092e 0xad415b8197042a 0x844748271108e 0x5c124824317fe) (w 0x7c21d88c506e6 0x1b4467806511a6 0xc8401b89a9118e 0x2d6c0538062819b)) (q (w 0x2ffc2e8821503ce 0xf7c00b82490486 0x194469801f006e 0x1b406684a10642) (w 0x108437a828080c7 0x7642da85d30c56 0x155c0cb857d045e 0x1d444c28a7d0aba)))) (q (q (q (w 0x1944698021092e 0x26a44638373003e 0x1b44678535006e 0x10ac14040e78642) (w 0x234407380d30203 0x1f8c06688d500c6 0x23141b98017049e 0x194469801f0876)) (q (w 0x26a4463806d119e 0x1f8a031c321006e 0x194469824f0202 0x3361908017003e) (w 0xd8c12a84210ec1 0xb9c23788c906be 0x235439f865115e6 0x3b424b80e70ea2))) (q (q (w 0x234429f80cd01a6 0x23141b988cd0042 0x231c03688cf0876 0xb4414b828d1352) (w 0x90c5ff803700c6 0x7c03288d30492 0x14ea066c321002e 0x1332073c0a7055e)) (q (w 0x10ac2e889a70a66 0x148415d8197042a 0x235c06680e702b6 0xdcc031828d05a2) (w 0x1b4467843b118a 0x90c5ff824f0fc6 0x7c03288d30492 0x26a446383df002e))))))) (q (q (q (q (q (q (w 0x1cba031c321006e 0x281c0ad88c513c6 0x234c12787e30042 0xc8400b801f00ca) (w 0x1cfc2158400819b 0x23141b984970ea2 0x93c3f18021079e 0x5c00f806511a6)) (q (w 0x34c01b89a9118e 0x1b446783af019a 0xfac1f740e78642 0x288c2be82e707a6) (w 0x234c01083ff06e6 0x34c4d488c700ca 0x174117819701ce 0x33400f83df014e))) (q (q (w 0x1b44678063075e 0x2bf2080c0370642 0x1042089c0210842 0x2354089808506be) (w 0x231c00f803711fe 0x1942042c3211192 0x2e8c22388d50ce2 0x14bc3b189e1092a)) (q (w 0xdac37784210872 0x149c1e688c9010a 0x65c1588101118a 0x174468853f045e) (w 0x34c07680a701ce 0x231c03183af019a 0x233401b80211352 0x90c5ff806d119e)))) (q (q (q (w 0x7c03288d30492 0x18e19083df002e 0x18a042c02f056d 0x195432840639516) (w 0x3b413782ba819b 0xdc0318c090432 0x234c124824317fe 0xc8400b801f00ca)) (q (w 0x240d4809c80c7 0x7c01b80630006 0xb34097813a80c7 0x934495808b01f6) (w 0x3ec166813a813b 0x194126892b0116 0x18c01b8017003e 0x59418a85f281cf))) (q (q (w 0x2141498271088a 0x25641178a5f01ee 0x2c02c805b160e 0x1b404e80e70006) (w 0x3ec16685270496 0x194126892b0116 0x18c01b8017003e 0xf340448920813b)) (q (w 0x58452f8833075e 0x26a40ad80f3014e 0x149c0458b6d013a 0x1b403280370042) (w 0x5c00f8063049a 0x92c18d87f08113 0x224480806d126e 0x5c00f8063049a))))) (q (q (q (q (w 0x9ac29d409d80ca 0x2c2c4f6893f0166 0x48427f842b14ee 0x58449084411066) (w 0x244c1b9809d0a42 0xdc01080811352 0x1b449b824b0fe2 0x18c12680891202)) (q (w 0x2760328017003e 0x2a404b80090e41 0x24ac01b80fb059a 0x5c00f8063049a) (w 0x26a04bc09d00ca 0x3b404dc01104de 0x25c04382190e42 0x91411f8037013a))) (q (q (w 0x7c031824d1256 0x1c8204bc065002e 0x21c10c81570136 0x9344958245047e) (w 0xdcc27f865e8137 0x244c4908833128a 0x1524096812711d2 0x1b449b80210e42)) (q (w 0xb3408b80891202 0x24ac04b809b01f6 0x5c00f8065049a 0xb340d18063006e) (w 0x24ac01b809b01f6 0x5c00f8063049a 0xf0a010c09700ca 0x240412587f10856)))) (q (q (q (w 0x164117800f0112 0x8409488330102 0x7c031824d012e 0xc62010c065002e) (w 0x240430589370d7a 0x234c12587f10c1a 0x180403280170642 0xae202cc01f0042)) (q (w 0x86c46980590676 0xdc19080210c02 0x5e032801f002e 0x1e2a00fc4830955) (w 0x3ac15b40218856 0x17bc2ef8b3a806f 0x131c284897080b3 0x14d43bc86a680c7))) (q (q (w 0x440bf40658baa 0x1b62a68007001a 0x1862044c01102f1 0x14d42bf863d14a2) (w 0x26e0fa8b62812f 0xb8c04ec2450679 0x4062bf868881cf 0x192a061c0c30ca5)) (q (w 0x119c5a3411388ce 0x4762748b4e8233 0x1804090c24f0455 0x4ee3698a9e8247) (w 0x10dc2968519153d 0x28141cf8aa6827f 0x15020a0c4ab0962 0x5163a78bfd16aa)))))) (q (q (q (q (w 0x55e263843712e9 0x1aa0c0c5d10be9 0xe9434f406b804a 0x181c2e84185874e) (w 0x195c2bf80648347 0x5141048bfc80cb 0x6c62298990828b 0xad20d9c0f1056d)) (q (w 0x270c38941bf8356 0x25417441c18a56 0x7161b98b0c812b 0x18f20f4c0f71679) (w 0xb6c03641f186ee 0x443fc41f585a2 0x202c003880b001a 0x44003817a83ef))) (q (q (w 0x81e312869883f7 0x85e03a83bb15f1 0x21a2103c2070d69 0x14d40d84219802e) (w 0x81e103833c8363 0x1c10dc0171085 0x154c33a8011001a 0xcf41298b41040e)) (q (w 0x87600b8a72840f 0x81c10fc30d0622 0x75c2fb81b6847b 0x1426a803b01de) (w 0xda421e808d02ca 0x10e435e8601030a 0x19cc57a89f30c66 0x1a6434f86ad0cce)))) (q (q (w 0x63400280130016 0x8f412c82070b3e 0x23633386988077 0x17fc31686ad0d31) (w 0x8f412c82070b3e 0x22ac27f8216836f 0x22dc40f88af0fc2 0x17c0a88b1083af)) (w 0x17c425842178006 0x11cc10b818301ea 0x10bc18d155e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,59),(14,1135039060446134318),(15,9039904513996642492566),(16,4464580483633425621009),(20,1071953480082710663),(23,1761465),(24,9187577559522485928113),(25,7158165463547801387146),(26,8412544060559849750675),(27,968375087236792473),(29,9335174030108353036435),(31,1085489569880154247),(32,100067639132328),(36,2268352339660451890939053325606752926706107784534572679193),(38,1573046),(39,8781713157805590298796),(41,1139516820946280621),(42,1071953480082833547),(43,569519521424225365398324953222),(44,76473708765689468830515373),(49,4612231017757732479001),(50,309521584070648513799190446118),(52,480499473734255572127530993747382554083357),(53,101167351849095),(54,124806650757288),(61,8781442908838572466311),(62,106115221553213),(66,118209782366358),(68,564559297457987292910505246854),(70,1139547611231748280),(72,599232499037977971053370343591),(73,264157013802066686670622294039328351100254361189892121),(74,623997044361371742119478616244),(75,2454458798891753094050231674617904),(77,2028392006581302911773276692037642),(78,869298094524981417),(80,896264710197477398),(83,71938244428025984411877514),(84,101167352160403),(88,1378133375638200343),(95,1425561),(97,1094498966211616915),(99,1515673),(100,9187523484988258820246),(102,1094498968359288949),(104,1062978716488294539),(107,3800425643785433825297),(111,39549157744366023161490262293113553030),(114,64986847187276621310918807),(115,1121502422705234089),(116,68916963040788673358667911),(125,71939498851661743459262606),(127,4464621029224010162193),(128,13872496542763753201720),(131,13355924648408021327914),(132,1139543212648366256),(134,396360202615660558),(135,70729761325748478248968206),(136,8781438404139433443466),(137,1099011914909573335),(140,8966117539351138852999),(142,4612194984015327518780),(144,8892402596457995182222),(145,1085463728873414798),(154,101167351947411),(155,4243161012903638163485),(157,15680295474736128458800),(158,71939609680763667063554182),(159,4612194984015327264785),(160,68916963067816319242567830),(162,626472622208523650349258932401),(164,589329584920792352575284904130),(171,4464634545520651739153),(184,14905428604010761609222),(186,8929048386624566739079),(187,29922832695026112912244742),(188,873790146729820294),(189,873792345753075846),(190,873796743799586950),(191,124804368777350),(192,594283158688024219005331275946),(193,873791246241448070),(194,136903225057464),(195,873797843311214726),(202,107214464712872),(205,119857237680263),(206,878302542450212950),(209,1058470170803429546),(211,1139547611231781084),(216,284758551638698843234070356047),(217,968375087236792467),(218,1035927981128999046),(219,9335174030109292634296),(222,15503909039),(223,1040432681274720431),(224,4612231017210393067580),(226,3813882065134531181969828853543102339344777250),(228,1071985366591201449),(233,74962256325246109491724454),(235,4746623651377055047874642918719535),(238,13355929156954310008879),(239,96217066496016),(242,15772401871),(244,1040449723772100783),(245,128654538801323),(246,4169428079804328566806),(247,128654404575370),(248,37783212025555599678210098),(250,1121521114201645228),(251,810742502202212376),(253,68915929865476964667949194),(254,129359047465727611898249228),(259,9335174030108353069240),(263,100067303374991),(267,1483627810271725338687825029293506628569833912173985939596),(268,1425454),(269,9799024774),(270,12081004712),(271,139101174472872),(273,12322906976431257542726),(274,71938244396500787288752267),(286,9335174030108353036456),(298,100949254004974105169363023),(299,85768148836410),(304,8191336239217782145159),(308,12322906976431257542670),(310,207266331164701),(314,100067639189650),(315,133052988022930),(316,133053122240658),(318,73148498399705322359160999),(328,1612380482799722594),(337,1121523863249158325),(351,4503205021946363380188458440016006),(357,2434136757675242939008448914014232),(368,8191178612130775646294),(371,1949915),(372,1121523865061171383),(373,52896887929271740504588426),(382,1134992872366907451),(383,130857387450534),(385,1139516820879220912),(398,34760011924705551143452694),(406,1751935443311968302),(408,950360688727310483),(416,1135020365459718225),(417,2028466291749516060052333485178886),(418,75264044968212307621019794),(424,927827294809628700),(426,1089972277175812262),(445,12027736550504451858438),(446,1121523315976560841),(450,3948017612972643180561),(453,7158160953349493571718),(454,963883583378350214),(455,1035941177416278150),(456,614085362801592058547415859383),(461,869298094457921712),(464,576949579732942313738684973250),(465,343046002966324822253793276812472977064108),(472,132507124932784),(475,74961998034795331998515350),(476,14020088505352482938909),(480,12175328519691929477130),(482,508966137426739217),(484,563013731001794589),(485,71939757236704607144108174),(490,71939794188743398680805580),(491,999917326521548935),(493,1053962173398212746),(497,13208337187767973437478),(500,126034501605920164077453324),(505,75264635363083714307678358),(516,1121530462130938039),(517,15772401839),(519,963865983741968409),(522,68626223045590200259018752761619218519),(523,7969961814929763066010),(524,193521630543889),(525,1085495067505451184),(536,1071958427885191337),(537,819754099772031030),(540,8892357580805304344770),(544,131955422773392),(545,71939720136026685193937062),(550,122607896027302),(552,69521167655635011272523910),(557,133055068405939),(561,626471110534659224960098320523),(567,981902380739747986),(569,1089990970819895442),(570,396360752975888398),(578,1071984816164249742),(589,1071983718195601507),(590,8191322743262038540422),(592,16242229475),(602,824256049930616982),(606,1116976276444995642),(607,67103463572327997010272278),(608,16443400371),(609,614090803520925905122914476080),(613,76171514199768713148104873),(617,12765561280206010277917),(619,136354006220952),(623,184175781675025),(630,1080992019110232231),(631,133605831155925),(634,5111783787408652626005323712725159),(637,614091105974102072920221810888),(647,9335079443521531822237),(651,138553297944732),(652,3023201),(653,299615645461891783585207615510),(664,1058473471284658342),(667,194621209395299),(668,130307833077937),(669,129204361674891),(671,15705358563),(672,1117027414004367540),(673,16242262243),(674,1049460773398061206),(692,1094498968359329939),(695,1573038),(707,9335169526511208620205),(713,8966203116541158547657),(722,1080992019110232232),(734,13577348635934797389872),(735,414379550068850710),(736,133602945056915),(738,591806371546135859858295660754),(743,1071984270166769763),(751,9150688575525389566132),(755,9335174031210683580598),(758,9335169527061703000269),(760,118210855911559),(762,1080994218401956012),(763,74055635675427997001891982),(764,8892402596458196713614),(778,9298276039463033012434),(801,1135043461982617785),(813,27808651527896491276943374),(814,563009332955283485),(816,138553096110173),(817,4464621029224211488785),(818,76473598022154291630325941),(820,4169446095852172599366),(828,1103483076057931942),(829,101717040849042),(831,9335174029561080512725),(833,8781704117616959930506),(841,16175194339),(842,37783396492986990186651673),(849,114363102478511),(861,1139547611231781052),(864,14351864145614343323654),(867,14647012050793696149510),(868,14315123789751604543522),(869,14942159955973048975366),(870,15089733908562725388294),(872,37783396497491139636985912),(873,3481969),(874,28790456400),(876,32342381650910976496230442),(878,3547409),(880,3547417),(882,3350811),(883,3547421),(885,14647165183078376472610),(886,1099011911687364691),(887,8781650092566125265071),(892,544999333566283856),(893,119861331779735),(894,8929034874177625145458),(896,3547439),(898,12322888959833657434129),(900,3350835),(902,3547447),(905,14020088512500852293692),(907,13577366650333239771215),(909,3547457),(912,1080944184179867760),(913,4243165518152600313878),(914,15052993570294320398402),(917,702641815480746012),(920,1053922586415644778),(922,16040878255),(923,508966137426731025),(924,1117027414004408500),(927,3481935),(928,3514703),(932,2028466291749516073564784185065478),(933,3514715),(935,9335151511563211866284),(937,3514711),(939,601710194387062244390360170690),(940,3416411),(957,977398780709625990),(963,7195099482442733838508),(971,1026919683100868776),(974,70729761208660938741301306),(976,9003105606939157643476),(980,3948017612972642934798),(981,3800425643785501401110),(986,4464621031972453687313),(988,8781695141208057634985),(989,1035943925054292115),(993,552179897212756986745675104394),(997,133605831188693),(998,309521584107542001946609549368),(1001,76473265980763713637466300),(1002,1425463),(1005,133605831123122),(1025,1585329197416120399),(1028,792729753094504463),(1036,16175128798),(1053,15503966415),(1055,819735405792378934),(1057,80273610948666),(1060,70729134109445421756694666),(1064,963869287847886934),(1065,981864992377716826),(1070,124806851911818),(1071,36573843430029008950460454),(1092,986394982230483078),(1121,136904567341208),(1133,16309330130),(1137,810743601982406702),(1140,133603012305043),(1146,1134987379708313724),(1158,14315123807345938333762),(1177,16980418748),(1190,1094495120471548102),(1191,13429788191944845393964),(1192,1504264403250921542),(1195,626472924513747514806054297794),(1197,3383655),(1198,119311374590104),(1199,1117024659184681049),(1200,3449209),(1201,3088753),(1202,299615645461891774238419107865),(1203,1117012018828288152),(1204,1094503917638443206),(1205,8781690611216795689130),(1208,544999332760977464),(1209,131955220422673),(1210,544999332492476472),(1212,134706416558269),(1213,12322888955985366491143),(1214,1049465169229701254),(1218,3481959),(1219,100615448510550),(1220,8486326530506415587462),(1222,130857723322563),(1223,10257078785413855985670),(1226,9187577558973266985127),(1227,9003105614084372316335),(1229,27649572944),(1230,1657454966879428688),(1231,193521630511121),(1232,1491009),(1233,134705611301043),(1234,1425473),(1236,118209782169742),(1239,1121529913046130869),(1240,136353804386393),(1241,1026942225236975816),(1242,8523395679932774670486),(1243,1540278906819895321),(1244,139104596893867),(1245,76473450479740094625972418),(1246,8781695141208057634991),(1247,1139547611231568050),(1248,16175161566),(1250,22482223184),(1251,14899863727),(1254,8191223666821565898919),(1255,3514721),(1256,3383643),(1257,2892123),(1258,414375151485403150),(1262,16980418780),(1263,3449175),(1264,3383639),(1267,1040432131183337622),(1268,9335079443522806939842),(1269,2892119),(1270,3394597274163891191830),(1271,3416445),(1272,1121530462063755417),(1273,1085497268072095913),(1276,74962293209714411527602344),(1277,2535581007851665260734022372622370),(1278,1139547611231617208),(1279,12765628834750780792858),(1280,67103315912804819283296390),(1281,999895334879674507),(1282,122060220686486),(1283,113811198787734),(1284,1085473625686343855),(1285,9187550532427431878822),(1286,1139547611231699122),(1287,1094504467595583658),(1288,626472924476817990714052501698),(1289,3383631),(1290,2892111),(1291,1040428282691272873),(1293,15503966383),(1294,4612194984014522048541),(1295,1139547611231748312),(1298,1695919),(1299,1135013221654495404),(1301,1044962120432017583),(1302,1040432130981970062),(1305,1035923583082487942),(1306,614091106047893552814687125672),(1307,8781519474430888452238),(1308,16711983288),(1309,71939609680742224103784590),(1311,626472924218563573681246240962),(1312,1071985917487980717),(1314,3383659),(1316,1116994424628682904),(1317,999919524134936651),(1318,3449203),(1319,3383667),(1323,16616688715103144019930474951534026758),(1325,36574286205938771480215602),(1326,941365585442832528),(1327,589328980125787104889837568134),(1329,136904768422005),(1330,76169447907695388718850204),(1331,623994624701735413707848360092),(1332,9298244486775031799964),(1333,8966117537701803770003),(1335,122056125636623),(1337,98967590600762),(1340,1139531664621740211),(1341,61484137663793644405439341881795108962),(1343,1071960626908471438),(1344,16617053857904990317674203731435069449),(1345,139100838338669),(1346,623991300155731475127288053916),(1348,1085498366039531625),(1350,122060489121946),(1352,12766097217358431739983),(1354,14020088508102268911676),(1355,15772475614),(1356,122059683848335),(1358,1949911),(1359,13577366650333239574576),(1364,133056410607751),(1366,999919527894032538),(1368,873796744135131270),(1369,16175055055),(1370,72241435275770306198257839),(1372,4243161012903637917722),(1374,13872496542762007986201),(1375,113643639274792352479641625),(1377,1094498968359321746),(1378,75264635363109006095352008),(1381,14020088509751939129436),(1382,3122240455364105195389349438561857214248787978),(1383,8377184876975509462031282068906058),(1384,1085495067505197165),(1385,136905573728361),(1388,12618090910408166268998),(1390,1121530462063894697),(1391,136905573990569),(1394,84629271881429188815798289),(1395,122057670385831),(1397,1099011915513651410),(1400,1139544311555875029),(1401,1139544311555596466),(1402,8892402629997260972201),(1403,184174372388944),(1405,13356005721448725102666),(1406,396364601333694486),(1408,4464621029225822355481),(1409,1040449725517127830),(1412,414381199403401290),(1413,414381199403401242),(1415,1670892643272114214),(1416,69521425950599287017750662),(1417,396360752975921222),(1418,1589839395187032124),(1420,193521630511183),(1421,15973703895),(1423,1094498968963571890),(1424,534854176828931903333271257224),(1427,1657386792527921231),(1428,8486331036855090659496),(1429,8892402627248079167657),(1430,193522167414809),(1431,8966135553749580955794),(1433,16175055023),(1434,12618036865563303231567),(1436,1121530463808585897),(1437,1139544862318100653),(1438,1040432681274695830),(1439,8191327264457543041159),(1442,1121502422705299632),(1444,1089971726278901906),(1446,569519521424225367597751271618),(1447,193521630543951),(1448,9187505488733838868674),(1449,1657386792527716400),(1451,109413756493959),(1452,508966138500841551),(1453,71938244391981243870298246),(1454,508966138500808783),(1455,1139547610493149365),(1457,2028384577127457100133599765872650),(1458,1071983720075411561),(1459,1135041812513849533),(1461,1121523315305275561),(1465,103367400792108542938767439),(1466,37783101309060160976257103),(1467,1116978479696125980),(1468,4503229787091574301223221572788298),(1469,1080992019110232241),(1473,1139544861915447469),(1474,1589832798117167152),(1475,1117012564556595289),(1478,995415378108162204),(1480,8929052894624253919378),(1481,101167352135833),(1484,544992735691210808),(1485,193522167373904),(1486,73148498413213370851410054),(1487,1589832797848731696),(1488,508963938403483665),(1489,12618090910408166268950),(1490,27808651550416138681237526),(1491,101167352037427),(1492,1139547609419415733),(1495,9335151499467107565724),(1496,648580472641036335),(1497,15369437304),(1498,1139540460714762419),(1499,132506588045534),(1502,69521425950599287017750671),(1504,20106946762926914808466907235166257186),(1505,1071983720074961031),(1507,1139547611231699154),(1512,873799495061913738),(1515,85837127803408787347546131),(1516,12322888959833724805134),(1518,13577312602188029493265),(1521,409871551522119706),(1522,8412584591307564245127),(1525,810742502202163258),(1527,14631223386),(1529,71939498793112749145948328),(1530,3039585),(1538,9298276039463032791218),(1539,8966189605742276296870),(1541,8892204438074592379026),(1543,76171219038350535755694252),(1546,3948013102772590428177),(1554,193520221151249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1868427 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x94600b832b110d 0x85c0a5814d0bee 0x10fc26a835907ea 0x297434f81eb0432) (w 0x18cc35e8601030a 0x1ab43398af513e6 0xc440b281b70d32 0xec12c82070212)) (q (w 0x53611e859f011a 0x18cc0c2843d06d1 0x63410386ad0ce6 0x61611e859f04b2) (w 0x86a0dbcb390479 0x6dc0c28009001e 0x10201dc03b029a 0xb8c16f85ef05ae))) (q (q (w 0xcac219414d8076 0xec16f82e305ae 0x18041d88bf2830b 0xb7c0c288e3049a) (w 0x2cea0c2c03b05c6 0x94c01d862d0d22 0x5360a681850622 0x5360a686010431)) (q (w 0x53401d82d704a1 0x940f7822a8077 0x3400a414d8006 0x61600886fc802b) (w 0x1f84455842b03ad 0x2ab40a084f0836f 0xad20a0c51d08ce 0x54c15b41d785ae)))) (q (q (q (w 0x154c2a78696840f 0xd2c1ad8614842f 0x1fc090423d869a 0x181428f83ca8243) (w 0x15cc24281d284b7 0x99e0f181f484bb 0x194a135c1e70455 0x18f2140c2730662)) (q (w 0x2f0c09e428397ea 0x1b34394837a850b 0xa2e0638b928513 0x282a150c5910d31) (w 0x10e431742a78342 0xace11d8bdc855f 0xb0e32987db08dd 0x285a163c0171159))) (q (q (w 0x1a6a164c1a10886 0x2822172c66b05be 0x134a178c28f051a 0xa3c53c42f389fe) (w 0xbde33386b685eb 0x75430081090391 0xc062148b0085f3 0x179a182c5370ab9)) (q (w 0x31413a43098a7a 0x14c42a18576862b 0x7fc10485cc8633 0x1540148ab08637) (w 0xa60d58b3d056a 0xbe2190c2950d69 0xa5c19042f98492 0xc8602a87c2852f))))) (q (q (q (q (w 0x27f404683a916f5 0xbdc1d4850e864f 0x1a6a194c9fd011a 0x2d7c33a85a50752) (w 0xcfe0ea87b88663 0xd521a7c27115e5 0xa5415a4357838e 0xeec0ee435b851e)) (q (w 0xdc60cf835483bb 0x266a1bbc3a30c59 0x10ac48243798856 0xdee295852d0972) (w 0x1a7a1bfc5eb0b99 0x2bf21b4c3690b42 0xdb61b684b7084a 0xdec29584b90fe5))) (q (q (w 0x20d41a88b9a86f7 0x252c1a08b9a86a3 0xd461bd83510a12 0x25cc3f384290fe1) (w 0x1424034841886f7 0xe1e2cc857880d3 0x14bc27e842b11f1 0xea426a43898a56)) (q (w 0xe4e34d8699090e 0x1fea1cac2410455 0x8b21ccc801064a 0x8b21d1c247033e) (w 0x7ea1d2c19f096a 0x1ad20fdc195001a 0x24b40c243a78aa2 0xece1198b52830b)))) (q (q (q (w 0x341dac1790569 0x14544ee43bf800e 0x2d3a1e1c36506ce 0x2d3a1d9c3b30a32) (w 0x1faa1e3c429173e 0x1c921e5c7f509fa 0xd521e6c5070a0a 0xd1c2b843d1834a)) (q (w 0x4400a43d3869a 0xa4c3cb4015800e 0xf7e0e6835487b3 0xed21dfc797077d) (w 0xc1c743b582fa 0x17a418b86ba87c3 0xb3c1388036862f 0x149c29088f8859f))) (q (q (w 0x1b1c371812487cb 0xa1205ac0b507cf 0x14cc2ae42858d7a 0x284c4f081c487d7) (w 0x1c008872a838b 0xebc18d43ef801a 0x1c008872087eb 0x268c4ca43f9801a)) (q (w 0x103632a8b8287f7 0x1046316820d181d 0x1af42e58201009d 0xfae0cb83ea8827) (w 0x1a621b4c67f06d1 0x191434c441d8cd6 0x1e841af8148883f 0x7fc0fd44258d7a)))))) (q (q (q (q (q (w 0x10ce1888058885f 0x10e645a87050fc1 0x22d445c81011179 0xc44186806c8203) (w 0x63c186874e8877 0x11163cb82c2887b 0xefa225c0e30571 0xda1dfc1950022)) (q (w 0x97a22ec0eb1642 0xae2232c18b031e 0x2ec445c446d838e 0xf0c1ec86b488df) (w 0x94c19e43c38bc2 0x44036844487b3 0x340038852888b 0x24ac1fc44718022))) (q (q (w 0x2014263890487f3 0x11c648d847088ef 0x1f5a23ec4c71179 0x11dc21587f3098e) (w 0x2ea2241c52b0a5a 0x10344b8448585a2 0x22bc45e8257036e 0xb5c4d88161002e)) (q (w 0x148410880bf057a 0xc440b385270a4a 0x6dc1f6837e881b 0x1ffc24684bb0a2a) (w 0x7fc35c86b5115a 0x10340b0833d0412 0x2fc35e831102ce 0x149c29285210422)))) (q (q (q (w 0x7fe00b8a73002e 0xf0c01d89b1036d 0x54c0b382b708ca 0xb34186839b02c2) (w 0x2fc00b81ff031e 0x149c29285210422 0xcf40a9846c83ff 0x14f41aa420985a6)) (q (w 0xdcc45a81a50af6 0x12ec0db810d06d6 0x22ac45687ff00ea 0xb4c0b081670fc2) (w 0x1af400b81ff0316 0x14942908211017e 0x1fb400a41ff8a4e 0x8440ff856e802b))) (q (q (w 0x2054263894a83ff 0xf0e23e87fe86ff 0x14bc29584fd0681 0x120c27e837e8683) (w 0x10a44af43418682 0xdfe295852d08ee 0x8143178167087d 0x13541478363063e)) (q (w 0x1a6415083a9150a 0x1aac32a85d30812 0xc7e17d82d70d52 0x17c18d80351085) (w 0x2641d781d900c2 0x10ac03a84030426 0x1f8421c8197035e 0x59c11882b9036e))))) (q (q (q (q (w 0x54c0aa814f00bf 0x28e429086bd168a 0x149c455816105ae 0x84405f87ff0976) (w 0xd52030c525115a 0x16942b1853d06b6 0x1a6445b83a90826 0x19542e985d50812)) (q (w 0xc7c1e4865d1172 0x284c4f7806105f6 0x1d8c3b287010dba 0x207c25d852b0ede) (w 0x1af445f87ff115a 0x149400b8211017e 0x58433082d70a4e 0x58402f40618a42))) (q (q (w 0xcf40a98155029e 0x22ac45985210d7a 0x17e29288ad0a4e 0x6dc21c853d0825) (w 0x174c45d816102ce 0x17c17d86ab0e26 0x22b429388ab1362 0x1dbc36e87010a4a)) (q (w 0x1d944f787631426 0x22bc45f84fd165a 0x84405f87ff0a42 0x17e0308017117a) (w 0x10943d4853d116d 0x22a43f0843900ea 0x149445685271156 0x59c2908017115e)))) (q (q (q (w 0x195432b857d1176 0x17c15e8abd0d1a 0x1d8c3b38a1312c2 0x22bc45e84fd165a) (w 0x5c45f87ff115a 0x2fc03089b10a42 0x289a02fc5250422 0x17c10481890316)) (q (w 0x17e10881ff0ade 0x1a4c59489af0f2d 0x2ecc3cb40618bfa 0x7fe3cb8a0c8133) (w 0x27f427785a109a9 0x10ec2774209811a 0xe4c1d482f709aa 0xc6e333808d13fa))) (q (q (w 0x13a18fc18f0865 0xc7c25085fb0bc2 0xb4588404f9032 0x194a1adc2b90962) (w 0x107a206c1d70ada 0x15944a644138abe 0x128c2bb441f85d2 0x44c20f868f0562)) (q (w 0x1036233840d0826 0x190c1af84891699 0x28cc00183da8827 0x188428b82b907fa) (w 0x82c106849f068a 0xcf42048699061e 0x18459482530982 0xb5c51c86bf1032))))))) (q (q (q (q (q (q (w 0x159c174406188d6 0xb5c15b81d70df6 0x127c2b382b88417 0x82c26084090d32) (w 0xb5c35f80610c1e 0x24945c3838880c3 0x82e24183410796 0xd6c0e684c10d31)) (q (w 0x30121a0c2b70572 0x3e40bf43458a7e 0x17c40c40f181e2 0xf2e02f89c08713) (w 0x2e721edc0171179 0xb63dd8b49005a 0xf621e8c18b07a1 0x1c4c443d98622))) (q (q (w 0x1c044441f8f2e 0x1bea044c00d032a 0xc6c15c864b081a 0x27f42cc85670abe) (w 0x136a206c667011a 0x12c41cf856b15e2 0x1bec32544258956 0x2e0a219c66713fa)) (q (w 0xe7c26d443f8622 0x26521cfc4ab0962 0x198c3f0446d8cce 0x11de45e88b51172) (w 0xc442f485df087d 0xd540e6809088fb 0x246174869b0cea 0x1502174c257115d)))) (q (q (q (w 0x18ca00fc739003e 0x128c3bd43df87be 0xa645a244838056 0x13d41aa448988ca) (w 0x72c22e448f9472 0x3ac25582b908c2 0x2ca413e835488bb 0x127e11a8ba084fb)) (q (w 0x128e0d281d10ae5 0x1821f7c82d07dd 0x18607b835b08ce 0xc035813105c1) (w 0xd6c15c84671466 0xb86474849101ee 0x432252c18914cd 0x22b403a83730976))) (q (q (w 0x84455980611156 0x1f8400b88b51382 0x2a1413884a5002e 0x186108805f02c2) (w 0x22ac50984391159 0x2cb42ff876305c2 0x83403088bd146a 0x207c2848253067a)) (q (w 0x22cc3ff88bf17d6 0x2a1413884a5002e 0x844474838902c2 0x17c018406180be) (w 0x9f4147833d0526 0x8440b08a8514d2 0x195c1418b2c8063 0x22ec45e85350a12))))) (q (q (q (q (w 0x22fc45b88b5103e 0x98c01880170ffe 0x1841088161150a 0x4fa018c3890796) (w 0x207c45c82350a12 0x5c45f87e1116e 0x17c54b816100c3 0x22aa141c031027f)) (q (w 0xb821e5c8ad0872 0x22b21a0c0f70682 0x137c252c7ff0976 0x22e445688ab0872) (w 0xa0c1a080170fc2 0x7940b082110062 0x299415c434180be 0x2a1413880f705c2))) (q (q (w 0x1cfc00b83ca85c3 0x26c421cc52f0ed2 0x7941bd834105c2 0x844018828300be) (w 0xc40b0806102c2 0x254244869880c3 0x22f41e18068812b 0x5c45388b11082)) (q (w 0x1b4c30e857d012a 0x10dc11a84190ed2 0x207c45d88b90a12 0x84400b88bf0fc2) (w 0xc6018806102c2 0x1861da81af17a1 0xc60b281670061 0x5c034c4770ffd)))) (q (q (q (w 0x27041c48344812b 0x6be01882d700be 0xab40d7813f0129 0xc416a82d7057a) (w 0xaec139821a835f 0x8441c482839466 0xb860d7803105a6 0xb4c108813f0505)) (q (w 0xa0e0d782e10062 0x17fc0ad805b14bd 0x1d8c50983cb0106 0x22fc40f85090a56) (w 0xb5c4d88389002e 0x6bc01882d502c2 0x209a02dc05f0506 0x20e415883103ba))) (q (q (w 0x250c49281dd120d 0x1d8c52280830772 0x104a041c76513de 0x14fc08984671566) (w 0xbc02d41af9382 0x236c0a0405b8062 0x4fa0eec467025e 0xaf402d809500b6)) (q (w 0x16e01882d505ae 0xd4209fc389027d 0x5c45683cb142a 0x259c56880828507) (w 0x12c42598461036e 0x4c410585f1095e 0xa0c0d783b70cc2 0x1400189c11566)))))) (q (q (q (q (q (w 0x171427740098012 0x20e2338119073e 0x3cc09f80090129 0xaf402f833b00b6) (w 0xc416982d705aa 0x18a004c16702c2 0x22ec45e881f0cae 0x58400b87ff117e)) (q (w 0xc416b82d5057a 0x147408c40098012 0x16e07b80848063 0x2caa01fc527007d) (w 0x5c19640638bfa 0x256007819c810b 0x26f208cc5270ddd 0x1804090413f8c16))) (q (q (w 0x67635e83a48243 0x11f20d7c03b063d 0xb44064420b831e 0xa630580288193) (w 0x1142141c6bd0641 0x63c02c42e181ee 0xc7e0b98b6280b3 0x1e7204dc1730135)) (q (w 0x28e427a4173802e 0xcb61d883768643 0x252024c0170091 0x183408c40138026) (w 0x4662158402812b 0x1821a0c0f30715 0x80c0fd4351801a 0x516232814486ef)))) (q (q (q (w 0x6141f7813714e5 0x2ca209bc47110a2 0x6da0c2c6b50526 0x22b445d88af082a) (w 0xe262958763002e 0x187c1c4801705d1 0x206409b81850a72 0x6121c4c211028a)) (q (w 0x187c35f41858422 0x206412c821d030a 0x17c108814507b2 0x516004833d02ce) (w 0x61645c83c50fc1 0x13c12f846506ad 0x84419e81450416 0x5160b3800900be))) (q (q (w 0x8d412cc57f1741 0x22e445a88bd0fc2 0x8721abc01704bf 0x1221c5c35707a2) (w 0x1d8c4f089d1149e 0x1ffc45782e9165a 0x22d445d8841117a 0x5c45b88ad114e)) (q (w 0x150c031829d1362 0x142c35882ae8093 0x293c1e58a7b0bfe 0x14d45468a13148a) (w 0x2c432042af916a 0x1a344ef8a4d092a 0x1c242d9857d0f12 0xebc22385d30836))))) (q (q (q (q (w 0x13c41ef88ab079a 0x1084215843509e6 0x1edc295852f09f2 0x1f8429a82af0ec6) (w 0x22ec45888bd103e 0x22dc45688a7116a 0x5c2a18063031a 0xc441c583390092)) (q (w 0x5944d88145061a 0x17c004816102ce 0x514188830d043a 0x2a5c1ab40638012) (w 0x2402f8211009e 0x162c2c68bc08163 0x2e840ab81f30bae 0x1ffc53982350e6e))) (q (q (w 0x210445888bd0fc2 0x22dc45c88a71176 0x16410e4145802e 0xb3419b814500b3) (w 0x2c403182bd05a6 0x5944d881670012 0x4d44448b4880c7 0x97c55c8aa9115e)) (q (w 0x22b445488bb103e 0x59c0b08117002e 0x18c0a581651362 0x26c40b381448163) (w 0xb3416982bd02ca 0x82c10e41178162 0x2c416982cd022e 0x4b45c840b18012)))) (q (q (q (w 0x5940b0818b0092 0x2c402780630296 0x126108805f0012 0x4dc18683890735) (w 0x5944d8816702c2 0xf64108805f009e 0x13e02480090162 0x27a435b85ed0cc9)) (q (w 0x284c1bc41178326 0xfc09ac3cb1156 0x22a43f08843022e 0x206410e830d002e) (w 0x59c027812f025a 0x17c03181651362 0x12400480b107b2 0xb3419b8058807f))) (q (q (w 0x24058803f05a6 0x22bc0a58a7a807f 0x18ec1318453056e 0x1d8c5228a4f0c7a) (w 0x1f8445a899f0a6a 0x22dc45688b91176 0x12cc5a286af002e 0x265404881c70caa)) (q (w 0xb5c0c583d106aa 0xd42024c03b02ce 0x84a027c195006a 0x22ac03a84030b62) (w 0x1a7c33984d506fa 0x15f43808a130d32 0x10dc24f876f0ec6 0x22e43f08185133e)))))))) (q (q (q (q (q (q (q (w 0x5940b38017116e 0xd540cb803b0a86 0x13c188833d0462 0x84402f804904fa) (w 0x2401f82d71472 0x12400b84a48093 0x11941cd404982ca 0x12cc21c404f861a)) (q (w 0x2a5c0f2809106f6 0x8440b3804f0092 0xfc01d82d700be 0x26c41ab403f8012) (w 0x1660b381650093 0x125403a8a4b0805 0x22b43f081b71156 0x1d8c4f08a13002e))) (q (q (w 0xdec069814b0a5e 0x1640d2883b0572 0x26c402f816702c2 0x59c1ab406382ca) (w 0xe41b583ac8123 0x4bc231857d080a 0x18424f80750006 0x1f8445c81b71156)) (q (w 0x110447488b31152 0xdec29787631426 0x18c02c883b002e 0xfc02f816702c2) (w 0x5944d884d70012 0x1cdc5418abc8073 0x1f843ff88bd1172 0x25844d88017115a)))) (q (q (q (w 0x20ec1bd852f0ece 0xe415e83370092 0x26c4004805f02ce 0x4d43f0403982ca) (w 0x59c40c8ab3002e 0xe40b289b100be 0x2a5c4e083568073 0x5940b389b10072)) (q (w 0x16ec29f403980be 0xc6c1c98209034e 0xe416b840d0cce 0x2401f86bf02ca) (w 0x2c0c15f403980be 0x9dc00580c1018a 0x244554805b007f 0x13c248801301ee))) (q (q (w 0x17c004803902ce 0x274c1bf40498422 0x1665c384ff05e6 0x2aa401f89b50575) (w 0x12cc25784ab005a 0x124400980f70092 0x2401c8167009e 0x6da016c21100be)) (q (w 0x20ec233803f802e 0x58407b8091084a 0xb435f816502ce 0x126004803900be) (w 0x124030c0170785 0x20c588404982ca 0x984588406388ce 0x1641e14075977a))))) (q (q (q (q (w 0x1d4223835716ee 0x2a5c35f802d00c6 0x3dc02f804903ca 0x5940b381610072) (w 0xadc22d835a805b 0xcdc1d3841e8093 0x7e00f804905a6 0xe6c15b861f1769)) (q (w 0x6bc00f82cd061a 0xfa00fc6bf1566 0x2acc1cf846700c2 0x58429f801f15e2) (w 0xb44e0816502ce 0x17c004803901ee 0x17c01688190422 0xafc54c84b0803f))) (q (q (w 0x2c06080c51352 0x12440098277000a 0x13c07b82d7056e 0x11b2009c1670076) (w 0xae400986bf081a 0x59400f82d70076 0x3dc004805f0422 0xd2c32540138072)) (q (w 0xb625e88ac803f 0xe64578501103d 0x3400881790279 0x7c201fc195000e) (w 0x175429a8197174e 0x21ec027c0650cae 0x21fc441887d110a 0x182c0e940599102)))) (q (q (q (w 0x9643f0405f8356 0x18600b88b9116a 0x184031c4b91159 0xbfc0144065802e) (w 0x207a03ac1ab0c16 0x20e00b88bf0cba 0x2460098b330431 0x5ac346826d103d)) (q (w 0x22e445a80690afe 0x22aa058c8bd117e 0x17545ae8117938e 0x5c45b88b9117e) (w 0x22e445a802d0afe 0x8642058017117a 0x86450d81650026 0x22f209ac0910026))) (q (q (w 0xa4415a41379732 0x25c3cc826312b6 0x195c29a85d50c32 0x21ec440887d0afe) (w 0x4c43f8883110a 0x16204bc2310676 0x4c017805980fa 0x7203ec135012e)) (q (w 0x4c02c41458026 0x91410e4059812e 0x2b9c5a44097847e 0x25c09a826f01ee) (w 0x55c07b82b682af 0x22d202cc13500b2 0x22ec45c88b7009e 0x22fa027c2fb002e)))))) (q (q (q (q (q (w 0x13c1ed4157802e 0x13e02c833d02ae 0x16f40dd804b063d 0x1b4c2ac85b30b6a) (w 0x1efc13f895b148a 0x7cc0808a5b0f6e 0x15fc2ea85350f9a 0x22dc45a8a730cae)) (q (w 0x22fc45d88b91162 0xaf403e8211002e 0xf6c02782d3059a 0x13e00982188097) (w 0xf0c3068b5d1155 0xae407c8ab100aa 0x166454819f056a 0x5c3ff84c70105))) (q (q (w 0x1954089803880fb 0x1f2041c6a70d56 0xbec02c8a73061e 0x17542bf8097067a) (w 0x13c00b88bf116e 0x9c402d4059826a 0x16609a804b00b2 0x1f4428484370da9)) (q (w 0xbec40f80830fc2 0x25c19e816902da 0x17540278059059e 0x4d400b88bf116e) (w 0x22d2025c04b0a7e 0x12e0258059802e 0x12c03ec0171171 0xaf41e180b08097)))) (q (q (q (w 0xf6c00b804b05aa 0x12c205804e8097 0x20e0c583708097 0x25e187823f0679) (w 0x13a058c2d307a1 0x12e02581019436 0xa616982450051 0x20a025c0910095)) (q (w 0x1e5c326413585a6 0x10fc35a806d0aa2 0x5c03288bc82af 0x8e407f86c880cb) (w 0x22d43ff87e1046e 0x22f445c88b11082 0x59400b808500ca 0x844197829d02ce))) (q (q (w 0x110c1144065809e 0x18e03188bc810b 0x3fe118824b00c1 0xaf45808429022d) (w 0x22f445a8a7300a6 0xb5402941178ffe 0x3fc1818a73022e 0x4d40258017117a)) (q (w 0x2a4208bc07d009e 0x1acc32588af09f2 0x1d8c32a89d10226 0x2d7429786f90ba6) (w 0x22dc455857f0852 0x14fc00b88bd116a 0x102c08b86bf0c1a 0x1f40258065009e))))) (q (q (q (q (w 0x65c58786408227 0x12ac15c8263088e 0x15fc07582d5006e 0x22d445b87ff0a6a) (w 0x12cc26380171176 0x13c032840b0226 0x14c53940eb87b6 0x1ffc16a816908ba)) (q (w 0x12c25984c7002e 0x14fc075834f07b6 0x12c02780650816 0x404048807d0226) (w 0x1960cf80548097 0x9aa075c2730365 0x8ec030407980f2 0xba2030c1630fc2))) (q (q (w 0x7bc503825b024e 0x90402e817b0682 0x25940cb822d045e 0x183404a86a306d6) (w 0x1fc21084291156 0xb1403481371602 0x22d42bf88a90ffe 0x22942b78061002e)) (q (w 0x130a030c04b002e 0x105c0b187e10476 0x12cc1e18063018e 0x15bc4528061002e) (w 0x5c45c80170096 0x4b44c38a0080c3 0x256230864e80d3 0x1e2080c0811351)))) (q (q (q (w 0x1841ed40798c0e 0xd7c23f805680c3 0x19202bcb1108e6 0x67c11440658492) (w 0x29a089c6010492 0x1234321411782a2 0x5ae13988e90c9e 0x184599804b0add)) (q (w 0x1244097806882db 0x30e06080c280d3 0x2520c2c7cb0a25 0x11ac32940958cda) (w 0xd1c254418d84e6 0x38c17741a58696 0x5e40be83b50576 0x29aa0bec1870306))) (q (q (w 0xc1c54a40ef81de 0x4140658a808307 0x8c25741058206 0x26a4257838f004e) (w 0x57c3f0402381ee 0xd741af8512830f 0x14f41fb81848367 0xfdc27d41858eae)) (q (w 0x11ac13a41b787e2 0x1c5c1b5849a8377 0x291436982230b66 0x10a43e387cf1426) (w 0x7961dd8a950baa 0x2d3a0f8c2171589 0x286c10c41f3939e 0x50e0a189a88417))))))) (q (q (q (q (q (q (w 0xb5c15c83fb056d 0x3a61c180e88427 0x3dc09883e1095d 0x93c11640238046) (w 0xfdc57885148263 0x2e3211ac7570a7a 0x3e459f425986ba 0x1afc2b284ae81f3)) (q (w 0xa54072425b81ee 0x2542b08baf095e 0x27f412d867b141a 0x3bc3338adf0d2e) (w 0x8c33d864c812b 0x199c07780950a7e 0x6ec325402393fa 0x286c35f853f132e))) (q (q (w 0x96411a81b6812b 0x3be4dd851101cb 0xb5c29f843307e5 0xec21e80951436) (w 0x149420540958cce 0x6ee2928b32836f 0x22dc10c83850fc1 0x1cc05a425b9156)) (q (w 0x100c27089ff008a 0x14b43b18a1313a2 0x1ea05ac3bb0856 0x57c12d407b835a) (w 0x6ec28b801709f2 0xe1a0d6c017115e 0xa9a0ddc60b0342 0x17541d9425b8c16)))) (q (q (q (w 0x22fc45288b90432 0xf1a12fc8ab116e 0x13e412f42338466 0x9860d68017037a) (w 0x982135c57d16b1 0xbb2130c51702c2 0x2d40ef416982d2 0x210409984f90286)) (q (w 0x97c4d0818d114e 0x22ac45b84f9114a 0x98400b853f02c2 0x5c4578517035a) (w 0x50c043816c831b 0x145c0c2804d0a4a 0x50e28b8161031a 0x2412841ad8ade))) (q (q (w 0x50e0a18219035a 0x6b624084871699 0x77e1b283670a25 0x97e28b81610099) (w 0x144c5a8848d03e1 0x15ba0d9c1df0366 0x63429281df8816 0x51e0a38a0884c3)) (q (w 0x173410981e701e1 0x6cc1fb83ed0b92 0x2410c8607028e 0x61412f826105ae) (w 0x260c685170286 0x50e4438a1b0fa9 0x136c00280e11621 0x200a070cb4d1586))))) (q (q (q (q (w 0x2ccc0b288b90786 0x13844e887d50ec6 0x14fc0d680e1088e 0x22dc1dd84f90286) (w 0x221c02688ab115e 0x5842928259002e 0x2543ea40e1809a 0x13407085250012)) (q (w 0x22e204ac017110e 0x164c2e9896904d6 0x22ac27c87570702 0x2400b88b30a1e) (w 0xf1c0b3846e81c3 0x39445c857f1172 0x6b420585150432 0x22f445588b309f2))) (q (q (w 0x2411a88b504b2 0x13404a8525002e 0x4e20a1c04d02c2 0x1b04375811f0196) (w 0x253c0cc87910f26 0xf1c5ae855903f2 0x6e4171808d0afa 0x10ec373895b17ae)) (q (w 0xf743b7876305f6 0x2d442948baf0ffe 0x7c4259848709a2 0x1a8427c8259103e) (w 0x22c445788411166 0x22d42998667114e 0x32e01d88b90852 0x2b7419482df02ad)))) (q (q (q (w 0x134065850f0626 0x50c33385e70612 0x22ac44380950b56 0x25600480171166) (w 0xc9a065c57f0465 0x1b40ff4139839e 0x50e599856e80db 0x121c1b584470721)) (q (w 0x2744567895109c2 0x22e45a787631426 0x22ac1dd84f90286 0x22bc04a82590a4a) (w 0x2de20a3c017116e 0x82c45a41578852 0x1ffc1628b01064a 0x22e42148157099e))) (q (q (w 0x149445288bd0286 0x51c28788b70776 0x13e445988af1156 0x22e20a1c009002e) (w 0x6b428a80e50196 0x86412c8235116a 0x50c00484f90816 0x229445e88ab1166)) (q (w 0x15fc09b40cb802e 0x3bc3ff88b9058a 0x22d407c80e90966 0x144428780e102da) (w 0x25400484f90196 0x22f445288b30286 0x12a065c525002e 0x32e04a80cb0a4a)))))) (q (q (q (q (q (w 0x5c4528a1b1349 0x2c24259802281c3 0x38429f864b088e 0xeec33384f904b2) (w 0x32c45588af116e 0x2832011c0170012 0x165c2a2853f055a 0x143c5a889fd0d2e)) (q (w 0x199c04a80230a22 0x5c45980090196 0x8e29281df0a4a 0x10cc07880d10a7d) (w 0x29cc1f98029048a 0x4c18683110432 0x10245a883f70d76 0x22cc01182d70076))) (q (q (w 0x2404a80cb0cce 0x2600b88a9002e 0x6d200fc34d003d 0x19e434d4023804a) (w 0x78c2a1402585a2 0x90403d8229027a 0x150c2bd40298c16 0x25630085f880f7)) (q (w 0x8b2065c47913f5 0x20404a40d1810e 0x3a6005822481cb 0x1382077c42908e9) (w 0x15ea078c74d0eb2 0x28444fe40f98356 0x5c45241378866 0x51e03780948287)))) (q (q (q (w 0x1e006800701bd 0x3600381e30129 0xff204ac45909cd 0x522028c05100ba) (w 0xc74457405d87a6 0xa1451d40df9176 0x1a7a0a4c6bd03a6 0x78c1ca415789da)) (q (w 0x1af407d822c830b 0x276169809c81f7 0x6362ca85fd0c61 0x10720ccc2950545) (w 0x9c1c641ad85be 0x8ac01182288367 0x6d60aa822a8047 0x6ca0e9c5190831))) (q (q (w 0x6341168575073a 0x63630085950342 0x6ce1ec81651491 0x77e21384230e49) (w 0x12ec29789eb1745 0x7e657b825483e3 0x18635e860b00c1 0x7fe3058bc31459)) (q (w 0x3c656c845301e1 0x7c2105c0c109ed 0x22bc3ff88bb01b6 0x84e1d485a483e3) (w 0x8961e781e70345 0x14b204fc09f0229 0x90c3cb4233970a 0x9061928142846b))))) (q (q (q (q (w 0x902121c399081e 0x129c2bd425f8026 0x230a130c6bd027a 0x25c2135ca3905ba) (w 0x14c15e82d50786 0xdc031426d802e 0x5c0df80ff0786 0xc0c5048293006f)) (q (w 0x5c1368a73052e 0x13e435a8655013a 0x26340f7426d8d72 0xb4c02a82290506) (w 0x9d635e8245033e 0x1af45f98335077d 0xc4413a821e84ff 0x7c141421f84da))) (q (q (w 0x9140cf82d30106 0xc44356830d04fe 0x1ed40fb426d8aa2 0x92c16a83f9002a) (w 0x2fcc1df8231049a 0xdec11940158d7a 0x8ce166844c83ef 0xd341a483590301)) (q (w 0x2a41da41818d7a 0xfdc17a80368153 0x541668a090606 0x9b42a885d3013a) (w 0x8940fb4037843e 0x9c417a84a109f2 0x8c401b85f5040e 0x8540c080a90356)))) (q (q (q (w 0x92c11981a91412 0x27400a82cd0606 0x87c13685510ba6 0x541668a0900fa) (w 0x9b404e85d30aa2 0x80c0da4015843e 0x1af410f8015047e 0x8f4141401587b6)) (q (w 0x9140cf82d30106 0x5da04ec21d006f 0x18ec05780d90386 0x2afc343830b1616) (w 0x195c0e084531746 0x25843b18a4f13c2 0x2a627e852b0ece 0x2a445d8271040d))) (q (q (w 0x22b440f87ff0086 0x58401a81650066 0x9ec0c980370a4a 0x22a41ed809d059a) (w 0x86400a8017117e 0xdc0b283c2806f 0x14940314037802e 0x2a629288ac813b)) (q (w 0x1af419e815514fd 0x78c1a240af847e 0x3ec11581ab0556 0x8fc0c8818f0d7a) (w 0xaf455f88bb02aa 0x2a40b287ff015e 0x274295876712c2 0x541ed88bf09fa))))))))) (q (q (q (q (q (q (q (q (w 0x5600b8219006e 0x22ba01bc2d7015d 0x5c10880150a42 0x18a01bc037013b) (w 0x5c07f88af0a3a 0xfcc1cd83db002a 0x2cf41788293051e 0x561668211056e)) (q (w 0x22e445581ed1159 0x54c00a40a9802e 0xb5c13583be802b 0xae200ac015006e) (w 0x540cf8a3702b2 0x1af4292809d05ae 0x71c09c8354802b 0x27600a804e806f))) (q (q (w 0xa82057c42d0809 0x44207dc2d10cd6 0x182c09e80031786 0x36c24b40ff8356) (w 0x5840cd41118976 0x5c51288aa8273 0x56600b832b10d2 0x5c10c825f110d)) (q (w 0x22e20acca2502b2 0x56445541778bc2 0x67c0424159802e 0x2e4067418197e6) (w 0xc345d4829b0916 0x19d421e40b98cea 0x75c1d484ec819f 0x64e13882e5035a)))) (q (q (q (w 0x1920cdc55106ed 0x149403440658c02 0x3e00780e880d3 0x562072c1e101c9) (w 0x196c0ac40e9982a 0x4360868158835b 0x182010c02102b1 0x6945a640618c02)) (q (w 0x6960d283a0836b 0x5620e0c9330fa5 0x146c0ac41c38f56 0x7b60f6815883ef) (w 0x32003c195000d 0x9240c6400d8bf6 0x2e616f80b8831b 0xcc20b6c68102d9))) (q (q (w 0x13f40f2419585a2 0x81e2cc853e83cb 0xda025c09d0095 0xde0c5804b05ae) (w 0xb5c2cc808d0161 0x22415a40b18096 0xb5c3408bb30132 0x2c401b40898096)) (q (w 0xea409b84d4806f 0x23427782b90216 0x4d40cf853f13fa 0x14c20580890162) (w 0x12c16b86811766 0x120c305807a8133 0x62c5d4819504e2 0xae40eb815907fe))))) (q (q (q (q (w 0x7a03dc04b05ae 0x22da04cc0990cce 0x14c13e40b18276 0xc9c01b81950112) (w 0x20a085c04b05ae 0x274044804f0132 0xb5c5a283030622 0x1ec04440998096)) (q (w 0x14c0d580150816 0x42c01b804b05ae 0x51401bc04f0132 0x13c00a840a809f) (w 0x94109869880f7 0xb5c24781350526 0x13c00a8a1b006e 0x2d1204cc04b03ae))) (q (q (w 0x1ec5f2810b9092 0xb5c3408bb300d6 0x5450d80990326 0x12a035c04b009e) (w 0x8fc3c3407b8216 0x42c0a8807a8217 0x64c035840b076a 0x75c15c80bd0132)) (q (w 0x5450d804b05ae 0xb5c140406b809e 0x10a450e407b8096 0x1c8439888430e56) (w 0x22404b807b11ea 0x12c16b81590326 0x1ac0d4819f006e 0x13c00a8a1b0a7e)))) (q (q (q (w 0x265414c89cc80f7 0x5450d807b0642 0xb5c01b806b009e 0x13c00a840b0096) (w 0x2c44260899480d7 0xffc07b82b70572 0xc02582d702b2 0x7e445a404b80d6)) (q (w 0x22bc45684a5116e 0xdec00e80170816 0x58433081650026 0xffc01b809d0096) (w 0x1294054407b82b2 0x5940698017116a 0xdc009801d1406 0x1ac097815907fe))) (q (q (w 0x59c03d85210096 0x13c00a8a1a8027 0x27404840138026 0x38c25240138026) (w 0x1ffc16288bc802b 0xde0e384b4803b 0x1af434181e1045d 0x69c10687968097)) (q (w 0xcf2027ca0d05ee 0x2c02035c6b9133a 0x8340d3407b858a 0xb04180408985ee) (w 0x207c18388be8123 0x92411a409985fa 0x190413189e6813b 0x2a631a85330942)))))) (q (q (q (q (q (w 0x1aea085c9c517b1 0x45209ac5e91482 0x27ac59a41378756 0x2f413c413b9632) (w 0x64e32a82a0828b 0x1b40d3c66715bd 0x75e00b87e0838f 0x69c10b829500d9)) (q (w 0x22d2036c2f713fa 0x301a0d3c8b70a6a 0x224036420d8c06 0x114c22c828880db) (w 0x27fc270801b008a 0x284c4e882690802 0x140ba42138776 0xc4be805482eb))) (q (q (w 0x8c10081ef065a 0x1804504824d0996 0x132423081b48047 0x3e20dac52506be) (w 0x2aa409e40f98c16 0x22e2100c60b0356 0x1aa415e801d0326 0x1c6c3e383330306)) (q (w 0xe4083878f148a 0x28b40ec88b7103e 0x15404080990462 0x137407980e302fe) (w 0x182c2998159002e 0x1a840d585430b82 0x302c0f288b88307 0x9c445b8099088a)))) (q (q (q (w 0x2cf44f3802f0392 0x13742a185c10306 0x50c3508159002e 0x6ac305854d069a) (w 0x60c29e88ba8307 0x60e2b7804d002e 0xcfc0fd827113cd 0x3fc5ab81ff0056)) (q (w 0x182c0ac83ff027a 0x4fc2a780f90356 0x79601781e88327 0x279c10ac28d085d) (w 0x9c015833f045a 0x79409e8b5703fe 0x6ac07c813f0a9e 0x1340c1856f0c16))) (q (q (w 0x802013c15907fe 0xae0ac83ff03ca 0xffc2bd8b570279 0xac2b740f982b2) (w 0x8a209fc0270c6a 0x2afc11888bd04ce 0x293c38d87b70666 0x1ffc22980a90f62)) (q (w 0xaf400b8099058e 0x150c29d885d018e 0x14ec5e886a10c6a 0x180c2b781ab03ca) (w 0x50c09f834d0a86 0x9e02680270c6a 0x1a0a09fc5430055 0x1f820c1c17f010e))))) (q (q (q (q (w 0x77c03988b90262 0x1b941ba8401080e 0x1d2c4ff812507ce 0x112422a878d0e82) (w 0x28b40ec86d9020e 0x14cc0c180430102 0x4fc1dd85c10326 0x6ac3058159116e)) (q (w 0x5c45388b11082 0x64a021c1e5058e 0x36424c40738a7a 0x138c1de83e706ea) (w 0x1ebc3a9874b09c2 0x21740bf80a90156 0x22ec0158aa908a6 0x2f4406387ff00e6))) (q (q (w 0x229c16380430a76 0x6ac0f282ff1082 0x4cc0ac80170c16 0x3641de83e68057) (w 0x1c8c5848b0b01aa 0xac2b7404388a6 0x9e27e804d004e 0xcc15d80370429)) (q (w 0x22dc303822f045a 0x57c3f084fd016a 0x229c420813302b2 0x21c0d488a91166) (w 0x5c094884301e6 0x854116402b824e 0x67401982bb045e 0x6a4079815b0d7a)))) (q (q (q (w 0xde45488b31086 0x17043ba81970609 0x36445d895b0d9a 0x27b40218763077a) (w 0x10ac252852d1626 0x57c3f084fd016a 0xdc055815d0ffe 0x5644d482c706e6)) (q (w 0x5c45388410266 0x10ac08540378056 0xb84163815909fa 0x1bc03f80870fc2) (w 0x22d40ac83ff006e 0x50c4d08017004e 0x68c4ad83ea806f 0x1d8c1d7853b03ce))) (q (q (w 0x2d42958b13116e 0x5743f084a50856 0x229c420813302be 0x40427e82c706e6) (w 0x22d44d0802b006e 0x9c0a18159002e 0x6b45378ba48057 0x10e0f987d0806f)) (q (w 0x7432886550da1 0x9c4223802d117a 0x1c01b80df135e 0xb1c03280e506e6) (w 0x52c0a98151022e 0x137406980f701c6 0x22a445989a102b2 0xb0a01bc601002e))))))) (q (q (q (q (q (q (w 0x32403140ab84e2 0x22ec0d880f10afa 0x40416383730156 0x2ae00583bb09ba) (w 0x2ac007824f02e5 0x20403280e5000e 0x26840ac83ff0006 0x18042d580171166)) (q (w 0x1aac2108a88801f 0x26143e382550ab6 0xdcc3ae89d10e7e 0x15a445d40ab82b2) (w 0x2ac270844708a6 0x6a41708843058e 0x22d41ff8683032e 0x14fc0ac83bb002e))) (q (q (w 0x332055c6010b56 0x27bc45d86a904e6 0x6b439d844708a6 0x210c1638373080e) (w 0x2ac037808705c2 0x22d41ff8037001e 0x137400b80391342 0x50c01586a10132)) (q (w 0x16ac29f81590776 0x47445c400f804e 0x5c01c8159001e 0xac350809909ba) (w 0x10c0ac400f8286 0x160c14382ca806f 0x2f7407e83330afe 0x5643f0816f0476)))) (q (q (q (w 0x22c442081430646 0x32c2704043802e 0xf1c1d785810b06 0x1e40f382310b9a) (w 0x22f416880350066 0x29cc3ff827b00f6 0x1fc0c281630746 0x1c6c4e886d30086)) (q (w 0x10a43b787630ed2 0x1aa42e985dd169e 0x22d40ac80370d56 0x229c42089a1004e) (w 0x137401c88a91166 0x50c01586a10132 0x5c00788b70c0e 0x157437688ba806b))) (q (q (w 0x27844ad8ad90926 0x9bc1b9852b0ec6 0xb8442182c7094a 0x29cc0f381970352) (w 0x48409881630746 0x5641ff807f030a 0xde3038017116a 0x1a64163857d07c5)) (q (w 0x10e063815913e2 0x22ec0aa82710019 0x10c45e865702da 0xae40cb819f0352) (w 0x22a445988b50516 0x38c0638655002e 0x10ac296876312b6 0x195401b87e102de))))) (q (q (q (q (w 0x50c4d0802702b2 0x22dc26e802b0072 0x5c01a88b9001e 0x58c61287e0801b) (w 0xb1c25d83c8804f 0x9c3ff86bf0a4a 0x3435487d1139e 0x56400788b70c0e)) (q (w 0x137400b8039103e 0x50c01586a10132 0x3e0f18a72801b 0x862006c00d0add) (w 0xae009802784a2 0x3c5074035801a 0x1a9410685d30342 0x44432a829306d6))) (q (q (w 0x27844f78aeb0ca6 0x16fc3b18765088e 0x5c25d80db0a56 0x5943ff400f8a7a) (w 0x221c0078017006f 0xd40068013002e 0x36c2df400f89fa 0x114c01b80438976)) (q (w 0x4c00b88871176 0x22d400784fd001a 0x6dc01a400f802e 0x3c54e82c6806f) (w 0x56a007c0350c0e 0x1e629280f50272 0x1ffc25280db13d9 0x1f842158165002e)))) (q (q (q (w 0x5c44384fd02ce 0x4c01b82c706e6 0x3e0ac800f001a 0x59c0fc842b03ad) (w 0x2dd445c8591116a 0x3c45b81590afa 0x129427e800d058e 0xde0178017018e)) (q (w 0x59c1018147021d 0x5641ff86010c5a 0x2bea03dc23f0026 0x22d4522860b0b9e) (w 0x14a40fc836b0ec6 0x1ec45c842913da 0x36c27e84a5006e 0xb7c16387ff0082))) (q (q (w 0xd4171802f018e 0x22dc1dd8013110e 0x340ac8017001e 0xbec58a8418806f) (w 0xe40b3833d03ae 0xd426e8097047e 0x22dc2ea8037001a 0x39a03dc017001e)) (q (w 0x25e0098041144e 0x75a04cc1990679 0x8c41258a9f03a6 0x22dc0ac84290132) (w 0xdc03d8097001e 0x5c00686a1006a 0x5c26e81610072 0x1044504407b801a)))))) (q (q (q (q (q (w 0x1ec45c824d0c02 0x3c01a80170d42 0x8a03dc037001a 0x2d62011c0130b22) (w 0x22e42ea81610072 0xdc03d857d0046 0x34350815909ba 0x3c45b88a9006a)) (q (w 0xf0c32e4023802e 0x5840b282fb103e 0x3401bc017067a 0x3c45b85d50046) (w 0xe420c407b802e 0x2a7c3d189cf02c2 0x8c412587e1085a 0xd400684dd00f6))) (q (q (w 0x56400b800f116e 0xb042be802080f7 0x174c3ff862d0043 0x59c01b81650fc2) (w 0x1ec45c824d0c02 0x340098887006a 0xde00b8023117a 0xe43f089cf1849)) (q (w 0x1a340b081670f82 0x9343008c0f0afa 0x26a03dc2bd0d42 0x8dc11c8093008a) (w 0x1064074810f0cba 0x207c01c87e1078a 0x8441ff816102ce 0x22dc2ea88b11082)))) (q (q (q (w 0x724176827b0d2a 0x22e40fb88b50c16 0x13740ac8a4900f6 0x1ffc06d802d057a) (w 0x22f401782c7110e 0x31c01a800f002e 0xdc011800d0026 0xef408f8be2801b)) (q (w 0x1494163400f82b2 0x34c06d815b0047 0x41423d8102806b 0xe61a082ba806f) (w 0x70a022c0171175 0x12e424b407b81b6 0x13e44ea409386e6 0x25e27b84f1075e))) (q (q (w 0x2660c481cd0109 0x2cf204dc28d13cd 0x6ac0b640ab81c6 0x22c09e40b58352) (w 0x32600981428117 0x6fc03a82710139 0x32e58f8044813b 0x3360468207178d)) (q (w 0x63c0c4816907b1 0x11206ac03b0026 0x2d441b440d9937e 0x182c16440df9472) (w 0x3c6290840a81d3 0x3d603f852102b5 0x22fa080c5211665 0x5c5f7800d801a))))) (q (q (q (q (w 0x41e35e896a820b 0x112085c63504ed 0x19bc022410f84e2 0x45e32580448223) (w 0x11208ec64f0089 0x18d42a1411f8a7a 0x49632280448243 0x11ca093c6490089)) (q (w 0x199c02241298c6a 0x4e647480448267 0x1120a3c6351551 0x18d45b3414b965e) (w 0x57631a897882a3 0x1120afca0d0089 0xc40224163932e 0x5a635d80448063))) (q (q (w 0x112046c08d0089 0x26bc02241418282 0x6164fe804482ff 0x1220c9c34f0089) (w 0x18d40d740498c6a 0x67610480448333 0x1120d1c46d0089 0x18d41e841ad83ba)) (q (w 0x20e31a8082835f 0x1120b5c16b0089 0x18d402b40eb81d6 0x30e061804480af) (w 0x112004c0090089 0x18d418c41b1862e 0x74e5e38044836f 0x11200fc01f0089)))) (q (q (q (w 0x18d401441d7943e 0x76631a81f08053 0x11207dc0fb0089 0x18d40a240898112) (w 0x4d609a8044828b 0x1120e3c1c70089 0x1cc022404f809e 0x4fe31a813e80e7)) (q (w 0x1120bac63502e9 0x6d4022406d80da 0x7762e08044836b 0x11204ec09d0089) (w 0x5541174045819a 0x3360d586bd03c6 0x8840cd862f02ad 0x66e0d582ab04de))) (q (q (w 0x6ac0cd812302ad 0xf405180a5013e 0x2ec08a80050396 0xf605f80bd0556) (w 0x42c01e80bb026d 0xf616e84850d3e 0xb4406082eb0021 0x2c15c82bb05b6)) (q (w 0x21c03c400b81da 0x1e619181428023 0x27e41f85250939 0xf5c5028a0302f1) (w 0x182c12e40a38a4a 0x5c00688ae814b 0x3ec29f817e801b 0x3062148b128177)))))))) (q (q (q (q (q (q (w 0x56445b86691171 0x1fc11640ed802e 0x3ee0d0860b048e 0x42e03c829d0365) (w 0x28fc2ce89570c65 0x5a4286801f040a 0x64408580890266 0x66403c401f8bde)) (q (w 0x35403c401f803e 0x42e1ac851481ab 0x42c12c81c113f1 0x62435c86b5091a) (w 0xc44129803b0bde 0x25200fc0d5003e 0x11e459a40958236 0x3564f08429038a))) (q (q (w 0x32c06180bd0281 0x298c35340bd8296 0x1b4c38b85d50afa 0x30e3b289ef0ed2) (w 0x1761b0854f00b9 0x221c3ff84530085 0x148400b8bef05d2 0x5842928013058e)) (q (w 0x31c3ff404382ca 0xa140f181208197 0x42e35e822d0452 0x32a08ac1ab17e6) (w 0x2ac02640cb802e 0x3f402180cb017e 0x4f40f38120817f 0x172065c2ff16b6)))) (q (q (q (w 0x42c0fd405d8a9a 0x90c0d58107004a 0x1af402e89b116d6 0x1af402e8114804b) (w 0x1541468038822b 0x1af40d58075020e 0x3417c88b88073 0xbfc085803917e6)) (q (w 0x17429081ab00ea 0x5c35e85250a4e 0x45417f80388217 0x149c29286bd0356) (w 0x32408589a48073 0x10141f2410b8c22 0x28ac054836b08a6 0xbfc0ea834100de))) (q (q (w 0x15411680390292 0x1af40d58075020e 0x293c4d285270a4a 0xdec29787631426) (w 0x41e06485270216 0x41c5b580390431 0x149401180250482 0x13402180bf0a4e)) (q (w 0x10c02640238086 0x1d416d8038804b 0x135c01280c9134a 0x8e05f85250046) (w 0x149c079885d04c1 0xa3406687968073 0x2f440e7803913ce 0x4fc0d5853b05fe))))) (q (q (q (q (w 0x1af4292852700ba 0x10c0a189a50046 0xfa011c043009a 0x17416d82d103ea) (w 0xcc00180ca8073 0xbfc02e800b0072 0x8bc29285270052 0x1fc35e80250356)) (q (w 0x29c04d40038046 0x17c09081e717a2 0x4c411780070006 0x1fc07d82ff0052) (w 0x1494293805d0356 0x269401280230d7a 0x1afc001c0250192 0x182c04580a4800f))) (q (q (w 0x1b2c0b882a88017 0x125405680710c72 0x27840818ae50232 0xdd4370870d1426) (w 0x2bf44ba876f0ec6 0x12fc21583af0a5e 0x210445381670fc2 0x5943ff82c101b6)) (q (w 0x564215852e8047 0x102a012c0170fc2 0x4bc42140298006 0xa410c4039825a) (w 0xfe0a3817c8053 0x22021c0171165 0x10c5a840098252 0x17602189ba809b)))) (q (q (q (w 0x60202fc0431365 0x10c0e3408b8086 0x13e021804e8137 0x2f204ec0430139) (w 0x5c45340438086 0x29e07b81ac814b 0x43c0c789e703d5 0x22d404888b8815b)) (q (w 0x56444387ff117a 0x81c04640bd802e 0x8445e408d833a 0x8600b803b0212) (w 0x2140fc81a100b1 0xb1c2528041116e 0x2a7400f830d0042 0xb9c0828bef05d2))) (q (q (w 0x5943ff88870c02 0x1f8421581611412 0x56400b824d02ce 0x53401c8022817f) (w 0x1642908029010a 0x36c5d1809317de 0x18041088159058e 0x221c00f87ff049a)) (q (w 0xec0b283c3117a 0x13cc5f74023802e 0x69c2d983af0776 0x6842e986b102e6) (w 0x214522862d029a 0x843b18099116e 0xc343f080250082 0xbc504816702c2)))))) (q (q (q (q (q (w 0x5641ff80230a4a 0x7c3ff824d0c02 0xec0b283c3110e 0x111c08e4021802e) (w 0x1044db82f10222 0x2fc54e82f9058e 0x5943ff86010042 0x7e00b8887003e)) (q (w 0xf0c00f89eb0049 0x5c0b3803b02ca 0x404006401f8026 0x7e0098027003e) (w 0x2c9a010c2450081 0x8e2e986ad15a6 0x8dc2ec81db03f9 0x99452b8037159a))) (q (q (w 0x18f405b829f054a 0x8c35986550c76 0x14344bd806b05f6 0x284c52786d307ba) (w 0x1da44e7804d0dc2 0x12cc58c876f0ec6 0x207c4588841110e 0x22e4214805902c2)) (q (w 0x1ffc0b387e102b2 0x1040dc81a7116e 0x2f458d8607019e 0x5c454801f02ca) (w 0xac0298013037a 0x7ba011c0a5005e 0x11a4107822700a2 0x1ab435781cd034a)))) (q (q (q (w 0x1a7c06f824501ce 0x33c020802315be 0x110405e8b1b0c0e 0x14c0de816702ca) (w 0x147400f815907fe 0x5c45480130056 0x2ad458d4023805e 0xa60a8836308be)) (q (w 0x22dc06181670049 0x2c6c34d86070966 0x7c00b88b902b2 0x7c05e4037805e) (w 0x574014403b8026 0x22a40de803b006e 0x59400b8023117e 0x1da2014c2fb0056))) (q (q (w 0x14245a7840b0162 0x584118837b103e 0xffc014833d02ce 0x7c45c851d02b2) (w 0x5c01188bf005e 0xe5c10940238056 0x2a5c076868d116e 0x2f41e182c10122)) (q (w 0x14944208887117a 0x1ffc1ff816706f6 0x1d9c4b0876302ca 0x2fbc0b08257169e) (w 0x8c00f88b902b2 0xa605280170026 0x96c486836f00b1 0x2e4026804107ba))))) (q (q (w 0x113c36081450952 0x2541b5815b088e 0x88c037801b09c2 0x4840b982690776) (w 0x2744014840b116e 0x3c5a787631426 0x59c0b2837b04ae 0x440b08053103e)) (q (w 0xbc0828bef0a4a 0x22e442088b11152 0x5641ff8017004e 0x294011801f0026) (w 0x23 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14794586003383372562438),(1,15503974515),(3,15973802099),(4,66801195282514881545879698),(5,614090803558139187329536147590),(6,2064602),(7,50033148010507),(8,14429986931),(9,1581239),(10,963870935705395258),(11,59),(14,1116976274834145337),(15,1974465),(16,7121262966551994556588),(18,23623499864),(19,1491118),(22,1117010365533331514),(23,1761465),(24,986407080079450226),(25,7158165463547801387146),(26,693632411631820823),(28,120406926213178),(30,5132066189152183310392660258373747),(31,614088082109832853527679025267),(32,100067639132328),(33,1017933926738870386),(34,76473745623131776531898482),(36,4665503919204690597957558313599091),(37,8634080625431852400782),(39,76473745587108476802629746),(41,1139516820946280621),(42,1071953480082833547),(43,4665503920111717103122904545017971),(44,1884262),(45,14429905074),(46,9335137998014409965762),(47,121510196502728),(48,1117024111509758086),(49,136353803870266),(50,1085468127255666827),(52,986406528176316550),(54,1139547609688113266),(57,8671010163817438371954),(58,1040432681274704047),(60,1572919),(61,3800425643785501204505),(62,1966192),(65,828762948495548531),(68,1139547609687761010),(69,71939720167554631633068204),(70,626472924144713527747822157938),(75,67103463608356793492299790),(77,9335174016363585175666),(78,8892371076209278574706),(79,968354193495605302),(80,896264710197477398),(81,7932888173449453944978),(82,67),(83,986406528176185458),(84,111834013960417611940257874),(85,1040432681274695833),(86,70730683667476109621117042),(87,12322933991431280402446),(90,999899734335611001),(93,9187564044872695849074),(94,1117024664419745944),(96,508955141706694726),(99,1515673),(103,9335174029561348759733),(104,1071953480082833543),(106,562165912425303196434465659302221768572962),(107,3800425643785433825297),(108,1139547609016713330),(112,15503966400),(114,132502896615563),(116,8634116654778761445545),(117,968375087236538482),(118,1080992559536996422),(119,508955141706661902),(120,15772377263),(122,986384535997563025),(124,71939609680763665587298470),(125,127005338443921),(127,69823804974949733793915053),(128,16175030447),(130,16913219766),(134,48383209381902),(135,100617462112370),(137,1085468127255675049),(139,134155586912370),(143,129208120270962),(144,15705333875),(146,134705409581170),(147,124808731189362),(152,8892402596457726746766),(153,139104933027954),(154,76473745641159920144719986),(156,101167351881842),(157,4169428079804328591439),(159,1053969318680060019),(161,1572928),(172,78),(175,1139547610090455154),(177,9003087574945777442930),(181,76171477216193176596013170),(182,1035949972367917177),(186,824254949143666803),(187,1139541013624127546),(189,873792345753075846),(193,71939720365710265786974346),(194,1139547609419415666),(195,10536566800),(198,72846304045474638944657577),(201,1139534962821079154),(202,76473745650164369345388712),(209,76473745650164369412382834),(211,1053968764360220730),(215,1040432681274646643),(216,9335174026808475754610),(218,9187514494833447780466),(219,1044962120431878259),(221,1121523314097250473),(223,1040432681274720431),(225,463919145969909782),(226,562165413741641321675455296180960576946210),(228,1071985366591201449),(233,1139547610090717298),(235,1139547610493419634),(236,65892065497157488997777463),(238,100616455217266),(244,1040449723772100783),(246,508963388647989270),(247,128654404575370),(251,36574175471422336863240214),(261,8191340772507713429651),(269,9799024774),(288,1572911),(300,121510666248348),(301,1121523315976298665),(325,12282380441),(331,139104060121269),(345,13577312602188029632529),(355,1753174),(372,119857237172282),(380,1139543209292456105),(384,4464621029225755246617),(394,116010692018355),(415,8781690634856899731625),(416,873798944500670602),(417,2028466291749516060052333485178886),(438,47834058006550),(445,131955220938833),(480,12175328519691929477130),(483,508963938672173104),(490,71939794188743398680805580),(500,126034501605920164077453324),(506,1071985915810127947),(517,15772401839),(523,7969961814929763066010),(536,1071958427885191337),(542,9335151511563211907253),(549,101167352037529),(578,1139547609419407541),(593,8781690634856765464745),(594,117657945448506),(669,129204361674891),(671,15705358563),(707,9335169526511208620205),(735,414379550068850710),(867,14647012050793696149510),(870,15089733908562725388294),(873,3481969),(907,13577366650333239771215),(922,16040878255),(927,3481935),(932,2028466291749516073564784185065478),(957,977398780709625990),(1028,792729753094504463),(1057,80273610948666),(1070,124806851911818),(1071,36573843430029008950460454),(1198,119311374590104),(1201,3088753),(1218,3481959),(1223,10257078785413855985670),(1234,1425473),(1244,139104596893867),(1248,16175161566),(1264,3383639),(1267,1040432131183337622),(1271,3416445),(1281,999895334879674507),(1293,15503966383),(1302,1040432130981970062),(1337,98967590600762),(1355,15772475614),(1358,1949911),(1381,14020088509751939129436),(1406,396364601333694486),(1416,69521425950599287017750662),(1420,193521630511183),(1438,1040432681274695830),(1451,109413756493959),(1458,1071983720075411561),(1465,103367400792108542938767439),(1499,132506588045534),(1512,873799495061913738),(1527,14631223386),(1541,8892204438074592379026)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1868427 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1ffc1bd84bb00f5 0x6e02c816502ce 0xb1c00f815907fe 0x1c0098017110e) (w 0x4c00880270c0e 0x9c11f8020800f 0x96c00d40218026 0xb1c00f815907fe)) (q (w 0x4c00b8887004e 0x7b450d80588037 0x76425d80db0a42 0x1f84063842d0ffe) (w 0x6c020816700a6 0x22e401382c702b2 0x4c00b8887003e 0x6e00880070242))) (q (q (w 0x62402980c705d9 0x3a402c40238026 0xb416080db03ee 0x8c02081650ffe) (w 0xb1c010801b117a 0x221c00f88b9004e 0x1c00980170022 0x8650d80268037)) (q (w 0x7dc02c80030026 0x1ffc01682c101b6 0x221c00f88b9058e 0x5c00888bd0026) (w 0x1c00d8165019e 0x2d9438b4007803e 0x182c54b88b70242 0x1da445a836b0da6)))) (q (q (q (w 0x129429781ed15fa 0x5641ff816706f6 0x22fc00f88b9004e 0x36c00381050a42) (w 0x221c00882c70ffe 0x1e0b28013002e 0x4600985210041 0x5c0b384a50049)) (q (w 0xdec25281c28037 0x5943ff80db02ce 0xffc29f8043058e 0x221c003801f02b2) (w 0x4c0828011116a 0x414290840b002e 0xc52008c013004e 0x1cd40b18117087a))) (q (q (w 0x2f435f81330816 0x22a4013801f1436 0x440b28007002e 0x47c1ea40118026) (w 0xfa42e985d7116e 0x1d241a183dd00ce 0x3c1b6805906ea 0x1d9406b8afd0b7e)) (q (w 0x12945f782e9006a 0x5540a782c70036 0x4435e85250a42 0x5843f0837b103e) (w 0x22e40ac83ff02ce 0x22c44208887003e 0x4c0b287ff000e 0x3e0708007802e))))) (q (q (q (q (w 0x7740c180810095 0x6ac007800300e6 0x5641ff860b01fe 0x5c4438143134a) (w 0xbba008c00700f2 0x4e15d80c7051a 0x14ac215818705d1 0x2dcc4f087630a5e)) (q (w 0x5c45a815909ba 0x15744e081a68037 0x1f8403f8131032e 0x26143b1852f0856) (w 0x22d40ac875113c2 0x26943008521002e 0xe200fc0070286 0x1fc09880f50352))) (q (q (w 0x180403c8017110e 0x860038143134a 0x4ac36f898f02dd 0x1bc00c815b0002) (w 0x843f0810d00e2 0x124c24b845701a6 0xdcc4208079003e 0x14840ac8017116a)) (q (w 0x5c45780a5000e 0x1a344b182b2803f 0x5c45e801d0afe 0x86003814302b2) (w 0x37404780fd02dd 0x1b6c36f812b00ee 0x11c363800102b6 0x115c03780d30032)))) (q (q (q (w 0x4ec07781ed0182 0x22bc290801f00fa 0x9040ac83730036 0x22d4420800700f2) (w 0x28a000c0a5002e 0xae404f8057025e 0x14940ba804904de 0xffc07b805b005e)) (q (w 0x1e400b888702b2 0x6e0038143134a 0x25a011c01700c5 0x1294215828b018a) (w 0x280c3f0806f1086 0x5d401c80f502b6 0x40a189a502b2 0x5c443801b058e))) (q (q (w 0x54003852100f2 0x221c00d82c70002 0x560038079002e 0xb74071803d0571) (w 0x5400684a50516 0xb1c00084b30046 0x1c03c88870036 0x8c44044001802e)) (q (w 0x1f41e3837301de 0x26e427c82c7094a 0x15f401780c71816 0x121404d813300da) (w 0x26940ac81d7030a 0x221c0ee88a90286 0x560038079002e 0x140c3998acb0781)))))) (q (q (q (q (q (w 0x7144f786cd06a6 0x11c059801901aa 0x3040e187630eca 0x10a4077813b1632) (w 0x66052815906e6 0x6200dc2dd0895 0x22fc42082c7094a 0x6600684dd002e)) (q (w 0xbc0188069082d 0x269403c8017110e 0x22e2011c0070286 0x8c012c0190202) (w 0x50c4d28015001a 0x1e400b88870036 0x940064015800e 0x1c00b8143134a))) (q (q (w 0x17405d8a728047 0x22a40a189a51816 0x1e400b888703ba 0x1cd41174025800e) (w 0x1bc22389b903a6 0x654077813b14e6 0x8c099802500fa 0x564163895d06e6)) (q (w 0x221c00d8143134a 0x54259800700f2 0x5600b88b50002 0x5407b802f0571) (w 0x1c03c8017110e 0x24027800c802b 0x2c4408780a7024e 0x149407581b5013e)))) (q (q (q (w 0xffc07b805b005e 0x5c443800102b2 0x56a004c00700f2 0x68c00685210072) (w 0xadc0878a7301ca 0x4e401980810352 0x5c44380011152 0x1c0a189a500f2)) (q (w 0x57c5db81a2804b 0x54c07182b10046 0x2400088b5004a 0x221c0a189a50352) (w 0x960038079002e 0x3c409a825900bd 0x14fc39a80d90362 0x8c539815f0112))) (q (q (w 0x9406382d10556 0x269400a81a90012 0x221c00088b50286 0x2600b800700f2) (w 0xa5c2bf81770a7d 0x31c177885f0326 0x1c03c8887057a 0x5c45e8001116a)) (q (w 0x8ac1fa80c0802b 0x161c0f0807d01da 0xcc15b810f14e6 0x341b980150272) (w 0x54c1638063115e 0x184292852102aa 0x5640cb81a9016a 0x22d44548143134a))))) (q (q (q (q (w 0x1c03c88870002 0x600b8009117a 0x560a980f302d9 0x400a80130571) (w 0x5c4438009117a 0x28b2000c00700f2 0x5540a98a73015a 0x2a74007801100e6)) (q (w 0x182c03c8017110e 0x1c0a189a50002 0x24001800e8013 0x10b405040018002) (w 0x1f4163802d0af2 0x2740f481d101a6 0x7240458b3d0156 0x6240c58159027e))) (q (q (w 0x1e4443860b033e 0x50c4d280fb0fc2 0x2600b8001000e 0xfc4f3820b115d) (w 0xb1c2e3800308a6 0xbc218811f10ba 0x2429d8bd1067e 0x182c000819f1152)) (q (w 0x5c4438143134a 0x1a72001c00700f2 0x7a45ab877b024a 0x16640dd8083037e) (w 0xffc001825b05b6 0x1e400b888702b2 0x40038143134a 0x14ec02280228007)))) (q (q (q (w 0x20c15c8bd101ee 0x67c454801b05b6 0x269403c88870002 0x5c45a80070286) (w 0xb40fb807c801f 0x3dc032801d058e 0xae45e880d301c6 0x221c000819f1152)) (q (w 0x1c0a189a500f2 0x22d4008c017117a 0xc0403e4013802e 0x22d40ac8453003e) (w 0xb43ff82bd117a 0x1c03c888705b2 0xbc16380170002 0xc040ac40158026))) (q (q (w 0x7600b87ff117a 0x19430080d102f5 0x40cf88a90226 0x269403c8017110e) (w 0x1f2011c0070286 0x540ee8023003a 0x4c15e82d9039e 0x67c00188b5001e)) (q (w 0x1e400b88870002 0xe0038143134a 0x2694305801d1169 0xb6c16c82bd0286) (w 0x40038079110e 0x77410d4013802e 0x4c116808700aa 0x40cf81cf00fa))))))) (q (q (q (q (w 0x269403c8017110e 0x2ba00ac0070286 0x2a41b587ad0e7e 0x8445a800b036e) (w 0x1fc00a83410fc2 0x8b402a806f010e 0x75401680130862 0xb6c16c802f039e)) (q (w 0x40cf88a902b2 0x221c03e8143134a 0x2e0038079002e 0x15e4004877b0d39) (w 0x128c0e88073024a 0x1d40f481af01e6 0xffc3058b3d037e 0x221c000819f02b2))) (q (q (w 0x50c4d28079002e 0x3c0084009800e 0x5c0058009116a 0x67c5e840038006) (w 0x50c4d2800300ca 0x22a403c88870002 0x7a004c007002e 0x13c42e3816b031a)) (q (w 0x1374290803909ee 0xbe401682c7001a 0x2416d82d9005e 0x92401181ef000a) (w 0xffc001811300ca 0x1e400b888702b2 0x6240038143134a 0x31415d40038002)))) (q (q (q (w 0x19412480230682 0x40cf88a90226 0x269403c8017110e 0x1600180070286) (w 0x111c002800b0021 0x23400c40098006 0xae45e880f70a76 0x22d4004801b0106)) (q (w 0x2694000819f1152 0x5c443807d0286 0x14005800700f2 0x3e2004c003088e) (w 0x6fc0f481af024e 0x1400580090c16 0x40cf8003088e 0x1e400b8887134a))) (w 0x70286 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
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
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h48 h55 h59 h61 h79 h80 h93 h95 h112 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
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
  have good : Claims4 f s1868427 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3925,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1107 82),(R (R Z1979 u47 47) u55 55),(R u127 Z2841 127)⟩,⟨⟨(R u79 Z340 79),Z4031,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u18 Z1297 18),(R u98 Z2148 98),Z3071⟩,⟨⟨(R Z587 u16 16),Z4110,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1506,Z2339,Z3543⟩,⟨(R u18 (R Z900 u2 2) 18),Z1780,Z2653,Z3794⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3946,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1168,Z2011,Z2891⟩,⟨⟨(R u80 Z393 80),Z4048,(R u80 Z393 80),(R u80 Z393 80)⟩,Z1344,Z2201,Z3177⟩,⟨⟨Z628,Z4129,Z628,Z628⟩,(R u63 (R u31 Z1557 31) 63),(R u127 (R u79 Z2424 79) 127),Z3637⟩,⟨Z950,(R u98 Z1828 98),Z2693,Z3830⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z3985 u93 93),(R Z193 u66 66),(R Z193 u66 66)⟩,Z1211,(R Z2061 u112 112),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z449 65),Z4065,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1404,(R u48 Z2236 48),Z3317⟩,⟨⟨(R u80 Z700 80),Z4160,(R u80 Z700 80),(R u80 Z700 80)⟩,(R u34 (R u1 Z1666 1) 34),Z2538,Z3686⟩,⟨(R u18 Z983 18),Z1877,Z2733,Z3863⟩⟩,⟨⟨⟨Z247,Z4013,Z247,Z247⟩,Z1234,Z2093,Z2977⟩,⟨⟨Z542,Z4084,Z542,Z542⟩,Z1436,(R (R Z2297 u47 47) u61 61),Z3439⟩,⟨(R u80 (R u79 Z806 79) 80),(R u98 Z1737 98),Z2623,Z3756⟩,⟨Z1052,(R u34 Z1911 34),Z2781,(R Z3902 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3930,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1115 82),Z1986,(R u127 Z2849 127)⟩,⟨⟨(R u79 Z344 79),Z4035,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u18 Z1305 18),(R u98 Z2157 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u80 Z597 80),Z4114,(R u80 Z597 80),(R u80 Z597 80)⟩,Z1519,(R u48 Z2345 48),Z3561⟩,⟨(R u82 Z906 82),Z1791,Z2657,Z3805⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3950,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1177 u95 95),(R u48 Z2019 48),Z2904⟩,⟨⟨Z402,(R Z4052 u93 93),Z402,Z402⟩,(R Z1365 u59 59),(R Z2217 u123 123),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u79 Z646 79),Z4142,(R u79 Z646 79),(R u79 Z646 79)⟩,(R u63 (R u31 Z1568 31) 63),(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3651⟩,⟨Z960,(R u98 Z1839 98),Z2699,Z3835⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3992,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1215,Z2065,Z2958⟩,⟨⟨Z460,Z4069,Z460,Z460⟩,Z1415,Z2252,Z3323⟩,⟨⟨Z722,Z4165,Z722,Z722⟩,(R u98 (R u65 Z1692 65) 98),(R u34 (R u18 Z2560 18) 34),Z3710⟩,⟨(R u82 Z998 82),Z1888,(R Z2747 u125 125),Z3874⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4018 u93 93),(R Z294 u66 66),(R Z294 u66 66)⟩,Z1251,Z2103,Z2994⟩,⟨⟨Z547,Z4094,Z547,Z547⟩,Z1441,Z2303,Z3488⟩,⟨(R u80 Z815 80),(R u98 (R Z1745 u66 66) 98),Z2630,Z3761⟩,⟨(R Z1070 u93 93),Z1929,Z2788,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3937,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1129,Z1997,Z2859⟩,⟨⟨Z354,Z4039,Z354,Z354⟩,(R u82 Z1322 82),Z2170,Z3112⟩,⟨⟨(R u80 Z610 80),Z4119,(R u80 Z610 80),(R u80 Z610 80)⟩,Z1541,Z2375,Z3589⟩,⟨(R u82 Z912 82),Z1796,Z2678,Z3810⟩⟩,⟨⟨⟨Z141,Z3956,Z141,Z141⟩,Z1182,(R u48 Z2026 48),(R Z2910 u128 128)⟩,⟨⟨(R u1 Z420 1),(R Z4057 u93 93),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1381,(R Z2222 u123 123),Z3223⟩,⟨⟨(R Z669 u93 93),Z4150,(R Z669 u93 93),(R Z669 u93 93)⟩,(R u31 Z1608 31),(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3668⟩,⟨Z964,Z1854,Z2710,Z3841⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3996,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1222,Z2074,(R Z2962 u123 123)⟩,⟨⟨(R Z510 u66 66),Z4074,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1424,Z2259,Z3333⟩,⟨(R u80 (R u79 Z755 79) 80),(R u34 Z1720 34),(R u98 (R u82 Z2586 82) 98),Z3721⟩,⟨(R u82 Z1009 82),Z1898,(R Z2752 u125 125),Z3878⟩⟩,⟨⟨⟨Z304,Z4022,Z304,Z304⟩,Z1265,Z2114,Z3001⟩,⟨⟨Z554,Z4099,Z554,Z554⟩,(R u31 Z1448 31),(R Z2325 u125 125),Z3496⟩,⟨(R u18 (R u1 Z833 1) 18),Z1754,(R Z2641 u123 123),Z3765⟩,⟨(R Z1075 u93 93),(R u98 Z1942 98),Z2795,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3942,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1161,Z2007,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R Z377 u16 16),Z4044,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u82 Z1332 82),(R (R Z2196 u47 47) u59 59),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z624,Z4123,Z624,Z624⟩,(R Z1548 u93 93),(R Z2379 u112 112),Z3613⟩,⟨Z937,(R u34 Z1815 34),Z2682,Z3826⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3981,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1201,Z2040,Z2922⟩,⟨⟨(R u65 Z434 65),(R Z4061 u93 93),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1392 u95 95) u123 123),(R u48 Z2229 48),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R Z694 u16 16),Z4155,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u80 Z1646 80),Z2512,Z3680⟩,⟨Z970,Z1862,(R (R Z2726 u55 55) u61 61),Z3859⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4008,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1226,Z2083,Z2968⟩,⟨⟨Z521,Z4078,Z521,Z521⟩,Z1428,(R Z2274 u112 112),Z3341⟩,⟨(R u79 Z768 79),(R u98 Z1731 98),(R (R Z2616 u55 55) u59 59),Z3735⟩,⟨Z1023,Z1903,Z2757,Z3896⟩⟩,⟨⟨⟨Z329,Z4027,Z329,Z329⟩,(R Z1287 u93 93),(R u34 Z2125 34),Z3013⟩,⟨⟨Z558,Z4104,Z558,Z558⟩,(R Z1472 u61 61),Z2329,Z3506⟩,⟨(R u82 (R u65 Z859 65) 82),Z1766,(R Z2645 u123 123),Z3786⟩,⟨(R u18 Z1089 18),(R u98 Z1949 98),Z2805,Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3927,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1109 82),(R (R Z1982 u47 47) u55 55),(R u127 Z2843 127)⟩,⟨⟨(R u79 Z341 79),Z4032,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u18 Z1299 18),(R u98 Z2151 98),Z3085⟩,⟨⟨(R Z588 u16 16),Z4111,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1508,(R u48 Z2341 48),Z3546⟩,⟨(R u82 Z901 82),Z1781,Z2654,Z3799⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3947,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1171,Z2014,Z2892⟩,⟨⟨(R u80 Z396 80),Z4049,(R u80 Z396 80),(R u80 Z396 80)⟩,(R u31 Z1346 31),Z2205,Z3194⟩,⟨⟨Z638,Z4131,Z638,Z638⟩,(R u63 (R u31 Z1560 31) 63),(R u127 Z2425 127),Z3639⟩,⟨Z951,(R u98 Z1829 98),Z2695,Z3831⟩⟩,⟨⟨⟨Z194,(R Z3986 u93 93),Z194,Z194⟩,Z1212,(R Z2062 u112 112),Z2946⟩,⟨⟨(R u65 Z450 65),Z4066,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1410,(R u48 Z2240 48),Z3318⟩,⟨⟨(R u80 Z701 80),Z4161,(R u80 Z701 80),(R u80 Z701 80)⟩,(R u34 (R u1 Z1668 1) 34),Z2539,Z3703⟩,⟨(R u18 Z985 18),Z1881,Z2736,Z3866⟩⟩,⟨⟨⟨Z249,Z4014,Z249,Z249⟩,Z1235,Z2096,Z2978⟩,⟨⟨(R u79 Z544 79),Z4090,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1438,(R (R Z2299 u47 47) u61 61),Z3445⟩,⟨(R u80 (R u79 Z808 79) 80),(R u98 Z1739 98),Z2624,Z3758⟩,⟨Z1053,(R u34 Z1912 34),Z2782,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3933,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1119 82),Z1988,(R u127 Z2850 127)⟩,⟨⟨(R u79 Z346 79),Z4036,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1311,(R u98 Z2158 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u80 Z598 80),Z4116,(R u80 Z598 80),(R u80 Z598 80)⟩,Z1520,Z2361,Z3569⟩,⟨(R u82 Z907 82),Z1792,Z2664,Z3806⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3951,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1179 u95 95),(R u48 Z2020 48),(R Z2906 u128 128)⟩,⟨⟨Z406,(R Z4053 u93 93),Z406,Z406⟩,Z1369,(R Z2219 u123 123),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u79 Z648 79),Z4146,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u63 (R u31 Z1571 31) 63),(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z3654⟩,⟨Z961,(R u98 Z1841 98),Z2700,Z3837⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3993,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1216,Z2067,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z471,Z4071,Z471,Z471⟩,Z1418,Z2253,Z3325⟩,⟨⟨(R u80 (R u79 Z751 79) 80),Z4167,(R u80 (R u79 Z751 79) 80),(R u80 (R u79 Z751 79) 80)⟩,(R u98 (R u65 Z1694 65) 98),(R u34 (R u18 Z2561 18) 34),Z3716⟩,⟨(R u82 Z999 82),Z1892,(R Z2748 u125 125),Z3875⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4019,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1254,Z2106,Z2995⟩,⟨⟨Z548,Z4095,Z548,Z548⟩,Z1442,Z2309,Z3489⟩,⟨(R u80 Z817 80),Z1746,Z2632,Z3762⟩,⟨(R Z1071 u93 93),(R u98 Z1932 98),Z2789,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3938,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1152 u55 55),Z2003,Z2872⟩,⟨⟨Z356,Z4040,Z356,Z356⟩,(R u82 Z1323 82),(R (R Z2191 u47 47) u59 59),Z3113⟩,⟨⟨Z611,Z4120,Z611,Z611⟩,Z1542,(R Z2376 u112 112),Z3596⟩,⟨(R u82 Z914 82),Z1798,Z2679,Z3813⟩⟩,⟨⟨⟨Z146,Z3957,Z146,Z146⟩,Z1191,(R u48 Z2028 48),(R Z2911 u128 128)⟩,⟨⟨(R u1 Z421 1),(R Z4058 u93 93),(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1388 u95 95),Z2223,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z671,Z4152,Z671,Z671⟩,(R (R Z1632 u16 16) u64 64),Z2488,Z3670⟩,⟨Z966,Z1855,(R (R Z2721 u55 55) u61 61),Z3848⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3998,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1223,Z2076,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z512,Z4075,Z512,Z512⟩,Z1425,Z2265,Z3335⟩,⟨(R u80 (R u79 Z757 79) 80),(R u34 Z1723 34),(R u98 (R u82 Z2587 82) 98),Z3722⟩,⟨(R u82 Z1010 82),Z1899,Z2753,Z3879⟩⟩,⟨⟨⟨Z307,Z4023,Z307,Z307⟩,Z1277,Z2115,Z3003⟩,⟨⟨(R u79 Z555 79),Z4100,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u31 Z1449 31),(R Z2326 u125 125),Z3498⟩,⟨(R u18 (R u1 Z836 1) 18),Z1763,(R Z2642 u123 123),Z3773⟩,⟨Z1076,(R u98 Z1943 98),Z2799,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3943,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1162,Z2008,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R Z378 u16 16),Z4045,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1337,Z2197,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z625,Z4126,Z625,Z625⟩,(R Z1549 u93 93),(R Z2381 u112 112),Z3619⟩,⟨Z938,Z1824,Z2683,Z3827⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3982,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1202,Z2043,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z440 65),(R Z4062 u93 93),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1393 u95 95) u123 123),(R u48 Z2230 48),(R Z3229 u128 128)⟩,⟨⟨(R Z695 u16 16),Z4156,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u80 Z1649 80),Z2513,Z3682⟩,⟨(R u18 Z971 18),Z1866,Z2727,Z3860⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4009,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1227,Z2086,Z2969⟩,⟨⟨Z522,Z4080,Z522,Z522⟩,Z1429,(R Z2275 u112 112),Z3385⟩,⟨(R (R u79 Z776 79) u95 95),(R u98 Z1732 98),(R (R Z2619 u55 55) u59 59),Z3737⟩,⟨Z1033,Z1904,Z2767,Z3899⟩⟩,⟨⟨⟨Z332,Z4028,Z332,Z332⟩,Z1288,(R u34 Z2126 34),Z3015⟩,⟨⟨Z562,Z4107,Z562,Z562⟩,Z1500,(R u48 Z2331 48),Z3517⟩,⟨(R u82 (R u65 Z862 65) 82),Z1770,(R Z2646 u123 123),Z3787⟩,⟨(R u18 Z1094 18),(R u98 Z1950 98),(R u127 Z2834 127),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3928,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1113 82),(R (R Z1983 u47 47) u55 55),(R u127 Z2846 127)⟩,⟨⟨Z342,Z4033,Z342,Z342⟩,(R u18 Z1302 18),(R u98 Z2152 98),Z3086⟩,⟨⟨(R Z590 u16 16),Z4112,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1510,(R u48 Z2342 48),Z3553⟩,⟨(R u82 Z902 82),Z1789,Z2655,Z3800⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3948,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1174,(R u48 Z2016 48),Z2898⟩,⟨⟨(R u80 Z397 80),(R Z4050 u93 93),(R u80 Z397 80),(R u80 Z397 80)⟩,(R u31 Z1353 31),Z2207,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z639 u15 15),Z4132,(R Z639 u15 15),(R Z639 u15 15)⟩,(R u63 (R u31 Z1562 31) 63),(R u127 (R u79 Z2427 79) 127),Z3641⟩,⟨Z952,(R u98 Z1836 98),Z2696,Z3832⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3987,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1213,(R Z2063 u112 112),Z2947⟩,⟨⟨(R u65 Z452 65),Z4067,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1413,(R u48 Z2241 48),Z3319⟩,⟨⟨(R u80 Z712 80),Z4162,(R u80 Z712 80),(R u80 Z712 80)⟩,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2551 18) 34),Z3706⟩,⟨(R u18 Z986 18),Z1886,Z2738,Z3868⟩⟩,⟨⟨⟨Z261,Z4016,Z261,Z261⟩,Z1239,Z2100,Z2990⟩,⟨⟨(R u79 Z545 79),Z4091,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1439,(R (R Z2300 u47 47) u61 61),Z3449⟩,⟨(R u80 (R u79 Z809 79) 80),(R u98 Z1740 98),Z2626,Z3759⟩,⟨Z1059,(R u34 Z1916 34),Z2783,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3934,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1120 82),Z1991,(R u127 Z2852 127)⟩,⟨⟨Z349,Z4037,Z349,Z349⟩,(R u82 Z1316 82),(R u98 Z2160 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u80 Z603 80),Z4117,(R u80 Z603 80),(R u80 Z603 80)⟩,Z1539,Z2363,Z3579⟩,⟨(R u82 Z909 82),Z1794,Z2665,Z3808⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3954,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1180 u95 95),Z2021,(R Z2907 u128 128)⟩,⟨⟨(R u1 Z415 1),(R Z4054 u93 93),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1370,(R Z2220 u123 123),Z3221⟩,⟨⟨(R u79 Z657 79),Z4148,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u31 (R Z1574 u15 15) 31),(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z3656⟩,⟨Z962,Z1850,Z2706,Z3839⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3994,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1217,Z2068,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z472,Z4072,Z472,Z472⟩,Z1421,Z2257,Z3327⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 (R u65 Z1695 65) 98),(R u98 (R u82 Z2577 82) 98),Z3718⟩,⟨(R u82 Z1000 82),Z1893,(R Z2750 u125 125),Z3876⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4020,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1256,Z2109,Z2997⟩,⟨⟨(R u79 Z550 79),Z4096,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1444,Z2315,Z3491⟩,⟨(R u80 Z820 80),Z1751,Z2633,Z3763⟩,⟨Z1072,(R u98 Z1936 98),Z2793,Z3911⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3939,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1156,Z2005,Z2878⟩,⟨⟨Z359,Z4042,Z359,Z359⟩,(R u82 Z1325 82),(R (R Z2193 u47 47) u59 59),Z3117⟩,⟨⟨Z615,Z4121,Z615,Z615⟩,Z1545,(R Z2377 u112 112),Z3606⟩,⟨(R u82 (R Z916 u66 66) 82),Z1799,Z2680,Z3817⟩⟩,⟨⟨⟨Z158,Z3959,Z158,Z158⟩,Z1192,(R u48 Z2029 48),Z2912⟩,⟨⟨(R u1 Z424 1),(R Z4059 u93 93),(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1389 u95 95) u123 123),(R u48 Z2224 48),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R Z692 u16 16),Z4153,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1643,Z2499,Z3672⟩,⟨Z967,Z1856,(R (R Z2722 u55 55) u61 61),Z3854⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4005,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1224,Z2077,Z2965⟩,⟨⟨Z516,Z4076,Z516,Z516⟩,Z1426,(R Z2271 u112 112),Z3337⟩,⟨(R u80 (R u79 Z759 79) 80),(R u34 (R Z1729 u2 2) 34),Z2594,Z3724⟩,⟨(R u82 Z1011 82),Z1900,Z2755,Z3881⟩⟩,⟨⟨⟨Z310,Z4024,Z310,Z310⟩,(R Z1282 u93 93),Z2117,Z3004⟩,⟨⟨(R u79 Z556 79),Z4102,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u31 Z1450 31),(R Z2327 u125 125),Z3500⟩,⟨(R u18 (R u1 Z838 1) 18),Z1764,Z2643,Z3774⟩,⟨(R u18 Z1081 18),(R u98 Z1944 98),Z2802,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3944,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1165,Z2009,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R Z379 u16 16),Z4046,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1341,Z2198,(R Z3121 u123 123)⟩,⟨⟨Z626,Z4127,Z626,Z626⟩,(R Z1550 u93 93),(R u127 Z2420 127),Z3620⟩,⟨Z940,(R u98 Z1826 98),Z2690,Z3828⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3983,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1203,Z2053,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z446 65),(R Z4063 u93 93),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1394,Z2233,(R u127 Z3260 127)⟩,⟨⟨(R Z697 u16 16),Z4157,(R Z697 u16 16),(R Z697 u16 16)⟩,(R (R Z1654 u95 95) u128 128),Z2525,Z3683⟩,⟨(R u18 Z972 18),Z1867,Z2729,Z3861⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4010,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1228,Z2089,Z2971⟩,⟨⟨(R Z533 u15 15),Z4081,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1430,Z2276,Z3399⟩,⟨(R u80 (R u79 Z804 79) 80),(R u98 Z1735 98),(R (R Z2620 u55 55) u59 59),Z3738⟩,⟨Z1038,Z1905,Z2768,Z3900⟩⟩,⟨⟨⟨Z333,Z4029,Z333,Z333⟩,(R u18 Z1290 18),Z2140,Z3016⟩,⟨⟨Z565,Z4108,Z565,Z565⟩,Z1503,(R u48 Z2332 48),Z3524⟩,⟨(R u82 (R u65 Z864 65) 82),Z1778,Z2647,Z3789⟩,⟨Z1100,Z1955,(R u127 Z2837 127),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3929,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1114 82),(R (R Z1984 u47 47) u55 55),(R u127 Z2847 127)⟩,⟨⟨(R u79 Z343 79),(R Z4034 u93 93),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u18 Z1303 18),(R u98 Z2154 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R Z591 u16 16),Z4113,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1516,(R u48 Z2344 48),Z3560⟩,⟨(R u82 Z903 82),Z1790,Z2656,Z3801⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3949,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1176 u95 95),Z2017,Z2901⟩,⟨⟨(R u80 Z399 80),(R Z4051 u93 93),(R u80 Z399 80),(R u80 Z399 80)⟩,(R u31 Z1358 31),Z2214,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u79 Z645 79),Z4141,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u63 (R u31 Z1566 31) 63),(R u127 (R u79 Z2428 79) 127),Z3644⟩,⟨Z953,(R u98 Z1837 98),Z2697,Z3833⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3988,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1214,Z2064,Z2948⟩,⟨⟨Z455,Z4068,Z455,Z455⟩,Z1414,(R u48 Z2242 48),Z3321⟩,⟨⟨(R u80 Z713 80),Z4163,(R u80 Z713 80),(R u80 Z713 80)⟩,(R u98 (R u65 Z1689 65) 98),(R u34 (R u18 Z2557 18) 34),Z3708⟩,⟨(R u82 Z997 82),Z1887,Z2745,Z3873⟩⟩,⟨⟨⟨Z262,Z4017,Z262,Z262⟩,Z1242,Z2102,Z2992⟩,⟨⟨Z546,Z4092,Z546,Z546⟩,Z1440,(R (R Z2302 u47 47) u61 61),Z3458⟩,⟨(R u80 (R u79 Z811 79) 80),(R u98 Z1742 98),Z2627,Z3760⟩,⟨Z1065,(R u34 Z1924 34),Z2787,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3936,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1126,Z1995,Z2855⟩,⟨⟨Z353,Z4038,Z353,Z353⟩,(R u82 Z1319 82),(R u98 Z2163 98),Z3111⟩,⟨⟨(R u80 Z608 80),Z4118,(R u80 Z608 80),(R u80 Z608 80)⟩,Z1540,Z2374,Z3582⟩,⟨(R u82 Z910 82),Z1795,Z2671,Z3809⟩⟩,⟨⟨⟨Z139,Z3955,Z139,Z139⟩,(R Z1181 u95 95),(R u48 Z2025 48),(R Z2909 u128 128)⟩,⟨⟨(R u1 Z417 1),(R Z4055 u93 93),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1375,(R Z2221 u123 123),Z3222⟩,⟨⟨(R u79 Z659 79),Z4149,(R u79 Z659 79),(R u79 Z659 79)⟩,Z1606,(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),Z3661⟩,⟨Z963,Z1852,Z2707,Z3840⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3995,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1218,Z2070,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R Z507 u66 66),Z4073,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1423,Z2258,Z3328⟩,⟨(R u80 (R u79 Z754 79) 80),(R u34 Z1719 34),(R u98 (R u82 Z2583 82) 98),Z3719⟩,⟨(R u82 Z1007 82),Z1894,(R Z2751 u125 125),Z3877⟩⟩,⟨⟨⟨Z300,Z4021,Z300,Z300⟩,Z1264,Z2112,Z2998⟩,⟨⟨(R u79 Z551 79),Z4098,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1446,(R Z2323 u125 125),Z3495⟩,⟨(R (R u80 Z829 80) u112 112),Z1752,Z2639,Z3764⟩,⟨(R Z1074 u93 93),(R u98 Z1937 98),Z2794,Z3912⟩⟩⟩,⟨⟨⟨⟨Z88,Z3941,Z88,Z88⟩,Z1159,Z2006,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z365,Z4043,Z365,Z365⟩,(R u82 Z1329 82),(R (R Z2195 u47 47) u59 59),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z618,Z4122,Z618,Z618⟩,Z1546,(R Z2378 u112 112),Z3608⟩,⟨Z917,(R u34 Z1802 34),Z2681,Z3823⟩⟩,⟨⟨⟨Z159,Z3960,Z159,Z159⟩,Z1198,(R u48 Z2031 48),Z2920⟩,⟨⟨(R u1 Z426 1),(R Z4060 u93 93),(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1390 u95 95) u123 123),(R u48 Z2228 48),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R Z693 u16 16),Z4154,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u80 Z1644 80),Z2511,Z3675⟩,⟨Z969,Z1860,(R (R Z2724 u55 55) u61 61),Z3858⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4006,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1225,Z2080,Z2966⟩,⟨⟨Z520,Z4077,Z520,Z520⟩,Z1427,(R Z2272 u112 112),Z3339⟩,⟨(R u79 Z761 79),(R u98 Z1730 98),(R (R Z2615 u55 55) u59 59),Z3733⟩,⟨Z1021,Z1901,Z2756,Z3895⟩⟩,⟨⟨⟨(R Z321 u15 15),Z4026,(R Z321 u15 15),(R Z321 u15 15)⟩,(R Z1286 u93 93),(R u34 Z2122 34),Z3010⟩,⟨⟨(R u79 Z557 79),Z4103,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u31 Z1459 31),(R Z2328 u125 125),Z3505⟩,⟨(R u18 (R u1 Z840 1) 18),Z1765,(R Z2644 u123 123),Z3784⟩,⟨(R u18 Z1087 18),(R u98 Z1948 98),Z2804,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z3945 u93 93),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1167,Z2010,Z2889⟩,⟨⟨(R u80 Z384 80),Z4047,(R u80 Z384 80),(R u80 Z384 80)⟩,(R u31 Z1342 31),Z2200,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z627,Z4128,Z627,Z627⟩,(R Z1551 u93 93),(R u127 Z2422 127),Z3632⟩,⟨Z948,(R u98 Z1827 98),Z2691,Z3829⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3984,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1210,(R Z2059 u112 112),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z447 65),(R Z4064 u93 93),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1401,(R u48 Z2235 48),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u80 Z699 80),Z4158,(R u80 Z699 80),(R u80 Z699 80)⟩,(R u34 (R u1 Z1663 1) 34),Z2537,Z3684⟩,⟨(R u18 Z981 18),Z1868,Z2732,Z3862⟩⟩,⟨⟨⟨Z244,Z4012,Z244,Z244⟩,Z1231,Z2091,Z2972⟩,⟨⟨(R u79 Z539 79),Z4082,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1433,Z2281,Z3427⟩,⟨(R u80 (R u79 Z805 79) 80),(R u98 Z1736 98),Z2621,Z3739⟩,⟨Z1044,(R u34 Z1910 34),Z2778,Z3901⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4030,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u18 Z1293 18),(R u98 Z2145 98),Z3017⟩,⟨⟨Z567,Z4109,Z567,Z567⟩,Z1504,(R u48 Z2333 48),Z3533⟩,⟨(R u82 (R u65 Z866 65) 82),Z1779,Z2652,Z3791⟩,⟨(R u82 Z1103 82),Z1958,(R u127 Z2840 127),(R Z3924 u93 93)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
