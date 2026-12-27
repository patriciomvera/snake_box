import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 128656685744206) (lf 141838208024582) (lf 141838208024582)) (lf 12685025453) (lf 52232104534031) (lf 1135043461982863540)) (node (lf 7600842263877932630150) (lf 7852171315) (lf 12617996333166656798742) (lf 3391773)) (node (lf 50031738724379) (lf 103916399583387) (lf 15705358563) (lf 3440987)) (node (lf 10847144907794660253702) (lf 963883583378350214) (lf 130307900154029) (lf 102264245534736))) (node (node (node (lf 13355835527) (lf 138553095848026) (lf 13355835527) (lf 13355835527)) (lf 11745452199) (lf 114912858316945) (lf 136905574121656)) (node (lf 12013707411) (lf 31339772796967) (lf 119311441764505) (lf 3506479)) (node (lf 120409073868947) (lf 8389107757) (lf 15503777959) (lf 3342697)) (node (lf 3288670247) (lf 15638143177) (lf 1695919) (lf 126454038577176))) (node (node (node (lf 5033385995) (lf 133057014022256) (lf 5033385995) (lf 5033385995)) (lf 132503030849709) (lf 120410953392339) (lf 139104597278908)) (node (lf 47832446984199) (lf 3825655861) (lf 121510733439131) (lf 3350935)) (node (lf 10805797015) (lf 4228341807) (lf 136905372803241) (lf 3359091)) (node (lf 8560118009301034123400) (lf 129207314784459) (lf 64329148555315) (lf 138548935098396))) (node (node (lf 43433863553039) (lf 11289920813158069854226) (lf 7852499029) (lf 3195139)) (node (lf 118209782145159) (lf 136901614280857) (lf 139103053717661) (lf 3359055)) (node (lf 10805813393) (lf 1745101) (lf 130307900334251) (lf 3187075)) (node (lf 129205167022219) (lf 7315529805) (lf 66528306159701) (lf 128655075131446)))) (node (node (node (node (lf 9799024774) (lf 138552290541646) (lf 9799024774) (lf 9799024774)) (lf 15906218125) (lf 12322848423588720590862) (lf 2039929)) (node (lf 7674638247921714299016) (lf 7852236853) (lf 119311441649815) (lf 3227941)) (node (lf 10537361555) (lf 103366643826842) (lf 57731273482279) (lf 3318163)) (node (lf 100616656707719) (lf 5436416071) (lf 1080994218401956012) (lf 1179664))) (node (node (node (lf 7305658333200028598407) (lf 1982578) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1450033) (lf 941365585509941392) (lf 1121530463204868280)) (node (lf 14161207443) (lf 11437260579666835849238) (lf 136903762026649) (lf 3359031)) (node (lf 51131384569883) (lf 139100906021045) (lf 62129454243913) (lf 3457387)) (node (lf 7046832169) (lf 1663051) (lf 62129454063665) (lf 138548666662936))) (node (node (lf 11476787339) (lf 797232803100295312) (lf 120410953375891) (lf 1056863)) (node (lf 10268893319) (lf 8120639543) (lf 990912328639266970) (lf 3473729)) (node (lf 87971266216078) (lf 4094107681) (lf 1117020816129196200) (lf 3506547)) (node (lf 58827831877675) (lf 120410416439435) (lf 1666395641519685682) (lf 119858445107246))) (node (node (lf 9731956875) (lf 133603213615283) (lf 14295916693) (lf 3326211)) (node (lf 101715631349911) (lf 1116994424628740248) (lf 1135028616763703452) (lf 3490127)) (node (lf 1417385) (lf 56630687948871) (lf 1062978719843958954) (lf 3416479)) (node (lf 1053944578930204810) (lf 15906480331) (lf 68727597867093) (lf 113262180548666)))) (node (node (node (node (lf 4764852231) (lf 128657222615126) (lf 4764852231) (lf 4764852231)) (lf 26941189349391) (lf 113813078204559) (lf 13872528070710125199416)) (node (lf 5570207763) (lf 16443154611) (lf 118761685827734) (lf 3162407)) (node (lf 102814874558611) (lf 1548349) (lf 1612345848116297766) (lf 3359079)) (node (lf 127005875364007) (lf 7047094345) (lf 1974503) (lf 136349106503696))) (node (node (node (lf 900803498022609030) (lf 131956831289446) (lf 900803498022609030) (lf 900803498022609030)) (lf 3288719377) (lf 63227757764691) (lf 14020102025498824900668)) (node (lf 29139004497941) (lf 101717107859607) (lf 1794139) (lf 3522871)) (node (lf 121508719730843) (lf 139100905971869) (lf 66528037642313) (lf 3244397)) (node (lf 11342766217) (lf 50033081278475) (lf 13577380161131920359472) (lf 117658213859356))) (node (node (lf 13624500363) (lf 63225610018867) (lf 981902380739747986) (lf 8658067577)) (node (lf 118207768879239) (lf 8120639541) (lf 120410617757850) (lf 3227973)) (node (lf 10738647182) (lf 11806492702015303909408) (lf 58830516477995) (lf 3342709)) (node (lf 58827831861259) (lf 981897982156300426) (lf 134706483585203) (lf 131953073193006))) (node (node (lf 113809185431687) (lf 133603213598867) (lf 14832803989) (lf 3482023)) (node (lf 119309428072601) (lf 33539064487979) (lf 6376087631) (lf 3408215)) (node (lf 1368103) (lf 118211393167559) (lf 62129722712109) (lf 3408255)) (node (lf 4094009387) (lf 15906611405) (lf 13724936103172250435636) (lf 128655343566906)))) (node (node (node (node (lf 11208302727) (lf 128657491050586) (lf 11208302727) (lf 11208302727)) (lf 11142112670088899641358) (lf 1712209) (lf 136905641238713)) (node (lf 3422773267) (lf 12685058197) (lf 66526426882121) (lf 3359023)) (node (lf 14698111123) (lf 8389107771) (lf 128108608643271) (lf 3506535)) (node (lf 1035923583082487942) (lf 14564270279) (lf 1925327) (lf 102264782405656))) (node (node (node (lf 1812062219) (lf 131957099724906) (lf 1812062219) (lf 1812062219)) (lf 3288670225) (lf 50033618214931) (lf 139104664395965)) (node (lf 954862087519248530) (lf 828762948696850582) (lf 12765570287955625000986) (lf 3473723)) (node (lf 8117288054694580748428) (lf 516155) (lf 136904835915977) (lf 3408241)) (node (lf 15637815465) (lf 12175328513094859710474) (lf 16175145169) (lf 128653330300956))) (node (node (lf 95118293082253) (lf 63225878470707) (lf 1744981) (lf 1056889)) (node (lf 118209782145171) (lf 136901614297269) (lf 121510733455517) (lf 3375433)) (node (lf 2214830097) (lf 630857) (lf 1630361895557480490) (lf 3424633)) (node (lf 102815948431499) (lf 5436448843) (lf 134156727763122) (lf 113261912113206))) (node (node (lf 13892706443) (lf 1089973376486105234) (lf 48934106488855) (lf 3162383)) (node (lf 7969822190145161576596) (lf 11584834534455803985946) (lf 194620672491619) (lf 3539287)) (node (lf 30239724199943) (lf 127008023109831) (lf 13429788193594314162220) (lf 3539327)) (node (lf 11879686315) (lf 52232238784587) (lf 139104664576213) (lf 117661569302606))))) (node (node (node (node (node (lf 1138823) (lf 131955220676686) (lf 1138823) (lf 1138823)) (lf 15906250925) (lf 52232104501263) (lf 1117027414004367540)) (node (lf 1187857) (lf 4094107701) (lf 12617996332616565440534) (lf 3178785)) (node (lf 50031738707987) (lf 102816351084699) (lf 16242229475) (lf 3473755)) (node (lf 10847144912192706764806) (lf 1035941177416278150) (lf 139104396091597) (lf 113259361976336))) (node (node (node (lf 11208417415) (lf 1884262) (lf 11208417415) (lf 11208417415)) (lf 11745452175) (lf 114912858284177) (lf 136905573990584)) (node (lf 14161191059) (lf 30239992635415) (lf 136903762043081) (lf 3522863)) (node (lf 120409073868939) (lf 8389107741) (lf 1044962122311188646) (lf 3359083)) (node (lf 3825541159) (lf 14564270217) (lf 1080992568866095278) (lf 128653061865496))) (node (node (node (lf 11476770955) (lf 136355548954736) (lf 11476770955) (lf 11476770955)) (lf 97318524493969) (lf 133605092925651) (lf 139104060407996)) (node (lf 10268893331) (lf 66524279136309) (lf 121510733373595) (lf 3375425)) (node (lf 10805797007) (lf 4228309039) (lf 136904835670185) (lf 3391859)) (node (lf 1400875) (lf 120410282221707) (lf 63228563054643) (lf 100067235512366))) (node (node (lf 43433863536651) (lf 11289920815357093109778) (lf 14564368595) (lf 3260675)) (node (lf 7896026202252887867526) (lf 136901614182553) (lf 139103053652125) (lf 3408207)) (node (lf 10805780625) (lf 14228750536) (lf 130307900137643) (lf 3219847)) (node (lf 837765199746654346) (lf 7315628109) (lf 66528306159669) (lf 131953610063926)))) (node (node (node (node (lf 1105927) (lf 119861129461846) (lf 1105927) (lf 1105927)) (lf 8707709976289488486540) (lf 12322848423038629232654) (lf 66528306077785)) (node (lf 7674638256168252850316) (lf 12416622771) (lf 118211661586583) (lf 3260709)) (node (lf 10537361547) (lf 103366643761306) (lf 57731273252903) (lf 3514795)) (node (lf 127005875314855) (lf 5973286983) (lf 1135037413930401964) (lf 126453501706256))) (node (node (node (lf 84122371432583) (lf 2031736) (lf 84122371432583) (lf 84122371432583)) (lf 3288719405) (lf 1080978823225868432) (lf 2072701)) (node (lf 12013756563) (lf 11437260579116744491030) (lf 136903761928345) (lf 3408183)) (node (lf 85837127663781805736280084) (lf 103916399599773) (lf 62129454243881) (lf 3506539)) (node (lf 7046897705) (lf 50033081294923) (lf 13577380161132188991568) (lf 100066027552796))) (node (node (lf 13624270987) (lf 1080961229026328744) (lf 133605092909203) (lf 1056831)) (node (lf 12282175639) (lf 31339772715033) (lf 120960977617050) (lf 3522881)) (node (lf 87971266216078) (lf 4094042145) (lf 1117024664621220008) (lf 3539315)) (node (lf 32438747488267) (lf 129206509461643) (lf 1666395090623021106) (lf 1425454))) (node (node (lf 113809185431691) (lf 102816619585683) (lf 14832836821) (lf 3350935)) (node (lf 119307817394327) (lf 1116994424628641944) (lf 1135028616763637916) (lf 3539279)) (node (lf 1482921) (lf 56630151012359) (lf 1941613) (lf 3539325)) (node (lf 1053944579064422538) (lf 13758980237) (lf 68727597867061) (lf 119859250413626)))) (node (node (node (node (lf 2617434119) (lf 131955757547606) (lf 2617434119) (lf 2617434119)) (lf 25841409253391) (lf 13893197967) (lf 13872528070710125068344)) (node (lf 1812127763) (lf 12685090997) (lf 118211594469526) (lf 3162411)) (node (lf 102814874558603) (lf 4094124085) (lf 1612345848116068390) (lf 3408231)) (node (lf 127005875298439) (lf 7047159881) (lf 1974479) (lf 138548129792016))) (node (node (node (lf 900812294652502150) (lf 133056342933606) (lf 900812294652502150) (lf 900812294652502150)) (lf 7583703087) (lf 63228026200147) (lf 14020102025498824769596)) (node (lf 46731190542357) (lf 100617327796375) (lf 51133398278219) (lf 3359035)) (node (lf 121508719763613) (lf 139100905906333) (lf 13282196222757367775272) (lf 3342701)) (node (lf 15637749927) (lf 58829174300683) (lf 16175177961) (lf 119857237147676))) (node (node (lf 7453250302387237781643) (lf 63225878454323) (lf 1089988771796639890) (lf 8658067569)) (node (lf 118209782161559) (lf 8120639529) (lf 1810525) (lf 3293509)) (node (lf 10335993998) (lf 11806492702015303843872) (lf 1630362445917470794) (lf 3252619)) (node (lf 10994736874783114616842) (lf 1053955576194228362) (lf 133605898215603) (lf 133052584837166))) (node (node (lf 11745239183) (lf 837769598330101906) (lf 16443416725) (lf 3514795)) (node (lf 119309428007049) (lf 32439015923739) (lf 6376054863) (lf 3424599)) (node (lf 30239724216359) (lf 113812943986823) (lf 68727060930637) (lf 3441023)) (node (lf 7315234859) (lf 14832738445) (lf 139104933028083) (lf 131953878499386)))) (node (node (node (node (lf 13355786375) (lf 131956025983066) (lf 13355786375) (lf 13355786375)) (lf 11142112669538808283150) (lf 62127843434573) (lf 136905641107641)) (node (lf 5570256915) (lf 16443220149) (lf 66526426882073) (lf 3408175)) (node (lf 12550627467) (lf 68723570860085) (lf 15638257863) (lf 3539303)) (node (lf 1035927981128999046) (lf 15638012103) (lf 1925295) (lf 113259898847256))) (node (node (node (lf 2885804043) (lf 133056611369066) (lf 2885804043) (lf 2885804043)) (lf 7583703081) (lf 63227757748243) (lf 139104127525053)) (node (lf 1237015) (lf 101167352037526) (lf 12765570287955624935450) (lf 3506491)) (node (lf 8117414157133615939724) (lf 516151) (lf 136904835915945) (lf 3457393)) (node (lf 12416524425) (lf 12175328519691929477130) (lf 16175145137) (lf 131951865233436))) (node (node (lf 918828892453732493) (lf 63225610002451) (lf 6241820755) (lf 1056881)) (node (lf 12282159239) (lf 101717107875993) (lf 139103053766861) (lf 3244363)) (node (lf 2214797329) (lf 178126521466952) (lf 15906726115) (lf 3449251)) (node (lf 129205167038635) (lf 6241755211) (lf 133605831098546) (lf 119858981978166))) (node (node (lf 11745222791) (lf 1482805) (lf 47834326425623) (lf 3211535)) (node (lf 7969822186296669536392) (lf 11584834533905444192282) (lf 194621209362531) (lf 3178841)) (node (lf 56628540203047) (lf 118211393151111) (lf 139104396091627) (lf 83572547584016)) (node (lf 12684992683) (lf 44535523106831) (lf 139104664576181) (lf 119860592590926))))) (node (node (node (node (node (lf 1204359) (lf 133054732320846) (lf 1204359) (lf 1204359)) (lf 12684992653) (lf 12322848423588720623686) (lf 1135041812513849524)) (node (lf 44532435656719) (lf 3825639445) (lf 119311441748167) (lf 3244321)) (node (lf 50031738707979) (lf 846779546229620890) (lf 16242262243) (lf 3490139)) (node (lf 100617059377319) (lf 1035945575462789254) (lf 139104396091565) (lf 117657408552976))) (node (node (node (lf 13355901063) (lf 1917034) (lf 13355901063) (lf 13355901063)) (lf 11745419407) (lf 132505178579089) (lf 1121530463204868280)) (node (lf 10403111059) (lf 11437260579666835947558) (lf 119311441666201) (lf 3162419)) (node (lf 8043618171440365453450) (lf 95509714816837451367415836) (lf 1908841) (lf 3391851)) (node (lf 7046766631) (lf 15638012041) (lf 1974385) (lf 131951596797976))) (node (node (node (lf 13624254603) (lf 138554572243056) (lf 13624254603) (lf 13624254603)) (lf 132503030833297) (lf 133605361361107) (lf 1139544861982818492)) (node (lf 100615582834835) (lf 3825655849) (lf 120410684874907) (lf 3408193)) (node (lf 10805764239) (lf 4228358193) (lf 1117024664621465800) (lf 3424627)) (node (lf 32438747504683) (lf 129206375243915) (lf 1666395641519816786) (lf 102266258800686))) (node (node (lf 43433863536647) (lf 102816619602099) (lf 14832804051) (lf 3285391)) (node (lf 31337759285257) (lf 833265998702641304) (lf 1135028616763703500) (lf 3440975)) (node (lf 88521156264080) (lf 1630279) (lf 15772442795) (lf 3375485)) (node (lf 1053944579064430763) (lf 14027432139) (lf 68727329415253) (lf 136351656640566)))) (node (node (node (node (lf 1543626759) (lf 1753174) (lf 1543626759) (lf 1543626759)) (lf 1433647) (lf 14027448523) (lf 66528306077753)) (node (lf 7674638256168252833928) (lf 12685058227) (lf 118761685926086) (lf 3309861)) (node (lf 12550643867) (lf 846779546229620890) (lf 56631493189671) (lf 3162467)) (node (lf 127004935774343) (lf 7047028807) (lf 1135039063399170220) (lf 128652524994576))) (node (node (node (lf 92918464454791) (lf 2064508) (lf 92918464454791) (lf 92918464454791)) (lf 62125695688749) (lf 1728595) (lf 68727329366077)) (node (lf 14161240211) (lf 101717107957927) (lf 977398781112287384) (lf 3424567)) (node (lf 103914654638235) (lf 139100906021037) (lf 66527500755017) (lf 3539307)) (node (lf 11879653543) (lf 58829174317131) (lf 13577380161132188991536) (lf 102265050841116))) (node (node (lf 11476885643) (lf 1466419) (lf 133605361344659) (lf 778303)) (node (lf 14429659287) (lf 66524279136297) (lf 120960977551514) (lf 3547567)) (node (lf 10738679958) (lf 3825606689) (lf 1925227) (lf 3277173)) (node (lf 58827831894059) (lf 129207314768011) (lf 134706483716307) (lf 126455514972206))) (node (node (lf 9731956871) (lf 133603213631667) (lf 16443449557) (lf 3416479)) (node (lf 119307280507017) (lf 1116994424494424216) (lf 1135028616360984732) (lf 3342675)) (node (lf 1482925) (lf 56630687883271) (lf 68727060930667) (lf 3359103)) (node (lf 1417261) (lf 14832771277) (lf 13724918087124272185396) (lf 1523770)))) (node (node (node (node (lf 4764917767) (lf 1785946) (lf 4764917767) (lf 4764917767)) (lf 11142112670088899674150) (lf 13893165199) (lf 13872528070709319761976)) (node (lf 3422740499) (lf 12416622741) (lf 1777753) (lf 3244331)) (node (lf 120409073885339) (lf 4094124077) (lf 1612345298024710182) (lf 3424615)) (node (lf 819750800968704134) (lf 99135754527527676485877768) (lf 1974447) (lf 85772107743256))) (node (node (node (lf 900812294652559497) (lf 136354877866086) (lf 900812294652559497) (lf 900812294652559497)) (lf 62125695688721) (lf 63227623530515) (lf 14020102025498287898684)) (node (lf 99516339658901) (lf 101167352135846) (lf 50033349713947) (lf 3391803)) (node (lf 121508719730837) (lf 851282596235411612) (lf 13282196226605859799080) (lf 3285391)) (node (lf 12416589993) (lf 58829979607051) (lf 16175177937) (lf 1277980))) (node (node (lf 95117487743115) (lf 63225475784723) (lf 1089990970819895442) (lf 1056893)) (node (lf 12282159251) (lf 8120639513) (lf 68725718605853) (lf 3342661)) (node (lf 1318945) (lf 11806492702015035408416) (lf 1630362445917470762) (lf 3375481)) (node (lf 10994736881380184383498) (lf 1053962173263995018) (lf 134156727894226) (lf 136351119769646))) (node (node (lf 13892722831) (lf 1089973376620331187) (lf 1761367) (lf 3547567)) (node (lf 6789122479188201341064) (lf 11584834534455804051498) (lf 1859683) (lf 3473751)) (node (lf 56628003282983) (lf 127008023060679) (lf 68727060930605) (lf 3473791)) (node (lf 7315267629) (lf 15906480269) (lf 136905641320661) (lf 136351925076026)))) (node (node (node (node (lf 10134610055) (lf 133055537627226) (lf 10134610055) (lf 10134610055)) (lf 11879702699) (lf 62127843434569) (lf 136904835801273)) (node (lf 5570453523) (lf 16443154581) (lf 12691900403601361141784) (lf 3440943)) (node (lf 14698111115) (lf 68723570860061) (lf 15504007367) (lf 3178857)) (node (lf 1035927981531652230) (lf 14564335817) (lf 1892559) (lf 117657945423896))) (node (node (node (lf 5033287691) (lf 136355146301546) (lf 5033287691) (lf 5033287691)) (lf 7583703057) (lf 63228026183699) (lf 139104597410012)) (node (lf 47832447000599) (lf 100617260679318) (lf 12765570287405265141786) (lf 3522875)) (node (lf 8117414155484147122316) (lf 516143) (lf 128108608430249) (lf 3482023)) (node (lf 15637881001) (lf 120410416455883) (lf 1085497268139327664) (lf 133051376877596))) (node (node (lf 1171471) (lf 63225878437907) (lf 7852433491) (lf 3162371)) (node (lf 14429642887) (lf 136901614297257) (lf 121510733389981) (lf 3293515)) (node (lf 1297054836503805968) (lf 1679561) (lf 15906726091) (lf 3473785)) (node (lf 102816082649227) (lf 7315497035) (lf 2007157) (lf 1490998))) (node (node (lf 13892706439) (lf 3825639475) (lf 12617996333166656897094) (lf 3277083)) (node (lf 7969822190145161576584) (lf 103916399648939) (lf 194621209395299) (lf 3359067)) (node (lf 56628003266567) (lf 127007486173319) (lf 139104127639757) (lf 85771570872336)) (node (lf 11611234445) (lf 52232104534087) (lf 139104933028053) (lf 1687630))))) (node (node (node (node (node (lf 1204363) (lf 136353267253326) (lf 1204363) (lf 1204363)) (lf 15906349229) (lf 12322848423588720623630) (lf 1135043461982617780)) (node (lf 44533509398543) (lf 7852204085) (lf 119311441748119) (lf 3178789)) (node (lf 10404368996933625331722) (lf 103366643826858) (lf 1892455) (lf 3539291)) (node (lf 96218610196615) (lf 1646665) (lf 132507057627309) (lf 119856431841296))) (node (node (node (lf 13356032135) (lf 1966192) (lf 13356032135) (lf 13356032135)) (lf 792729753094504590) (lf 132505178546321) (lf 136904768684216)) (node (lf 12013723795) (lf 11437260579666835947542) (lf 136903762043033) (lf 3277107)) (node (lf 1286173) (lf 103916399665309) (lf 66528037642343) (lf 3441003)) (node (lf 3825606697) (lf 8560262142083443769480) (lf 62129722695729) (lf 136349643374616))) (node (node (node (lf 10403045515) (lf 138555109113976) (lf 10403045515) (lf 10403045515)) (lf 132503030800529) (lf 133605361377491) (lf 1139544861982818492)) (node (lf 118207768879251) (lf 3825655833) (lf 120960977617098) (lf 3440961)) (node (lf 10403111055) (lf 4094107697) (lf 1080992019110232232) (lf 3473779)) (node (lf 58827026571307) (lf 129207314800843) (lf 1666395641519816754) (lf 117659421818926))) (node (node (lf 9961593089371192508422) (lf 133602945179827) (lf 16443416787) (lf 3293443)) (node (lf 101715094462613) (lf 1116994424628740264) (lf 995415378645057692) (lf 3457359)) (node (lf 160532187676712) (lf 56630151028807) (lf 15772246187) (lf 3391869)) (node (lf 1053937981860438154) (lf 14832738507) (lf 68727329415221) (lf 138550679928886)))) (node (node (node (node (lf 2617368583) (lf 126458199326806) (lf 2617368583) (lf 2617368583)) (lf 26941189349415) (lf 14027448463) (lf 13872528070710125199448)) (node (lf 1204243) (lf 12148170901) (lf 118761685926038) (lf 3326245)) (node (lf 14698127515) (lf 102816283967642) (lf 1612345848116297798) (lf 3342691)) (node (lf 100617059360903) (lf 5973352521) (lf 1974507) (lf 131951059927056))) (node (node (node (lf 110511187435657) (lf 128658296356966) (lf 110511187435657) (lf 110511187435657)) (lf 3288719401) (lf 50033618231379) (lf 14020102025498824900700)) (node (lf 14161436819) (lf 101717107957911) (lf 1117012018828214424) (lf 3473719)) (node (lf 121506840682651) (lf 139100906021021) (lf 66527500754985) (lf 3178861)) (node (lf 12416524455) (lf 58829979639883) (lf 13577380161132188794928) (lf 113260167282716))) (node (node (lf 13624369291) (lf 32439284441139) (lf 1089990970954121427) (lf 210015311609918)) (node (lf 100615582834823) (lf 66524279136281) (lf 990912328639266970) (lf 3178821)) (node (lf 10738679950) (lf 11806492702015303909424) (lf 59930564976683) (lf 3309941)) (node (lf 58827026554891) (lf 1053962173398221003) (lf 134706483716275) (lf 128654538260526))) (node (node (lf 96216999387271) (lf 133602945163411) (lf 16443482325) (lf 3449251)) (node (lf 119309428007061) (lf 1531963) (lf 6376087639) (lf 3359063)) (node (lf 12081004712) (lf 12027736546106405347334) (lf 62129722712141) (lf 3383707)) (node (lf 3288703019) (lf 15906513101) (lf 13724936101522781667380) (lf 126456320278586)))) (node (node (node (node (lf 9597689991) (lf 126458467762266) (lf 9597689991) (lf 9597689991)) (lf 11142112670088899674126) (lf 936862535504150670) (lf 136905641238745)) (node (lf 5570224147) (lf 16443187381) (lf 66526426882133) (lf 3309867)) (node (lf 12550627475) (lf 4094124061) (lf 15638257891) (lf 3457383)) (node (lf 1035927981531660455) (lf 14027399367) (lf 1925351) (lf 100065759117336))) (node (node (node (lf 1138699) (lf 138553901154406) (lf 1138699) (lf 1138699)) (lf 7583703085) (lf 63228026216531) (lf 139104664527069)) (node (lf 954862087250813074) (lf 101167352135830) (lf 12765570287955625001034) (lf 3440955)) (node (lf 6936696433977169445004) (lf 1135011022027194524) (lf 136905372803303) (lf 3375473)) (node (lf 11879653513) (lf 12175256455500821782538) (lf 16175177905) (lf 126454307012636))) (node (node (lf 95118293049483) (lf 32439284424723) (lf 1089990970954113170) (lf 8658034801)) (node (lf 14429642899) (lf 101717107974297) (lf 139103053766869) (lf 3342663)) (node (lf 2214830105) (lf 11806492700915523780640) (lf 1630362445917274154) (lf 3408249)) (node (lf 102816082665643) (lf 1679437) (lf 134156727894194) (lf 102266795671606))) (node (node (lf 11745222795) (lf 1089971177462849682) (lf 48934106587159) (lf 3383707)) (node (lf 7969714099905612644488) (lf 11584834534455804051482) (lf 63229100089443) (lf 3490135)) (node (lf 56628540153895) (lf 118210990497927) (lf 13429788191944845393964) (lf 3506559)) (node (lf 7315365933) (lf 1695823) (lf 136905641320629) (lf 138550948364346)))) (node (node (node (node (lf 11208351879) (lf 136354072559706) (lf 11208351879) (lf 11208351879)) (lf 96218744414351) (lf 62127843434513) (lf 136905574121688)) (node (lf 10403094675) (lf 1499191) (lf 136903762043093) (lf 3457327)) (node (lf 14698373275) (lf 8389107765) (lf 15504007335) (lf 3309929)) (node (lf 1384489) (lf 15638077641) (lf 1892527) (lf 1245208))) (node (node (node (lf 2885902347) (lf 138554169589866) (lf 2885902347) (lf 2885902347)) (lf 97318524526737) (lf 12470404365078758055954) (lf 139104597409980)) (node (lf 47832446984211) (lf 1515577) (lf 121510733439179) (lf 3277117)) (node (lf 8117414157133615890572) (lf 4228341815) (lf 136905372803273) (lf 3539313)) (node (lf 15637749897) (lf 113813212455051) (lf 1990771) (lf 136349911810076))) (node (node (lf 25839664226311) (lf 11289668611578937106450) (lf 7852466261) (lf 3187075)) (node (lf 14429905047) (lf 136901614297241) (lf 139103053766813) (lf 3342667)) (node (lf 10805813401) (lf 1745097) (lf 15906726059) (lf 3539321)) (node (lf 129205167055019) (lf 6241787981) (lf 68727597867123) (lf 126456051843126))) (node (node (lf 13892968591) (lf 4094074931) (lf 12617996333166656897046) (lf 3375389)) (node (lf 1269787) (lf 103916399648923) (lf 133606435250403) (lf 3391835)) (node (lf 56628540137479) (lf 127008023044231) (lf 139104127639725) (lf 100065222246416)) (node (lf 15906218155) (lf 43435743043599) (lf 139104933028021) (lf 126457662455886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f2a424c4470919 0xd8a425c789046a 0x1d6c34e484d873a 0x2146066848e909f) (w 0x214e41185271055 0xc2242ac76f0d85 0x19d43654857814a 0x1d663ad87588d97)) (q (w 0x37400448598d8e 0x217606b800890b7 0xd8a42fc39d095d 0x1dbc34c4861894a) (w 0xcf419d87c290c7 0x219e293860e90cb 0x21a6053801d0011 0x19cc435c7770c9d))) (q (q (w 0x19dc3b6864e90db 0x1d52438c75510df 0x1dbc35948738ede 0x1b4c384868c90eb) (w 0x184a43bc35b02ce 0x19c438b487990e2 0x2243ec51510f7 0x6bc15b487f822e)) (q (w 0x220e43888669103 0x1aa234cc8550d31 0x32c15b487390e6 0x221e0258008910b) (w 0x1db4444c76f0e6d 0x149c32785b11117 0x223e19e8218911b 0x2246210842306c5)))) (q (q (q (w 0x15dc34487530e61 0x5ec10a489382ce 0x225e1368306912b 0x1de244cc23306a9) (w 0x1eea44dc64f0cea 0x2940a7489d862e 0x344248489f82a2 0x2034277881481a3)) (q (w 0x228e0e682169143 0x1f1619e83390f89 0x1a92452c2710011 0x59c13086870ec2) (w 0x1a9606f815284c3 0xd3a453c2c90549 0xa5c30348a98632 0x22b600c80329157))) (q (q (w 0x22be1cb839d0921 0x9ca388c8890e21 0x7fc31f48b18516 0x21d436148b383f6) (w 0x22de2538626916b 0x187a45cc5f30bb1 0x1fc0a748bb8a7e 0x1f0c03b8008917b)) (q (w 0x22fe19c83528f87 0x1ba2460c73d0dcd 0x1a8635086e98e16 0x1b12461c66f0d59) (w 0xd4c462c7670ed2 0x23263b786fc918f 0x1ad2339c6730d75 0x19cc38246bb8ed2))))) (q (q (q (q (w 0x232e32a882c8ce7 0x22466c8c90ec9 0x193a467c1090216 0x226c35847738ee6) (w 0x128625088609137 0x864430c6710d3d 0x1e43fe48d18d92 0x13cc40648d38012)) (q (w 0x2246bc8d311ab 0x236e08c88d9823a 0x184a354c76f0d51 0x1aa436148dd90b2) (w 0x1bca470c2a911bf 0x1dbc37746f38eb6 0x1a7c39e87748ddf 0x238e10c869f8c9e))) (q (q (w 0x1b92351c6750d45 0x136c1b148e58de6 0x23a63b4876691cf 0x1f74475c2c91055) (w 0x23be07882b691db 0x46c478c079029d 0x23d608d800891e7 0x1a2c13186650d4d)) (q (w 0x59c335868e84c7 0x19ae03b814e8ccb 0x45c347c0c30299 0x23e62f9862291ef) (w 0x23ee184804d060d 0x54a47ec049061d 0x77400448ff823e 0x21fa481c7cb1203)))) (q (q (q (w 0x1dc0a949058236 0x1f72484c11b120f 0x1fc0a9490b8676 0x243e35d86aa921b) (w 0xd4a488c5f30bad 0x4640a648d191a2 0x24563b786e09227 0x1bc437fc7690dfd)) (q (w 0x246638a8512922f 0x246248dc5f30c3d 0x195c41549198cde 0x247e32c882a923b) (w 0x2e2356c84f0d59 0x4d614c8471026a 0x20cc14cc437102d 0xc6418b87c09067))) (q (q (w 0xd4c42a876c909f 0x2486191876d8c9e 0x248e3f783170f6d 0x24963dc8323107d) (w 0x2092493c5270a25 0xa3c05c492989ee 0x1dde3858776851f 0xada48ec91d104d)) (q (w 0x19c439d492b84d6 0x20b426a8814925b 0xd84215492f8f6a 0x177c309442b86be) (w 0x24ce3b787229263 0xba6175816b05d1 0x1342175c23106a9 0x1d1249ac3a9085a)))))) (q (q (q (q (q (w 0x24e635b89378eb6 0x5323a0c76f0e81 0x24ee066876f82be 0xf4a391c8550e45) (w 0x215626584d107ce 0x92249ec6750e95 0x6bc0cb4249836a 0x1f6c0bd8816832f)) (q (w 0x25064998764927f 0x250e3a187690d55 0xc224a2c7550c29 0x1d5a4a3c28b0526) (w 0x1b0c1a8475791d2 0xd4445a82f69293 0x86c35682a49297 0x25363268259039a))) (q (q (w 0x253e3fe84f11029 0x1a1c4a8c7610cb9 0x73c4a9c1670002 0x1f44694955838e) (w 0x25663b4874292af 0x1d524adc8730549 0x73410d495d8e82 0x1d0c3b4871292bf)) (q (w 0x85c34c835292c3 0x197c32e800092c7 0x197e35d87128cbb 0x18524b2c8e90e71) (w 0x1a6a439c2a910e6 0x25a635a89678ed2 0x1e9a4b5c13309d9 0xbe23d3c2c70592)))) (q (q (q (w 0x25b61a888b5916a 0x25be32686490632 0x1f563fa81cd0fa9 0x209a4b8c11f0995) (w 0x5ec15449738ada 0x193412c82fa92eb 0x25e60bd821a92ef 0x18ca33ac6750d79)) (q (w 0x2ec0a946bd8bbe 0x235e03e88d692f7 0x5424bec17b0a29 0x19c4357497f80fa) (w 0x96418787ec9303 0x17224c2c24d1307 0xd524a1c2a51286 0x149c4a249878592))) (q (q (w 0x262e29386149313 0x1b862d888890dc1 0x18f2444c6710d91 0xc5c4a5498d8bba) (w 0x16b24a5c64d0c92 0x222439d498f90a6 0x177418886408e77 0x243e48782a49113)) (q (w 0x131c473c4d711cd 0x264e46a87fc9323 0x5324bcc64d12f1 0x11b430149958152) (w 0xd4446f82a6932f 0x25360bd894c9333 0x26323a1c9670e85 0xc2a4b3c5c50ad6))))) (q (q (q (q (w 0x484265498d8982 0x267639e87289337 0x18f24cfc5590d72 0x1c5a4d0c6430536) (w 0x145415287179302 0xa6c30149818c9a 0x25da4d1c6430c7a 0x5ec0e685150cbe)) (q (w 0x96417b465f89ee 0x269e0e68556934b 0x1aac4d4c7690e49 0x26b623384529357) (w 0x1d163a2875b0e4d 0x5924d7c5c50aa6 0x19d417a49b189be 0x26d61fb89569367))) (q (q (w 0x5ec15249b7929e 0x26ee08b87ec9373 0x1e7a4dec46f0c85 0x8c43c749bf817a) (w 0x83411987d18fa2 0x1f4642587d09383 0x18d24c5c6491315 0x149430f49c38ada)) (q (w 0x1f40118152938b 0x27261cc8382938f 0x14524e5c493091e 0x1c9438a855907fa) (w 0x1a6c34e866d0cde 0x193427b81cd0436 0x19be22384d087fb 0x1c52392c56d0b5d)))) (q (q (q (w 0x22040cc47158eb6 0x2206026814e8eb7 0x273601180270925 0x123c4e7c46b06c5) (w 0x105a4e8c3ed115e 0x172a4e9c01f004e 0xaac27b86b1127a 0x27560138490927b)) (q (w 0x123a4ebc7430b95 0xf9c26549d98732 0x277608c815293b7 0x277e23683a306c5) (w 0x8524f0c37b0925 0x93415e46ad8d5a 0x27960b482ec93c7 0x177c309895d0b91))) (q (q (w 0x15a42cb850292bb 0x189c14b860493cf 0x14242aa49e98c3e 0x1a6c39485ad042a) (w 0x19dc33686710e6e 0xbe435986b50d72 0x1934324831d0ada 0x259c2a94509839a)) (q (w 0x144c38b82a88cdb 0x1ace2ee861e8ce3 0x151a394c28b05c9 0x259e30f8623037a) (w 0x6624f5c99d0aad 0x1d6c15e49ed835e 0x3540a680ab13df 0x19dc3b2863493e3))))))) (q (q (q (q (q (q (w 0x44a886ce8cef 0x166c28046cf86b6 0x254a4f9c59f12a3 0x181a4fac24f04ae) (w 0x53a4fbc6390536 0x13d42eb49f980d2 0x27f613682bc93f7 0x190a4ffc26d061d)) (q (w 0x11b431e4a018622 0x204c27988029407 0x193435682aa940b 0x135431a46ad82f6) (w 0xcda503c6490ada 0xe02504c6390536 0xd8427543818732 0xf0426644e989d2))) (q (q (w 0x128406844eb89b6 0x282e23785d481a3 0x28362a184a30c3d 0x283e30f81bd0c45) (w 0xd524ecc9d90925 0x59a46fc2a711be 0xfcc044426384c6 0x276c2684a1187da)) (q (w 0x284e13685da93b7 0x12dc50ac6ff0ee1 0xec43674a178c9e 0x13c1e943ab8756) (w 0xd421d8c4cb098e 0x180a50cc6550646 0xd4250dc2910ba2 0xc2246ec65911ba)))) (q (q (q (w 0x19dc37e4a1d823e 0x15b42a94677896e 0x10e421786ce8dfb 0x22c00b8032885f) (w 0xde4249408b811a 0x1dc63b8864e8873 0x1c142e2870b0e91 0x21b64368704943f)) (q (w 0x175a510c16302a1 0x43c0a74a2384da 0x289e12685d8944b 0x93444dc89b054d) (w 0x1a40b181489453 0x1dd63ba864e9457 0x1b9e20586e70e7a 0xc2a39ec5dd144d))) (q (q (w 0xcec1534a278622 0x28be0f089fe945b 0x1dde32787770ded 0x1d9c518c7690ee1) (w 0xaea317c62f0ecf 0xd6a519c18905b6 0x1e40a946d58daa 0x28de0aa814c946b)) (q (w 0x229237bc70b0ded 0x19d43bc4a3983c2 0x1ac251dc64f05f6 0xb3c44d46b18d9a) (w 0x5540a846cd817a 0x1234012848e947b 0x28fc1c1848c947f 0x662521c4951483))))) (q (q (q (q (w 0xad415b8a458046 0xadc0b58a44948f 0x222c3274a45856a 0x2926293850e9117) (w 0xada525c1b50575 0x99c2eb4a4d8152 0x1b441ad4a4f8bee 0x1ad651886b48da3)) (q (w 0xa6c1844a3185f2 0x294e29b861e94a3 0xada52ac5f30c79 0x6cc2a34a578c36) (w 0xd6e369835a8367 0x181a369c4f50ba9 0x29662ea85db0522 0x143c28a81a50a69))) (q (q (w 0x296e2548622834b 0x1342382c70b0e09 0x1ad417b470b8246 0x193c50a84b88d6b) (w 0x101252ec101142b 0xde42464a5f86d2 0x298e07f814c94c3 0x29960a6804702a1)) (q (w 0x2372533c08102a5 0xb1c1aa48dd85aa 0xadc01182b494d3 0x6c60d888ac94d7) (w 0x27da050c0a1051d 0x196c413428f88de 0x219e32b8866915b 0x22a24fbc0cf1465)))) (q (q (q (w 0xcec45348a98672 0x248632a8920914f 0x2333c6670001 0x198400046698cd2) (w 0x633180008cc3 0x59a331c68702cd 0x1a2c0b346878d12 0x59e34681668d13)) (q (w 0x193a1cac6d90729 0x1da4340464f8ef2 0x1a2e3b0870c8d03 0x1a4233cc7610cf1) (w 0x1d84349468d8ec2 0x19863b186608d23 0x1b42343c7530d0d 0x1cd400046938ea6))) (q (q (w 0x1a2639a86888003 0x199a368c7090db9 0x1c241ad46678e12 0x19a6360866886b7) (w 0x22a2360c4671435 0x125c1ad46d98caa 0xebc52f44978932 0x1b7637f86e28933)) (q (w 0xaf2384c2af1161 0xc5c1a8470d803e 0x114405785d68e6b 0x1d8600e80e28ea7) (w 0x27ba3b1c9ed0579 0xcda3b4c0050152 0x7ec0f3477983f6 0x27b618783091153)))))) (q (q (q (q (q (w 0x1b0a50dc007015a 0x222c2d74a3390de 0x47c1e184cc94bf 0x29be472840a94db) (w 0x176a505c4651415 0x16ba538c5d708ce 0x81c2c44a73847a 0x4341844a758c82)) (q (w 0x18d446684ba94ef 0x29e618e84d50202 0x29ee06d80d50011 0x1b4a2d5c88b0b55) (w 0x28cc1aa46d3885a 0x29f605484509117 0x79a53fc4f50bb5 0x19a43874a8191f6))) (q (q (w 0x2a1602481e69507 0x21661aa88590c29 0x934543c42d0bb1 0x2a2e16982609513) (w 0x29fa546c0050249 0x21da53fc24d085a 0x9344fd4a8f8392 0x9bc06a82b693f7)) (q (w 0x297e2b68a5e9523 0x124a549c1ad0569 0xdfc2494a958896 0x1b9254cc0dd152f) (w 0x12da372c5c5126e 0x1b2c1a846dd8dba 0x15b41d786769537 0x12dc38287188cef)))) (q (q (q (w 0x1c661d783690a1e 0x1dae3b586cb06ad 0x1c8238fc35b0e3d 0x267437a46698cd2) (w 0xda427b847d0aa6 0x54237ac437075e 0x47c2664a9d80da 0x2a8606d8150953f)) (q (w 0x21da551c0bb02a1 0x18f2552c5750ae6 0x17f431e4aa794ea 0x2aae18c876c9553) (w 0x2ab61aa873b0b61 0x193419188c7140d 0x1da60578768918f 0x2abe07f824d0611))) (q (q (w 0x124a50fca1f096d 0xebc50b4ab18042 0x13842718362942f 0x2ad633287329567) (w 0x1152501c46b1405 0x2ade248848d0152 0x175255cc0cd0921 0x124255dc5f90886)) (q (w 0x17ec2eb4abd81a6 0x2afe1f483d28bf7 0x1024202803d0775 0x2a5e0708a968777) (w 0x154a560c3650921 0x1c821edc3e307b6 0xdd424643e38cca 0x2b161e684cc9587))))) (q (q (q (q (w 0xcb40f34ac78246 0x18e41844ac9861e 0x22ac5224acb8bb2 0xdfc2484a458c0e) (w 0xc2c1468276959b 0xa9a568c30f159f 0x44c1854ad3849a 0xada56bc1e115ab)) (q (w 0x2b6e0528ad98156 0x2b7611d82d30db1 0x286a56fc36908f9 0x2b8e2298ae1815e) (w 0x2a94169823b069d 0x18d431985eb0bd2 0xd7c1cb8ab695cb 0xd7c1ba8ab695cf))) (q (q (w 0x2bae21685c895d3 0x2b4576c3d30999 0x2bbe1d88453000e 0x5ba578c26d0569) (w 0x22241a84af3865a 0x28041a94af590f2 0x2bde15f83509403 0x136626e84d906c5)) (q (w 0x74e343869503a5 0x53a34ac3770921 0x160c31e4af980ba 0x10b41d4866c95f7) (w 0x9e2336c4cb099a 0x2bf615e82bb0516 0xd8a57fc53f06c5 0x2b32580c4a3093e)))) (q (q (q (w 0x12a41b14b0381c2 0xfb44264b058956 0x14fc4f4484d88d6 0xc641a84b0786be) (w 0x2c2e18c88be9613 0x8c0d782b10329 0x1882586c4910a46 0x189a587c5ff05b2)) (q (w 0xcb43214b0d961a 0xca43204b118afe 0x2ac13b4b138bfe 0x171258ac3070616) (w 0xaf258bc773126e 0xa6c3024b1984d6 0x2c7616e86269637 0x6d43134b1f8a76))) (q (q (w 0x2c8e13580089643 0x1ddc56fc43715bd 0x295e52b85d68eef 0x2c9613681db060d) (w 0x16f2593c8e714a9 0x161e2c38b29848a 0x131a595c2070c81 0x2952596c3f107d2)) (q (w 0x2cb45804b2f89b6 0xfb41b14b31888e 0x2cd613683089667 0x2cde2fb82690bb1) (w 0x2cbe5808b31165d 0x295431f832f09cd 0x161431f4b318be6 0xd8c2c18a549673)))))))) (q (q (q (q (q (q (q (w 0x2cf622288e71677 0x151a3a9c7530ba9 0x17f44b34b3f8372 0x14dc0cc4b4186be) (w 0x15fc31f4b438a82 0x239c5548362968b 0x177415f86249553 0x2d261af84e6968f)) (q (w 0x2d2e11b823b0cc9 0x5de29781770a21 0x17b2130c27d04c1 0x273a13ec35b0e9e) (w 0x29d452a452f87ce 0x29d62f983bd097e 0x2d3622580d9091d 0x9ca5a7c44b091d))) (q (q (w 0x9c41874b51851a 0x21c6438861496a7 0x156212fc6a704bd 0x118c22a46a783a2) (w 0x12440548a6096ab 0x29421c437986f2 0xc441a94439815a 0x1d2637b874894c3)) (q (w 0x2d5e1b085831345 0x2d6629d82e30c4d 0x11fa5adc3ef06c5 0x128455c4b5d886e) (w 0x2d7e45283089573 0x26225b0c0d50299 0x245c241498990de 0x19cc17c4917896e)))) (q (q (q (w 0x2d9612682b496c7 0x187a5b3c6370c3d 0x1caa5b4c63d109a 0x37c1724b6b8dd2) (w 0x2dbe30b863c96db 0x18125b8c4630761 0x5425b9c62108da 0x17a45524b758196)) (q (w 0x40425c45e98bd6 0x2de6476861096ef 0x13c4502866f1035 0x2dee0548008940b) (w 0x3740a94b7d8046 0x2e061bd849096ff 0x1a46331869103a9 0x13425c1c1dd0615))) (q (q (w 0x104622484930822 0xc3a3f2c2d50fc9 0x1cec3924b8583c2 0x8ac11786628e77) (w 0xc6445a8b0a970f 0x2e261f08578916b 0x2e2e115822f02cd 0x2e36185828d061d)) (q (w 0x17525c7c1150615 0xc2a5c8c46d08c6 0x30c0a94b93865e 0x118c2284b958232) (w 0x2e661468640972f 0x251253ec46314f9 0x29bc56f46ef8dde 0x9c4184494586d2))))) (q (q (q (q (w 0x8cc293885894df 0x6fc1d2808a90b3 0x17dc2eb408b811a 0x842484b9b84d2) (w 0x1b4c37e4b9d82a2 0x23b4253879e8da7 0x6ec01a4b9f858e 0x1c420b403581e6)) (q (w 0x239c26540f386f6 0x2e8e23584ca9743 0x25643364ba586c6 0x25842e2466d9352) (w 0x2e9e2ee862492c3 0x1b6a5d4c29104ed 0x2df424846db8d0e 0x2e8c2474bab891a))) (q (q (w 0x14525d1c0a70156 0x2eb615487178e2e 0x20b25d7c6a3042d 0xf942144bb18dfa) (w 0x277606b89dc87cb 0x253c26c88e7109d 0x192416389989767 0xa3419b49998c9a)) (q (w 0x26625dbc201176b 0x2eee3da8bb9862e 0xc3c188824d1331 0xacc1874bbd8616) (w 0x237e16388de977f 0x12425e0c8e106a9 0x216c4504bc396aa 0x53c08f89bb0236)))) (q (q (q (w 0x2242dc7ed02a2 0x11945994bc5814e 0x9ca599c4d1099a 0x2f1e2ed85d50522) (w 0xb7c0b24bc99052 0x2f362ed88289797 0xc5c16388e106a1 0x2362470c64d0c92)) (q (w 0x27740a8814f01ba 0x244a5e7c993129e 0x1ec004891381ae 0x264c4a78bcf00ee) (w 0x2f4e22489ca97a3 0x1dc03d81450012 0x2f444c9894f0b3e 0x214c3384bd58b42))) (q (q (w 0x66c0d7862711d6 0x20a2338c64d02e2 0xa9c12685db1306 0xd5436186a91307) (w 0x19c41138229058e 0x12241cd84d100a2 0x19241b283830916 0x167c41189f30c9a)) (q (w 0x2f440aa8595104e 0x1f74066879f0176 0x2408e815301be 0x264c5ea894f13ba) (w 0xb1c15346718b42 0x172c4ac86ab17af 0x2ec326898517b3 0x37c3ee80cd0f3e)))))) (q (q (q (q (q (w 0x13dc4c98bd502a6 0x167c411859b104a 0x9645ec4bdb8b42 0x13dc5ed81dd0fda) (w 0x21242468829085a 0x20942cf88230c9a 0x3343cf80bb0b36 0x4740a980df0fba)) (q (w 0x2f544a789dd0012 0x19c633885a11326 0x262c3af86b11305 0x144580882b11d6) (w 0x125424384d113b6 0x2ec06f87dd0ce2 0x1934004811d02a6 0x209c2cf882313e6))) (q (q (w 0x253c5ea89dd0b2a 0x176a338c5a11326 0x9644c1c829088e 0xa442ed4bd9849a) (w 0x254a5edc4470baa 0xddc4734bdd83e2 0x10b42ee84930c82 0x2f7e27b85cb0b8e)) (q (w 0x111c5ed82730bb5 0x16bc1fc86fc97b7 0xbdc35c892d133a 0x1934324831d0ada) (w 0x8042ff833487f3 0x2cb44d1863d0c86 0x264447383d306c2 0xddc11483f9105a)))) (q (q (q (w 0x1ff44e68493044e 0x3fc0018595104e 0x1fb45ec810f0f6a 0xa7c5ed882909ee) (w 0x19c406e8153023e 0x253c4c98bd513ba 0x208c2cd882513e6 0xbda1fcc5a10b3e)) (q (w 0x172c3a58675062e 0x20a427b83f9085a 0x193414f8bd917b6 0x20942cf882313e6) (w 0x1fb407f89dd0b36 0x54c08787b5023e 0x2f544c9867101ba 0x252a1fcc5a1129e))) (q (q (w 0xaec126894b857e 0x1f740c78b2d857a 0x3fc5e8815507f2 0x43c3da811f0fda) (w 0x264c33880dd02a6 0xfe62d0894f17aa 0x186c1bb80f1095d 0x1754249848f08da)) (q (w 0xaf415d8279088e 0x15b44164be181ba 0x267449b855517be 0xbec27b86b90d6e) (w 0x1f745ed8bd91052 0x7a40b681fb17c2 0x1fb41fc81c30442 0x3740a980ff023e))))) (q (q (q (q (w 0x2f544ee86710006 0x208c413882517a2 0x16542cd894f1326 0x19342d089f30b3e) (w 0x8860ee8ad083d3 0xfe6326864911bd 0x123c4ed83991749 0x236c4a746718926)) (q (w 0x2e964ed8ba491bf 0x1cee11e873b1615 0x192441588eb1261 0xaec1458be09263) (w 0x1c5c1554bd1857a 0x37442e471789ee 0x2f7e2ce894e97ab 0xbe2541ca8309f9))) (q (q (w 0x7344124be192d2 0x2f962cc882497c7 0x3740a84be7839a 0x55c4704be98012) (w 0x42c0bd87b511c3 0x37c004879f0fba 0x216c05d80dd019a 0x22844db8151029e)) (q (w 0x2f7c41181e90f96 0x2fae15e87dc90b7 0x218c10c817102f6 0x56418b88bf0d86) (w 0x2ac3c487b50462 0x17403a89bb0212 0x216c06b8151029a 0x19343248bdf1046)))) (q (q (q (w 0x7a43e588a1129e 0xc5c0ac88be90b7 0x2e7e5cf87dc97bf 0xdec4f084630921) (w 0x2d844ab814e97db 0x1f4550495787ee 0x216c4ab88db1543 0xf1c5f187ec92af)) (q (w 0x85c0e184d1061e 0x56c1aa86c310c6 0x29c054879f058e 0x1934324814d0186) (w 0x1744ab87dd10b6 0x8c41fb807d11a6 0x7a43e580750f12 0x2fc627a855897df))) (q (q (w 0x208a5f7cbef029d 0x2fd60bd8bf38b3a 0x255c3ee81e90f96 0x324470879e97ef) (w 0x1ed403e81510176 0x47c08788db0fda 0x2fdc4ab87dd10b6 0x72c33348e197de)) (q (w 0x19d41a782f91716 0x1c6c12b824f0d96 0x193432485151302 0x243c17b471b82f6) (w 0x5ec38d84f517b2 0xd941bf8b9f1046 0x1f2c3268493091e 0x2c3ee899303d2))))))) (q (q (q (q (q (q (w 0x93412c8bea8e37 0x1b0c43a82f7121f 0x8c42238bdf1052 0x8418b87890926) (w 0x1fb43da806d003e 0x47c08788df028e 0x1f2c326864901fe 0xfe24abc99303d2)) (q (w 0x8c40ad8829130a 0x12c02487890cde 0x1f743cf800900d2 0x37c06e80cd01ae) (w 0x2f3c4ab814d0176 0x1f2c42d88e11326 0x25a417a43f983d2 0x532470c21710b7))) (q (q (w 0x4740a7495781ae 0x6bc13c82b692d3 0x260657e819902d6 0x2cb24c2c2330429) (w 0x23bc42f4b2d82aa 0x20b431e8a550ba2 0xfbc210884b0a12 0x110c42688af06c6)) (q (w 0x3fc2498491082e 0x7a43e583f90282 0x5c44a582ba8843 0x17444b388530a26) (w 0x50407f8155090a 0x934283882707f2 0x219c41548ef86ca 0x175424a85dd0be6)))) (q (q (q (w 0xfe40a088ef091e 0xc7450348ef904e 0x10841b888ee9297 0x141c2a68501104e) (w 0x1adc3ac86b910f6 0x734326824d05f6 0x20b407f81e90f96 0xbec43a87651296)) (q (w 0x19344c089ef049a 0x1ed440a804f01fe 0x73428388270216 0x2408d87ed0f96) (w 0x7a41fc814111b6 0x7a411987ca86e3 0x23ac42986108843 0x175c2ee85f31056))) (q (q (w 0x20a4284882d0c92 0x1d6417d824d12ee 0x85434d869d0d76 0x14041b887dd02f6) (w 0x3fc326854d039a 0x1fb408587b50f96 0x10840f480090236 0xdc65f28507104e)) (q (w 0x14260be817512a5 0x1674411859306e1 0x197c2808bcc86e3 0x7a43e588230a9a) (w 0x27bc07f87dd17ca 0x504249836503d2 0x26ec05580ad07f2 0x139a1b8c3710872))))) (q (q (q (q (w 0x10e6320863f07e2 0x216232fc5d705fe 0x24e42e248ef85aa 0x8d43c0493985f2) (w 0x25de12c85c89297 0x18f418885dd1271 0x22d249cc64d0c86 0xfe40aa864d0c92)) (q (w 0x7a43e581cd0842 0x17cc477882a916b 0x4bc22a879f0c82 0x1924087815f025a) (w 0x1f2c1fc81550c9a 0x2d6c49c412d83d2 0x20a420b84f7115e 0x49422384c50982))) (q (q (w 0x73445a882d025a 0x1400180ff0fda 0x12544f0842d17da 0x7a43e5837b0922) (w 0x164c4138599104a 0xfe40a0859d1046 0xf9c500412d86e2 0x10642b5841707aa)) (q (w 0x1b2c49685b10b5a 0x214c433875f0eba 0x197c2ee85f31056 0xfe40aa864d0c92) (w 0x43408f84211046 0x1d74463882c8ebb 0x43422a88150f6a 0x209c210812d023e)))) (q (q (q (w 0x164c2ce88250a02 0x278424884950b32 0xc002837b17da 0x554324814106e2) (w 0x19245e0412d87f2 0x10841fc81550c9a 0x4b435287dd02f6 0xb1c05d81e90f96)) (q (w 0x1a943ee80cd0f3e 0x4b60968153025a 0x17221b8c12702c9 0x1a8c10a475d92b2) (w 0x22d612c82a48ebf 0x2ef2463c3c90011 0x8cc53448ef82aa 0x26ee0f487ca9273))) (q (q (w 0x852096c12d17e5 0x13dc4cf46998d32 0x280618587ec933f 0x4b4503c593104d) (w 0x29a64578b32825b 0x2d6e1d0839b0921 0x96441484470e35 0xd4c361887505ee)) (q (w 0x5543268649062e 0x1fb446f80ff07f2 0x253c08787b5023e 0x54c210871b853e) (w 0x8c43e54bbd825a 0xb1c4b64bc183d2 0x1e240b1879f062e 0x1934324871b1782)))))) (q (q (q (q (q (w 0x1fb407f83f902aa 0x253c08787b5023e 0x25b62c788248e37 0x209c38d8bc1839a) (w 0x1fb40f487cb177a 0x4b44a78153023e 0x7a45e087ca8e37 0x2ef64a7811f0fda)) (q (w 0x14542ac89a90e25 0xff427b84030802 0x5c44e684471052 0xff60f487cb129e) (w 0x163c412850117a2 0xfe45de85911046 0x237c08f87fd0fda 0x2cb41fc4401929e))) (q (q (w 0x1884496898e8807 0xd7417b81b30d72 0x20b42b5858d063a 0xa440f186410ad2) (w 0x9e4156816d051a 0x7a43268649049a 0x140c41384210fda 0xb6442c882a83c7)) (q (w 0xfe40aa864d0c92 0x163615f81e90f96 0x25ba389c0610431 0x18f42b4882d0386) (w 0xbb4580861b0b02 0xafc078858d02de 0xfe40aa81e3056e 0x12544118189104e)))) (q (q (q (w 0x111c28180271756 0x1fb42018193139a 0x7341fe41e3929e 0x131426081e3104a) (w 0x100c0c989cd1046 0x1ed438d87dd0802 0x7a43e587ed0ffa 0x43c08f88df01fe)) (q (w 0x4b44a78153023a 0x23ac4ad898a83c7 0x78a1fec64d1056 0x78e096894f13ba) (w 0xd8c24a83751091 0x17642ee846f0c26 0x20ac47582a7049a 0x1f7405d864d0c92))) (q (q (w 0x253c4ed84cb01be 0xfe40f18141025a 0x176445886248803 0x14641ba836308de) (w 0x1d642008b011092 0x156439687270d62 0x37c5ed84f50a02 0xbbc1d489db0996)) (q (w 0x20940f487cb039a 0xfe40a084d1079a 0x78c06b80dd0012 0x1eea200c12d129e) (w 0x155c17a856d063a 0x1abc355899d0d76 0x20b42c882c7054e 0x19341ba8ba109b2))))) (q (q (q (q (w 0xfe40a080bb129e 0x1f2c0e680cd0f3e 0x1f74414825903d2 0x2c0424681e301be) (w 0x5ec38b431d825a 0x12341b2831d1046 0x7a43e5864d1602 0x1f7441482590176)) (q (w 0x20b218ec1e301be 0x184c49885dd0c7e 0x2ecc1ba848d092a 0x15ac27b83111046) (w 0x1d542ab855905ea 0x1aac354899d0d76 0x20ac47582a70d5e 0x10044148259063a))) (q (q (w 0x1f2c3268649039a 0x37c3ee80bb03d2 0x20941d489db0996 0xfe40a084d1079a) (w 0x78c06b80dd0012 0x1fb218ec12d129e 0x1344028831d11de 0xfe40a080bb129e)) (q (w 0x37400480df0fba 0x78c066879f01ae 0x177c3ae431d825a 0x18fc153882d0d56) (w 0x14e42c4882b11d6 0x2ec32685230b22 0x122c21680df0fba 0x111c282882903c6)))) (q (q (q (w 0x253c18e844106c6 0x5ec49e4401825a 0x188c2a544038c9a 0x148c200859106ba) (w 0x209428284031046 0xa440ca830b03c2 0x5ac0b6828d0516 0x7a43e5824d04ee)) (q (w 0x1f741fc81410176 0x35c06e800901be 0x78c2458487085a 0x253c18e84471052) (w 0x1aa44a44195825a 0xfe40aa864d0c92 0x14f40b744018622 0x184226cc8e70652))) (q (q (w 0x20b42ef86bd0eae 0x5c4291852509b2 0x20ac47584010552 0xc444a7864d0c92) (w 0xa4c17244d989a6 0x2c6a29ec623141e 0x5ec41145818c72 0x10044ba88228b1b)) (q (w 0x1f2c32688eb09b2 0x13342c0853d03d2 0x78402881d90a0a 0x2ec0ca830f0612) (w 0x1f741fc8141019a 0x35c06e800901be 0x11040f1848b090e 0x253c18e84471052))))))))) (q (q (q (q (q (q (q (q (w 0x14e45864195825a 0x18b44d1882c8803 0x155c17a85c90ad6 0x1aac4ce86bb12b2) (w 0x100447582a70d5e 0x14140e684031046 0xf0c1e68363104a 0x1f2c32684cd0752)) (q (w 0xfe40a080bb03d2 0x10b406b80dd0012 0x964220848b090e 0x111c41481950fda) (w 0x37c3ee894f063a 0x2eea1e1c12d03c6 0x137c066879f02aa 0x25642e485df105a))) (q (q (w 0xfe447582a70d56 0x964216864d0176 0x37c3ee81950fda 0x111c414882b03c6) (w 0xf0c096894f063a 0x100e49488228803 0x136641683191331 0x1aa632688c317ad)) (q (w 0x13661fc815509b1 0x5ec31385391045 0x193415382ab057e 0x1eea38bc1e90f96) (w 0x187c29f8bb91272 0x1aac4ac85c90bba 0x136426f88e70e2e 0xf0c20086a90d8e)))) (q (q (q (w 0x20a40ca87ed04b2 0xc742168487088e 0x253c0aa864d0c92 0xfe405d81e90f96) (w 0x3343cf80df0fba 0x16f2096c12d03c6 0x123c415861d13a2 0x177c15d84c9104e)) (q (w 0xea42b5856d085a 0x172c2e3822902e2 0x85c10d85590aaa 0x1adc430899d126e) (w 0x17432682f50d72 0xfe409681450286 0x7a43e581cd129e 0x7c4f741958632))) (q (q (w 0x7a40ca824d121e 0x13dc1fc812d028a 0x96442d41959046 0xc640ca87dd12f2) (w 0x4b402e864d039a 0x65641181e90f96 0x25642ac89350b95 0x13dc4bc869b1352)) (q (w 0x2e8c4ed896a83c7 0xa3413b84491336 0x78c0e1830f0616 0x4b40a1805d0fba) (w 0x20a40f487cb07f2 0x844e4431d929e 0x5921e1c493091e 0xe0c2488401894e))))) (q (q (q (q (w 0x13b435e835d1056 0x12c26684d30266 0x50c324800900d2 0xfe40a283c30882) (w 0xc444a7882d025a 0x7c57b82ba8993 0xc2c13583110992 0x5543268649061e)) (q (w 0x6543f6831d0286 0x1d943a586cb105a 0xf0c21685cb0e82 0x13dc09683f9028a) (w 0xd42264c8291046 0xfe40aa864d0c92 0x18742de44d9857e 0x136431686131056))) (q (q (w 0x209c24882bf092a 0x15b401082bb14d2 0x7fc0fc81710752 0x86c2ac85550012) (w 0x13240e1804903ce 0x1b2c351899d0eaa 0x172c3a587470e82 0x1743268649063a)) (q (w 0x10b40f487cb0286 0xfe40a283c30892 0x208c27b854d025a 0x20b441481950fda) (w 0x124454431d929e 0xc74126830f0612 0x7a441481950fda 0x20b41fc812d0286)))) (q (q (q (w 0x24e43cf41958a9a 0x24c42c784a7104e 0x1a7443187590d86 0x12443ee849512f2) (w 0x2400f8021057a 0x93418781c30092 0x1740aa864d0c92 0x208c0f487cb0286)) (q (w 0x209441688290892 0x5141e18447032a 0xc764a7812d07f2 0x14a428983670ff9) (w 0xb2c2698635154a 0xf04413879f099a 0x179c580858f094e 0x172449882a50bca))) (q (q (w 0x23a43ac88c30e2a 0x25e434d869d12b2 0xaf418887dd02f6 0x17432686490612) (w 0x208c0f487cb0286 0x20944168829085a 0x70c18e8447032a 0x842488495003e)) (q (w 0xf0c22480490012 0xfe40968145129e 0x163c2a386208597 0x1a743ac89310946) (w 0x25e40b5828b0522 0x1f2c02e87dd04ee 0x20a4224882303d2 0x111c0ca8825105a)))))) (q (q (q (q (q (w 0x4b41fc81450786 0x20aa264c495129e 0xafc0b782dd12ba 0xb2c26482bb04ca) (w 0x7c0108491092a 0x70c02481db0012 0x20a4224842d0c92 0x111c0ca8825105a)) (q (w 0x4b41fc81450786 0x219a165c31d129e 0x844138491092a 0x134c56380090b1e) (w 0x1d043aa87650d7a 0x208c32485df0b92 0x20b44148449085a 0xb2c1858311063a))) (q (q (w 0xf0c2238195104a 0x4b40a1894f028a 0xfc42b4431d87f2 0x27a21e0c3c1099a) (w 0xf041b18b0116b6 0xb2c18e882b0993 0x209428184410286 0x5141e18447032a)) (q (w 0xb2e4a7812d07f2 0x140c0ca84c91049 0xf0c2208143088e 0xfe40968145129e) (w 0x9644758942832b 0x7a43e5864d02f6 0x260400f8afc863b 0x20ac2ef831c8993)))) (q (q (q (w 0x70c42d821a863b 0x5ec12c831d032a 0x1fb418c84c90fba 0x174326882d0596) (w 0x10b441181e90f96 0xf0c22388290892 0x253c09683f9028a 0xb2e24a8ac0832b)) (q (w 0x209c29383fd0a26 0x2094357887b0b1e 0x20ac475894d054a 0x208c0bd805d0c9a) (w 0x13243ee82590f96 0x111c41481e90892 0x4b41fc81450786 0x1aca18ec7ed129e))) (q (q (w 0xd8c58085c916b6 0x209435584eb12b2 0x174326894d054a 0x5ec220842d0286) (w 0x1f7412c87cb1046 0x20a40f484490992 0xfe40a283c3088e 0xc743f6894f025a)) (q (w 0x2d6c31343fd832a 0x78a26cc3631602 0x13642758825039a 0x96418e83fd057e) (w 0x1743f684c90fba 0x208c0f487cb0286 0x111c41484490882 0x4b41fc81450786))))) (q (q (q (q (w 0x1e220f1c94f032a 0x1b41a9831d8462 0x12c36283110012 0x160c266866d0c86) (w 0x554326864909b6 0x253c0f487cb0286 0x160418543fd87f2 0x240258049099a)) (q (w 0x2d6c248861f0042 0x11040a183631602 0x5141e184470892 0x78c4a7812d07f2) (w 0x168c27b83fc89b3 0x7a426c84eb104a 0x20a422488230286 0xfe40a283c3088e))) (q (q (w 0xff64a78195025a 0x3c447582bb0fb9 0x124424a84af10b2 0x12c004801f0042) (w 0x136c5ab84cd104e 0x554326864906ba 0x208c0f487cb0286 0xf0c22384490882)) (q (w 0x65409683f9028a 0x13661fe882b129e 0xf4c55c89b10999 0x50c001806d0042) (w 0x253c0ca83f9025a 0x7a42d1450389b2 0x157c360863e8b03 0x21da2f2c30b0612)))) (q (q (q (w 0x7cc1f085e10bc6 0x16b42d885c902ea 0x1d04496824d0432 0x1b0c364830f10c6) (w 0x8cc4b183530386 0x149c2c085e50622 0x5543268649104e 0x7a43e5814300ba)) (q (w 0x111c414842d1046 0xff441581e3032a 0x110426c8363070e 0x4b40a2894f0786) (w 0x6dc07d43fd87f2 0x16f40b784a10492 0x18ec146832d02ca 0xc3c18584df026a))) (q (q (w 0x1a40258049099a 0x50c0f485030012 0xff42c781e30892 0x13641b18b5b115e) (w 0x5144a783c30882 0x4d60ca83f9025a 0x124c24783751749 0x6de2c88134832b)) (q (w 0x137c1ba8ab902c9 0x234a0f1c8e709b6 0x1a40f14249883e 0x50c0258135099a) (w 0x78e1fc812d129e 0x270c0e683111401 0x1ce435188e9042e 0x78c41687250e7e))))))) (q (q (q (q (q (q (w 0x13342698597104a 0x50c02e864d0c92 0x12c09a894f07f2 0x7a43e582350092) (w 0x1c03487890492 0x4b40db88270006 0x926119896283c7 0x20921bac64d11c1)) (q (w 0x243c1ba81cd0b2e 0x111c414805d0632 0x1b43c48235003e 0x4d40ca84490012) (w 0x253c1fc8143028a 0x6dc413812d03c6 0xc2a1bac1e90f96 0x1a8c10b81c314c2))) (q (q (w 0x14942d6873f0d96 0x2094282856d0a46 0x20b41ba87ed0b2e 0x1740aa864d0c92) (w 0x8d4010801f088e 0x1124004806d0f12 0x50c0a28135032a 0x4b40f1894f07f2)) (q (w 0x7a43e581b7104e 0xfa45b789a2836f 0x2d6c1b188e7099a 0x8400f85050a46) (w 0x240db8597159a 0x65422384410892 0x50c4a7813503c6 0x4d61fc812d028a)))) (q (q (q (w 0x220cacb5b0a89 0x275c10c41b780f2 0x1f743f6817b04b2 0x20a44f78a1b09ee) (w 0x208c22580af046a 0x209c4db8789104a 0x1740f4864d1376 0x16742c9807d00ea)) (q (w 0x4d420a8493085a 0x78e1fc812d028a 0x16640f184110011 0x1e41fc81450286) (w 0x4b6096813500fa 0x78e08c80a902a5 0xdd608784df0999 0x264a1fecac90611))) (q (q (w 0x70c4b144118b32 0x114c23284cc882b 0x1c07144d98e16 0x4b420845038006) (w 0x41c04183708823 0x32c33d867d00ce 0x78a083c6610002 0x29d432089ad0826)) (q (w 0x19241aa82d51056 0x16941fc81550c9a 0x22841e3882d0842 0x190a0f1c12d1326) (w 0x1b0c49985570ad6 0xf1c41281cd03c6 0xdd43cf84cb0752 0x20b4087815f09be))))) (q (q (q (q (w 0xfe418b83190f6a 0x4b44dd88a11326 0x104441241e38622 0x26ec3268215039a) (w 0x108445f86c310c6 0x19240f183f902aa 0x26ec096899317ea 0x41c0a943718fba)) (q (w 0xe400780ff0132 0xbd410a82f900ba 0x12c446a864d042e 0xdc44dd812d1142) (w 0x22fc361887510c6 0x78c1fc81550842 0x4b44c98be70c92 0x5c45b241079376))) (q (q (w 0x1a8c33a821505ea 0xad406d8bc483c7 0x2bc15b43718576 0xdc44e38b7d0012) (w 0x264c26684cb0792 0x228408387ed023e 0xacc0a943c7825a 0x8640e1805d061e)) (q (w 0x114a2c0c171042a 0xf2438585e188ca 0xad41b880d504da 0x19241a945e38576) (w 0x218c36183f902aa 0x264c1e385e30b02 0x41c3f688a1023e 0x19344dd8421025a)))) (q (q (q (w 0xacc46981528b03 0x1604188830904d6 0x23541e385e3138e 0x41c3f6811f1326) (w 0x54a1e3c12d1142 0x264c13582af11ae 0x160609688a1023e 0xa3c2f1c5010bad)) (q (w 0x119416e859d08a6 0xf24385816f099a 0x10440a981e701aa 0x70c0fd896300ba) (w 0xc2418783110526 0x193432483c70b02 0x264c1fc815503d2 0x1fb408f84211376))) (q (q (w 0xf1e09688a1020e 0x1606057841309a1 0x41c3f6811f0612 0x264c03e88d31142) (w 0x1602309c12d11aa 0x228408387ed023e 0x23544c9807d11a6 0x10541874581825a)) (q (w 0x17430983110b02 0xfe40aa864d0c92 0x1fb408f84211376 0x105609688a1020e) (w 0x16742298a090bc5 0x140c266846502be 0x79c00383c90e16 0x47c0a9830f03f6)))))) (q (q (q (q (q (w 0xfcc102805a8b03 0x14c266815f02c6 0x1e7a02dc3c90a06 0x16c5e280c911de) (w 0xfe40f4858105fa 0x10441e387dd1326 0x47c20a81530176 0x4b445081070fda)) (q (w 0x70c3568bf280b7 0x16c184830b049a 0x1f7420a81530176 0x41c3f6811f078e) (w 0x4b445089930842 0x20a202dc8271376 0x164c4c941078bb2 0xbd202dc05b025a))) (q (q (w 0x4b619f824f0636 0xe120f4c4f71031 0x13dc2e3433f8732 0xfe62f98a22878f) (w 0xa342b482fd04e5 0x15f431e863f07ce 0x12fc17e85688823 0x263220ac63d0c7e)) (q (w 0xbfc26644218c76 0x157c2108641097f 0x188445884150aba 0xd8c58083a10ea6) (w 0x175c2ea80af0822 0x18fa208cb910be6 0xa2c0b7857f065a 0x10443118a0f1162)))) (q (q (q (w 0x17cc2eb85d5015e 0x194c19182488823 0x1022124c82d0f6a 0x107c2d8441586d2) (w 0x157634f821a8843 0x284406e84cd14f9 0x86c3e8805d02a6 0x5ec32a869f042a)) (q (w 0x1f8c4188845140a 0x324256455f9006 0x922309c3a101ba 0x24e2124c4cd09ba) (w 0x129c3ee879f115a 0x218c36182490ea6 0xd8c2af884b042e 0xe842a381b9037e))) (q (q (w 0x5540a9806d00ba 0x17545c88613029a 0x159c2cc88650f96 0x70c0ef83031472) (w 0x151c0b582730822 0x175c2ea80af0742 0x4e609c83368493 0x212c41686530ed9)) (q (w 0x5842afc865104e 0xfd409c8155066e 0x157a2b3c31107e2 0x16343ee455f80da) (w 0x192620f87888c27 0xd4c3618915080e 0x1ff4413884b0cb6 0x17403688650622))))) (q (q (q (q (w 0x4e400481550052 0xea41f383eb078a 0x4d405b85670ad2 0x1d4c2538487090a) (w 0x6cc20883c10616 0x5ac13981bf02d2 0x166c2eb80af0a8e 0x2e441d083630b32)) (q (w 0xa447a41358baa 0x1d4c24384850286 0x2bc0b582731722 0x9cc08f85d70baa) (w 0x175c2ea80af02d6 0x9cc08f87528273 0x4d42eb80af02d6 0x17545c885470492))) (q (q (w 0xc8c3da43c18742 0x157c1f5c82d078b 0x54408d810d0012 0x104409c83c1090e) (w 0x9cc09a81bf0366 0x151c2eb80af02d6 0x17541d082490b36 0x1a8c2c682188273)) (q (w 0x19242d843c18e7e 0xf061e087dc8abf 0xf04413855f0ff9 0x219403687d1115a) (w 0x544023800900ba 0x2bc5c88753090e 0x5543e585d70baa 0x16642928139023e)))) (q (q (q (w 0x2bc0b58273026a 0x9242cd85470bae 0x4d602d85d50742 0x219409cc9b90f95) (w 0xd0c32987728493 0x230c41387cb105a 0x166c3ee88230492 0x4d431082bf00b6)) (q (w 0x165c2eb824d0822 0x9260da8620826b 0x211209ac58f0269 0x33417243c18cb6) (w 0x165c4b38b5b0abf 0x283c311828b0b1e 0x159e09a861f0bae 0xda42058a9b0dd5))) (q (q (w 0x208c3fe880d0ca6 0x1740aa8827105a 0x284064802901ee 0x2194188832b00b6) (w 0xf34185800905ca 0x76c15f83a9098a 0x2bc458828b02de 0x8cc2d640a1832e)) (q (w 0x192608f830a832f 0x1d4c0508569040e 0xd7c1cd83a50ace 0x166c2cc859712ce) (w 0xa2c0b781db0b1e 0x188c507861f1162 0x17540578411026a 0x26cc32740a18bae)))))))) (q (q (q (q (q (q (q (w 0xc3a2b3c319026b 0x1ec0a8466d823e 0x1a3a34fc0c90cfb 0x167c0cd46a98232) (w 0x46c185419b844e 0x130423284548d5b 0x13543b589c28d6f 0x180a35cc32302b2)) (q (w 0x1b26321863f08de 0x1bae2eb8a711155 0x1c2e061811702a5 0x1dc38bc07b0011) (w 0x1ce605582bc8e37 0x21443a0c0f102a1 0xc3c0fd83088eaf 0x216e05784d08ed7))) (q (q (w 0x2a72433c293060d 0xcb458a487782c6 0x22a623284509143 0x1622455c9bd0c05) (w 0x18fc0f383f10b2a 0x79a469c8b30c82 0x190c0ff85890b2a 0x2356469836108de)) (q (w 0x1fb246bcb2b0c79 0xaf413588df8672 0x1f143b5816e91c3 0x238415682db05ae) (w 0xc3c10f870a91df 0x238415688ef11be 0x238603d81528e17 0x1c2e385871b02a5)))) (q (q (q (w 0x23be29185970a09 0x1c2c487c33d0f95 0x53a385c33b0fba 0x32406180e90f86) (w 0xcec19e870b0196 0x219e14588668e17 0x24a60da81af044d 0x2052300c8ab0c01)) (q (w 0x20943c487b50d72 0x180431f882d104e 0x32c325811f13fa 0x8fc34f815f0fda) (w 0x166c11482010406 0xafc0c78595044e 0xb7c16b870b0672 0x24143f642039216))) (q (q (w 0x1c2c19c82030d73 0x80c03d86b88407 0x80e48783390e16 0x5ba385c0cb0ead) (w 0x242c16d82d70406 0x5bc0eb890e8407 0x242c16b82db0406 0x2eaa101c3390fda)) (q (w 0xaf4013801f0e82 0x13408b83030012 0x64404047578196 0x27cc2eb48ab8786) (w 0x24d619c86b89263 0xd249ec20302c9 0xd624880290946 0x250e247861b0ba9))))) (q (q (q (q (w 0x272a48ac915080d 0xebc20249498b3e 0x253e0848956929b 0x24124adc44b1395) (w 0x25760a8814f01ba 0x45c4ab496b91be 0x255c38d896a92af 0xa4c182496b91be)) (q (w 0x25be49482e50516 0x37c0a0800903ba 0x25ac46f820301ba 0x9c5e141418e36) (w 0x8fc0b74975939a 0x24a4113816512f3 0x63c15e828b0606 0x46c086890b0012))) (q (q (w 0x80c38d814102a6 0xc3a0a0c96b11be 0x25ae13582bd043e 0x1cc4b5833b0efd) (w 0x50408b80d702a6 0x374470496b91be 0x25ac041893c9317 0x26360c782bc927b)) (q (w 0x242a42ec85d02a5 0x51410f80091632 0x24f4086898b10ba 0x1f0a0a2c8df03ba) (w 0x2574106807b0676 0x1c5c0a847c392ae 0x5144ab87c301be 0x25ba0a2c8df03ba)))) (q (q (q (w 0x1c5e08d80770d4a 0x2c623e1c33b0fb5 0x20c48580051156 0x1fc0a2871712d6) (w 0x35c46f811702a6 0xc3a03fc2030282 0x45c03f8083815e 0x243c46f81450282)) (q (w 0x506036800880ff 0x251c0b7414580d2 0x1c5e13b83088407 0x1b7632686dd0815) (w 0xc2a38bc9470e2d 0x217608d814f0092 0x22ae2c785910a01 0xc2249ec277061d))) (q (q (w 0x18fa434c14f10d2 0x13dc3ef49478be6 0x217642e886892bb 0x1622434c21d10cd) (w 0xca4183458987e2 0x25be2ee8a8692d7 0x21524c7c33b0fcd 0x19024c9c007132a)) (q (w 0x89a2c4c63f0b12 0x1be121818700de 0x2acc1f688e709cd 0xe840d9418788de) (w 0x189a4cac6210c46 0x1814236835f0366 0x17cc22a4999932a 0x26c61b084289337)))))) (q (q (q (q (q (w 0x2e3a4d9c5270b59 0x61c32149b7865e 0x16442a441878c7e 0xca431f49b98b7a) (w 0xebc25d49bb8bfe 0x271e2138362937b 0xe0a4b0c9610a1d 0x272622a8ab7000a)) (q (w 0x16ae329856d0b55 0x152a4e8cb01172d 0x6f630e81bd0742 0x8622a5c1cd0aa9) (w 0xccc323461d8d42 0x21f43ba46479566 0x126c3cf487d89ee 0x2d824eec82b13af))) (q (q (w 0x9e239cc0d50e72 0x27a614885d1015e 0x2902500c9dd1019 0xee2502c48d0736) (w 0x29c13c43b98db6 0x172a50dc2bb056a 0x1d2621b8b5d0e92 0x24aa530c9050d49)) (q (w 0x24140a9492b81aa 0xc2c0ee8bc494d3 0x121c53e4a758612 0x1ade05686b694fb) (w 0x2c2a4ebc9d71019 0x10942c34a878caa 0x1c9632987248b0f 0x270a35ec6510d79)))) (q (q (q (w 0x13bc5ae49c38ca6 0x21de06488769537 0x12624c6c0e11319 0xe74573449989e2) (w 0x2b062788ade954b 0x1cea3bbc4f10eed 0xcec49c473b8cb6 0x264e08c89929273)) (q (w 0x245a441c6571105 0xcf44b1491789de 0x2aae19c8aaa92c7 0x21622b3c3390acd) (w 0x13cc38c4859867a 0x78e1a081e28e33 0x8821a0c5a11291 0x196c49c4221800e))) (q (q (w 0x25262788a169273 0x2aaa4a2c4f31289 0x19542b34a178caa 0x1bd627986f48acf) (w 0xf5242cc65b10b1 0x175a555c04f0986 0x2ac2303ca710c0e 0x63c57e4ab1803a)) (q (w 0x25ee02e897a958f 0x2a32564c4f70a21 0xda42894a8d8006 0x2b7e0558278959b) (w 0x9e613c80050331 0x2d82573c3830921 0x6444ca4af78212 0x2c3605685da9617))))) (q (q (q (q (w 0x54c15b829115bd 0x2c2e58582ba95bf 0xda429386ef0901 0x2d82326c64d0c96) (w 0x532377c0d515b2 0xf8c2994ad98196 0x2c6e28f85d68a67 0x22595c0db0011)) (q (w 0x1882596c371031e 0x107c3fe4b5d8536 0x3540a94b658f12 0x205454d880c96df) (w 0x15625c7c82916fb 0x1fc15b4ba3875e 0x2ece233848e974b 0x1baa5dcc3a50065))) (q (q (w 0x180459c4bbb84da 0xab418346018b0a 0x9940b74bbd844e 0x2f3e23386049783) (w 0x140235fc6890d7d 0x216c1844bd18b3e 0x111c2ea485b8242 0x2f04195830a97af)) (q (w 0x270c4b2872497b3 0x2f665ec830e92cb 0xaea5efc1110609 0x8c15b4be5804a) (w 0xada5f3c26d15e2 0x8e01181891782 0x1b0636086b70c81 0x123c2498399139d)))) (q (q (q (w 0x7c00e82ba97d7 0xdce1b9841697df 0x181613682650c09 0xada5f9c0a5061d) (w 0xc161358305014a 0x1af25fac3a909a1 0x18ca35ec6510ece 0x1d943b3c4b912de)) (q (w 0x25be435886f0e0a 0xb3c24d80bd10e5 0x21ce12c82a6859f 0xb645fbc2dd02dd) (w 0x2fee194830897f3 0x19ba528ca511445 0x188a337c04d00a2 0x2b842ec4bfd85ca))) (q (q (w 0xa4c0d7816e97ff 0x1f62600c2bd056e 0x171a601c7ff02f6 0x1d1627b854b0e8a) (w 0x1d0c10a4c0584b2 0x17cc31047438b8e 0x1ff41d78814980f 0x152c4d582a49813)) (q (w 0x9641a184f702f6 0xf7422e871e9357 0x171c1c681a90a6a 0x144428a85590b96) (w 0x13dc0e689ab042a 0x1abc4ce887b10c2 0x96415286ab12b2 0x1f82355c34302f6))))))) (q (q (q (q (q (q (w 0x22d2357c7d7039a 0x1a84203471f8672 0x1d7c32746a1842e 0x19c622386708ebf) (w 0x22d61cd83a11091 0x21261cb839d1091 0x26ae19c86530ee9 0x86410a803b17b9)) (q (w 0x1ad619c86b497bb 0x229c28885dd13f5 0x1d6446187150c22 0x9a613485fa8eb3) (w 0xd4a4fdc01d0299 0x95c1554c0b8466 0x232c2ff891e981b 0x25de21b8976981f))) (q (q (w 0x101c1b483af105d 0xf041a74c118812 0x6d41254c138db2 0x222e164888a982b) (w 0x2cb260bc26d0bb1 0x15940f34c199256 0x5b44f24c1b93e6 0x12ee5b184ba93cb)) (q (w 0x1b0c5b1c05b10dd 0x217642e814c983b 0x30860aa8c1f821a 0x17b4611cb4b0ea1) (w 0x33c15d4287850e 0x286a612c193019f 0x3c0c14c278b7e 0x6020c1c215042e)))) (q (q (q (w 0xb0c33240138026 0x4341854181859a 0xb3612688848587 0x1a3a442c1110611) (w 0x1a340c1468f8212 0xca40b741838cc6 0x53a615c32d1853 0x30be07f8c2d80e6)) (q (w 0x27e2618c99d0aa9 0x2c640044c338216 0x87c5344c3594f6 0x30e629b8620986f) (w 0x30ee2b68c311355 0x1d92210c23d0841 0x30fe3188c3d96c6 0x31062ed8a7108a1))) (q (q (w 0x1d9e47486ff0ecd 0x17c2621c3390ed9 0x1a34331445d88ba 0x2bae2ee8aea8d1b) (w 0x193a622c33916c5 0x30741aa4c4780b6 0x310a625c2291893 0xce44d24c43862e)) (q (w 0x313602d86b4934b 0x1902627cc1d06a1 0x96435a4c518be6 0x31561198a1698a7) (w 0x144428a838d0a69 0xce40e6813498af 0x171c22e85ca826b 0x1a2c3a884f908bb))))) (q (q (q (q (w 0x152a62cc6630cca 0x71410a4c5b8ae2 0x9ce057827298bb 0x28da62fc5f90c81) (w 0x318e07f8c618176 0xbd24e3c425138d 0x9140b74c65839a 0x16c50b4c67848e)) (q (w 0xbd404c8260942f 0x2662130c33905f2 0x18fa4ccc9950522 0x172a634c2970526) (w 0xe8459f4c6b89ee 0x2aca59fc8f9180e 0x23e46038c510742 0x151c1d0862298db))) (q (q (w 0xae2637cb0f0bfe 0x99c2fd42b982e2 0x185422f85ee98e3 0x2ad42bc445f8c22) (w 0x18461ee85788bdf 0x117255ac3a9082d 0x17fc2c44c738ea2 0x3fc4f182fa98eb)) (q (w 0x85402e81710292 0x19d40e683391146 0x26a42ac41498d46 0x315a4f1c4f70ee2) (w 0xad263bc6650e42 0x269a63cc28d0526 0x2f8445149a7875e 0xb243d54be1839a)))) (q (q (q (w 0x31f6118898698f7 0x4f256ac1dd15a9 0x1de41874c7f83fa 0x8e41aa47798612) (w 0x1afc1924239858a 0x1afe19187ae864b 0x282640c36912f9 0x189a050c5d10ba6)) (q (w 0x11bc3024b7396e6 0x21bc36182ea9907 0x11ac1d084ac990b 0x1e5a643c6230c42) (w 0x1db23cbc7a70fca 0x17cc3a947e58466 0x238e0bd88e29913 0x322e0bd836910f9))) (q (q (w 0x1dfa540ca81060d 0xd4411887910592 0x158c55f4c8d86a6 0x11cc05c456380a2) (w 0xc8c422409f813e 0xafc3134abf8f76 0x5ec30e8414991f 0x324627a8c808c3b)) (q (w 0xaea649c24d0d69 0x8641aa8171057e 0xd4444c8abe992b 0x5bc5e08bfa992f) (w 0x3266148816e97f7 0x20f264dc0b501e9 0x150445b47d58faa 0x32760018382916f)))))) (q (q (q (q (q (w 0x327e192827f114d 0x32862bf8333128d 0x222a13ec39104f9 0x1f92651c6590466) (w 0x2ec51447e58cb6 0x14040c980089453 0xb842fb8622994b 0x2b360bd8acc994f)) (q (w 0x5ba654c3690a29 0x31ec3df4cab864e 0x1f64164880698f7 0xb8c29d8620995b) (w 0x234619e88d0995f 0x2e8a658c4df0c85 0x1944a94cb3839a 0x175c05788b0996b))) (q (q (w 0x4143334cb78baa 0x10b426741038206 0x32e60fc816e899f 0x20f265dc17b1591) (w 0x20e265ec7f5039a 0x1fca65fc7f3039a 0x321c320494b9296 0x330e1b488309983)) (q (w 0x286a1b9c3d506e5 0x11c405b4cc598f2 0x1d4a09dc1370276 0x150c2564cc79722) (w 0x150e60388f91722 0x272a664c01d13f9 0x332e15d8493004e 0x22666c361095d)))) (q (q (q (w 0x20fa667c0d901c2 0x1752668c7f7039a 0x334e2f988f914fa 0x123c2498399095d) (w 0x265c5d986028733 0x9424483808c07 0x335601381989767 0x9e652382791435)) (q (w 0x22317c56d0c5d 0x270c40d4cd783c2 0x23c608588f099b3 0x42c66dcbef0011) (w 0x2cac66ec14d02a2 0x1a44b44a919522 0x240c9837099bf 0x338e06d8a9c99c3))) (q (q (w 0x33960a280df02a1 0x2aaa673c11916c1 0x6fc5dc4aab87ce 0x27e14e809e9773) (w 0x1a3a14ec0df1749 0xce417b4ba582be 0xbe619c82f885ef 0xbd217dc33905f5)) (q (w 0xce445142f58672 0x105627984149147 0x10824a6c4f11299 0x58461944218cb6) (w 0x215e05388569867 0x2262528c26514a1 0x195c4d948998cb6 0x2f8619c8be09367))))) (q (w 0x8e2175c33d05d5 0x5b430042398676 0x30060fd8c008c03 0x304a25dc3390975) (w 0x9c45ff4c138672 0x31f619e8c7c97ff 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(9,10847144907794660253719),(17,6899911046515666509959),(26,5050852365374812762992500056113287),(45,95),(55,788223404620783751),(63,14429921343),(65,950362337122140307),(69,70427603630808318149271692),(79,134700644655253),(80,9187573052623585460403),(103,828762947891437703),(104,968386083359498375),(121,7933036814230610911367),(129,1824007880823758854),(131,134154512908402),(150,11585118260682304167978),(154,38689574254271261716135983),(156,93698170950976262201860146),(157,465519862336850895076083253388),(160,80274080784522),(162,9799082127),(164,1072111388281020389706378379311),(179,222104838832168),(187,13208413748962376736809),(192,1842038771873669164),(193,50180425800181033961131493015947657256),(195,1139540462124204220),(202,9150666052579047956630),(203,13577380161132188991535),(205,55012618834602977764950150),(210,891425031574052344718489616454),(216,109962371203209),(217,1080992019110232231),(219,113809252540550),(222,131957033476281),(233,32038452888361113923944458),(241,1072111691360620170398830813226),(244,8634058074443668545626),(257,842274846687953050),(272,8929066404873044705419),(284,11806492698165737947153),(292,1121530463204548777),(303,14757656497436332810258),(304,6368958884011645846577117779017768),(305,34456525915544702910005266),(308,1139544311555645621),(313,950361788171845811),(316,599232499111769452597506064552),(318,297140974715045566830726447156),(323,36272091640024608841080881),(327,136355885326525),(332,8486484121853924925523),(334,118209782366271),(348,828762948696719399),(353,103366643761309),(357,118207567044679),(358,101167351930931),(359,316949223900415307494430392345),(372,136351858475160),(373,11806492698715896414225),(378,1414163272303001642),(379,1414163272303001626),(380,1414163272302936090),(381,1414162721943142426),(386,6936818046012461760659),(398,9664077871),(402,37478951172067865624117276),(415,1035947225669755014),(416,968389380350853254),(429,222656742391880),(440,101167352037514),(441,4746623651983399795855580090941575),(442,139102919409821),(444,1040450275608486035),(448,977398780709625990),(458,124523196739434889154707464),(460,9150553451042148909206),(469,27506161805062804009533446),(472,8634067138824709456076),(476,262466865186226001313681178634),(477,6775141880085588885621298107613254),(480,138554572284028),(481,8486470663288824971407),(482,10470006845),(483,13651113095330943262770),(493,1630361895557636173),(497,198465338834984),(498,941365585442832528),(501,16912711741),(508,9335174031210079281335),(510,76473192009122789901680778),(512,9187455948034801893520),(513,128658296430691),(520,9335174031210683580598),(522,12322888959833724805134),(528,1657386792259280913),(533,131955691233424),(535,27506272503542194532073478),(540,9335151499467107565724),(558,921139219441970303187357696050),(559,7627107077052457967525339045756980),(587,1824024375511933004),(588,100949254004974105169363023),(592,119311441690777),(605,232760536037143348928926007322),(607,8117553791813956362419),(612,599232499111764944048062873743),(615,990912328102002771),(620,599229175598864247485581377675),(628,138553297944732),(629,1139539913039519898),(641,963870386017198219),(644,31131758528153741401669642),(663,121510599155912),(665,36271648864101102147436584),(670,9187577545776375971992),(673,626472924476808980763803721880),(677,13355929156955920621615),(686,38689094494803009225408526),(687,7932933217693809836183),(689,130305953980587),(691,563001634427650090),(704,318540687395331233360105871260726504726670),(707,1085495067303846033),(708,9335151511563211866284),(710,126447528566823),(725,37783101309060161110409278),(752,1089992620221554834),(753,1099011915446534322),(754,76473708734147778764562586),(756,37783396502006285545832488),(759,37480832969660159670714408),(765,1139544311555596466),(768,9335169527061702738093),(769,9150688575523980214422),(770,9298262511619103187123),(771,9298276039463032750258),(776,13429788193594314154028),(777,126456051392551),(782,17115717207659283387569644421469560846),(791,316950433269073898224575283262),(803,9335151509361906786461),(804,120409141239978),(806,2454451367623817491130021256298518),(807,237503102304318),(814,213856219643910),(815,5132053817913626334644123978662043),(816,216055242899462),(817,213308745809960),(818,224853617901608),(819,222652312666118),(820,198463056855046),(821,96218006110347),(822,120409074057386),(823,1094495120404078731),(824,1094495120403939478),(825,2842939),(826,3547451),(827,21270183513565901537836806884918157372),(828,3186959),(830,96218006077575),(832,3416349),(835,218256548134952),(836,220455571390504),(837,3187043),(838,162181455118376),(839,87971467567251),(840,32038674276311596202786826),(841,218258695880776),(842,972895730502123655),(844,11843088944889862635558),(847,96218006102151),(848,1906744597028558015456429025345550),(849,3547439),(850,118209782169742),(851,13355924648406880313355),(852,120407261913235),(853,2434173912501107104681488659439663),(854,103366643761291),(855,8633913996085943459883),(856,3547447),(857,136904768684149),(858,4722789854223926706202),(859,133055739748507),(860,10402971706),(861,3416379),(862,37783396492988639789695036),(863,927827293534535741),(864,76473708765672976156090523),(868,9335169527061367193780),(869,3547457),(870,316949223531480426020239458329),(871,3099395317538511470598),(872,3318091),(873,896342341883292443312474710090),(874,224306009833544),(876,1441220604195176496),(877,181972664418344),(878,227808473316528056540720521230),(880,12359895052267089952816),(882,1508769654561849426),(883,38689094571379048176926734),(884,3514703),(885,9298276039463032791218),(887,101167351988371),(889,3449175),(890,284758853980834210783664201807),(891,3514711),(894,13356005721448725102666),(895,3416411),(898,3514715),(900,837771247530205330),(901,7933045809333962743950),(902,824256598411174023),(904,3023207),(905,91276814245717717129936913),(906,3449191),(907,73146948904731627220058258),(908,2170475350252355925755882562535503),(909,11745247375),(911,11437499272096421175334),(913,2974017),(914,13577366650333239574576),(916,833265998635532440),(922,96718788214908819870056477),(924,100616455323795),(925,37783101309046964621672465),(926,133604756594739),(928,977382834233852046),(929,2353044269853599608671035514503206),(930,287236849716500806075570077743),(932,284755831186615783449415794710),(937,9003105606939157643476),(939,64986662719836433367130265),(940,8539496120686536751460354921783334),(941,69519986937908557633470598),(942,1878064824006098994),(943,38689094494803559316799526),(944,7896026202252887867535),(945,69520060747405050101547142),(947,69290938346567771454956415572857290778),(948,1035943925054292115),(949,102816283992218),(950,4722789855323505426464),(951,86321998798998),(952,228707009282110),(953,230906032537662),(954,233105055793214),(955,316947410474810426097557692478),(956,9298001285247925452954),(971,136351656902713),(979,136349642858551),(993,119858981978175),(994,12483674175),(1000,131953073455153),(1002,9150639005139001606187),(1010,4169387533112218869792),(1049,8929260079443331440723),(1060,1094495120404390089),(1061,95667176218673),(1062,14832836817),(1063,138548934582331),(1064,118761685926041),(1065,136354877808745),(1066,8634062630277010899082),(1067,103366643605651),(1068,36574175471422334782791712),(1069,986399381686542483),(1070,103366643679386),(1071,1117012018828288152),(1072,3481903),(1073,3383599),(1074,12215238719),(1075,102816753819818),(1076,842274847292006575),(1077,235304079048766),(1078,190773858123838),(1079,227057741840446),(1080,38690090808160015501213752),(1081,93695994050526330485137430),(1082,3383611),(1083,10268844167),(1084,38690090862203211029659704),(1085,3481959),(1086,316947410622438425180156444710),(1087,102814740201606),(1088,94018982756491),(1089,36574286196931022201487422),(1090,846779546229514387),(1091,111610229284998),(1092,139102985822269),(1093,38690090763106424826757152),(1094,316949224232528776009104212016),(1095,1360113478899384334),(1096,116562259992721),(1097,37480722275684918531293224),(1098,91277699689437103546294314),(1099,1094478076094898346),(1100,11806425148020624842784),(1101,38689094494807957900247062),(1102,1080949679992578107),(1103,10738622606),(1104,76473487157030168680571050),(1105,11142315338119512449038),(1106,1094477525801844870),(1107,1396182408629731366),(1108,995415378779332754),(1109,1974499),(1110,1966209),(1111,118211527385238),(1112,837771247731761298),(1113,139104596893867),(1114,1094502817254269129),(1115,9187564034427402395801),(1116,1139547611231568050),(1117,1121530463808848073),(1118,113811198836890),(1119,11806492700915725107232),(1120,3481935),(1121,3449143),(1122,3121473),(1123,986402131471908998),(1124,3383643),(1125,2064513),(1126,3121499),(1127,10537361542),(1128,38687840053155601924227086),(1129,9335151508261589835914),(1130,9335106460720444039306),(1131,139104597278893),(1132,120406926311558),(1133,14698111110),(1134,36574286084318489246695449),(1135,1523775),(1136,96217603424391),(1137,316943783365179566349508534286),(1138,2810191),(1139,139103053766856),(1140,3416445),(1141,16643465271),(1142,16644489273),(1143,1089998668676251814),(1144,113810192179339),(1145,113812004143243),(1146,102814740267142),(1147,102815075868819),(1148,1139547611231617208),(1149,103366643826827),(1150,842270997189091467),(1151,120409073827982),(1152,842269349062525062),(1153,842267148361449518),(1154,12550627462),(1155,96217603424395),(1156,102816082477195),(1157,1491007),(1158,113811198787734),(1159,1425471),(1160,1139547611231699122),(1161,120410952958099),(1162,15237433987234829778958),(1163,27808651550416138681237526),(1164,1896072624640409638),(1165,1139547611231748312),(1166,16644964481),(1167,2031745),(1168,4612109390880442679325),(1169,1035930179346415677),(1170,1135035759427665981),(1171,13208413754460270542886),(1172,833262149740863630),(1173,102816686727315),(1174,3481969),(1175,138553096110173),(1176,134156727500975),(1177,3383659),(1178,10402971711),(1179,3449203),(1180,11806425144171730042905),(1181,118208037339289),(1182,73146911988722732079726738),(1183,8486484158686758821927),(1184,3121515),(1185,75264598406562216347639958),(1186,284757342233196325944452268046),(1187,1139547611231781052),(1188,38689574245281106435366974),(1189,8855274904080005603375),(1190,12322906976431257542726),(1191,118208238690451),(1192,15436898479),(1193,1918659564040838266886),(1194,32340684347767820887670790),(1195,118210050654355),(1196,3416435),(1197,73450730012249808406995078),(1198,8486321992267675230262),(1199,91277847263391892178780174),(1200,35063091988392191936053318),(1201,38687840053155602192662542),(1202,37783101309053563100954672),(1203,9187577558973267247304),(1204,120407261823115),(1205,1139513522210095274),(1206,1974378),(1207,40378910957826702094111176657683841050),(1208,120960977617083),(1209,131949784834155),(1210,73148055835466941607329927),(1211,111829918476942290041921591),(1212,810745251451175057),(1213,10334953487),(1214,13208332681418425950255),(1215,113810192121991),(1216,599232499111764944048062873734),(1217,1017933926738837618),(1218,11142342361366476963878),(1219,96718788480622847085379616),(1220,316949224232528776009641082936),(1221,118209245298823),(1222,968374537145409671),(1223,138550679928895),(1224,1139531116342493384),(1225,1053962723153674387),(1226,9187577558973266985127),(1227,1117027414004408500),(1228,623997044361407791257462661287),(1229,76473745672675772358877330),(1230,3481963),(1231,11621966739224950030378),(1232,139104060407989),(1233,9335169527061367455956),(1234,11585073225236054728730),(1235,109411771653779054783848495),(1236,3416427),(1237,1909594969065898043),(1238,1103514963975757970),(1239,35063092006408789468790858),(1240,959381633421082768),(1241,13577348635934797389872),(1242,13892731023),(1243,1139531114798727325),(1244,74962293209714411527602344),(1245,1139547610761617589),(1246,104576031423286146071388186),(1247,83568722632727),(1248,131951059410991),(1249,14020088508102268911676),(1250,136905573990505),(1251,132505379938449),(1252,4908912642396202648349303235002568),(1253,8486470663288824971398),(1254,118211594215559),(1255,121510599164104),(1256,9187460452737296728210),(1257,936862535503896711),(1258,972895728220422279),(1259,117657945710681),(1260,118211594494102),(1261,120410617782426),(1262,136349643120727),(1263,134704738697353),(1264,968389382498336903),(1265,316947410622438425180424880170),(1266,136351858401432),(1267,1090000867967975594),(1268,134704335896755),(1269,1914089222441615402),(1270,8633918497494601515146),(1271,8486326530506415587462),(1272,8486326528306452783238),(1273,1859759),(1274,17833685210871661313736710),(1275,100616656593031),(1276,87971266175115),(1277,87971266158727),(1278,1094477526070509718),(1279,1094477526070542490),(1280,136353804386393),(1281,139104060383445),(1282,8597218685024632193230),(1283,1695856),(1284,1103503417425625244),(1285,133605831188693),(1286,1121530462063894697),(1287,136905573990569),(1288,8154384215269987958920),(1289,1094498968359362743),(1290,38689094629935189986885658),(1291,68723436552224),(1292,11806479191216153165853),(1293,8929061902373466046630),(1294,120409141239986),(1295,287236849347507371761057022026),(1296,84122707042446),(1297,1099011914909311159),(1298,120407261945998),(1299,102815746965565),(1300,54105001920977349363826743),(1301,693638465322098827),(1302,1396146674501828630),(1303,8966176068551893532811),(1304,38689094494810157191872538),(1305,176480206962750),(1306,113809789468811),(1307,10335993889),(1308,8966176068551625236614),(1309,38689094494809606832078874),(1310,10067492897),(1311,118761685926023),(1312,8486475169637500305608),(1313,8486470663288825380953),(1314,623996742240588306150480822446),(1315,8486331036855090659496),(1316,13208413754460270772294),(1317,824256049930616982),(1318,950360688727310483),(1319,1121529913046130869),(1320,8966135536155247419546),(1321,1121530463808970968),(1322,1139547611231781084),(1323,75264598406563314047271062),(1324,9298276039463033012434),(1325,1121530461929537689),(1326,316941063208429076372567580701),(1327,316950433158366405036788400176),(1328,968376736503939206),(1329,10738647067),(1330,10738647179),(1331,62266099870727869073277062),(1332,102814404690054),(1333,101167352135815),(1334,990912328303599755),(1335,1094478076094660755),(1336,133605831123122),(1337,13577380161132188794897),(1338,6936818041062713122950),(1339,103366643826845),(1340,316950432973840415854866948125),(1341,12282159242),(1342,119861331779735),(1343,133597307232307),(1344,8633923006042299809964),(1345,4206335084793312657414),(1346,1053937981860438159),(1347,1441220604195110944),(1348,134156726722611),(1349,299615945996093090830559313938),(1350,981886983818403975),(1351,264944558653512676857186967592),(1352,8965946382770330902666),(1353,828762948696940713),(1354,1094492920239800467),(1355,1040449725516931207),(1356,127008023134343),(1357,12618090910408166268950),(1358,87970997739655),(1359,120960977551547),(1360,113811735707783),(1361,10738581527),(1362,1089990971021205705),(1363,9335151511563212128460),(1364,9335174027361318961352),(1365,128657693171867),(1366,316946806048744553038756577312),(1367,103366642786331),(1368,118211594018951),(1369,139103053611165),(1370,936862535235256395),(1371,8929206035155875692742),(1372,118211191816345),(1373,1139544311555875029),(1374,972895730301067417),(1375,1135039057962598461),(1376,103367400792108542938767439),(1377,1040450275608510665),(1378,1058466873409224843),(1379,73146875099735434166681735),(1380,13208386729564038815782),(1381,76473524203656097062863002),(1382,108202698242195238399959087),(1383,73146911988722182323912850),(1384,8929066404872709161106),(1385,11437787504121840328726),(1386,846779546028187787),(1387,1058449279075721355),(1388,100616052621465),(1389,101167351947411),(1390,11806479223655571611689),(1391,74055635513298410416554126),(1392,1053958323832209555),(1393,73148646126798443791212718),(1394,63144820487807105951007829197584842812),(1395,69521204589668203077222534),(1396,8929264583050610270409),(1397,1666466566462398514),(1398,70730278001249820706291850),(1399,599233709292125307270466224332),(1400,1094477526137757862),(1401,1139514622124392616),(1402,53174251825758666165099982740351549472),(1403,100616052646035),(1404,10738679823),(1405,1139544862318362829),(1406,8929061901822569136274),(1407,1121528814004502732),(1408,136903762043084),(1409,1040450275608289415),(1410,136903761952921),(1411,9298280542513911234761),(1412,96718788498637245863362592),(1413,75264635363083714307678358),(1414,1094498966211616915),(1415,1139547610493149365),(1416,1139539913106481325),(1417,1139547609687875765),(1418,8929070911221921120426),(1419,38689906390261073732845630),(1420,842273746773524627),(1421,1099011915244781735),(1422,1121523865061089449),(1423,1121523315305275561),(1424,1121523865061040297),(1425,842273747645841542),(1426,8966176069101918019757),(1427,9335174031210750632136),(1428,8892393620597372199057),(1429,100615448576138),(1430,828762948495360138),(1431,9335174031209609765079),(1432,626472924476854018960980017339),(1433,986403230916870298),(1434,1094478076094898330),(1435,1121529911972421813),(1436,1139544862318100653),(1437,76473745663681218024734920),(1438,76473745663681217957617864),(1439,76473745663680668939780273),(1440,9335174029561080512725),(1441,9187564044322335940742),(1442,1139544861915447469),(1443,1121523865060548665),(1444,995415378108162204),(1445,224857711607857),(1446,1094493471136735379),(1447,1094493471136465043),(1448,851282596369686674),(1449,1094477525197996179),(1450,1089990971155439762),(1451,9335169527061703000269),(1452,1121523315305160857),(1453,128107534688406),(1454,1121523863249158325),(1455,8965964399367460831366),(1456,100616052621459),(1457,27717009470),(1458,113259362263121),(1459,9335174027911947329752),(1460,9335174031760506552529),(1461,2974031),(1462,7932933216593492770967),(1463,100615649910926),(1464,70730278001255868624650444),(1465,9298280542513306992820),(1466,100616052613262),(1467,104575551798932480008347677),(1468,113648177448561211406712936),(1469,116008611299462),(1470,12618554848791562485782),(1471,118207835914375),(1472,972895730904776839),(1473,846779546028163211),(1474,1058448728715903115),(1475,213308745850927),(1476,13429788193594314203180),(1477,222104838873135),(1478,102816485294234),(1479,12618662937388286410774),(1480,133605831155925),(1481,1139513521471725722),(1482,120406792102030),(1483,981904030141407378),(1484,1139544860908757171),(1485,1121529913046163637),(1486,972895727750660231),(1487,119311441510457),(1488,1139531116342476954),(1489,13355924648408021327914),(1490,10537345171),(1491,1121523865061097589),(1492,1103514961828012178),(1493,972895730300936330),(1494,255045269358192319330250965014),(1495,15975159617400802197518),(1496,13356577678601401155658),(1497,119310837670039),(1498,1135011021960085660),(1499,1135011021960126620),(1500,128103306305670),(1501,76171477315281164759933111),(1502,465521978879489530049099808910),(1503,6899906535768877908119),(1504,842273747646120104),(1505,73148055835491134084399250),(1506,98416425255046),(1507,8966135548799832473746),(1508,8338874179505261527154),(1509,9187311815254539993232),(1510,124258908258418),(1511,1135041812513841332),(1512,15705333935),(1513,69521315270132641979064454),(1514,14429642890),(1515,1099011914909573335),(1516,6899906535768945041562),(1517,73450582456316567458594962),(1518,50179614501320403205255507223513284614),(1519,6936818042713054355603),(1520,32340979549718945017839630),(1521,128646820257835),(1522,896317493198766215),(1523,1094477526137757831),(1524,968361890613936266),(1525,995413729243398294),(1526,968391031765778567),(1527,101167351849095),(1528,1630427866859126826),(1529,842270998262898835),(1530,120410617364555),(1531,1121498024323219628),(1532,136901614297260),(1533,9334894775044209442970),(1534,75264635254996223537774744),(1535,9003105611335123452051),(1536,851280946833744022),(1537,8486430115490425069607),(1538,287236849716500806075570118703),(1539,1139547611231748280),(1540,119860592730187),(1541,96718788444594050401951776),(1542,93694038682141518159069203),(1543,16443154561),(1544,6774904233074746505169469876854798),(1545,96723363809080383468142640),(1546,1080965627274182828),(1547,1099011913835569335),(1548,842274297670393994),(1549,124806113878154),(1550,21542993982),(1551,103366643679389),(1552,103366643654689),(1553,205066502307889),(1554,1040432681274515591),(1555,6863017558368784269427),(1556,1139514622124327080),(1557,139100906021032),(1558,96218006110353),(1559,96218006036507),(1560,1914089222441812010),(1561,10537279627),(1562,842273746773426310),(1563,6899870507521614725254),(1564,1121530463808970936),(1565,37783101309056862575353898),(1566,25569525822),(1567,4722929496601989201980),(1568,8966135553199758000274),(1569,4722789853673432547357),(1570,27717009467),(1571,28992077886),(1572,576494840922374176),(1573,797207506949963808),(1574,576493741612089370),(1575,576494841190875168),(1576,1139547611231649980),(1577,38689869402176441069002778),(1578,4612194976866287083552),(1579,891425031574052344718489354278),(1580,61479310120983581885907971940762877992),(1581,109411956121223638827786285),(1582,91276187042908412123127846),(1583,1139544311153205436),(1584,10335035415),(1585,2214813719),(1586,94904624722236330264117295),(1587,132503232192657),(1588,139104060121269),(1589,13651108587333000773682),(1590,9335174031207529119901),(1591,626472924366146514227314466984),(1592,1139544311555612853),(1593,1010270902270517682980094640178),(1594,76473745650166568704188588),(1595,7261399777570449922909246547361830),(1596,103916131229862),(1597,1116992773615460380),(1598,96718788480618998257680401),(1599,66497856833793073716871316),(1600,108202661326189092844003375),(1601,9298262516566905512115),(1602,38689094494807957363228689),(1603,9187577548526832779416),(1604,76473745663672971553325268),(1605,21269980674613375623865864887892107311),(1606,6490985146439458115533167367938080),(1607,136904768684089),(1608,108207236141237370949656623),(1609,6604510890821396422682),(1610,53175245572228331539950776126208737294),(1611,6490995067489639504845258354974752),(1612,134702188298408),(1613,55617266144289887205113992),(1614,1035941177416278155),(1615,51510100155056270648036277387278991388),(1616,9335174031210683146397),(1617,36574175430875644418187296),(1618,8634098644228005576842),(1619,1121529912375025817),(1620,13208332681419566997542),(1621,851283145454321821),(1622,1117005969499996217),(1623,1121530463137374361),(1624,1139540462795194525),(1625,109411734719758510718410799),(1626,195610243976937196917075599370),(1627,9003105606937009922230),(1628,98967926169768),(1629,108203104088588605979025455),(1630,9150639005135377129515),(1631,8855491099955487432747),(1632,76473745668169972097417368),(1633,8855473044873370263623),(1634,8929075414271926919334),(1635,9003105606939157668054),(1636,8965959893569615552647),(1637,69521167673662056447795350),(1638,1117012018358452376),(1639,118209782145162),(1640,9298212957725321977899),(1641,76473745663672971553079447),(1642,1035937327380496551),(1643,1058448728246075526),(1644,940906973449409311594649436220),(1645,828762946549178506),(1646,6789226065828391338130),(1647,120407261847691),(1648,1040432681274458250),(1649,100616052547719),(1650,968374535937212561),(1651,120408805474451)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x328a471c34311c5 0xce451d4ca38686 0x30462778c109477 0x28c2445c33b1115) (w 0x13cc6454a318672 0x1b9e27886e689e7 0x21ca572c65b15c9 0xcf444c48738672)) (q (w 0x13c627889bc9133 0x31f24dec33918c9 0x13bc3a44c658cb2 0x1d2632c888a89df) (w 0x13ca445c65314bd 0xd0c30e44f38686 0x297e02584d88c3b 0x2bb24d8c35f1361))) (q (q (w 0x2154229846506c2 0x47c4ba8a6095db 0x2f0a4bac0df0286 0x79a5e1cab10042) (w 0x4043dc4c7d83f2 0x11c3778cda9917 0x336e06f814d02a2 0x1ff440a8c091289)) (q (w 0x33a60038a5e928b 0x1e32675c5250b79 0x33b60e68cbf046a 0x22677c6ef19c1) (w 0x13dc2774cf19866 0x33d608087c099e7 0x2a6c67bc369102d 0x40440b4cf98902)))) (q (q (q (w 0x412f4cfb8f6e 0x63c03b8a608003 0x1fc13582bb165a 0x9e212fc0df053a) (w 0x2dda14eca1b035a 0x21d446482f71512 0x2a2635188a29437 0x2962561cac306c5)) (q (w 0x2a4c5234cfd9416 0x33fe08084f09527 0x3642ec846d0731 0x11b62258b4d04de) (w 0x181a42cc2d510b1 0x9b4517850114a2 0x9b43ad89fc94a3 0xf341e485a28eb7))) (q (q (w 0x340e0b08b609a03 0x341613580d913dd 0x2882683c16311ed 0x2bc57e4a2180e6) (w 0x1d45ba4d09857a 0x310431c84cc9a17 0xc3c28080511446 0x2fea686ca2f0612)) (q (w 0x592687c30b065a 0x9b46864d1180e6 0x343c0ec8bfa9a1b 0x34360038d0c97f7) (w 0x1a40248b9302c9 0x307a5c9c153029a 0x2c8c1844d0f865e 0x1a6634c83529a27))))) (q (q (q (q (w 0x117a4c0c5bf1301 0x110c2ec4c239846 0x345e06c8b189a2b 0x1a9268cc4df0995) (w 0x11cc09e4d1b80ee 0x11ce0af8ad8827b 0x2b9a642c33d1909 0x2b9e22a835f08c6)) (q (w 0x272a635c43718d5 0x1da42ed4ae795ce 0xb5c15b4d1d84de 0x21bc3618af49a3f) (w 0x14400384d895eb 0x344a690c6491a26 0xf3426c4b839706 0x1243524d23800e))) (q (q (w 0x29360578a4c9a4b 0x225ccc2911731 0x1d8c56d4a5194a2 0x1d8e05280ab0b2a) (w 0x2e8a586c0ab1619 0xafc15c4d2789ee 0x348469286488573 0x34a612985089a4b)) (q (w 0x2f9a695c00515f9 0xc8c3d64bbb9776 0x11544f04d2d8632 0x2f0a697c00517da) (w 0x47451a4bc3800a 0x34ce0ee830e9a63 0x176a68ac5f91a29 0xbb269ac26f0896)))) (q (q (q (w 0x9ac1fe4d379252 0x136269dc1211a73 0xbe226cc0070246 0x11244434d3d839a) (w 0x272c0a98887899a 0x2f4a69fc0df11b6 0xe6c1c14bd381b2 0x246678a949a83)) (q (w 0x46c47e4a958a0a 0x2247eca6104da 0xf2426c4ccf99ce 0x35160bd88a69a87) (w 0x2a726a3c1590ef5 0x3345104a9d81ba 0x55c0ad877c9a93 0x2d3e06b8b4e9a97))) (q (q (w 0x25fa6a3cd470f29 0x8f44b24d4d8192 0x2b1608e8ac492cb 0x188c50787290bad) (w 0x146e28d84908e53 0x54a051c0a3016d 0x352c6a340b780fa 0x1e640ab87ac9a8f)) (q (w 0x195c32888449a97 0x202427888209a9f 0x33d44104d51907e 0xf3e1f383ce99eb) (w 0x354425c8cd91031 0x12e602d88e90dfe 0x3366010801d0921 0x194632886531085)))))) (q (q (q (q (q (w 0xe0a6a9c3391291 0x37c352849119b2 0x354e6a988249aab 0x1e2418c8b6512c9) (w 0x2c224b2c827104a 0x5843c44b098672 0xafc66d8b9e9aaf 0x13c402d886c9ab3)) (q (w 0x356e03086a090db 0x16c19c8c9312dd 0xd741af84e49927 0x156453f84b69abb) (w 0x21d41d781cd137a 0x21d602d89331192 0x22464ccd90101 0x10b46a9493390ee))) (q (q (w 0x357426985911482 0x29fe40a87fd1196 0x56e3cf815b0f11 0x5340a8810b1191) (w 0x23260aa815b019a 0x157253fc58f14fd 0xbe22aec05b02f6 0x150458e4d538ce6)) (q (w 0x357e18c8c92963b 0x209233bc05b0ced 0xc6431a897392e6 0x358619c877111d2) (w 0x2e726b1c05b0ca2 0x358a097c383025e 0x249a1c1ca7f09a6 0xd9c08187dd02fe)))) (q (q (q (w 0xee441185e902ce 0x3554520842d096e 0x15d42f5810501fe 0x209c56e805b0ae6) (w 0x1b2c64986350c66 0x1dc447486ff0c9e 0x16c19c87730e2a 0x165c41586510632)) (q (w 0x153453f84d31aba 0xd9c1dd41058706 0x165c0b388170da2 0xd6420e85750bd6) (w 0x2b7457286350c66 0x21ac36588e90dd2 0xce4269864f0ee2 0x16c18c87fb0a9a))) (q (q (w 0x41440f881b0ca2 0x22082ca7f0706 0x16c6b0438380d2 0x165c53f83b989a6) (w 0x15ce4a488248777 0x23a431985dd12cd 0xc6402d83390ee2 0x4141dd8d5d09a6)) (q (w 0x21d43b2410594fe 0x4bc24843bb9386 0x13c2097c0df1aaa 0x4122bac9c3119a) (w 0x14642ea41058caa 0x20b22f4c48d0c3e 0x353c4234105820a 0x3345318d5e8bd7))))) (q (q (q (q (w 0x13a426988cb02be 0x4146ae846b095e 0xeec41246d1902a 0x30ba1ddc319104e) (w 0x2594412857502c2 0xc641dd87cb104e 0x165c2c887fd102a 0x26f21ddc4e909a6)) (q (w 0x10b412684b70ce6 0x18cc2ee85d50bae 0xc641d788750eca 0x1f2c280805b104a) (w 0xee43fe88cb0b2a 0x205426983bb1196 0x166c3f287ca8773 0xeee02d83190672))) (q (q (w 0x1cc619889f17d1 0x207e57b8ce48ce7 0x8cc6ac8a331825 0x5540ad86730f96) (w 0xc642c788270776 0x16c46584a70672 0x41436883b909d2 0xee61d786fc820b)) (q (w 0x2f1a082c1051059 0xeee5a7848f01be 0x1242068c37701a1 0x355406f8125193a) (w 0x21d626985728da3 0x227e3fe891f102a 0x33fc3da48cd885a 0x1dc437f882512cb)))) (q (q (q (w 0x28ce48f805b0672 0x73408083170975 0x16c41287b51812 0x205451987fc94c7) (w 0x29fe08087b49467 0x21d2519c4d31465 0x1384561842d123e 0x205419c87fd09c6)) (q (w 0x227a43ac1051466 0x14041dd842d0672 0x2a2a1ddc2ef10ea 0xd4414280910592) (w 0x1b2c0f7812b16ee 0x28c43b686810dfe 0xc5c3b8864f0d6a 0x134c41587b50202))) (q (q (w 0x24602d83390b7e 0xeec048858f1239 0x209c4298c228123 0xd441aa83130b1e) (w 0xa16415862b0672 0x37c3cf815f19b9 0xa1415f88ed05aa 0x193c43786cb0eaa)) (q (w 0xce42df8b4f0b2e 0x414415891f0776 0x24640a809100b6 0x1a52142c35d1691) (w 0x29743da468181c2 0x10b434ac05b0672 0x165c14284d31482 0xfec49348758776))))))) (q (q (q (q (q (q (w 0x8cc471817b111a 0x19cc67287cb0fba 0xce43b98715169e 0x214c210878900b6) (w 0x21bc39b858f104e 0x1ff441585971046 0x5541dd833910ea 0x247c40a805b0122)) (q (w 0xeee119834e8123 0x157a1fdc0df0a35 0x146421c84910526 0xfec45889111a2a) (w 0x17cc507861f11f2 0x22c42eb43fb969e 0x2d3c1fd85010da2 0xbbc14288f90be6))) (q (q (w 0x1c221fdc1050122 0x140450285d70896 0xfec559853916b6 0x17cc30f88f905de) (w 0x31a21fdc1050122 0x37c20882e50ab6 0xa142c789668a37 0x2ab22adc5970be6)) (q (w 0x157e413865b16ca 0xe6c5ad8ab90a35 0xfec2ad84e31566 0x17cc30f8a0f11f2) (w 0x1f2a048c1050122 0x2054269859514c6 0x7345f843fb8b1e 0x10b42ee87cb0baa)))) (q (q (q (w 0x252443c89a90b2a 0x30243fe83390ee2 0x1e7c16a805b104a 0x1254269882b0942) (w 0xfec48f84e30122 0xfee2c78815020a 0x1bfc41289650ff9 0x16c19c84d30ee2)) (q (w 0x1ad228dc3fb123a 0xc5c21688830e7a 0x209c34a88230202 0x247419c882b0f6a) (w 0x134c28d859700b6 0x205404883fb092a 0x93444d87dc8a37 0x2fac2ec80bb01be))) (q (q (w 0x252443c842d0bba 0x20943fe833909a6 0x20ac3cf82d500b6 0x165c4c488228ab7) (w 0x12843cf82d50ab6 0x125419c882b104e 0x138c1fd891d0122 0x205402d81050a36)) (q (w 0x146e3cb835487f7 0xbdc1268bd11221 0x1c1c0e686750f96 0x302408084f10976) (w 0x16c3fe88250f6a 0x17cc23584390622 0x134c082809107f6 0x128c0828ab3102a))))) (q (q (q (q (w 0xe5225dc09107f6 0x1b5420e83670a52 0x22fc1a88b4b01ca 0x2cc2c78827115a) (w 0x1b0c33f812b0162 0x208c08081571436 0xce43fe879f0f6a 0xc4425385f3092a)) (q (w 0x139c1eb881500b6 0x165c2f9846b0872 0xfec26981050976 0xfec2518ab30122) (w 0x1db2048c1050122 0x196442340b180b6 0x1f144a440b38caa 0x288c1368a4481cb))) (q (q (w 0x4ae35f8808820b 0x25244d485dd0da5 0xe561d787710c5e 0xfee4fe89d50eb5) (w 0xe5225dc33d1815 0x147467e439580b6 0x19442f5455b891a 0x18448a86c28bd7)) (q (w 0x19ce47e80088c5f 0x1dfa33fc8c50975 0x14a34ac78b02f6 0x2b545af405380ee) (w 0x1afe04887ec8d6b 0x27f2368c8a513d9 0x22369c19301c2 0x2cd402687078222)))) (q (q (q (w 0x3943f84709912e 0x219446640e58fd2 0x10b42ca80e5020a 0x24426980b314b2) (w 0x3962c885011416 0x1e22082c8cb0ae5 0x319c02d8b9f190a 0x29042ea86170b7a)) (q (w 0x14045cd8105085a 0x21943e587fd1196 0xfb46ae859509a6 0x140450584e507e2) (w 0x41607286bf0b22 0x4bc13680df14ad 0x2f14619815a825f 0xcac06e8a85061e))) (q (q (w 0x5540a7885d029a 0x43449d812f020a 0x39435f8d5d0b2a 0x39627485910a02) (w 0x230c5cf824d0271 0x10b43b98a410bb6 0x140441187dd0ae6 0x29f452b410580b6)) (q (w 0x1f16086893a8e7b 0x1c22072c0e51029 0x21d63698a23051e 0x1ad656a87070d69) (w 0x4cc1878a85029d 0x174c53b81310656 0x13a43f6859f0ab6 0xe54413455b8122)))))) (q (q (q (q (q (w 0x12ba1cac82d104a 0x35742ad846b0f8a 0x156e04884e90fda 0x219405983950ff9) (w 0x1fb42cf855b10ea 0x394274809109a6 0xee44a089c28167 0xe564168825104e)) (q (w 0x157a029c10d00a5 0x44c452455b973e 0x1e222afc3070616 0x21d610b870780c2) (w 0x27041aa86c310c6 0xb8c09d8c3302aa 0x10c2e78625057e 0x215c0f3811311f6))) (q (q (w 0x1f2c2478b3702de 0x222e7c1c310ca 0x173c0ec88a5110a 0x1ff451f87090abe) (w 0x1fb4465848d0a32 0x24407284e90b3e 0x1c8c44c45198166 0x20944138b9f0772)) (q (w 0x44c09d8155105a 0x29ba1dcc4f50012 0x1f2c3fe83b90222 0xfcc2538b370e12) (w 0x1fb428c8a991602 0x39427480b30b3e 0x25cc41641118122 0x4442e98a768773)))) (q (q (q (w 0x44604884e90fda 0x134c3fe84f50729 0x2fe40c582b4872b 0xc441ca451984da) (w 0x270a088c0e50222 0x1b4c38443958cfe 0xebc5b28d5a8abf 0x16c41288270f12)) (q (w 0x58418589c10386 0x1f2c086885d0b9f 0x21943f686258ffa 0xe522afc7ed0abe) (w 0x20b441288271192 0xc3c4528c331196 0xc443e5814f150a 0x14ec29143958656))) (q (q (w 0xc1bf816f1756 0x4c41958133072a 0x134c3f68b9b0abe 0x1c244328624872b) (w 0x4342e7813a8abf 0x1b4c43287cb0ffa 0x2e6c1f9855f000a 0x18cc416413b894e)) (q (w 0x86434d88e90abf 0x14ec2ee852302e2 0x30cc0b785d51382 0x1b4402e848914fa) (w 0x2e6c465814f029a 0x284a244c8650f96 0x148a2e7c26d0e7a 0xdfc0b7853b031a))))) (q (q (q (q (w 0xcac09985cf0912 0xe5409d83110262 0x282c27287ed1736 0x134c059859f0222) (w 0x205407284e90122 0x24b41a289b28167 0x19dc4a484b70e06 0x1fd43f783af0ada)) (q (w 0x1fa43f887f70fe6 0x44602d85eb09a6 0x262a09dc10d16fd 0x242c466418d821a) (w 0x63435a813114a2 0x296421681110896 0x282c04884e901ca 0x2cc2d180b30a02))) (q (q (w 0xc3a088c81501ca 0x19541e04345914a 0x14e0ee8052872b 0x14c09989570011) (w 0xfcc1e7818d0d6a 0x1fb42808a0b09ca 0x14e27480b30122 0x14c43283950209)) (q (w 0x2cc6ae84d30ffa 0x4443f6812f01ca 0x14046ae809109d2 0x2902029c8150166) (w 0x1d62059c46508d6 0x336409d40e58592 0x181a097c0090223 0xc2418783270aca)))) (q (q (q (w 0x15a40888a38864f 0x12bc52083270ba6 0xf9c059810d0f8a 0x13a405984e507e2) (w 0x14c2cb8d5d0d7e 0x11942378c168223 0x15a40f0812e864f 0x29044b3844b0b9a)) (q (w 0x1f440ad876c825f 0x53406e80091866 0xc2c5a983110266 0x215a1e0c05b021a) (w 0x53c0a980090266 0x1f8a09dc10d0276 0x8cc1e7c83102f6 0x4ec02e821b042e))) (q (q (w 0x1f2c1e081c303c2 0x219402d864f0d46 0x4be465812f094e 0xf0652085cd12cd) (w 0x444274858f025d 0x1afc2cd83e707e2 0x35742cb80b309ca 0x283c5fe412f80a6)) (q (w 0x1226232846f166e 0x2d340708cd70ad1 0x27fa1e0c3fb0782 0x173c2b288970262) (w 0xfc46ae84e90782 0x13942c7859b07ce 0x4442cb812f064e 0x1dca029c6bf00a6)))))))) (q (q (q (q (q (q (q (w 0x9342ed411180b6 0x1ac405d8ad2825f 0x10b43278beb0bb6 0x4c602d84d31292) (w 0x209a1e0c05b0e91 0x13a602d84e59946 0x13a42b4c59f0f95 0x2b2c514814c8b9b)) (q (w 0x1dc437f84f101fe 0x16c2698949085a 0xb242e68155104a 0x14c4158815123e) (w 0x1f742c886bf0ffa 0x247c26981048b9b 0xa142ca87fd102a 0x290c4c441058b9a))) (q (q (w 0x23b44138573085a 0x16c48f882b1046 0x4143fe8285102a 0x41648584d30b9a) (w 0x214c363817b01c9 0x20ac16488991046 0x163c3ee891f104e 0x4142cb859b0f96)) (q (w 0x21dc35c814c820b 0x5643cf8789019a 0x4140aa87b502ae 0x139441541058122) (w 0x1f2c2c884e580b6 0xd422b9c7dd0b3e 0x8ac36186b1193e 0x1d24437864f045e)))) (q (q (q (w 0x16c4038cad1806 0x205409888248b9b 0x247c27182c90263 0x1734415850100a6) (w 0x18ac04885950f96 0x15cc082891f024e 0x1e9c098409180a6 0x1f2a098c501123e)) (q (w 0x4c406886b509ca 0x2acc27180910ffa 0x14c08286bf065e 0x4ea048c7dd0ae6) (w 0x2b5c51c85e51562 0xcbc086830b0612 0x14c08286bf0122 0x41435f832f1842))) (q (q (w 0x63435a409180a6 0x414197809110ca 0x2852048c6bf00a6 0x34440a9410580b6) (w 0x6d459f4131829a 0x129c53e81308277 0x2aec2ea865f12ce 0x1afc2ca859f0a02)) (q (w 0x14c04882850be6 0x240368164836b 0x29f40a98b93029a 0x2cc2ea865f0e52) (w 0xa142f985911156 0x139602980910d7e 0x222244c46b0911 0x301c60a81bb028a))))) (q (q (q (q (w 0x5022b9c51702de 0x197c53e81531726 0x59429e85730baa 0x17cc21c832d0652) (w 0x56c31782ea8283 0x1e245b28c09115a 0xafc3fe8825104e 0x1f2c28b8573180e)) (q (w 0x53229ec05b0b46 0x175432f872914fa 0x13942d181410a7a 0xcb419481b517fe) (w 0xfcc1f685f30872 0x24435f848909ce 0x2bcc21c414180a6 0x17cc35f80b3036b))) (q (q (w 0x122614280530122 0x12242f484650369 0x129c47c8a0f05c2 0x2442f986bf0282) (w 0x56c2ad414180a6 0x1b41a241b59382 0x23450880690286 0x14940df81b50287)) (q (w 0x23420dac3f307da 0x208c0bd88ad02b6 0xb8602e89c10fba 0x5942ec8a7d02a2) (w 0xbfc170814e868b 0xc443e58165068a 0x6d460381bb0286 0x1f2c2c7813b0aca)))) (q (q (q (w 0xfcc1f6859b10ca 0x5bc50784a709ce 0x2cc21c8329065a 0x104435f8597050a) (w 0x24402985f30282 0x2408981368167 0x2d6c06880e701d2 0x824488872904e2)) (q (w 0x14fc63685890a02 0xcbc580861f0a72 0x219c0b740e78be6 0x39c208857f0ac2) (w 0x17cc2718c6d141a 0x1384598832f1566 0x1afc04880b309c6 0x1d5c4f2409180a6))) (q (q (w 0x13400481e717ce 0x288c1478b35112e 0x2ce2ca88ab1a6a 0x39e59a804d112d) (w 0x24435f86d30ce5 0xa3c0738008826f 0x14042d18a23131a 0x1afc059826d026e)) (q (w 0x14744e540b38122 0x112c0628d35152a 0x2cc002800708da 0x1d0425740b38122) (w 0x1d6c1fd82b7003e 0x31613680df13fa 0x31209bc32d1649 0xc9c14285970b36)))))) (q (q (q (q (q (w 0x2ce04886bf0166 0x2cc197810d1669 0x2ce02980910d7e 0xca4196851902dd) (w 0x112c369800901ce 0xada062c5f3182e 0x4dc5fc88f914fa 0x9b460b80c50a02)) (q (w 0x2cc35f85f307f2 0x11f2029c0530122 0x16c25b409180b6 0x31602d84808167) (w 0x11fa0a0c05b0905 0x16c25e414380b6 0xb8602d8406836b 0x1012193c05b0811))) (q (q (w 0x16c205434580b6 0x101602d892087f7 0x1b32203c05b1135 0x16c43c440980b6) (w 0x112e02d87708817 0x1dd2236c05b10d5 0x16c50f447d80b6 0x120602d8a3a88ff)) (q (w 0x159a241c05b14f1 0x16c5bb448980b6 0x12f602d85aa896f 0x2c5a272c05b10f9) (w 0x16c621451980b6 0x14f602d86a08a3b 0x25ba2adc05b0d79 0x16c4d5456180b6)))) (q (q (q (w 0x15ce02d8c3a8acf 0x222a09ac05b0269 0x16c62a45ab80b6 0x173e02d87668b9b) (w 0x1d7a2edc05b13c5 0x16c47145e580b6 0x17ae02d861c8bd3 0x328a303c05b1461)) (q (w 0x16c3f2461d80b6 0x18be02d8c528c4b 0x33e2327c05b1311 0x16c438465f80b6) (w 0x19de02d8c848ce7 0x2bd233fc05b1119 0x1bdc062405b80b6 0x1ad60138be48d43))) (q (q (w 0x1af62f988bb1675 0x1afe1d78c111021 0xb92363c01d1785 0xe0429142e5852e) (w 0x2e021c0c53b163e 0x2efc113452381c2 0x270a366c1dd0246 0x2d6c2a346d389a6)) (q (w 0x1ca61358bde8e13 0x85208ac11517b1 0x1da44e5473d8346 0x2a1c2bb4741800a) (w 0x6ac2994577839a 0x1cf639e81828e93 0x1d6636586a31929 0x189c1cd81b30575))))) (q (q (q (q (w 0xe6e25382df0922 0x59c1608313069d 0x5e40e281cb0cce 0x1a8c10c821702e6) (w 0x2e123afc33b0d96 0x30741a747678236 0x189619e86248edb 0x16a3b8c1cd0901)) (q (w 0xc8c25d405b8cb2 0x1c3638689ee8ee7 0x2fca3bacbe712e9 0xc4436947a784d6) (w 0xadc0c78b228da7 0xcac39447e58576 0x21965db82268e53 0x310419b81330999))) (q (q (w 0x2cd413685011a1a 0x9ac52f800890d7 0x47c69081fb061e 0x21c616e82b690df) (w 0x21e620a88e51581 0x21f620b85991555 0x37408b87750575 0x2edc0b4819a8eeb)) (q (w 0x2cbc47c419b976a 0x10dc082488399a6 0x109c2128aa8820b 0x222e21b81b4910b) (w 0x223610082050119 0xf4238cc4f70e31 0x164c45643d187ce 0x20a435587dc87cf)))) (q (q (q (w 0x18fa355c823104a 0x226e46589bb15e6 0xc5c0808d53096d 0x227e41487b5086e) (w 0x5ba452c5411135 0x14fc5b348bb8526 0x155427b8828918b 0x1fb441281cd1046)) (q (w 0x233618387f29193 0x1fca468c32d0615 0x2fe435548e384b2 0x20644de8c8a91cb) (w 0x24564de82f711f7 0x232c58084e314c5 0x134c40a891f07ce 0x24ee1f387fc9243))) (q (q (w 0x18c007843b0cd1 0x228c10a8091034a 0x1c9c35186f30e2a 0x192c0e688c90e5a) (w 0x22b42d2891f0c12 0x209441484f705de 0x69649d882306d2 0x1bd441485f3198d)) (q (w 0x247c24a88cb102a 0x1362334c80d1276 0x23260f386f580a2 0x25062f9863715dd) (w 0x2bc0b782dd1161 0x232c48885d50516 0xafc47288b1923e 0x169448f86090c42))))))) (q (q (q (q (q (q (w 0x1f2c455858f0b22 0x23963f688ad0b2a 0x2c5237ac6f511a5 0x18ec37a886717ee) (w 0x163c4a0858515de 0x232c1f3891f115a 0x1ac409c87dc8deb 0x93421680910df2)) (q (w 0x1bd448885d51446 0x250431088e5057e 0xf9c465864b0b0a 0x22ac2c7891f092a) (w 0x208c40683690b2a 0x4e649d88ad0b22 0x92648f82491135 0x163c0b488c90c91))) (q (q (w 0x192237ac8ad0b2a 0x1bd437cc16f03f2 0x9242f98aef0c72 0x247c1f388cb1376) (w 0x1bd609c88ad0b1e 0x251c44dc20111c9 0x1bd43f681a50be6 0x19a409c85bd0452)) (q (w 0xe1c1d084a3101a 0x1254465835d06be 0x164441188ab123e 0x16543e5858f104a) (w 0x16cc4724139915a 0x232c473863d11ae 0x248457d41a5915a 0x232c0d286691602)))) (q (q (q (w 0x164441188ab123e 0x16543e5858f104a 0x1f720d2c7ed115a 0x1d142de824d1526) (w 0xd8c4148583180a 0x17f42f986170c36 0x232c3f681a50bba 0x20942c88823123e)) (q (w 0x22b42ca87cb0b1e 0xd9c36741a58272 0x86428a81cf00ca 0x10cc3518715042a) (w 0x154c4d7872d0e4e 0xd9e27b864b075e 0x239c536811f13d9 0x24ec12d8367102a))) (q (q (w 0x232c1eb858f104a 0x1644411817b0452 0xd9e45685950f96 0x86428a83ff0aa5) (w 0x1d1c351887b133a 0x5ec1b385c70e96 0x1f2c49d8a930fba 0x208c27b864b0b2a)) (q (w 0x22b42c788250b22 0x12fc32143678452 0xea41d7881511ce 0x171c3a3899d0aa6) (w 0x13dc2de8367049a 0x186c1b188290b06 0x17742fe85f30c2e 0x208c49d891f1196))))) (q (q (q (q (w 0x22b42c788250b22 0x9221b3c1a50272 0x92645685bb0b6e 0x22b448f88a50b79) (w 0x19a42358b70870f 0xe1c2c18b0106c6 0x4e40d283670492 0x22ac48f83e71196)) (q (w 0x163c41285911046 0x322444f4139915a 0x20540e68921101a 0x134c27184db0fda) (w 0xe8431e838706c6 0x22ac48f85bd0c2e 0x16543e5858f104a 0x4e42b58a03115a))) (q (q (w 0x226c31f41a59196 0x22b42dd88cb0492 0x5ec12c87428493 0xa743ee43678c96) (w 0x1f2c3f681cd06ce 0x208c41484f70452 0x1d2c3518874853b 0x192c1268c670b8e)) (q (w 0xd9e114893b115a 0x10b440684a31321 0x171464083a9102a 0x256438a85591746) (w 0x85434d869d1352 0xd9c54987dd02f6 0x192c2ca87cb1276 0x186c2ff85dd0452)))) (q (q (q (w 0x9242f9882909ee 0x232c09c856b034a 0x20942c88823123e 0x20321b3c8ad0b1e) (w 0xf840328b010bd6 0x9442f7895507ae 0x18ac2e285c7013a 0x13dc114893b0b4a)) (q (w 0x1f2c0e388231052 0x22840b7819f0fba 0x186c14e83670386 0x163c41285dd0be6) (w 0x17fc45685910b2a 0x4e42b581a50492 0x86204ec8cb123e 0x2743a586a30e0e))) (q (q (w 0x22840bd816f048e 0x1f2c411893b0fba 0x186c14e82290c96 0x232c48f85ff0be6) (w 0x4e42b582490bba 0x16542c78825034a 0xd9c0e188ad0b22 0xa76383893a813b)) (q (w 0xaec1c3c0df1019 0x8641fd817106d2 0x1d1c35188c1053a 0x93463385c70e96) (w 0xd9c2a7809d1526 0x17cc30d882909ee 0x8a412485dd0bfe 0x1f2c09c856b034a)))))) (q (q (q (q (q (w 0x163c2ca8823104a 0x247c465864b0b22 0x205204ec93b115a 0x2214411882910f2) (w 0x247c465859114aa 0x16d420c893b115a 0x247c4e3849f101a 0x2744568495109a)) (q (w 0x2a7c69e87ec8273 0x13dc2e2874b0cea 0x10b407f83110bba 0x2ccc0c3863d104a) (w 0xfbc1f2858f098e 0x26c459d88290852 0x247c46588ad07ce 0x163c5f182f8834b))) (q (q (w 0x9263f688ad0622 0x7341708b6b0ab1 0x163c41284f7075e 0xd9e49d88ad0fda) (w 0x17bc1288cdb0fb9 0x15642a985c7038e 0xb8437189a912b2 0x163c41284f7075e)) (q (w 0x5942ee861b033e 0xcb4197863d02de 0x129c32183670652 0x69440a8879101a) (w 0xfbc41485911046 0x26c42148b3b07ae 0xf9c465862b0272 0x22b42d2891f092a)))) (q (q (q (w 0xe7442684191276 0x16d404e4139813a 0x2744e38a03115a 0x4e414e88ad1196) (w 0x4e62ca87ca813b 0x140204ec8ad013a 0x13dc372419f8a2e 0x14f214ec4370932)) (q (w 0x5ec5d6436780c2 0x209441182c709ee 0xe76325879f0fba 0x123c1b280bb01be) (w 0x1f2c04e848d10a2 0x22b42c8858f0b2a 0xe8621b842d101a 0x294c1ebca050c3d))) (q (q (w 0xfbe2c88a4087cb 0xfbc2c78ae90739 0xd942df85950f96 0x21441f380bb091a) (w 0xe7604e848f01be 0x20a42f988ab0ba9 0xe8448f83ef9196 0x9221d0c42d115a)) (q (w 0x1af43218829133e 0x208c1b08583039a 0x163c2c883b1104a 0x131c1d4809d07ce) (w 0x1fb446584cb01fe 0xec64b885950f96 0x82c0a782451795 0xf4c02880450096))))) (q (q (q (q (w 0x109c0b240458986 0x9c00c8151074e 0x2406d8d2b0992 0x1142688119023a) (w 0x1aac58e82df02de 0x1f2c2ff8639057e 0x163c2ca861f0c4e 0x18242d283e70b22)) (q (w 0x14fc48d84df09b6 0x232c04e83b111ce 0x31a431440458fda 0xe9e04e88cb181e) (w 0xe8448f80451029 0x2152214c8ad085a 0xcb4324805103b6 0x24f2246c11f09a2))) (q (q (w 0x215225fc00700a2 0x5bc58e84bf0b1e 0x10a408f84d1091a 0x14fc48d83e7074e) (w 0x27440a83b111ce 0x22b421683a1123e 0x239c29f8b671196 0xe8448f88150762)) (q (w 0x22b404e88cb085a 0x247c04e88c48743 0xec447380451196 0x47c465891f115a) (w 0x163c456442989a2 0x12fc58e816e898f 0x14fc48d83e7091a 0x130c465809d11ce)))) (q (q (q (w 0xe9c022891f0762 0x131c1e988e70a7e 0x22b448f83b109b6 0x2d9c21483e71196) (w 0x232c1d888e70a7e 0x11648f88ad013a 0x208c2ee84f7135d 0x20942b585910c3e)) (q (w 0x247c04e891b1052 0xec6465857b0752 0x10a648f809d0c3d 0x208c3ee8c050f95) (w 0x164458e87ed0b2a 0x17fc31b816f153e 0x20a41d884290bba 0x15ac48f809d1236))) (q (q (w 0x232c2bd88250b0a 0xec61d088ad0b66 0x156404c80411a51 0x267412482f50a22) (w 0x1d2c3a3867510f6 0x1fb43e585c5039a 0xcb42ca84f703da 0x1774412816f0622)) (q (w 0x163c4d086431052 0x239c59e882315f6 0x14fc2a085371552 0x106465891f0a4a) (w 0x16f42ca81a50f95 0x190c2c882011046 0x232c1ae84db0b0e 0x189c55c8b6c8133))))))))) (q (q (q (q (q (q (q (q (w 0x163c1cb8aef0922 0xf9c32182010b7a 0x5a41d3809d1236 0x232c04c8aa906be) (w 0x18e430f41a5923e 0x1a9406f870c8493 0xafc355876908a6 0x163c2ca86270f96)) (q (w 0x246c30485a50b22 0xe5e465891f013a 0x1adc124863f13d2 0x264554835f034a) (w 0x232c48f809d1236 0x1adc1cb40998fda 0x2c7413a87ed09ae 0x27448d809902de))) (q (q (w 0x92648f88cb074e 0x17f419a810f072d 0x9d4124863d0c86 0x1fb404c816f163a) (w 0xec4020891b074e 0x27445683a1008a 0x27b204cc8cb123e 0x163c2ca8ae11752)) (q (w 0x2a7c0b78b1d097e 0x27448d863d034a 0xe840228041074e 0x247c46583b1115a) (w 0x220d2c099023e 0x1c5c58e8bfb0d02 0x189c5708ae30c72 0x246c2c785950c3e)))) (q (q (q (w 0x47c0d288e709ae 0x1141d880410132 0xe84456809d1196 0x27b43f64041923e) (w 0x2bc2ca858f072e 0x119435b8455000e 0x232c48f809d1236 0x2b841cb87ec808b)) (q (w 0x17f422a80af015a 0x246c2c785950c7a 0x114465891f013a 0x113a022c041115a) (w 0x6962fe80999392 0xf9c4658a550c7a 0x14dc29f8041013a 0x92648f88ad008a))) (q (q (w 0x26402988ab1911 0x14fc29b824908ca 0x2741f388cb008a 0x116020891f115a) (w 0x27446588b111f1 0xdac0814099923e 0x1c143a7850f036a 0x1c9c39585f10e2a)) (q (w 0x20a427b8553135e 0x9ec58987ed0132 0x140422c85fd08ca 0x14dc1b1816f1046) (w 0x18ac292853f0a82 0x247c30488ad1196 0x26ba04cc825075e 0x20a41d784f70d66))))) (q (q (q (q (w 0x232c48f809d1236 0x9242c888228493 0x160c2bd88250132 0x232c022856b0b0a) (w 0x10440a83a1115a 0x2662c888ac808b 0xda41008ceb12c1 0x268440685dd02de)) (q (w 0x232c1ce86430c7a 0x163c41284f70742 0x1141f780991046 0x9d64568041123e) (w 0x18f440685dd0539 0x9d420c827b873a 0x209441188151196 0x1141f780990b1e))) (q (q (w 0x9d64568041123e 0x208c40a827b1195 0xfbc04c858f104a 0x22b4020891f008a) (w 0x106459085bc84f7 0x27413a854104f6 0x1c6213ac8ad123e 0x11fc40685dd138a)) (q (w 0x13dc13a84d3073a 0x2742c78825075e 0x26441188150742 0x10448f804507de) (w 0xf944064275915a 0x1c9c38a850f06d2 0x26bc2a985250bba 0x20941d784f70492)))) (q (q (q (w 0x208c13a856b0af6 0x205402283ef0132 0xf9c465891f0082 0x1061d088ad013a) (w 0x792022c0390cb9 0xccc32140999192 0x2ac0a9409d8b0a 0x1c002808113de)) (q (w 0x10449d41e581aa 0x92608d8bfa8083 0x50213ac8e70c81 0x1cd43da427b886e) (w 0x311214ec0410fda 0x36c57e43978082 0x164c3fe439d800a 0xe9e5b187368743))) (q (q (w 0x10422543b18b62 0xfbe020846c87cf 0x173a203c041080d 0x1bdc0a0442989aa) (w 0x11660208518889f 0x312223fc6f707dd 0x1afc170448d8466 0x130e3ae844a897f)) (q (w 0x11f2263c0410161 0x27ac23e45379182 0x186c14b82e68a7b 0x161e1958caa8af7) (w 0x92a149c29316b9 0x189a125c16b02da 0x11f2172c61f05ca 0x194c61f45b5933a)))))) (q (q (q (q (q (w 0x2c1464345b78ada 0x7c0ce45cf91f2 0x17a602085e8833b 0x9da2f8c3110c49) (w 0x196c2464629815e 0x98e04a8262891b 0x31d231bc04116c5 0xa8462b465382da)) (q (w 0x14f61d7853c8cd3 0x311a340c9c70b79 0xebc0da469b8082 0x1f6c3ec87e1086e) (w 0x18d661e86348d3b 0x86410d8ced1295 0x1aae29b84988433 0x106e20e841b0da9))) (q (q (w 0x181a20ec42b0871 0x2c2359c101062e 0x11b235ec041047a 0x442350c3690d42) (w 0xc6431a46bf8082 0x10be21780908c6b 0x1562371c18f1209 0xb243fa45b58b6a)) (q (w 0x1bd60208c488dcb 0x2b3a383cc2d0f95 0x16d238bc76703c2 0x10409a47198082) (w 0x120612c84808e4f 0x17b2395c0410bc9 0xc6431a863108c2 0x21522f6cb630eca)))) (q (q (q (w 0x486003812115c2 0x273a161c32f0585 0x18c607a80f90746 0x1fe2356c1e10d59) (w 0x201440087ff18d6 0x104350472d8ff6 0x1d166418c868e87 0x20a440684ef1029)) (q (w 0x114c231862289df 0x8cc3924747979e 0xe9e02083a68e97 0x79a13dc36904f5) (w 0x2c8a3a7c08903fa 0x10942de475d81b6 0x3b44ef80310b06 0x2062018c1c10746))) (q (q (w 0x1ee21d1c81d078e 0x4f430243c7878e 0x1bcc5c7413d9906 0x132c48786058222) (w 0x46c05d846b0082 0x37c2ca826b0e8e 0x9b415782650eba 0x33cc3e447f9892a)) (q (w 0x1f4c3e387cf0f9a 0x1e2c35087848f8f 0x1a8441981428f93 0x32c3fc84ac8d43) (w 0x9945b980df0a7e 0x157a256c26d055e 0xc444878b630eca 0x53c437892f0616))))) (q (q (q (q (w 0xc065811b02ca 0x7642ca804101be 0x2dcc2a0816f0eba 0x188c2ee826d04ca) (w 0x4f22afc2af095a 0x22202bc32b00ae 0x319c03480550b72 0x5bc00180cb1772)) (q (w 0x188c02b855f04ca 0x2dcc2a0816f095a 0x46c157826504da 0x1a8440640578eba) (w 0x44437989370e5a 0x25c402087c7067a 0x164c5d988ef0b1e 0x2ec18582c31412))) (q (q (w 0x1f2209ec49501be 0x164c39644ad80c2 0x24dc3518217095a 0x1f1c19e8111188e) (w 0xbf40f085911a42 0x8a4123813d0386 0x188424a8031135a 0x5a42a08b1d0082)) (q (w 0x37c08d80570492 0x9ac136824d0b2a 0xc15982af0176 0xcf430240318eba) (w 0x100c27740578082 0x15c3e3413d9052 0x9b405d85a101be 0xcf42364057849a)))) (q (q (q (w 0xee40cb44ad8082 0x20ca0cbc041104e 0x20a42e385c909ee 0xcf40888937101a) (w 0x188a277c8250082 0x93424a84ef0bba 0x15c13680df055e 0x15e2ce85a10f96)) (q (w 0x149419e83a7032d 0xe041248b730f96 0x141406f80030b46 0xacc3ae803100ae) (w 0x15e1368265055e 0x90c5b982c302c9 0x65e100816f0372 0x1dc33582271706))) (q (q (w 0x994136805703ba 0x32c00182b3055e 0xe8a02bc75d0236 0x1fea0dcc5c9086e) (w 0x56c31243a38cbe 0x27e21d3c6ad0622 0x1f2c1d3862502aa 0x209c35683110236)) (q (w 0x32c01880570b36 0x1d144b840578eba 0x34041c082490e8e 0xacc157826504d6) (w 0x141406580310006 0x350c26c811b1a46 0x1d7402b826d01be 0xe0631288268063))))))) (q (q (q (q (q (q (w 0x65c36643a78622 0xbf452f814f0062 0x32c08d80571a42 0x994135826d01be) (w 0xc63ae8003055e 0xd4a02bc46708a9 0x2d944134197957e 0x1366191877c85fb)) (q (w 0x1d22133c2671a3d 0x6bc10144ef8722 0xb642fb8c388407 0x157e05e80c48a0b) (w 0x53a2dcc9d30575 0x243a2fbc05110d6 0xaea302c7fd0b42 0x944fe465f8062))) (q (q (w 0x19dc3c446a1804e 0x1d16020876c8d9b 0x215a3a3c01f1991 0x223a4c7a703f6) (w 0x104627475d90ae 0x80a3bec3110edb 0x284a101c9ff03f6 0x1e9c05487491836)) (q (w 0x80c59a4749800e 0x80e13682b7057a 0x2c344f9851f0eb5 0x143a482bd0406) (w 0x47c3fd474984da 0x1b1440487af0852 0x5bc1a781370656 0x225c43382330622)))) (q (q (q (w 0x14042cc85651006 0x18144f9851f0f96 0x6bc15f83a10082 0x3fc13682bd056e) (w 0x47c62045658406 0x2eec30d84910f4f 0x1a841018749065a 0x6bc2eb829702de)) (q (w 0x1f1e13682bd056e 0xbb23d3c26d0f4d 0x1e9c291861b0eae 0x1f1c44b8b250b46) (w 0x80c3a4819302de 0x175c14b82bd035e 0xe8447a826d056e 0x15962b282030e92))) (q (q (w 0x80c2b2818f11e9 0x15963a4826d057a 0xcac3bc811b1655 0x1d24136816d065a) (w 0x24c458d81988eaf 0xa6e0b5829b18f2 0x9b43b380490bed 0x16743fe45f793fe)) (q (w 0xcdc08680090bee 0xa6c06f87570e92 0x1e9e136856501b6 0x1ebc3cd81570c49) (w 0x167c2ce87cb1006 0x159406583a10622 0x223cdc7a7065e 0xa6c3cd88f50bee))))) (q (q (q (q (w 0x1d2413680db01be 0x1d7214dc5650eae 0x159414d80e701b6 0x19c33c871c8537) (w 0x176c27b803d18ae 0x86c3ff822f0462 0x5c40c98985042a 0x18240058a7b057a)) (q (w 0x311c35188050386 0x181402081110e2a 0xc24026880110fe 0x222b2c30703b6) (w 0x325a2fbc9ef014a 0x2704044889111aa 0x55462385e50d96 0x5c400c897f021a))) (q (q (w 0x17dc06d82bd0e1a 0x164c2ce8a47057e 0x76c0fc81fd0aca 0xc2418381c3009a) (w 0x18143e5829b0082 0x5b4450404d82d2 0xd7c2fe827483fb 0x159632f82b484eb)) (q (w 0x8c441c86810f19 0x1c69d45f78466 0x1ec06d81528cbf 0x1592340c11f0cf3) (w 0x54a386c18905ba 0x8cc65f471d90ae 0x17562f985d48e93 0x2d5a3abc0051a09)))) (q (q (q (w 0x424681479b89b6 0x1ebe0028bd28f4f 0x12ea3e3c6551611 0xd0c44a44bb8cb6) (w 0x1d76073875c8f93 0x23f236ec6dd0c09 0x143b147cd8006 0x3461ae80d08ec7)) (q (w 0x34e232dc65b0ee5 0xce439a4773800e 0x1f3e19e89848e6b 0x27c2326c64d0c09) (w 0xce431a47d3800a 0x19fe32b867e8c6b 0x349234cc33d0d31 0xcf464647f98236))) (q (q (w 0x1c5e00387168ff7 0x325a0cbc041032d 0x298c40a47ff867a 0x7ce0f985769003) (w 0x6922bbc2290bed 0x196407241a58c2e 0x17de19e875881cb 0xd4a2c0c5811439)) (q (w 0x16443b143538082 0x193e32b864e8cb3 0x336a1a1c3430ab9 0x195431a455d8eea) (w 0x195616c8c6e8c6b 0x1d0232bc12319d1 0x34c1cd474181b2 0x6962f981a481a7)))))) (q (q (q (q (q (w 0x14021cdc0c911c1 0x43c3b7453b8a76 0x1d8e2d087ca8eb3 0x202a1b7c50b06dd) (w 0x12fe25f832719ee 0x1c4a285c0610f1d 0x2652389c7891096 0x6e4419476f93d2)) (q (w 0x1fd20dcc4c312b2 0x292a3bac79905aa 0xee429e41ad835a 0xe5440a87fd104a) (w 0x2954103816e872b 0x214c5bc453d98a2 0x1e3e48e88271056 0x210a372c6e50fad))) (q (q (w 0x29523ccc7e30592 0x1f1a402cc51040e 0x16c415480b8592 0xc8c3fb405b91da) (w 0x24240ec84f0f5a 0x584671409186d2 0x13342f084d09067 0x120602084808bc3)) (q (w 0x1e22427ccc31005 0x2362433c7b502b2 0x21ae0a8814f0192 0x74a058c7d10161) (w 0xbdc17a803f03de 0xafc06f82b683a7 0xd8c2c1864283df 0x2f9c3ad486f9566)))) (q (q (q (w 0x11fe23f8a9a8eb7 0x105629386e10829 0x1b8603082350bd5 0x21d63f089871079) (w 0x41243cc0411291 0x10423e487f8082 0x1476020851c910b 0x292244ac3af05c1)) (q (w 0x3da44bc36909ee 0x283a07bc0fd052a 0x73430340fd8be6 0x26944448976852b) (w 0x5ba444c9590d76 0x12ec3cc489b81fa 0x29ca44fc04106a2 0x31ac41848a1883e))) (q (q (w 0x204c420881b1072 0x210611985ae9027 0x10dc0828aaf0985 0x10b40978c4c820b) (w 0x1c1408084b7062e 0x3092097c33908da 0x144ad44b785be 0x22b62df8b06914b)) (q (w 0xb145c38c5d0cc5 0x18c1a148b18582 0x2fc60648c58396 0xf641f085529193) (w 0x6ac0d1851087b3 0x23e407e88ba8347 0x13fc586455398a2 0x22ee2708c5e89ff))))) (q (q (q (q (w 0x179436182a10db1 0xc640e68b63026a 0x232e65b8622826b 0x234e3cf81570f69) (w 0x201462883f90669 0x13dc3f748d998e2 0x25743f048e18fe2 0x23d60e687c891cb)) (q (w 0x320247cc0410a6d 0xd0c08885510e2a 0x4461b4853707f6 0x154a29bc4471561) (w 0xdac3674553900a 0x10f42198ba3007e 0x13c41fd83d90712 0xebc44a894909ee))) (q (q (w 0x1c1423e899d1182 0x11e4154438988da 0x13f438781810ce6 0x1ac423e887b0a22) (w 0x17cc2e74181988e 0x33e16f80ce87b3 0x10ce08789fb1449 0x2da23cc1551541)) (q (w 0x19ce08f85cf81b6 0xeda367c3f70535 0x1b6e1ee81f70db6 0xac0dd826505d9) (w 0xa601482bd0576 0xee441388410ec5 0x100c5d8402b8082 0x1d3a44ac827104a)))) (q (q (q (w 0x289c312474f98fa 0x1eda47ec7cb0e9e 0x16e248fc8370646 0x1f42490c417004a) (w 0xfdc3028c490b42 0x11e415f80410b26 0xd741cf83729277 0x1c342a343738006)) (q (w 0x16645f783730a8a 0x604a800086e7 0x164c1b945458502 0xdce339893b0b3a) (w 0x222c41084050f65 0x270423c8c489277 0xafc02083f70c0a 0x6e4225493d8ec6))) (q (q (w 0x2aac20e89208373 0x55431283110c82 0x1f455085cf021a 0x248400e85b8883b) (w 0x18b431088468b73 0x16e420c85af0cfe 0x189449d891f0752 0x173c086815501fe)) (q (w 0x6e42ee841d1542 0x1f2c49e8373101a 0x1cdc23687050fa2 0x112c4ac881316c6) (w 0x167402086050b42 0x20a41fb829b0ce6 0x29aa1b9c3f70536 0x166449e8373049a)))))))) (q (q (q (q (q (q (q (w 0x1f4462443738b26 0x16e642c879e883b 0x280441388231056 0x164c3e584790b9f) (w 0xa2316c37310ee 0x18b40c9837d01b6 0xa62d0837300e2 0xf5443e83e90c85)) (q (w 0x11e4448841711fa 0x256419685fd1026 0x164c2258999132a 0x1041fb86050b32) (w 0x1ad41b980710006 0x8c00c8be70ce6 0x1c34523824d0aca 0x166440940198052))) (q (q (w 0x311c365824d1132 0xfdc302844b12b2 0x164c3e5826d0082 0x6415f84790ce6) (w 0x313c188804c80e3 0xafc16c816f00e2 0x181438680410032 0x1674014847907ee)) (q (w 0x173441640198b42 0x2272014c7ed104e 0x312411987f31066 0x1f2c020841d189e) (w 0x643f6404d857e 0xe7456f899480e3 0x1ed4636807d01b6 0xa43128311062e)))) (q (q (q (w 0x16843e58071104e 0x18142d0804d0032 0x3382026c01907ee 0x145634071837a) (w 0x6cc4f48620837b 0x16740018371056e 0x16642f141b38b26 0x6cc01a861b055a)) (q (w 0xdec367859d00fa 0x148c25180e113c2 0xaec3b782b6806b 0x164c2ce80e113c2) (w 0x1f1c39185568367 0x20b41dc82bf039a 0xa6c52a81b30fda 0x14bc1de83e916aa))) (q (q (w 0x166407988250752 0x27842c980051122 0x2c0425180e117da 0xfdc2d087cb0a46) (w 0x1401a8b5481e7 0x3cc07089e10a46 0x1774320802a806b 0x213428c83110e6e)) (q (w 0x13dc0588b630832 0x111c1de8829082e 0x1042cc8825006a 0xdec2ce88230b26) (w 0x18142d085231602 0x3844f0842d07ee 0x164c026807d01e6 0x326a015c4790b3a))))) (q (q (q (q (w 0x824322403585ae 0xcd2026c333027e 0x80a079c64111ae 0x284c62080ad0152) (w 0x275c46e41b384da 0xb5e66a84908413 0xcd61f683f10b79 0xdc65a8828f0bb1)) (q (w 0xdce08580690295 0x29021bdc4a710a1 0xdf61af849f0886 0xdca1e5c3cb0011) (w 0x1cec3c4437382c2 0x167c48743e985fa 0x166c500813c8887 0xc3c05d824d0062))) (q (q (w 0x7744ff8473120e 0x5ba09ec25f021a 0x21c416c821f0e52 0x9ac4958b191402) (w 0x20944068829128a 0x166c03d805d0012 0x18141fb820302a6 0x12c4221813d04be)) (q (w 0x29ec46f810d08e6 0x12c422188df027a 0x87e61b830e827b 0x4f423cc4431045) (w 0x25ec48b413d9216 0x1b8c15e44a38dba 0xc3c15988648a33 0x1dc0ee811b1706)))) (q (q (q (w 0x4f43158a7b01b6 0xc3c60083088a47 0x2c8c28c452f9646 0x12e2297c5230a5e) (w 0x204441d86c5086e 0x209c15f857506ae 0x8a42ca82bb02aa 0x1464181822702a2)) (q (w 0xfdc32584b101fe 0xc8c26a825f0c0a 0x1ec2cd818f13fa 0x54c31585230a5e) (w 0x12e6291852f00f6 0x18ac258892f0945 0x18141d7843706d2 0x80c3de859b0f72))) (q (q (w 0x128e3db825f0f62 0x172c01d85e70001 0xfec5d181410b8a 0x23044ce86f3126e) (w 0x13dc0da87030e02 0x1ef43dc8437075e 0x2c0c789fd0b36 0xda425180ff120a)) (q (w 0x242425c87b70f62 0x181419c825f0a46 0x242c09e84430676 0x20aa000c90f11be) (w 0x4f63ee879f059e 0xb3e412886d0ff9 0x1704251c7510bd9 0x4b42aa84891696)))))) (q (q (q (q (q (w 0x19d42b3899d0ada 0xce418c85b7188e 0xce45a584a28963 0x170413e85ac8947) (w 0x4b42aa84890962 0x19d42b3899d125a 0xc642db8461188e 0x15b431a83df0672)) (q (w 0x4b41c88a8e825b 0x16ac2d682c507be 0x1b2c2b3892d0db2 0xc642db8461188e) (w 0x4b62b686350672 0x15441a2859d100d 0x34062427d8dd2 0xedc21f8667064e))) (q (q (w 0x172c37e84b30136 0xe4c294883504fa 0x1bdc37486d5071a 0x25642b3899d08da) (w 0x11842d286510896 0x18d419c83190b6e 0x1b7c3fa81d10ada 0x13dc29940c58dda)) (q (w 0x16a4062835907b6 0x2d2c31a8567133a 0x1694328856d0946 0x8ec11b81670fea) (w 0x106c2d08806818b 0x9644d280c5097a 0x12c45a584a30f96 0x311c33a812d0466)))) (q (q (q (w 0x16dc23085a50ca2 0x15b431a83390632 0x3132062c7f5107a 0x93c3e382a718c6) (w 0x1ac436580c50582 0xce42d28651188e 0x1932062c7f50632 0x16f20e8c2d50936)) (q (w 0x22e10382050116 0x81619685850c85 0x16142de86191671 0x9f60208676840f) (w 0x190a193c3e11125 0xb543e343458ac6 0xe4624d855e86b3 0x25321c9c0410c0d))) (q (q (w 0x270445143b791f2 0x1334369830a87b7 0x1bf42aa83a90386 0x10d42e543df8ada) (w 0x1cc432e869304aa 0x169c2bc85ef0e5e 0xf400881f50352 0x2b2410d85e5071a)) (q (w 0x11f443d8c470d46 0x16d41ee844b12b2 0xde43ab425589ee 0xde666c80090102) (w 0x16844f98bd700a5 0x10d62b589a68837 0x30cc54e894f0011 0x10462088828887f))))) (q (q (q (q (w 0x96438f820f05e9 0x212c60483668897 0x20943c488270ffa 0x1ff21b3c7cb05fa) (w 0x1f743c488270dc2 0x11b617e87cb1046 0x208c41385270279 0x4f648e882b0c26)) (q (w 0x178223ec9bf0fb9 0x2e3a24dc11f10b6 0x2032258c79f017a 0x9444aa44b3886e) (w 0xf0c0a944b984b6 0x13562c585bc8787 0x2f32291c3651569 0x14a621684f50b86))) (q (q (w 0x20a4488819f180d 0x14be2698888833f 0x2952299c8b91051 0x474335455180a6) (w 0xaac358869a8aaf 0x158e45288288abf 0xec21ddc0410775 0xb040e943b18082)) (q (w 0x300a2b3c1a704b2 0x200a2bac69500c2 0x2e54435450b8a16 0x111e22388288af3) (w 0x20a22c5c5d71051 0x1041aa45ab8ba6 0xd5e020835686ab 0x9da1a7c041069d)))) (q (q (q (w 0x16fc22a42778b7e 0x16d62f9882888ab 0x18522e0c5f91051 0x10430745c38082) (w 0x111622288288ba7 0x115a229c5bf08a5 0x113441444578b7e 0x17462e88828889b)) (q (w 0x16b22d7c0410b5d 0x10431945ad8082 0x9b613688288baf 0x20a22ecc5f51051) (w 0x9bc414427184e2 0xd46020835084df 0x22fa2d8c0410b61 0x16fc4d645e38082))) (q (q (w 0x179e2df89968bcb 0x20a22f6ca2f1051 0x27f441445f394aa 0x102602084088beb) (w 0x2ada2fcc5bf1345 0x2aec41446078b7e 0x102e020840a8c1f 0x20a230aca0b1051)) (q (w 0x104241461994e2 0x18b62df8ae88907 0x2a92319cb2f1051 0x2cf4414464b8b7e) (w 0x19463a988288c9b 0x20a2339c0410eed 0x1044b146779722 0x1a565ed88288d27))))))) (q (w 0x20a235ac5bf15f9 0x2e6c41443f987f2 0x8862df82208d9f 0x20a2264c5bf0991) (w 0x16fc35b46d39286 0x139602084e48d6f 0x20a236aca6f1051 0x6dd8dd6)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8389353535),(9,10847144907794660253719),(12,963884132261617799),(17,6899911046515666509959),(20,1135039059975331872),(21,136903090692231),(24,1121499123834839191),(26,55315034689386229911437448),(32,129),(34,1751915099662180358),(38,76473561092620302077370516),(41,1094496220117393614),(43,1103514964244193426),(45,76473708666577834723491872),(55,788223404620783751),(56,72544146400066922349740170),(63,14429921343),(65,950362337122140307),(69,596749970051835241733584781457),(72,12618036865563303231567),(76,73148646149317538956542123),(78,1139543211641249949),(79,134700644655253),(80,9187573052623585460403),(81,954879131560116373),(88,72541969292404120653103136),(89,1558296054712647754),(91,113809789468807),(98,74962034730071763123576887),(103,1121496923670519943),(104,118210990121095),(105,9187559539076192723097),(114,127248408177052279909048358),(115,1094478076094898315),(121,9335151500564874297500),(123,7969808679346279465096),(126,1139547611231617193),(129,1824007880823758854),(130,3813556033751113162182670510907454),(131,134154512908402),(136,2596413379568870830008062401961998),(138,8080516178031825715357),(144,8634062628076712738963),(149,1135020366264647741),(150,2596457950549179193851105958592560),(151,73450582046421375026421789),(152,788215707032813718),(154,316950432936802794925910786095),(155,9335147005211651268781),(156,1974318),(157,76473745663680668939722921),(158,614090803521047506707745849391),(160,1540278906820018198),(161,1540279456911474710),(162,9799082127),(164,1072111388281020389706378379311),(173,10201727009),(179,222104838832168),(187,13208413748962376736809),(192,1427412408315198748150301729971113497651937318),(193,50180425800181033961131493015947657256),(195,1139540462124204220),(198,968376735967191175),(202,9150666052579047956630),(203,792357796324418876072712863776),(205,5111635216467800335646038409986182),(206,1035927981531652239),(207,9335174026259458310258),(209,1612345298024603689),(210,5132066197918740406717715165331656),(214,100617193595030),(216,109962371203209),(217,8966135553199758074039),(218,1558295504352788506),(219,113809252540550),(220,40213893525859268897552254628077748274),(222,8929061901823173116039),(232,36574175471421785496559638),(233,6368939076971017257972522568499240),(241,1072111691360620170398830813226),(242,8486430116046624153744),(244,8634058074443668545626),(247,118209782366265),(249,7383589410300383433029353218596896),(254,9335142475223409205418),(257,1094477526070411414),(258,1139543211641364653),(259,626472924402940925382088851629),(260,529884280459922631048837726233),(268,6125881982250684735367682497757198),(271,56523849896095908864639110),(272,6899902034917157068915),(284,11806492698165737947153),(292,1139513522344231051),(293,131953543487662),(298,174245177230202167180350143428537725829158),(303,968376736504209471),(304,6368958884011645846577117779017768),(305,34456525915544702910005271),(307,1094475326912929942),(308,1139544311555645621),(310,102816619585650),(311,100617327632498),(312,102816350888050),(313,950361788171845811),(314,1139547609620979900),(315,819754100241612915),(316,599232499111769452597506064552),(317,103367400792108542871592982),(318,30789479956497),(322,121510666248348),(323,36272091640024608841080881),(327,136355885326525),(329,136904768463029),(330,4722848401019082498074),(332,8486484121853924925523),(333,133603213631566),(334,11806753962470872121376),(348,824256598410469415),(353,139100771664029),(357,118207567044679),(358,101167351930931),(359,70729761082525511001292826),(363,69521204589650608743833750),(368,1504246261309063182),(370,9187523502580377649304),(372,136351858475160),(373,11806492698715896414225),(378,1414163272303001642),(379,1414163272303001626),(380,1414163272302936090),(381,1414162721943142426),(382,131955220938833),(386,6936818046012461760659),(398,9664077871),(402,37478951172067865624117276),(403,37480722275687667310362664),(410,1085495068377850032),(415,1035947225669755014),(416,968389380350853254),(417,4722830383870988599310),(418,9335043406478376927403),(423,1441185969646010416),(424,1441185969646010400),(425,1441185969645944864),(426,1441185969377509408),(427,1441184869865881632),(428,11806479223651947511833),(429,222656742391880),(435,594281949061138241086078566442),(439,98531328466168114862940166),(440,614091709883496945490031198354),(441,86321730297995),(442,139102919409821),(444,534855083633995103040919691402),(445,136903627784345),(446,9187573049875075080398),(448,131945422250016),(449,80274080784518),(451,12282159190),(452,2596433187819015570080188353462286),(456,12618117929805699014681),(457,32989308600346),(458,76171182126839191988322346),(459,3383355),(460,9150553451042148909206),(461,96217603448967),(462,1089973376687325319),(464,1974350),(465,6937153602761000305435512970862614),(467,131954079293472),(469,27506161805062804009533446),(472,508963937866727472),(475,3948013103325702045758),(476,138554573144173),(477,11806425148020893351983),(480,66524144861216),(481,8486470663288825004182),(482,10470006845),(483,916146356987535491015058538524),(485,1058459725509836934),(487,8855473083357954695207),(488,995415378242396298),(491,75264635318065312367788238),(492,76473745663670222505738424),(493,91282754466637057448337422),(495,7708211984171665776226566818062434),(497,198465338834984),(498,75264635367604908268863694),(499,3407934),(500,594273483849917990665437274144),(501,16912711741),(503,3506238),(508,9335174021861613166706),(509,1504245711217672206),(510,76473192009122789901680778),(512,9187455948034801893520),(513,128658296430691),(514,562984041503260701),(515,279253966913945622),(516,4464503913093844582425),(517,544999332492329016),(520,9335174026812032729202),(522,2596448044912875701541385454092302),(525,1099011914573996207),(526,72541969292404120653070368),(528,1657386792259280913),(532,8458366497383761163933457907425306),(533,131955691233424),(535,6936809416135599331503817682403334),(537,120407261945991),(538,109416530913750071848165423),(540,9335151499467107565724),(543,118208238690449),(545,1892415),(546,120410819158130),(547,120410953375858),(549,6369444173129812637842476311650351),(550,120410684416114),(551,1932092074401251350),(553,963886882650996851),(554,981901281160478835),(555,981902380672106611),(556,522480785270915134),(558,921139219441970303187357696050),(559,7627107077052457967525339045756980),(566,72544035606993247350685783),(569,100615851294873),(572,835647),(574,100065759387671),(575,4243161012903638188054),(576,517946396431958042),(577,4612172457219889520669),(580,68723436568618),(582,508940846511808544),(587,1824024375511933004),(588,100949254004974105169363023),(589,8929210537655118823611),(592,119311441690777),(593,2596457950549216114387789445234737),(598,3506223),(600,846824134927031063122482487351),(601,117655462436947),(603,1121523313090437255),(604,284758549830683712087677796358),(605,1441214007192444960),(606,4612194984016132833342),(607,827014676889565655717609332750),(609,4722888963653842223154),(611,34088887386144),(612,569508639874179046496250486899),(615,990912328102002771),(618,623994626214584615929455706284),(620,702640715096104976),(626,4243233078742872473638),(628,1080930434713772064),(629,1139539913039519898),(631,36271648864106050285371436),(632,12765628834750780792858),(633,316947410622438421332469669935),(639,1094503917570711699),(641,963870386017198219),(642,9187573055923462529205),(644,31131758528153741401669642),(645,8855364976076176875535),(652,6899906540167461298326),(653,792356585258758943290813710368),(654,32438814507037),(657,936862531476611143),(660,97863179329587),(663,8458391237142673787398800298926106),(665,1139547609016713330),(667,1094495120403849351),(669,1121524965713928361),(670,9335174031209676570792),(673,626472924476808980763803721880),(674,35363220289262872636243974),(677,13355929156955920621615),(680,76473745663678469111472334),(681,1139547611231650008),(683,120408268603531),(685,4612231017210392854588),(686,7932942225992777425031),(687,279253416822489110),(688,4929066279031579836464804787617818),(689,8486470661086043594866),(690,1121499123901980838),(691,6368961373794408245402899765927982),(692,1892398),(697,4612194984015730008106),(698,69520835506133846053937167),(699,71335257478441286274261039),(700,120407261913230),(701,1103501218134016168),(704,38884361254312894623469052245614796942),(707,103916399558813),(708,9335151511563211866284),(709,134155586650226),(710,126447528566823),(725,124808731189362),(726,1657386792527921200),(727,1657386792527724592),(728,1657386792259289136),(730,139104933027954),(731,4612208498113751007292),(732,45943645766385134997987360),(736,139104664330354),(737,1693419987324829752),(742,563012079788089376),(743,74962256289207961656877088),(744,134704335839346),(745,1693419988130267224),(746,1139547611231699154),(747,1711436585662906428),(748,136905641074802),(749,38689869460746876731506730),(752,8929210537655118545042),(753,1441184870067208224),(754,1103499570611110003),(755,1117027412326383731),(756,463901001410535438),(757,255041945181199821217651351566),(758,8670811988389457387634),(759,37480832969660159670714408),(760,103911432511520),(761,1139547610761887858),(762,842273746773524594),(763,1072111387911986396603986739214),(764,9335169523761758765171),(765,1139544311555596466),(768,9335169527061702738093),(769,9150688575523980214422),(770,639039),(771,8043753311868605218931),(775,1139534964968824946),(776,13429788193594314154028),(777,126456051392551),(778,124259646742642),(780,124259109585010),(782,544997681010171936),(786,62126433886240),(788,1089987120515678387),(790,8523377665534265466995),(791,4722884429816101527578),(792,66800678634040638034854036),(793,9335174018015335997554),(794,68726725247035),(795,3383358),(803,9335151509361906786461),(804,120409141239978),(805,981902930294153331),(806,76473745654661923538010226),(807,4464621029226359275576),(808,9003029041347177382002),(809,9335174029561348718773),(810,76473745650164369345388712),(811,8929210537654111821963),(812,132503433339027),(813,11806479219253095694365),(814,213856219643910),(815,76473192153242926384005267),(816,216055242899462),(817,213308745809960),(818,224853617901608),(819,222652312666118),(820,59822521210098784730594229708680224808),(821,96218006110347),(822,120409074057386),(823,1094495120404078731),(824,1094495120403939478),(825,34760417753075723381891134),(826,3547451),(827,124259378307186),(828,100617059254407),(830,96218006077575),(831,4464621029225822404656),(832,986391135013691527),(835,218256548134952),(836,220455571390504),(837,3187043),(838,162181455118376),(839,87971467567251),(840,32038674276311596202786826),(841,2213825487468602064910),(842,68312389450507019835555954),(844,38687840053155602192711712),(845,3539006),(846,7018293144695921571928420030791706),(847,96218006102151),(848,1094484123408851079),(849,3547439),(850,118209782169742),(851,13355924648406880313355),(852,120407261913235),(853,316944992623171196288982704190),(854,129205234262155),(855,8633913996085943459883),(856,3547447),(857,576510784042254365),(858,6863013045421294633075),(859,121510196109427),(860,10402971706),(861,3416379),(862,508940846780121105),(863,3440702),(864,76473708765672976156090523),(867,1089990971020664967),(868,9335169527061367193780),(869,3547457),(870,648588718844010528),(871,1121520564580032626),(872,73450877460084016599351430),(873,75263971167721363864731762),(874,846779544618819698),(876,1441220604195176496),(877,269898132273184108093777444874),(878,9298276030114432434290),(882,1116994974383554617),(883,38688983890914605919617038),(884,3514703),(887,101167351988371),(889,3449175),(890,34088618950688),(891,3514711),(892,8080520683831147503784),(894,13356005721448725102666),(895,3416411),(898,3514715),(899,87971266175022),(900,8855486620552029077654),(901,7933045809333962743950),(902,1121499123834757255),(904,3023207),(905,747768377314694165829284913190),(906,3449191),(907,8929282580404407320715),(908,481939041164967978),(909,11745247375),(910,846779544618819726),(911,11437499272096421175334),(914,13577366650333239574576),(915,481918149437308975),(917,279249568330498086),(918,7505090787060779112545627602010162),(922,11806492700365767835677),(924,100616455323795),(926,50180425800181940729301195231133532202),(928,8486470661088258408595),(929,3800425643785434152982),(930,34088887451696),(931,1094477526070321287),(932,8855491099951259574315),(933,13577366650333239574575),(935,579418808948415062281202778248),(939,8486470650642897944723),(940,120407060586646),(941,73450729886136926427529366),(942,8965964399369407094918),(943,1072094761824330511264897974286),(944,7896026202252887867535),(945,1695790),(947,129205167079563),(948,1035943925054292115),(949,102816283992218),(950,34088887451680),(952,4722848400468722704410),(953,76473192009125538680750227),(954,1116994972370288697),(956,9298001285247925452954),(958,103908010033184),(967,13873068568094002561140),(971,136351656902713),(972,1117024661197946937),(973,9335169527061702992077),(979,100615851237521),(983,8486488680436113793171),(993,119858981978175),(994,118210050629785),(995,1441220604195176480),(996,11142297321521979711530),(998,1094492919501873291),(999,1360149213027319846),(1001,1035928531287408787),(1002,9150639005139001606187),(1010,6899911046515867697290),(1020,73148092607368896418242694),(1021,792356585258722914493660520480),(1023,792357796324418884868403224608),(1024,70730204155699235404603439),(1026,1139547611231649965),(1029,11806479223651947700256),(1038,138550948626493),(1039,968374535937302673),(1049,100615851221127),(1056,13577380161132188794927),(1060,1094495120404390089),(1062,14832836817),(1063,8855473096552094556231),(1064,118761685926041),(1065,136354877808745),(1066,8634062630277010899082),(1067,103366643605651),(1070,103366643679386),(1071,1117012018828288152),(1072,3481903),(1073,3383599),(1075,10470162465),(1076,842274847292006575),(1079,9335137985368885264541),(1080,1121496924475957398),(1081,11437499272096421175318),(1082,6490985162156895723097137955078176),(1083,10268844167),(1084,3948017612972844769342),(1085,3481959),(1086,8154397743114857177230),(1087,4243165518152533000218),(1088,94018982756491),(1089,76473745663672971351752855),(1090,3473470),(1091,66499000721098818089771142),(1093,12765664862997775466522),(1094,7674696810111240904840),(1095,1360113478899384334),(1096,116562259992721),(1098,109417084915129658790273098),(1099,886401642377635721902182555727),(1100,1441214006924009504),(1101,9335174031209408135340),(1102,1080949679992578107),(1103,792356587398716327545924870176),(1104,13577380161132188786705),(1105,11142315338119512449038),(1107,1396182408629731366),(1108,995415378779332754),(1109,1974499),(1110,9298280541962477576307),(1111,118211527385238),(1112,960732746672498006682182737958),(1113,139104596893867),(1114,1094502817254269129),(1115,9187564034427402395801),(1117,1139544310683238557),(1118,113811198836890),(1120,3481935),(1121,3449143),(1122,38689426612764127604891659),(1123,986402131471908998),(1124,93694961032858202682998803),(1125,75264635376617605148655798),(1126,8855283929978474725434),(1127,10537361542),(1128,1139513521673158810),(1129,10470228001),(1130,9335106460720444039306),(1131,139104597278893),(1132,76473745663672971687288988),(1133,14698111110),(1135,1523775),(1136,8634112156672665083962),(1137,8855274888140710928435),(1138,8634112154473641828406),(1139,139103053766856),(1140,3416445),(1141,16643465271),(1142,16644489273),(1143,1089998668676251814),(1144,113810192179339),(1145,113812004143243),(1146,91277847448039477437923375),(1147,102815075868819),(1149,52176945458194211648724393209652174875),(1151,120409073827982),(1152,842269349062525062),(1153,842267148361449518),(1154,12550627462),(1155,96217603424395),(1156,102816082477195),(1157,1491007),(1158,113811198787734),(1159,1425471),(1160,1139547611231699122),(1161,120410952958099),(1162,777497074875149279111913291823),(1164,1896072624640409638),(1165,1139547611231748312),(1167,1135033560404377661),(1169,1035930179346415677),(1170,1135035759427665981),(1171,13208413754460270542886),(1172,833262149740863630),(1173,102816686727315),(1174,3481969),(1175,138553096110173),(1176,134156727500975),(1177,84122438606986),(1178,10402971711),(1179,3449203),(1180,11806425144171730042905),(1183,8486484158686758821927),(1187,1139547611231781052),(1190,12322906976431257542726),(1191,118208238690451),(1192,15436898479),(1193,1918659564040838266886),(1194,32340684347767820887670790),(1195,118210050654355),(1199,91277847263391892178780174),(1203,9187577558973267247304),(1204,120407261823115),(1205,1139513522210095274),(1206,1974378),(1208,120960977617083),(1212,810745251451175057),(1214,13208332681418425950255),(1215,113810192121991),(1216,569508639874179046496250413171),(1217,1017933926738837618),(1221,118209245298823),(1222,968374537145409671),(1223,138550679928895),(1225,1053962723153674387),(1226,9187577558973266985127),(1229,76473745672675772358877330),(1230,3481963),(1234,11585073225236054728730),(1235,109411771653779054783848495),(1236,3416427),(1241,13577348635934797389872),(1242,13892731023),(1243,1139531114798727325),(1244,74962293209714411527602344),(1246,11585037196439035723823),(1247,83568722632727),(1248,131951059410991),(1249,14020088508102268911676),(1251,132505379938449),(1253,8486470663288824971398),(1254,118211594215559),(1256,9187460452737296728210),(1260,118211594494102),(1261,120410617782426),(1262,136349643120727),(1266,136351858401432),(1267,1090000867967975594),(1270,8633918497494601515146),(1271,8486326530506415587462),(1273,1859759),(1274,17833685210871661313736710),(1275,100616656593031),(1276,87971266175115),(1280,136353804386393),(1282,8597218685024632193230),(1283,1695856),(1284,1103503417425625244),(1291,68723436552224),(1292,11806479191216153165853),(1294,120409141239986),(1296,96217536315537),(1297,1099011914909311159),(1298,120407261945998),(1301,693638465322098827),(1302,1396146674501828630),(1306,113809789468811),(1307,10335993889),(1310,10067492897),(1311,118761685926023),(1312,8486475169637500305608),(1315,8486331036855090659496),(1316,13208413754460270772294),(1318,116010826260627),(1319,1121529913046130869),(1325,1121530461929537689),(1328,968376736503939206),(1330,10738647179),(1331,62266099870727869073277062),(1332,102814404690054),(1338,6936818041062713122950),(1341,12282159242),(1343,85768014356507),(1344,8633923006042299809964),(1345,4206335084793312657414),(1346,1053937981860438159),(1347,1441220604195110944),(1348,15975362285431414972430),(1350,981886983818403975),(1352,8965946382770330902666),(1355,1040449725516931207),(1358,118208238592135),(1359,120960977551547),(1360,113811735707783),(1361,10738581527),(1363,9335151511563212128460),(1364,9335174027361318961352),(1368,118211594018951),(1369,139103053611165),(1374,972895730301067417),(1375,1135039057962598461),(1378,129207382007947),(1380,13208386729564038815782),(1382,108202698242195238399959087),(1384,8929066404872709161106),(1388,100616052621465),(1389,101167351947411),(1391,74055635513298410416554126),(1392,1053958323832209555),(1395,599232500292500697545736077446),(1397,1666466566462398514),(1398,599233709255209296722970951818),(1400,1094477526137757862),(1403,100616052646035),(1404,10738679823),(1405,1139544862318362829),(1407,1121528814004502732),(1408,136903762043084),(1409,1040450275608289415),(1410,136903761952921),(1413,75264635363083714307678358),(1414,133605830647955),(1415,1139547610493149365),(1416,1139539913106481325),(1418,8929070911221921120426),(1422,1121528812863414441),(1425,842273747645841542),(1426,8966176069101918019757),(1427,9335174031210750632136),(1428,8892393620597372199057),(1430,828762948495360138),(1433,986403230916870298),(1440,9335174029561080512725),(1441,9187564044322335940742),(1442,1139544861915447469),(1443,1121523865060548665),(1445,224857711607857),(1450,1089990971155439762),(1452,1121523315305160857),(1453,128107534688406),(1456,100616052621459),(1460,9335174031760506552529),(1463,100615649910926),(1465,9298280542513306992820),(1466,100616052613262),(1469,116008611299462),(1470,12618554848791562485782),(1473,6936818045462168944774),(1475,213308745850927),(1476,13429788193594314203180),(1477,222104838873135),(1478,102816485294234),(1483,981904030141407378),(1484,139102986346675),(1487,119311441510457),(1488,1139531116342476954),(1489,13355924648408021327914),(1490,10537345171),(1491,1121523865061097589),(1493,972895730300936330),(1495,15975159617400802197518),(1500,128103306305670),(1502,465521978879489530049099808910),(1503,6899906535768877908119),(1504,842273747646120104),(1506,98416425255046),(1508,8338874179505261527154),(1514,14429642890),(1515,1099011914909573335),(1518,50179614501320403205255507223513284614),(1520,32340979549718945017839630),(1523,1094477526137757831),(1525,995413729243398294),(1527,101167351849095),(1530,120410617364555),(1532,136901614297260),(1533,9334894775043940892811),(1535,9003105611335123452051),(1539,1139547611231748280),(1540,119860592730187),(1548,842274297670393994),(1551,103366643679389),(1555,6863017558368784269427),(1556,1139514622124327080),(1557,139100906021032),(1560,1914089222441812010),(1561,10537279627),(1562,842273746773426310),(1568,8966135553199758000274),(1573,797207506949963808),(1574,576493741612089370),(1576,1139547611231649980),(1580,61479310120983581885907971940762877992),(1581,109411956121223638827786285),(1584,10335035415),(1585,2214813719),(1586,11806461172968749006865),(1589,111829881547431942942285874),(1590,9335174031207529119901),(1592,1139544311555612853),(1593,1010270902270517682980094640178),(1595,7261399777570449922909246547361830),(1596,103916131229862),(1597,1116992773615460380),(1599,66497856833793073716871316),(1600,108202661326189092844003375),(1603,9187577548526832779416),(1604,76473745663672971553325268),(1607,136904768684089),(1608,108207236141237370949656623),(1612,134702188298408),(1616,9335174031210683146397),(1618,8634098644228005576842),(1619,1121529912375025817),(1620,13208332681419566997542),(1622,1117005969499996217),(1623,1121530463137374361),(1624,1139540462795194525),(1625,109411734719758510718410799),(1626,195610243976937196917075599370),(1628,98967926169768),(1629,108203104088588605979025455),(1630,9150639005135377129515),(1631,8855491099955487432747),(1632,76473745668169972097417368),(1634,8929075414271926919334),(1637,69521167673662056447795350),(1638,1117012018358452376),(1639,986388934446628998),(1640,9298212957725321977899),(1644,118761685377159),(1645,118209849516192),(1647,120407261847691),(1648,1040432681274458250),(1649,100616052547719),(1651,120408805474451),(1655,1040432681274572938),(1656,86321461862534),(1658,9298140883638609731611),(1661,8486484144393913065499),(1667,102814606057617),(1668,8929174493463661822102),(1669,932345738918305937),(1671,139100771582109),(1673,6936818045460759527558),(1675,968376736504135827),(1676,1139531116342124698),(1677,968374536943911051),(1678,8966153571994233585811),(1683,109412029908202684592807978),(1686,102265051390013),(1687,8929206034605582499975),(1688,120410416005259),(1689,842270998598467723),(1691,74960226922158432969752718),(1695,69521352181640139468365958),(1696,1049465170840576134),(1697,8929210537655454359691),(1698,11437526317883374059567),(1699,85772108693537),(1700,118209245290641),(1701,837755302798901281),(1702,113810192146567),(1704,856730678146176996341057290266),(1707,10805813264)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20a236fc9111051 0x2f5c41446e19262 0x18062df86008dc7 0x20a2375cbe71051) (w 0x2bc441446ed9446 0x1ca64a388288e47 0x20a2398c5bf15bd 0x16fc36445fb8bf6)) (q (w 0x1b062df86c08d93 0x20a239dcc071051 0x2c9c414466f8cde 0x1dbe0208c4c8ea7) (w 0x158602085611051 0x20a23bbcb251051 0x19c441447b19092 0x9a613488288ce3))) (q (q (w 0x1b9a3decbff1051 0x16fc4f346e78082 0x204e45a88288fa3 0x20a241dca4f1051) (w 0x31b4414484998a2 0x216663888289097 0x117a42dcc411051 0x1042ed445f8082)) (q (w 0xbae02082ea8bb7 0x13ca11cc0410471 0x16fc58a44f38082 0x18be020862e90cb) (w 0x180a13cc5bf04f1 0x2a4441446038b7e 0x21b62df8cc490d7 0x195a2a1c5431051)))) (q (q (q (w 0x347441446578b7e 0x1a6602086989113 0x1b1a3cdc5bf0f35 0x16fc68446c78b7e) (w 0x22962df8d2e9127 0x1fe245ac5bf15cd 0x1f3441447f98b7e 0x22e62df8d428f9b)) (q (w 0x20a245fcb0d1051 0x1041a1405380a6 0x146e020851a8687 0x20a2073c0e71051) (w 0x4dc41448dd9942 0x3960728828826f 0x20a2050c0a11051 0x4ec41446d18da2))) (q (q (w 0xe762df839c8277 0x262477c5bf11dd 0x16fc57640998b7e 0x17de02085f691f3) (w 0x20a23afc0410ebd 0x175441448fd9912 0x244648d88288bab 0x1cd2441c8831051)) (q (w 0x1043fd47358082 0x1c5e2df87168ff7 0x20a2355c0410d55 0x1414414429b8536) (w 0x245e2df8b728a0b 0x10a2396c5bf0e59 0x20a2214c8290082 0x1d7441442038406))))) (q (q (q (q (w 0x246e2df8ad08ebb 0x130a48ec5bf16a9 0x1043ff44c38082 0x1d1e3a388288fff) (w 0x20a202bc5bf00ad 0x16fc0fe46a18d42 0x17862df85e083fb 0x20a2402c8051051)) (q (w 0x14f4414489b9136 0x2c602080b08a7b 0x1052359c0410d65 0x10445044158082) (w 0x1dc602087709143 0x20a207ec0fd1051 0x104082475b8eb6 0x1040978828820b))) (q (q (w 0x21d60208874825f 0x312a462c0411189 0x22ec41449218082 0xf661ec88289177) (w 0x20a214ac0410529 0xdc441444ff89fe 0x1b3602086cc86e3 0x1072167c041059d)) (q (w 0x1041c4441d8082 0x44602081108713 0x6e2096c0410259 0x6f20dcc5bf0082) (w 0x154c41441bd8b7e 0x210602088408aa7 0x20a2314c5bf0c51 0x10409a48cb9196)))) (q (q (q (w 0x236646c8828826b 0x20a2251c0410945 0x6cc414437d86fa 0x14de29b88288367) (w 0x9520c0c0410301 0x106c41440418082 0x106e2df849a84ab 0x20a224dc5bf0961)) (q (w 0x329c41444b18aa2 0x99e13388288aa3 0x1b0a2dfc89d0fe5 0x214c2104829872e) (w 0x35411282ba913b 0x89603d80770012 0x1419c8a690fd9 0x55437a493181aa))) (q (q (w 0x24ee49880d502a2 0x45c35c88290539 0x5440a987a702aa 0x8f43c480d5000a) (w 0x209a414c9311276 0xafc41489318b2a 0x20a456d81529053 0x9ac3b5482981aa)) (q (w 0x1dae00287ed0d72 0x1e2437a823d1261 0x5bc3b58339057e 0xb7c16e82d902b6) (w 0x8964148073044a 0x6d437f890b07cd 0x3fc40a88251812 0x63c2cd85a1023e)))))) (q (q (q (q (q (w 0x63e4c589cd085a 0x1dae3e18001131d 0x2afc4a6823d0f0d 0x1bd43b689250256) (w 0xafc3e1c3ef0dd2 0xd9400d809f01f6 0x129c068849112ce 0xbf40aa81650ed6)) (q (w 0x1ec06e8151031a 0x262c08f859b0b3e 0x259a04fc5a10b2a 0x129c0688b411336) (w 0x47c0c6800502ca 0x1ec06e81511316 0x592068c59f0b2a 0x34404f40cf819e))) (q (q (w 0x3740a8818f019e 0x28fa04fc18d00f6 0x5440c6809f0802 0x20b204fc07b01ba) (w 0x1b82000c8150002 0x2a9c17f836108aa 0x33e2cd85950c82 0x33c068c5dd0f1d)) (q (w 0x18dc3aa8595000a 0x100649784d30b3e 0x100451f849500b5 0x205202dc4d3125e) (w 0x166c07f805b059e 0x1f0a02dc90b0b42 0x15c24880cf06ca 0x1c2c15f80f10d6e)))) (q (q (q (w 0x16c15d825f0bea 0x1417e809f02ca 0x3740a88155031a 0x166c2d0859500f6) (w 0x16e0c7898b023e 0x263414583031a6d 0x16243b5409f8576 0x8a411f8c990dea)) (q (w 0xbfc181822700de 0x1bd4614876a819f 0xc1c0378229047e 0x15c1cc418d844e) (w 0x5bc2c488d504d2 0x115413444018ed6 0xc46a816f0732 0xc2008395000a))) (q (q (w 0x702134c1c3000a 0x75c1808269005a 0x1e5c067818d043a 0x5540ca809f05d2) (w 0x16842cf859513e6 0x63c4c5811f0b36 0x3740a8805b1442 0x694247409f80f6)) (q (w 0x186c51f40cf8c2e 0x1b7c06780570382 0xe52067c0050b12 0x16842cd85950ed6) (w 0xb41bb80ce831b 0x194c02b816f0926 0xc040c685890dbe 0x140e1821d03ae))))) (q (q (q (q (w 0x167c2cd859513e6 0xa4c0b7402d8b42 0xc1c037823f0e12 0x262c08f802d044e) (w 0x1ec0c7859f0b2a 0xb606e805b013e 0x32640b788690c41 0x89c037823f0e12)) (q (w 0x16544c5802d0606 0x37402d818f0b3e 0x89a016c09f00f6 0x263415f83031242) (w 0x63c01682bb04be 0x3740a881551316 0x2404185402d80f6 0x302444a405b8daa))) (q (q (w 0x27e016800880df 0x2152067c1170236 0xb1c3b6418d888e 0x88c0418340831f) (w 0xcec164876c8107 0x35c0418152832b 0x20e067802d013e 0x4cc0cd863904a9)) (q (w 0x1dc016844712e2 0xc3c68d82210cd6 0x33c04181dd0616 0x87611484c6813f) (w 0x1f8a111c76b02aa 0x230c155877f0d7a 0x88c11381710d7e 0x1dac0cd8c330b2a)))) (q (q (q (w 0x55448480bb00ee 0xc3c126809f0cd6 0x346c0ee830b0622 0xb601680cf0106) (w 0x27e39f86cb06ad 0x220c3cb890b0ed9 0x3344f9816f1252 0x2e34110866b02aa)) (q (w 0x346c48480770622 0x774185802d065a 0x25e2016c0cf0106 0x241c00440838486) (w 0x13dc61840cf9316 0x140441d419b910a 0x18dc36142238a0a 0x1ee427287b6847f))) (q (q (w 0x1fc427287ee8487 0x26f414484c284ab 0x97e34d867504a6 0x9a62d784ef0b59) (w 0x1952144cb4b18e5 0x32ec3eb429382d6 0x1172174c7f10fde 0x9643b843018e9a)) (q (w 0xd061ae8ccc8607 0xd5e1b084710c61 0x1efc28e86490fe9 0x32e410088670782) (w 0x5a40b68229048a 0x109c2de440189be 0x39403085250f12 0x184c41186bf0222))))))) (q (q (q (q (q (q (w 0xcec14f88250ffa 0x164441587cb01cb 0x10042c785930b2a 0x10064738585101a) (w 0x16f414786f91791 0x1ec43718983014e 0x10042238beb1026 0x5b414f88e71156)) (q (w 0x100626d858502d2 0x11c65e488bf0995 0x2314127822f1969 0x1c9c1a7895f1192) (w 0x20943fe86131046 0xa7c40687ed11da 0x1a6c35886a30d96 0x16543e581ed0676))) (q (q (w 0x163c4558471088e 0xa7c10283110b26 0x16442c284010c86 0x14fc5b485bc8803) (w 0x1ca426d82011552 0x161420088050b6a 0x16f464789208803 0x17a2238c53f0b0a)) (q (w 0x8a412087cb00c2 0x1f2c15f82ea8483 0x271c3c485950c4e 0x239c29f84d708e2) (w 0x135e19d869b0d96 0x16f43cf82c71241 0x136c26b884d160a 0xcec2c288e70a7e)))) (q (q (q (w 0x109e2138b2889af 0x14fc213886709ad 0x135e26f858511ce 0x172407f842d1741) (w 0x1f2c17482590c5e 0xa7c292853f0b2a 0x1afc49b87150bba 0x235c2c8858f0676)) (q (w 0x8142c286430622 0x15da277c40109ae 0x141612c85e30e4e 0x14143c08231098d) (w 0x271c2ca88670f96 0x1a6c36584ef0b7a 0xc4410085fd0b1e 0x190c04e820511ae))) (q (q (w 0x100419d858509ae 0x1f546a2882e89af 0x1fb412c82f50e4e 0x1f2c34d86b10cea) (w 0xc4419d85950b1e 0x100426b8601065a 0x9643f644018b22 0xccc14244d7880e)) (q (w 0xd7c2c286010bf2 0x11dc12c84c289df 0x20ac20584d70fda 0x1fb2205c33b101a) (w 0x235c26981391002 0x10042c286470b26 0x1004277840b0bba 0x11de19986008817))))) (q (q (q (q (w 0x135e0b6832d0d91 0x161426b858f0815 0x1e2412088228817 0x13be2c985910ffa) (w 0xd8c2c9859101c9 0x163c2c2863f0b82 0x165441580e58f96 0x190c271880d09de)) (q (w 0x13be433840b0b0a 0x82c6198c1f03d5 0x10944dc405980b2 0x1620f5c4e7050a) (w 0x9142c785850b2a 0x18fc2e0824503d6 0x5a42c284010c86 0x1660aa840b09de))) (q (q (w 0x22c446802f1371 0x234a017c20102d2 0xdc408380a706ae 0x271c2e0863d08ca) (w 0xccc1738867005e 0xa7c2058059065a 0x5542c2816902da 0x3e4234885080b3)) (q (w 0x271c06681550942 0x219c017842511a6 0xb9c19981550b0a 0xbe14f816902da) (w 0x22e321859300a5 0x16401785850c02 0x42c0a6402f8802 0x154440820a80b3)))) (q (q (q (w 0x1562c2824500d2 0xbe14f88ed005d 0x1ed44118c91025d 0x12c4269880d102a) (w 0x1ff435f8715100a 0x1c9c47d40f98676 0x3e412c862f0b1e 0x1f2c34d86750fda)) (q (w 0x10042c285930b2a 0xccc2c883110676 0x24ca07cc02f065a 0x134c400410791ee) (w 0x1f2c08387ed0c86 0x234c0aa859500aa 0x3e4433858f0b26 0x109a02ac5850802))) (q (q (w 0x2acc04e41078a7e 0x2032097c585020e 0x163c2de81b90c96 0x177429f87290b22) (w 0x130c31684b283d7 0x17740f582411046 0x2c1429f83a10c3e 0x96404e84e31566)) (q (w 0x1e2440a87ed02b6 0x55402a812f1a1e 0x161407c87290676 0x2aca017c401005e) (w 0x27419d802f08e2 0xd94303880c80ab 0x209441183b70932 0x163c44288c1102a)))))) (q (q (q (q (q (w 0x138419985850e52 0x15420c85910742 0x15604e833b0802 0x203435f86f30935) (w 0x15424a8b01160a 0x1ca419d809d09c6 0x15619984010b0a 0x394406409d88ee)) (q (w 0x100416489210116 0x27432184e3005e 0x165419d85850666 0x1494566880c8117) (w 0x164c213880700a6 0xb0447a832481cb 0x1e4417582310472 0x1a8c38a80e50ff6))) (q (q (w 0x21bc34d86bf0d96 0x1f2c045883d106a 0x7b414f862b0b2a 0x154093802f0802) (w 0x161404e86431176 0x163c2c8833b0666 0x22e19d840680ab 0xcec37a409d84b2)) (q (w 0x3e618b862e81cb 0x1d34390866908b9 0xb0416286890cca 0x2e8c1088388825f) (w 0x164c2ca87e90f96 0x1db4188864309a6 0x1fc43f5812f0dea 0x16140f6862b0b4a)))) (q (q (q (w 0x1afc49b8715005e 0x100419d8885133a 0x8061178c7683d7 0x1bd42ca87cb02f6) (w 0x1afc38a81ed0b4a 0x171c128812f0676 0x7ac196863f0bba 0x16140f6862b0b4a)) (q (w 0x1afc49b8715005e 0x69450241eb8676 0x15dc29f81a58c2e 0x4140e1880d0e56) (w 0x5ec1d083f703fa 0x134c2ee85fd0f96 0xcb4321863f0b2a 0x7ac27b88e11032))) (q (q (w 0x182419d8585053e 0x1df20f5c4010b1e 0x161430084d70dca 0x16f40d2880c8417) (w 0x164c08389c7020a 0x205c490827d0f16 0x17f42ee864309a6 0x41619685850c7e)) (q (w 0x10b414c837b1019 0x1e841d0881710f2 0x134c3e58105058e 0x20bc19686430b2a) (w 0x82c2c781eb0fde 0xcec0178585053e 0x3e43db41058802 0x7a409740f999f6))))) (q (q (q (q (w 0x269416481010b1e 0x18ac2d283170e6a 0x19d4365802f03da 0x1afc49b87150d36) (w 0x15408280f90676 0x13dc3dc41018802 0x17742c783c6820f 0x4ba0d2c5850c7e)) (q (w 0x1db42c782c9020e 0x3e408081a50622 0x96435f8715126e 0x7b431585a5020a) (w 0x100419d8055005e 0x406476829c81f3 0x3e2082c1951055 0x29fc40a40f98b22))) (q (q (w 0x65602a8401020f 0x165441282950f95 0xcd20cac1950b1e 0x18542a484e7043a) (w 0x1db20d2c33b050a 0x22ac0d282050dca 0x10040b4829f0b22 0x3e419d8055005e)) (q (w 0xcb43f641a5832a 0x16140ca81a50e52 0x1ca4475419581f2 0x3e42c281950622) (w 0xfb44dc822901ca 0x1ca4237828509ce 0x65418886430c7e 0x1004017805501f2)))) (q (q (q (w 0x229a017c1690b0a 0x5ec27b81770972 0xb14117834e80ab 0x96c18389550622) (w 0x3960e1824d04a2 0xb04162843d12a9 0x1fd407282a50b96 0x14540e6836b00aa)) (q (w 0x1b2c27b817b1746 0x24dc38a869b0d62 0x156442899d0d7e 0x4e15380130549) (w 0x260c45f80a70ce1 0x118422c40a78d2a 0x186c2f340e58862 0x6000839481f3))) (q (q (w 0x31620b4c11b0441 0xb1c13e4177862a 0x56c3cf87dd0f12 0x6964df8406832b) (w 0xfba0f4c2c906a1 0x23a41f341eb889e 0x15b40cd41ed9386 0x55415f8cda840b)) (q (w 0x8fc11984c70776 0x6f607081bc8417 0x26d2070c0e11149 0x22e422b421d8152) (w 0x105a11cc3f70536 0x1fca035c06b1122 0x18140f5423f891a 0x5b413b424187ee)))))))) (q (q (q (q (q (q (q (w 0xa1648d89ed03ce 0x1ac43ee86130555 0x140430c869b049a 0x16842ce85990f96) (w 0xa214cc3f70c0a 0x554211816506ea 0xa9e08e814f1666 0x2a9c61988d30051)) (q (w 0x22a41b084670856 0x166420682a708a2 0x37c06580a90472 0x29ec03c85a10f96) (w 0xb9e2338966854f 0x143420b83a90e31 0x208c0f5872b06ca 0x1fb411981cd0b3a))) (q (q (w 0x1e411c8827104a 0x2a421680bb0b32 0x16843e5838701be 0x29ec15383f70c0a) (w 0x10b405d82408473 0x8e62c982388483 0xfdc302848d0ec5 0x8e43ee82c7140e)) (q (w 0xef422842a78f3e 0x2a41e542eb86c2 0x1b32192c2a70192 0x4a40da433391da) (w 0x8c438284c70166 0x20543c487b5095a 0xfdc30285a10f96 0x53c0b1815f0752)))) (q (q (q (w 0xf540278079085a 0x2a415380cd05d6 0x2a406488c7064a 0x8d447a40b3854e) (w 0x1e2441187ed104e 0x1a6c35187dd104a 0x9420b88910253 0x1334232823916f6)) (q (w 0x18143e585930b3a 0x166405985a107ee 0xe7c30f813c854f 0x32420b8b33109a) (w 0x1b442e8880d004a 0xa9c14289ed088e 0x164c2cc84cd0152 0xfdc30285a10f96))) (q (q (w 0xa1611c80b30b3a 0x3a42e886230665 0x17842c0816301d6 0x16640a780a901c6) (w 0x8e405985a10f96 0x1552074c2850006 0x209c1ef85150082 0x209420188230c26)) (q (w 0x70c38a87651352 0x246c35f863707ce 0x166405480e9088e 0x18142d087cb0b26) (w 0x3a611c859d07ee 0x1814245806b0251 0x8e423280b307ee 0xfdc302812881d7))))) (q (q (q (q (w 0x3a407580e302c6 0x164c3e582850006 0x53c2cc85a10b3a 0x2cc26682390152) (w 0x2dea071c0a9136a 0x20b2074c0e3023a 0x1e242a982350e4a 0x12545008827104a)) (q (w 0x18dc37b87370286 0x1814222889107de 0x3ae20c842d07ee 0x114c2f2835f12cd) (w 0x50c24a8a0101d6 0x32440683ef0dee 0x16743e580e901ba 0x16842cc8593082e))) (q (q (w 0x10b405d83f70c0a 0x13040a380b30152 0x7ac40640e381c6 0x38c074c3650916) (w 0x10b405d83f70c0a 0x20341b2824081c7 0xee442040eb8916 0x1f2c31b8737104e)) (q (w 0x23b2094c3f70c0a 0xaac15f824d033e 0x1f2c3ee86130552 0xfdc30286bf1186) (w 0x166420b84190252 0x16842ce80790b26 0x2ec11c80b301d6 0x67e14c8450828f)))) (q (q (q (w 0x2ec0a38b7b01ba 0x51e07182390152 0x166455385a10251 0x11941b080570b26) (w 0x2a4071814708aa 0x10640db841680af 0x37405980eb00ae 0x2a4071814708ae)) (q (w 0x2ce262814e80af 0x1e402b815512d1 0xf545ea82ea81c7 0x2a4209814f009e) (w 0x13e2cc805702aa 0x941c2835f08a1 0x105a012c0a90916 0x16740278025043a))) (q (q (w 0x8740748416804b 0x10b405d83f70c0a 0x13c20980b2809f 0x9602b8155004a) (w 0x13e05480e30011 0x351c21182e71121 0x20340a184951402 0x13c06480dd085a)) (q (w 0x181451283ef0dee 0x164c2ce80bb07ee 0x15c0aa8025081e 0x15c06688d2809f) (w 0x38e22b819e8167 0x38c059810b17a9 0x94207814f009e 0x2a411c805702aa)))))) (q (q (q (q (q (w 0x15d45d740258176 0xf62027c72b0d36 0x1184143405789b6 0x16dc0f6876d098e) (w 0xb6401185648153 0xefc4e8402382da 0x121419f40b38792 0x1f1c2b38a8681c7)) (q (w 0x7c434840e98632 0x154c57d8b0081d7 0x24243f241298b6a 0x8c386816e828f) (w 0x4a602981288047 0x3740cfc06d02a5 0x207a0f6c11f036f 0x11ac1cc421d82c2))) (q (q (w 0x14ec39d4235891e 0x8bc2f742398a86 0x299a120c1f50466 0x42400380050f4e) (w 0x55c39a410981aa 0x18dc361889e82af 0x32b42464285867a 0x23b424642879006)) (q (w 0x194031865c8533 0x70c17888cc854f 0x9fc5c382a70436 0xa941e0824d012a) (w 0xf3c42187990552 0x230c14382990fc6 0xc4444288610d7e 0xe2c2e9427f850a)))) (q (q (q (w 0x1cc2143c52d0a1e 0xb43e5429981aa 0x237c016890e85cf 0x237c0a3890e805b) (w 0x237c60c890e828f 0x243c46f8d3305d7 0x2cb2192c1470566 0x243c49583250236)) (q (w 0x36c482432591be 0xcf646f8147066b 0x1e8c2108711112d 0x181429381d10ef6) (w 0x27c21041d19046 0x1e743c2852705aa 0x29d418881d1101e 0x8a4041882702aa))) (q (q (w 0x89c2ca882b029e 0xbac0ee80770b36 0x1c8c15a8265067a 0x237c30283250aca) (w 0x2ec487802d0886 0xb60a380cb01b6 0x151203bc33511bd 0x31ac1fd85c50076)) (q (w 0xce41d784f71746 0x10dc30283690676 0x1c04460899d126e 0x18141d7888b0e06) (w 0x24d400580ff104a 0xebc412400b8b36 0x9ec37886ff036a 0x166c07f84370016))))) (q (q (q (q (w 0x237c08f88150c0a 0x2c13685188017 0x11e448788df00ee 0x2e016807f101a) (w 0x77461a80778cf2 0x2c8a03fc90f11be 0xb418782af1212 0x1dc00588df00fe)) (q (w 0x1dc10f407f921e 0xb403f82b1055a 0x242c487800b11be 0x21404383548017) (w 0x23041d783b707f6 0x2c34d86cb110a 0x6d402286fa805b 0x1161d5849d07f6))) (q (q (w 0x1a6a03bc00b07dd 0x2c31b407f8016 0x5bc5e0896a8107 0x2c2df876c810b) (w 0xd440d38260810f 0x2c36586750bc6 0x51e48687ca813f 0x2c27282a30281)) (q (w 0x69e00583e68283 0x20e20c7c00b031d 0x2c43f41b589ee 0x7760aa894e83a3) (w 0xbb210fc05d0bed 0x85a113c6df0bf6 0x2c10a42178016 0x86e005821a842b)))) (q (q (q (w 0xd4a130c00b06a9 0x2c1a742a38016 0xaa600582a8855b 0xa92158c00b06a1) (w 0x2c15542a58016 0xad600584048557 0x1022175c00b1431 0x2c35f43258016)) (q (w 0xce60058884866b 0x19ca19dc00b10f1 0x2c25e433d8016 0xd3e00584e4867f) (w 0x2f721a8c00b08b1 0x2c2ad43538016 0xd5e005856086ab 0x131a1afc00b0dcd))) (q (q (w 0x2c2ed43618016 0xdc6005872a86d7 0x60a1bdc00b0c9d 0x2c33f41838016) (w 0xe1e005851a870b 0x1bd21c4c00b0e79 0x2c14e438b8016 0x8660058218853b)) (q (w 0x16da1cac00b0e85 0x2c38c43998016 0xe8600586aa873f 0x130a1d5c00b0e25) (w 0x2c0cb43af8016 0x2c600580b0832f 0x23221dec00b0ed9 0x2c43a43bf8016))))))) (q (q (q (q (q (q (w 0xf2e00588b0878f 0x1232167c00b059d 0x2c20e43d58016 0x446005811087bf) (w 0xec20dcc00b0371 0x2c10443b18016 0x4d600581348413 0xd9a0c0c00b0301)) (q (w 0x2c02043678016 0x4f6005813c8083 0xeea1dbc00b076d 0x2c12143bb8016) (w 0x82e005820a8487 0x152027c00b009d 0x2c0f440558016 0x816005820483d3))) (q (q (w 0x11fa0f5c00b03d5 0x2c0cd43e78016 0xfbe005895e8337 0x157a12ac00b04a9) (w 0x2c12f43fb8016 0x1006005874484bf 0x392009c00b0025 0x2c11f40e58016)) (q (w 0x2a600580a8847f 0x692080c00b0201 0x2c13f41a58016 0x1fc35882a88017) (w 0x1f8c3e583cf04ff 0x3e614b80f8880b 0x1dc2073c7f901cd 0x64c35a425d84ba)))) (q (q (q (w 0x34c401284d0852f 0xd821e4c3c9023a 0x202c41e44078452 0x102641f87e10fe2) (w 0x249a205c4470995 0x2a5a165c37b0596 0x85a1bdc5010b56 0xce2206c23100c2)) (q (w 0xef2207cac910f6 0xafc1de44138622 0x1bac3ae82b6883b 0xecc353442184da) (w 0xbd401f82f68767 0x21ec49b812e807f 0xcd41c584f7062a 0xf0450b83610672))) (q (q (w 0x3f438444239072 0xd2417a44259222 0x1fc461867510e6 0x66a213c259066a) (w 0x238c3f140418082 0x10c615f838a8857 0x1ae421ec9f90011 0x110e54e82ef12ae)) (q (w 0xe4c0e281cb13e9 0xbde03f867505ee 0x20921c9c6130551 0x184c1b8444f852a) (w 0x1fb4544807e88a3 0x14dc0294457904a 0x82c3ee44598102 0x208c2c785e9104e))))) (q (q (q (q (w 0x8c45f088250b2e 0x20b43f687890632 0x1f2c0a680ff00ba 0x1f1406e81550d3e) (w 0x208a230c06d10ce 0x1f742f484570b2e 0x5bc2e8804c88cb 0xaec4fb82bd01de)) (q (w 0x116466c8ab108ca 0x7c02e800302aa 0x1f2c3c4823110ce 0x1d643e284610d8e) (w 0x1f4036869f10ce 0x1912026c15501ba 0x3d42bd813f07ea 0x2d401a83311566))) (q (q (w 0x1294250886708c2 0x554026816b01ee 0x5e00b806d01ba 0xd6248891d0925) (w 0x3740aa801702a1 0x28f4036815a802f 0x1d6200bc0dd002e 0x5c004404d819a)) (q (w 0x56a036c1551226 0x1b4026815519be 0x3341c1814a809b 0x5c02688d310ce) (w 0x5c46d81551226 0x1b640e862e809b 0x113a05ac0cd1479 0x3be07f856309fe)))) (q (q (q (w 0x82c412858f104d 0x3bc31787dd052a 0x1ed418b80b500ea 0x1fb402680ff024a) (w 0x3344338a210f96 0x3340aa814d11a6 0x1a40a8404d91a6 0x234c0668867009a)) (q (w 0x27641b1404d82aa 0x1340aa843e816b 0x5c0ee800881df 0x56c066815500b2) (w 0x4d200bc04d01de 0x314423404d8466 0x18bc1a4809c80b3 0x2b60568454813b))) (q (q (w 0x158a062c4a70aa5 0x110c43340c7818e 0x56a077c01702aa 0x5c07787c5087e) (w 0xb1c13f401782aa 0x3d60b0843e81df 0x189a07bc2c70551 0x17ca092c2bf173e)) (q (w 0x6ec172413f8afa 0xcd20ddcbb90c4e 0xbd20c0c1811232 0x198c1e581c50542) (w 0xb041a4875f054e 0x776351834d058a 0x82e22480d7091d 0x9fe0078011069d)))))) (q (q (q (q (q (w 0x2fea0ebc1d70f95 0x14e447343318246 0xa721c1c5531222 0x93429443f5857e) (w 0x10fe0bd8c810556 0x1ed21c4c3150711 0x166c3e5444989be 0xe8e1f383a2889f)) (q (w 0x208a1f3c5ff1981 0x134c2674455872a 0x20c36180e888b3 0x2a2074c1a70d76) (w 0x20b441284618632 0x128c0964465904e 0x2c142be8752825b 0x1a3400944678956))) (q (q (w 0x11a6115809e8027 0xc6450b81cd00fe 0x86c3a4888e88d7 0x55e16a81568437) (w 0x1a5a237c3190779 0x8ec00944718cce 0x4e0f483150626 0x32fc50b831908d1)) (q (w 0x11de03f87f3108a 0x1663cc82c900b1 0x222a167c2cf1029 0x209423cc8151812) (w 0x5c415f82ca88ff 0x272c45a8893149a 0x187400942cb837a 0x1f7c12c83c10592)))) (q (q (q (w 0x230c04186c31062 0x18441cf4013866a 0x1d4422e82f10aaa 0xc4c18a86650e66) (w 0x155222ec335126e 0x103a0e4c1c903ea 0xe2c22e81a90342 0xc9a0d0c4f7077a)) (q (w 0x26cc2d881f583ee 0x149c16882d3068e 0xc9e31283d503ef 0x103e332875108bd) (w 0x312242c23b04c1 0xb1424240c580a6 0x1f1c2928b46890b 0xcfe18c833f0732))) (q (q (w 0xe6609f8b010aa5 0xb740c284870575 0x6162a9853d0baa 0xc44491827510dd) (w 0x110424f8a408917 0x12664a885d4891b 0x111c2da863307c9 0x16d431983d687cb)) (q (w 0x724097449b888e 0x20fa097c4f70342 0x122441b41c981d2 0x4be0978422893b) (w 0xeba211c5d914b5 0x15cc3f3449f8bba 0x23943f087e30d5e 0x94c18d87268943))))) (q (q (q (q (w 0x129610280408637 0x944252836d12a9 0xaac12a852b04b6 0x1f5c3f7817b05d2) (w 0xcd438a88c30fe2 0x19c330867a86db 0x97c25a82fa80cf 0x94e03f867504a6)) (q (w 0x59c284810304b9 0x15642b883b504a6 0x69c4d488e50336 0x5d63ef817d02ea) (w 0x1c08e83cd0bc1 0x30421f81ea82fb 0x320446283bf1506 0x1ac42a6817b06d2))) (q (q (w 0x97619a871500fe 0x175212fc4f90b95 0xe7a139c6df04e6 0x24dc2e5842d17ea) (w 0x213c4be42fb866a 0x10fe29781d0876b 0x155c354869f0011 0x77e0ef87ca894b)) (q (w 0x20203dc07b0f95 0x8340f34081841a 0x6460c887ca83cf 0x168a039c0730f95) (w 0x8340cc44ad841a 0x12c64f987ca8333 0x1da2259c20d15c1 0x8344c044b5841a)))) (q (q (q (w 0x12f610689ee8973 0xff2110c2210f95 0x83426443fd841a 0x131634f87ca8987) (w 0x1f2a263c6e10f95 0x1c6c3e544c9931a 0x135e59687ca899f 0x1f2a270c20d1685)) (q (w 0x83452344e59616 0x13be10687bc89cf 0x1f2a13cc20d04f1 0x83454244ff977a) (w 0x143610688888a0b 0x1f4a28ac20d0ead 0x19ac3e54519841a 0x14a65c187ca8a37))) (q (q (w 0x27b2098c1310f95 0x834368452d841a 0x26610680988a5f 0x79229bc20d0e81) (w 0x8343b941e5841a 0x14ee45e87ca8a73 0x6722a2c20d1501 0x834090419d841a)) (q (w 0x92e106824a8243 0x1f2a2a4cd490f95 0x8341d545558d02 0x156e51087ca8757) (w 0x197a1cdc39b0f95 0x834058455f841a 0x1586106875a8163 0xb5a1efc20d07bd))))))))) (q (q (q (q (q (q (q (q (w 0x8343a742d7841a 0xd9e10683668ac7 0xde2236c20d08d9 0x33c3e54379841a) (w 0x16e02d87ca819f 0x1f2a112c2250f95 0x834084416982d2 0x83610684048213)) (q (w 0x1f2a202c67d0f95 0xb2c3e54185830a 0x126624c87ca8597 0x1f2a0dec1bd0f95) (w 0x12943e545578aae 0x159e00b880c894b 0x5540a68761029d 0x2c2274571802e))) (q (q (w 0x1aa40044573853e 0x5f42c68155080a 0x15cc00b8567137e 0x229c164808b0176) (w 0x5f612c807f0d62 0x28dc49f80ff087d 0x5f42b98567089e 0x22c35880bb114e)) (q (w 0x1fb412c807f034e 0x20ac2cc829f0592 0x8b410a417d8b1e 0x1fc0c086a3038a) (w 0x103a0c0c17b0a4e 0x1d5411d82370626 0xb2404183c1077a 0x584551421590a6)))) (q (q (q (w 0xf7c043820d00ea 0x113c164829f0c3a 0x208c0c08826810f 0x113c0438567041b) (w 0x20ac3f6817d0a9a 0x8b618b87b4810f 0x113c043829f0015 0x159c10687ec810f)) (q (w 0x113c0be854d010e 0x1ff2043c58f1056 0x11bc416417d9902 0x21e04382c90fda) (w 0x602106c3191059 0x208c41386130e3e 0xa7c03f86b1089e 0x1fb416485670a9a))) (q (q (w 0xefc0ee4087810e 0x21e043882a8303 0xd0a0eec4fd12f9 0x3fc179814b00ba) (w 0x2ec060823b85ee 0x1ac40bd88a70552 0xb24200822f00fe 0xbde347886685e7)) (q (w 0x8ea043c58f010d 0xa9405d80c1045e 0x1fc35882a90802 0x188c5758a048477) (w 0x154444d44018c4e 0x126c029440f91ba 0x138c09f43998732 0xd4a207c40f160a))))) (q (q (q (q (w 0x5ec15583bf0182 0x3aa21fc2f106a7 0x1fbc2f487c90076 0xc541a98c5881d7) (w 0xf5414180eb04b2 0x1b0c1198625090a 0x1fc35886a30106 0x2122075c335126e)) (q (w 0xf5418882bf07b2 0x7d42d643538c4a 0xa7c09285250762 0x8cc04187370c56) (w 0x3ac40641258506 0x189424283d5024a 0x20c361862b0c12 0x7d62538400824b))) (q (q (w 0xefc200c0c10cb9 0xb1c3d281f5101a 0xaac1e588c5057e 0xf3c401842b0e3e) (w 0xa7c09288310fe6 0x24dc03f86b10d46 0x15f43944125866a 0x7d631283530622)) (q (w 0x20340fa83b51061 0x49420884f50732 0x1c542a6829f0b32 0x496043844f066a) (w 0x7c40ea809508e1 0xa94154803b001a 0x5ec2f487c90e3e 0xc4c0b98c58812b)))) (q (q (q (w 0x1fbc12c83150e3e 0x75611983bb012a 0x7d617a81c518b1 0x25611980950775) (w 0x71415584010cc5 0xb043f68259077e 0x1f2401d8095058a 0x8cc2a6817b0bd2)) (q (w 0xb1416081f48077 0x1fbc12c81d50692 0x21c304854d0076 0x1c7a01dc5670c56) (w 0x1fcc1e788030302 0x20c361829f0076 0x1fc33a86b10d46 0x159c2278335126e))) (q (q (w 0x5f201dc599024a 0x208c2b383350e2a 0x21c14f841109ea 0x113c09285990076) (w 0xaac006865c8077 0x198c0bd85e9077e 0xfc17a81c518b2 0x7541a482c50582)) (q (w 0x3612c85670466 0x144c1d78525174d 0x12442478365085a 0x1fc35882ab0176) (w 0x20b2092c3350e2a 0x1fb401d854d01d2 0x496253812481d3 0x1ea40bd817d901a)))))) (q (q (q (q (q (w 0x24e415f883701d6 0x1b0c30483d50b9a 0x3a20c0c2590106 0x133a074c03b0052) (w 0x5340a7815b0186 0x18bc07f81f58e0e 0xec3f6882d0632 0x211217ac0e902aa)) (q (w 0x1a8c04186c3001a 0x24dc03f86750d62 0x10ec12f4353866a 0x1994331865d0e1e) (w 0xb14160817b02f2 0x3fc630808b0556 0x1224317803f038a 0x1fb412c83530632))) (q (q (w 0xcd43588675126e 0x3a42b382f500fe 0xec04386090a9a 0x30401f865c81d3) (w 0x7161e582ab077e 0x1c3c27e85111045 0x1c542518b4b0b4e 0xa844138a17066a)) (q (w 0x1f1c16282c103a6 0x1fb44168319142e 0x20c03f86c30cea 0x21c01d86090a9a) (w 0x21e01d802901d2 0x56c46980731449 0x7720e9c155094a 0xf2c033868b0022)))) (q (q (q (w 0xd343e485e90396 0x5540bd83bf0476 0x1fc35886a30ace 0x1972008c3350e2a) (w 0x223c1e5805f0396 0x8cc1dd83bf0f9e 0x208c41386130022 0xfdc3f6882d0632)) (q (w 0x3a414f803b0a9a 0x20c36180870ace 0x113c03f86b10d46 0x208c12e87fc8023) (w 0x3a422780110fda 0x10fa008c0870ace 0xe2c3e48283058a 0x1fc35886a306c2))) (q (q (w 0x108c57f86268077 0x12341b1405f960a 0x42033cb01115a 0x8f41c540118b1e) (w 0x462cb8010810f 0x12041a582130ebd 0x1c7c51b80ff0ede 0x22c35880bb017e)) (q (w 0x1fb412c856700fe 0x19d422586d881d3 0x72e18c86cb0d62 0x77606081790555) (w 0x209a109c1630a05 0x8cc2d6425d87aa 0x46608c814684bf 0x189424282c102ed))))) (q (q (q (q (w 0x8b4317414787aa 0x10b426580ff021e 0x96419a89370b96 0x8b6009883482ef) (w 0x13dc0bb84df0201 0x1b0c14f8825045a 0x40600887ed0106 0xa7428e82c10511)) (q (w 0x100c0bb84df0892 0x1b0c0808609104e 0xcd449b82590106 0x4063f6862b0022) (w 0x25c11b831312a5 0x21cc1c583bd02fe 0x121403f86b10e3e 0xecc04bc0830d86))) (q (q (w 0x172c47688270ffa 0xa7c412822d09ee 0x69c4d48335126e 0x4bc418417784b2) (w 0x24dc0d389a90e2a 0x2e7c1eb412f866a 0x203421685dd012e 0x31ac2e585c70766)) (q (w 0x208c3fe88150806 0x5dc3048825025e 0xa7c31587630202 0x69c4d48335126e) (w 0x25e3f682590022 0x1b607f810f00d9 0x18d42e583a908b1 0xee44168403112a)))) (q (q (q (w 0x26a419a893700da 0x1fb412c8011034e 0x1bc0e4406d812e 0x1fb404b806d0ec6) (w 0x1b600881a71352 0x1be07f80bb0139 0x264c26788f902a2 0x25e00b81550aae)) (q (w 0x5540a8806f029d 0x1cc17e84be80df 0x1ba4396806f00ba 0x5c19a893700ee) (w 0x1fb43b1809704b2 0x20c2036c01100da 0xb1c3d04097836a 0x1a2412d8300813b))) (q (q (w 0x7c413f810192aa 0x12ec160821b0f9e 0x8fc0bd85270a56 0x238417487f10fe6) (w 0x20c361829f0fde 0x24dc38a807f0d46 0x4be0368011066a 0x3ac0bd82bf02f9)) (q (w 0x20e441781d50f46 0x96435880830d86 0xcd4036812f126e 0x1824008807f0d46) (w 0x20e430e8939107a 0x4403680830d86 0x23d41a3871e81d7 0x5de12c872702f6))))))) (q (q (q (q (q (q (w 0x15ac0818cb1127d 0x1f3c134816702f2 0x248c11983d5090a 0xc540bb88310026) (w 0xc0c39383110626 0x4bc12c80eb039a 0x20c39b86c3053e 0x1b403f86b10d46)) (q (w 0xa041a840138c56 0x1f3c23d89550b96 0x25f429580c1017e 0x1fc43f9836d02f6) (w 0xa7c3f788e105d2 0x24dc38a807f0d46 0x3ae0368011066a 0x20bc00682c90129))) (q (q (w 0x1a8c04186c31072 0x24dc03f86750d62 0x18ac0368011066a 0x36009856701d6) (w 0x2561818c63084d 0x159c075800d039a 0x1fa2006c06d0026 0xffc20c805d082e)) (q (w 0x1d2c10d83650752 0x1fdc0bd897d0dfa 0x1fbc47087f10fe6 0x1fc35180830e6e) (w 0x69c4d483350e2a 0x4e006806d0022 0xa7c41c81810811 0x1b400880830d86)))) (q (q (q (w 0x1272075c013001a 0x4be12c81cd02ee 0xc640bd81c50acd 0x20fc41780eb0396) (w 0x340098259025e 0x1a8c358867500da 0x1e22006c01100fe 0x15a400640138ab6)) (q (w 0x133c17b815a80db 0x1bc039c07302aa 0x9a2075c7ed00df 0xf1a0bec56d0642) (w 0x53a0bfc8390466 0xe1c63d805d02be 0x1b0c11988991146 0xc5c03f86a30106))) (q (q (w 0x210a0c0c29f050a 0xc0c07f818109d2 0x20c361829f02fe 0x1b0c0a3883882ff) (w 0xcd449b82590106 0x26c24f863e828f 0x5e401c856b0cba 0x1f3c451866304d2)) (q (w 0x1b0c11984851132 0x1fc35180830e6e 0xc4c1888303039a 0x26e12c8727062a) (w 0x60613a84531a31 0x18240a3809b104d 0x34315850702fe 0xa43f6801100da))))) (q (q (q (q (w 0x5cc4a9400d80da 0x1f3c1898315017e 0xc0c3938039084e 0x1a8c4128457039a) (w 0x1fc358825903ba 0xe611985670022 0xe441c8cbf0129 0x34008806d0fda)) (q (w 0x9cc1468652801b 0x4414f80398dbe 0x256258806d801a 0x18420f854f05c1) (w 0x20aa04dc40d1142 0x3431587ed042a 0x3442c54147904e 0x34164808b049a))) (q (q (w 0x4404187550a02 0x55403981510176 0x3460a3882b053e 0xa7c0bfc23308a1) (w 0x20943f680d1039a 0xd2c47a41b58022 0x6d4418884305e6 0x5542b3882501a2)) (q (w 0x1fb403f86a3028e 0x51e2b480d18022 0x209c0a3861d1055 0x1a1c27d8c5a836b) (w 0x71634186850d16 0xf424b842f0db5 0x1564298836f0ade 0x1d4427d845f0a96)))) (q (q (q (w 0x19940b3870f0dae 0x26a403b86f70eaa 0x5cc11988a3034e 0x1a8c0e687cf02f2) (w 0xeec18a831300fe 0xf604186c30592 0x7144fa832502b9 0xc5401e809b00c6)) (q (w 0x5cc0bc83170626 0x8cc3e783bb1146 0x159c283862b0592 0x1a8c04187370d86) (w 0x26a403b86e900fe 0x20ac41281cd034e 0x3406887ed028e 0xf64138011036a))) (q (q (w 0x212c3da4063812a 0x189415f8311062e 0xa841b8409587aa 0x26f41278241055a) (w 0x15ac1ee87290622 0x1b0c33a89a90a96 0x20c03f81a7073e 0x13d40318825039a)) (q (w 0x44315803d00da 0x20b201ec7ed001a 0x20c36180590f8e 0x4401e87ed053e) (w 0x15e408788d280c7 0x294516824d10b6 0x1cc0a8814f0176 0x3414f850100b2)))))) (q (q (q (q (q (w 0x1fc358801702aa 0x15a4008803d00c6 0x209c026882c80b3 0x1fb44128059009b) (w 0x119202cc011007a 0x4401e87ed001a 0x4a031c0590c12 0x22c0d2823d0176)) (q (w 0x4b4160824f0db2 0x1b0c41383b9105a 0x1342b388250106 0x1643048063104a) (w 0x1fb40068011007a 0x4e18880b0801b 0xdd201ec1390019 0x164c40a879b07a6))) (q (q (w 0x24c081865d006e 0x83c5c381670902 0xc4c439871f02f2 0x8ac03f86b10fda) (w 0xef401e83c1045e 0xa7400882c9001a 0xde04186c30592 0x190a026c5930019)) (q (w 0x1e343c18787086a 0xa7c07a80a700a6 0xa9a02cc03d0022 0x1ff45c383ef077e) (w 0x16440688250c26 0x4414f8501009a 0x1fc35886a30782 0xc4c18881a71352)))) (q (q (q (w 0xf413e80370fda 0x342c882c9077a 0x13615383ee806f 0x20c36180370539) (w 0x13201bc82b0592 0x1c9c5c382570542 0xb0403f86a306c2 0x1662c8800c809b)) (q (w 0x159c0aa82f31045 0x18c1a5845080c7 0x20943f681cd053e 0x16401e8011006e) (w 0xf8c29a40379056 0x71c11587c880b3 0x1b61f2812880c7 0xdd42c9835d07a5))) (q (q (w 0x40c40b83730916 0xc4c1078b8b0902 0x5e405d878b0f6e 0x1cd41de838b02f6) (w 0x1b0c38f887304fa 0xf403f86b10106 0x4401b87ed001a 0x19741a3803e8127)) (q (w 0x203406083bf0076 0xaac3d183cb024a 0x1ac4351817b02ee 0xafc12c807f0cea) (w 0x60440b403b858e 0x52c08180cd0186 0xdc40af805d001e 0xd1c49181671146))))) (q (q (q (q (w 0x1c9c07f8311062a 0x20bc3d081cd0ee2 0xb0416382c50076 0x1a8c00882590126) (w 0xf401b87ed00fe 0x1ca42d9873a801f 0x1b7c139828d0516 0x4414f8501001e)) (q (w 0x342c88037001a 0x3c074806e801f 0x1c9c037403f8fda 0x1fb412c803f0692) (w 0xfe0078011104a 0xa2c5cc805711f9 0x1b7c13988cb08c6 0x140401f85b50baa))) (q (q (w 0x5c01b8011053e 0x3e0068591001e 0x3c3f6820d0209 0xe2c18f8200806f) (w 0x1c5404186c30562 0xb1463b403f866a 0x5ec031803f0582 0x1fc447087ef0fee)) (q (w 0x1fc351800d0b4a 0x4400783350e2a 0x20bc01d81ca807f 0xf401f812f107e) (w 0x1a8c35880370c12 0x3ac008800f00fe 0x1a8c35887ed025e 0x44412800f00fe)))) (q (q (q (w 0xc7c1178262806f 0xac41c582a50552 0x1fc35880830d86 0x27d41e582a48077) (w 0x20244628065054e 0x29c4068593077e 0x1ac401b8501053e 0x8bc031817b001a)) (q (w 0x1a8c3f6883f11ea 0x334441b834300fe 0xde01e8011001e 0xe84153872f1711) (w 0x203440483bf134e 0x1acc3e080f50b26 0x8c43c980371042 0x23d40bd80630686))) (q (q (w 0x169441f8cd1106e 0x26a403f86b10d46 0x1fb4008800f034e 0x1ff201bc00d007a) (w 0x1f1c2c98825009a 0x1b0c00680370632 0xf43f680110106 0x5540bd823a806f)) (q (w 0x4d41a688230ace 0xd3411d403f8632 0x20dc47a817b0696 0xf401f856702aa) (w 0x1fc35188250fda 0x164401b8011001e 0x3e3ee800d801a 0xf2453d81190011)))))))) (q (q (q (q (q (q (w 0xde01284248023 0x1fcc3c08775010d 0x67c4198a8c807b 0x1734193403f81b6) (w 0x1fb44138823009b 0x12e202bc0830e6e 0x37c35284bd0156 0x196047850880c7)) (q (w 0x7341b584190a45 0x209411983851492 0x209c41588230806 0xcd438a85990fda) (w 0x134417406f8ec6 0x20c39b87f11072 0x1fbc0328008809b 0xa0c0f888a3039e))) (q (q (w 0x32f41ef80b1009a 0x1e410c89c1042e 0x1664037805d00ea 0x1963b1807f0d46) (w 0x21e1ea82b90f9d 0x196032807d00dd 0x12f407f824d0ee1 0x24e06f86a500df)) (q (w 0xf6a037c06f02a5 0x20f2052c05d00ea 0x28042dc404d809a 0x24c053c8271046) (w 0x1343f6806f0196 0x20ac00787630b32 0xf406585f680df 0x17403a80a51382)))) (q (q (q (w 0x13403f86a300de 0xf63b18599001e 0x6240af885905d9 0xaf415b87bb08ee) (w 0xa541268317010e 0x1a8c3f681cd0ee2 0x134280800d00fe 0x2dc4bf80ff01b6)) (q (w 0x1d8c032803d01b6 0x352a01ec00f0b32 0x30cc3da404d919e 0xc5c032c15b0012) (w 0x35407f804d052a 0x5540a88b75029e 0x3c01e8763104a 0x2bdc3d6404d8b32))) (q (q (w 0x2943c0800902b2 0x2094026807500f2 0xf403f86a302aa 0x2a843b18599001e) (w 0xf6007803d02aa 0x115a026c2310bed 0x164c01e406f863a 0xec41f081f2807b)) (q (w 0x13e42e3860d04be 0x1994178870f0e66 0x1cdc35189370306 0xc4c18a82d30d86) (w 0xf54041807f066a 0xe2203cc2330c4a 0x18941ea86a30626 0xf2049c23300fe))))) (q (q (q (q (w 0x734049403d8b3a 0x24e0068825104e 0x234a052cb7511a5 0x2ae0aa88671a16) (w 0x2ac57b88f10011 0x2ae3ee81551542 0x1aa061c6771681 0x9421280e30166)) (q (w 0x9601585d50186 0x154a035c28302f9 0x14ca059cb971152 0xf24004826f089a) (w 0xc4434940d18056 0x34406188fc81c7 0x34601487628187 0x5d41d483750fb5))) (q (q (w 0x14741b8839f0f56 0x128435787e10466 0x1d8c00687e311ca 0x17414c800881d3) (w 0x309c0b889950436 0xf2441383d5057e 0x1a8c07482930056 0x3ae01e876300fe)) (q (w 0x1740dc80631019 0x1f3c10d85dd05e2 0xafc6138171132a 0xa4c01583d50c4a) (w 0x1d8c03f86a301d2 0x78a031c0eb007a 0x94c15f845d0482 0xe7c0d081a307ba)))) (q (q (q (w 0x32fc41c80970336 0x3ac03188311036 0xcd40d387151352 0x3a43b1860900fe) (w 0x18ac01e87ed0b32 0xe43f3406381a2 0x343eb87e30b9a 0x1404031803d0ec6)) (q (w 0x42c0b240398b32 0x28d45328025094e 0x143406f8009084a 0xf401587630186) (w 0x1664280803901a2 0x2b6c5b7402580c6 0xf542fb82bf00ba 0x962ce80248073))) (q (q (w 0x1fa01ec0930fd9 0xe611980d50072 0x2aa012c5930049 0x33a012c025001a) (w 0x18e06f87af11b6 0x22d204bc0cb0ab5 0x37c35a819100c6 0xb2a031c025037a)) (q (w 0x1f7401288230f5e 0xcd438a8569001a 0x37c03182251056 0x170a031c00d0fba) (w 0x25c4ee879f05aa 0x20ac44e88530f12 0x343ee85690157 0x20c3aa87370ffa)))))) (q (q (q (q (q (w 0x944138063101a 0x34641fa86268187 0x285c2d4833e819f 0x10b446d80cf105a) (w 0xe540f58815092a 0x1ad41ce80bb04f6 0xd3c28781710a4a 0x1fb441183690806)) (q (w 0x20c36180250ffa 0xcd438a80770dee 0x15a4412800d0fba 0x20340618225089e) (w 0x343ee882700c6 0x239c4438ba080c7 0x336c6ab87b48187 0x17dc15f831700c2))) (q (q (w 0x8cc03f83d50c4a 0x7dc03c40cf81be 0x1e7c065815f0292 0x173411987dd05aa) (w 0xe5c39b83d500fe 0x1e631283170f6a 0x240b88c330755 0xa4c13c8c270312)) (q (w 0x9408487fd104e 0x24a068c00d0fba 0x20ac06885070b2e 0xafc18b87b500f2) (w 0x1fc1ea86250d46 0x18c3f688270052 0x14040c24063801a 0x132203cc44f0526)))) (q (q (q (w 0x272c369844f06f6 0x4c2049c4471996 0xb7429e84df0982 0x3462da84e505be) (w 0x3a611c8c870a79 0x2cc06880cb055e 0x1264280858b015e 0x34622785b50526)) (q (w 0x3ae08e806902a5 0x1e7a081c5f700fd 0x8742a487b502ae 0x22740558789101a) (w 0x20c49686cb0eaa 0x1f74415833900fe 0x943fe87ed001a 0x11842278824820b))) (q (q (w 0x18243f680d1105a 0x343ee8063020a 0x8741f440d1904e 0xee460484830f6a) (w 0x1e4416844f104a 0x1e64138053102a 0x34403c80df0125 0x9441387ed020a)) (q (w 0x1e6031800d0fba 0x29c17e81630291 0x33c02b838500fe 0x1ff43f6800d0fba) (w 0x209c03c8233004a 0x29a02bc8231056 0x20ac02b80df0196 0x15e03c800d0fba))))) (q (q (q (q (w 0x1fb403180950051 0xa602b8079104e 0x141c01e40578ad2 0xa42cb80570052) (w 0xf603d80088053 0x101202bc0bb03d5 0x9c35a406381b6 0x37c29b8035116a)) (q (w 0x30cc0524079804a 0x41428c800900d2 0xa43ee815519c6 0x8cc20a4093801a) (w 0xbf45ba805d00e6 0x1ff40ad882b1046 0x1f742b38155004a 0x24e049800d0052))) (q (q (w 0x25c38388cf11a5 0x223a04ac15519c6 0x2439c81710466 0x2b645ba805d008e) (w 0x218400687dd02aa 0x33c204bc0290672 0x25c46940a58f4e 0x55467180a5012a)) (q (w 0x25600680290fba 0x1744e0859708ad 0x5540ad8b750ad2 0x24c00680290fba) (w 0x22049c827012a 0x2b645ba86ef008e 0x1e9c032409585be 0x338c04a88d3024e)))) (w 0x9782aa 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9298240005717674803242),(5,74962256289203565623631904),(6,1523767),(7,1523894),(8,986402130129633326),(9,1080967824081805344),(11,1761313),(12,963884132261617799),(17,1121499123834781831),(18,1695930),(20,16107651104),(21,136903090692231),(22,3948013102775342137361),(23,139104395567159),(24,1121499123834839191),(26,8043748798918967836787),(27,5132066196407472388682942389018738),(28,824239553497128992),(29,2535583468316906537168282895826976),(30,80273946525742),(31,981886985630261383),(32,307043890308155370335036063782),(34,31608697295079588116064290290408068527680766754822),(38,130872972157180370634285070),(39,69520835506133846121111594),(41,995415378846400626),(42,614053020050929689507282739247),(43,83018967040070),(44,36271907132028932963270696),(45,6936818029516498550830),(47,9187564028380088311922),(49,100616052465710),(50,684627416702001180),(51,5111783787106052186673450977951859),(53,7464236255425580095622086169927728),(54,9335174030109829611634),(55,1053944577050140686),(56,72544146400066922349740170),(57,9596944417),(59,428),(60,69521278376633501658013743),(61,9597673518),(63,432),(64,7600707155339020124207),(65,413),(66,9334894775044209459368),(67,747771098652333547634081218592),(69,30790016974870),(72,12618036865563303231567),(73,16644964538),(74,1121496923267866758),(75,136901479768097),(76,70730241085224981237751855),(77,911224825362320089969479507985),(78,1035911484024496183),(79,1072090530620873365907048841248),(80,9187537010630480781426),(81,954879131560116373),(82,100615851221126),(84,37783359595007339110301728),(85,7627097209803829261888267519385646),(86,981901281160552563),(88,1080943079433035808),(89,76473745551076383328977010),(90,968390482211733654),(91,113809789468807),(97,76472638732913461467144326),(98,76473745551076932749303922),(99,8486470661086244921458),(105,9187559539076192723097),(112,8043748803868984664179),(113,6973085458485666381838),(114,517967839459205205),(115,8080520683831348519046),(116,5132066197616545773225917474340978),(117,120406590759051),(119,30239120105494),(121,9335151500564874297500),(122,14429692049),(123,1396146123604959254),(124,134704738541683),(126,1139547609419292786),(128,33798608172834084827045338062267115496124772057094),(129,6752183897313234911246),(131,119857236893723),(132,927842139089559599),(136,32342566095827116572925966),(138,8080516178031825715357),(144,8634062628076712517679),(149,1135020366264647741),(155,9335110950026084720754),(156,1974318),(157,76473745650164368942637170),(158,74962256289190369471160367),(159,9335174026811630264434),(160,6936868843000473018281953585455155),(161,1540279456911474710),(162,9799082127),(171,1441218405171699737),(173,10201727009),(180,842273195205484590),(191,1035927977437028394),(195,1139540462124204220),(198,70730241089747271422132338),(199,32989040082969),(202,100065759854639),(203,96723363809133163582980128),(204,1035920284480225327),(206,1035927981061693487),(207,84672462856327),(208,60150082125198666234387639801284591648),(211,416),(214,100617193595030),(216,109962371203209),(217,8338910223695779127410),(219,118207835938951),(220,70730646931578211273465906),(221,9187451426292628529286),(232,517964540790104090),(233,14697218081),(235,102815948431406),(239,129205167022126),(242,8486430116044812189743),(243,1053936882281431087),(244,1441218405239021600),(245,47834259308566),(246,986406528444670087),(247,118209782366265),(250,87971265364001),(254,9334894774494520754291),(257,842273745968218226),(258,4612203994514123972650),(259,626472924402940925382088851629),(260,64683139704580399163506713),(261,120411020517523),(265,7896026207200690184331),(267,1360113478899417102),(271,130872972157233148266405920),(272,6899902023371278147630),(273,9187564044872695849074),(275,76472896852210410891444338),(282,9150580474289180573846),(288,4575283464424284102703),(289,70730646652354481600380956),(292,1139513522344231051),(293,131953543487535),(298,70730646787462470421659686),(302,131945153814560),(304,175925618933792),(307,824258247879999602),(310,102816619585650),(312,102816350888050),(315,819754100241612915),(316,569508639911113083534466506799),(318,30789479956497),(319,517972787932028935),(323,113652235457531251960594505),(327,136355885326525),(331,69822329095781459772366963),(333,102816619053134),(334,1441254145809383456),(337,175925887369248),(338,1396146674501828646),(340,1396146674501730326),(346,68722698223645),(353,139100771664029),(358,101167351930931),(359,1053962173397303322),(363,69521204589647310141702191),(370,9187523502580377649304),(371,14429937710),(373,1441220603993653277),(380,1414163272302936090),(381,66194370739048437453832234),(382,131955220938833),(386,6936818046012461760659),(397,4612203991212367454255),(403,911161350079068966706804547616),(408,9335038892432046751883),(409,1116992772810072096),(410,420),(412,424),(413,481935743771099215),(414,4243215057748501389391),(416,136354006147224),(417,463901001343385614),(418,9335043406478376927403),(423,517972787932479526),(424,63779392733266),(426,563016481593065532),(427,53801811172330366824841242),(428,11806479223651947511833),(429,222656742391880),(431,409871001766641678),(432,4026925088),(435,72544183235002224681017386),(437,517972787932512298),(440,26391433527334),(442,139102919409821),(444,534855083633995086548178124847),(446,9187514494833447780466),(448,131945422250016),(449,9335174024612539990130),(453,3758489632),(456,12618117929805699014681),(457,93700237342093589631852566),(460,76473745627646373356224626),(461,84672664100910),(462,837770147146031219),(465,846820508149536170096974290966),(467,131954079293472),(475,481935193277063238),(478,4026990624),(480,66524144861216),(481,8486470663288825004182),(482,10470006845),(484,14698537099),(488,995415378242396298),(490,62126165450784),(492,76473745564587181741637746),(495,1080943079164600352),(499,76473745533047689356681368),(501,16912711741),(503,11142315338119445266446),(506,1441254147756359712),(508,9335174021861613166706),(509,30239925518358),(510,76473192009122788559372335),(513,128658296430691),(515,11878760480),(517,990912328974418034),(518,1360130521329647633),(519,9335174026807401980018),(521,12684034080),(525,8080637785668333297779),(526,12415631392),(528,846779546632380530),(529,1121513417552896114),(532,1032495794575179479080858001434),(536,12415533088),(537,120407261945991),(540,9335151499467107565724),(542,720660612573700230),(545,118210050654353),(546,120410819158130),(547,120410953375858),(551,1925166),(552,1035927973074952234),(554,1035876298645954582),(563,76473745627640326176055410),(564,8782565626846194613513293222199328),(565,37783138202523566833262624),(566,72544035606993245336952879),(569,100615851294873),(572,104580127104886313314869274),(574,100065759387671),(575,104580717454789895864901658),(598,1080992568866095151),(601,1053958323831988271),(602,1035943925054070831),(603,1121523313090437255),(604,569508639874070957905364803631),(605,1441214007192444960),(606,8486326530504804843567),(607,827014676889565655717609332750),(609,569508639874070957905968783407),(610,87971198984238),(611,134152364900398),(615,9799065646),(618,623994626214584615929455706284),(619,828762946549137454),(620,702640715096104976),(624,9187564044321865908271),(627,8486331036855090610223),(629,1139539913039519898),(631,9003065053097269018671),(632,12765628834750780792858),(633,34760565381070958293868591),(639,465521978879489530048764035118),(641,963870386017198219),(642,1053936882281472047),(645,8855364976076176875535),(650,8486470650642897723439),(652,1035928530347778095),(653,87971266125870),(654,32438814507037),(660,6936818045460759494702),(662,8633918497493259206703),(663,70729060223369592003510319),(667,8486470661088258187311),(668,76473192009125537338515503),(669,113810192154670),(670,9335174018562608398450),(673,626472923849565622568469332082),(674,8633923006042299793455),(677,13355929156955920621615),(680,1121515066619011186),(682,986391135013363758),(686,7932942225992777425031),(687,76473192153242926383783983),(688,69520134538887691735285807),(689,579418808837617502599097942063),(690,1121499123901980838),(691,704545),(692,1892398),(696,819739804778512417),(707,103916399558813),(730,139104933027954),(743,74962256289207961656877088),(744,134704335839346),(746,1139547610090717298),(747,1711436585662906428),(752,8080637785666051260531),(756,463901001410535438),(757,255041945181199821217651351566),(758,8670811988389457387634),(760,103911432511520),(762,842273746773524594),(763,130872972157180921396854798),(769,9150688560678224183411),(775,1139534964968824946),(777,126456051392551),(778,124259646742642),(782,544997681010171936),(786,62126433886240),(788,950359589014364275),(804,120409141239978),(806,76473745654661923538010226),(808,9003029041347177382002),(809,9335174029561348718773),(811,8080637777418975797363),(812,132503433339027),(813,11806479219253095694365),(819,222652312666118),(822,120409074057386),(823,986406527370879090),(826,3547451),(844,2213825487468602114080),(846,7018293144695921571928420030791706),(848,896319142465953906),(849,3547439),(850,118209782169742),(854,129205234262155),(856,3547447),(858,6863013045421294633075),(864,76473708626048742719709299),(867,981902925864427635),(869,3547457),(870,79168595681312),(871,1121520564580032626),(873,75263971167721363864731762),(878,9298276030114432434290),(879,1139547610090455154),(884,3514703),(886,1099002566443196530),(889,3449175),(891,3514711),(898,3514715),(901,7933045809333962743950),(902,1121499123834757255),(906,3449191),(907,8670811987839701573747),(910,846779544618819726),(913,842274297670320242),(916,1139547610761625714),(918,7505070978810781986970028349177906),(920,74053569468954403721560179),(922,1441184320109936669),(924,100616455323795),(925,1139547610493157490),(931,842273745229897842),(933,13577366650333239574575),(942,6936818045460558168178),(945,1695790),(947,129205167079563),(951,32989308665882),(955,8670816494190054449266),(956,9298001285247925452954),(971,136351656902713),(994,118210050629785),(998,968376736503914610),(999,1360149213027319846),(1000,1062978718233084019),(1023,96723363809133159824875552),(1026,1139547609687761010),(1038,138550948626493),(1049,100615851221127),(1053,1121520564311597170),(1066,8634062630277010899082),(1067,103366643605651),(1070,103366643679386),(1071,1117012018828288152),(1072,3481903),(1073,3383599),(1074,6936818044912748806259),(1075,10470162465),(1077,6789226065828391239794),(1078,6973707030560253460595),(1080,1121496924475957398),(1083,10268844167),(1085,3481959),(1086,8154397743114857177230),(1095,1360113478899384334),(1096,116562259992721),(1100,1441214006924009504),(1101,9335174016363585175666),(1106,8043748803866770071667),(1107,1396182408629731366),(1109,1974499),(1111,118211527385238),(1113,139104596893867),(1114,569518312461471699435135221875),(1115,9187564034427402395801),(1128,1139513521673158810),(1129,10470228001),(1132,76473745587108477003858034),(1133,14698111110),(1136,8634112156672665083962),(1140,3416445),(1142,16644489273),(1143,1044962120431878259),(1145,113812004143243),(1147,102815075868819),(1148,579422134970316159343226077299),(1150,76473745587107379573063794),(1151,120409073827982),(1153,842267148361449518),(1154,12550627462),(1160,1139547610493419634),(1162,777497074875149279111913291823),(1163,9298280537012527595635),(1165,6899902032168378056819),(1167,1135033560404377661),(1170,1135035759427665981),(1173,102816686727315),(1175,138553096110173),(1179,3449203),(1180,11806425144171730042905),(1194,32340684347767820887670790),(1206,1974378),(1225,1053962723153674387),(1230,3481963),(1236,3416427),(1243,1139531114798727325),(1247,83568722632727),(1248,131951059410991),(1251,132505379938449),(1254,118211594215559),(1261,120410617782426),(1266,136351858401432),(1280,136353804386393),(1284,1103503417425625244),(1291,68723436552224),(1294,120409141239986),(1301,693638465322098827),(1306,113809789468811),(1328,968376736503939206),(1341,12282159242),(1359,120960977551547),(1374,972895730301067417),(1375,1135039057962598461),(1378,129207382007947),(1388,100616052621465),(1403,100616052646035),(1404,10738679823),(1405,1139544862318362829),(1408,136903762043084),(1409,1040450275608289415),(1410,136903761952921),(1415,1139547610493149365),(1416,1139539913106481325),(1422,1121528812863414441),(1425,842273747645841542),(1440,9335174029561080512725),(1442,1139544861915447469),(1452,1121523315305160857),(1453,128107534688406),(1456,100616052621459),(1466,100616052613262),(1470,12618554848791562485782),(1477,222104838873135),(1478,102816485294234),(1490,10537345171),(1493,972895730300936330),(1503,6899906535768877908119),(1504,842273747646120104),(1506,98416425255046),(1514,14429642890),(1527,101167351849095),(1532,136901614297260),(1540,119860592730187),(1551,103366643679389),(1555,6863017558368784269427),(1557,139100906021032),(1561,10537279627),(1586,11806461172968749006865),(1589,111829881547431942942285874),(1596,103916131229862),(1599,66497856833793073716871316),(1618,8634098644228005576842),(1620,13208332681419566997542),(1623,1121530463137374361),(1625,109411734719758510718410799),(1629,108203104088588605979025455),(1632,76473745668169972097417368),(1637,69521167673662056447795350),(1639,986388934446628998),(1640,9298212957725321977899),(1648,1040432681274458250),(1649,100616052547719),(1651,120408805474451),(1655,1040432681274572938),(1656,86321461862534),(1658,9298140883638609731611),(1667,102814606057617),(1671,139100771582109),(1673,6936818045460759527558),(1675,968376736504135827),(1676,1139531116342124698),(1683,109412029908202684592807978),(1686,102265051390013),(1695,69521352181640139468365958),(1696,1049465170840576134),(1702,113810192146567),(1704,856730678146176996341057290266)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x135c4358cef0985 0x42c16f80cb16ea 0x219c0ad8af708e6 0x343ee8155012e) (w 0xa60148093014f 0xb5c15d40938272 0x33e16f84a7116e 0x822068c58f0051)) (q (w 0xd643cf41058bbe 0x4663f6882b105a 0xa7428e82d10481 0x1fb431583750f6a) (w 0x2e2c22d835a823b 0xc642eb85c5050e 0x20b418d85df142e 0x15641d483ad023a))) (q (q (w 0x100c412854b039a 0x1fb43fe882b1046 0x20c3b287550d86 0x24dc19c899d10f6) (w 0x24c0688025066a 0x100c6598824823b 0x1fb43fe88150b1e 0x9419c899d0052)) (q (w 0x4a62618b74824b 0x1644049811d0249 0x3ac667411d8052 0x1ba092c0cb02c6) (w 0x1e24096c0610b1e 0x43c2398064825f 0x19609381550866 0x4240aa80cb0251)))) (q (q (q (w 0x49e00687dd004a 0x5540ad8ce319e1 0x1f7414b80088253 0x42c0938131801a) (w 0x42409480cb08e6 0x4743ee8093004a 0x1464004410b801a 0x2dd4023886719c6)) (q (w 0x1f740aa88d315b2 0xfbc4b64127801a 0xa4098873902e2 0x2dd4023805d0196) (w 0x1f740aa88d315b2 0x24c03f86a3001a 0x49c085811d0fda 0x42e0858093023a))) (q (q (w 0x47603b86f70745 0x1ff40048c33025d 0x3c01281090052 0x18402641278126) (w 0x1fc3fe804d8f12 0x3c09380db1066 0x42c01280a70126 0x49e0d087b880c3)) (q (w 0x9e2097c0250ff9 0x2c7431184e70522 0x12d42f041318052 0x3e4398413589a2) (w 0x1dbc47085ca81f3 0xef415f82b7049a 0x2c0407c8afb103a 0x3fc248842d0982))))) (q (q (q (q (w 0x1ad43528027139a 0x37c29b84c30972 0x24dc00780610052 0x94049810b066a) (w 0xe2c107836a81f3 0x309c09a82bf0752 0x14941ce8b0f11b6 0xda412a850f02e2)) (q (w 0x21ec3f788e10fe2 0xf9a09ac80d0672 0xaec613886d0196 0x1cd409387b6828f) (w 0xce44ce80830d86 0x208c2018ca8824f 0xafc0a3814982e2 0x18ac0978135024e))) (q (q (w 0xce443d86090b4a 0x4d6406802901a2 0xafc15d80bb08a9 0x1edc1b48242828f) (w 0x1ff40a481468297 0xef415f8131092a 0x3e44068135103a 0x344012833910f6)) (q (w 0x42c0308093001e 0x125405d811c81f3 0x4d601281310576 0x169415f81270fd9) (w 0x2452093c6090052 0x2ec18b82b7049a 0x5c43f6811d0296 0x19d40988135092a)))) (q (q (q (w 0xef2098c02500fe 0x4c415f81271a5a 0x3e403c880d025e 0x42c049806101a2) (w 0x164408580a7001e 0x17403740618052 0x2ec0a6815302c2 0x203403b86f70286)) (q (w 0x3464205842d1402 0xa409c858f09be 0x3c087847300c2 0x43c239811880f3) (w 0x1e400780830d86 0x734234851c80f3 0x1fb43da8825062e 0xa400681390b1e))) (q (q (w 0x1e6030807f00f2 0x103207cc8770249 0x42e3fe8789039a 0x24a052c03f0149) (w 0xa40528789025a 0x943fe800f00f2 0x1dbc166879e8233 0x41c18b8157057e)) (q (w 0x1fb408c87b5053a 0x3c04186c31056 0x334417c407980f2 0x192083c81d19ea) (w 0x343ee815519ce 0x3e4469406580f2 0x1e43ee806510ce 0x3440374065801a)))))) (q (q (q (q (q (w 0x2940ad8b7500ba 0x343ee806502aa 0x22037c0790126 0x2b645ba80470cb2) (w 0x1bc43388d3007e 0x1f7403281550052 0x332a01fc00d00f2 0x11e06f84470da6)) (q (w 0x137c29e82dd0a85 0x11ac41240659076 0x19403cc82d00df 0x3408784730fda) (w 0x11c09c80a70b1e 0x3c01485911156 0x1960128061007e 0x236426d83f507b1))) (q (q (w 0x16444558047014e 0x3c04186c3004a 0x19401f802900c2 0x34668809e808f) (w 0x29c01480610b1e 0xd84115806f007e 0x1943f68047103a 0x29c2c7800d00fe)) (q (w 0xa401f80610272 0x1962068788808f 0x163c07a810b1049 0xa4049807f0d46) (w 0x2cc2ea409f804a 0x1fb404f8079014b 0x29c2c7800d0a02 0x184014803f008e)))) (q (q (q (w 0x3c01280930212 0x23f203cc0290b22 0x16d407988ab0c2a 0x163c111802500da) (w 0x3c014803f00c2 0x3c0378106801f 0x24c03f86750fda 0x1842c7800d00f2)) (q (w 0x11c01f80a70052 0x2152007c2ef001b 0x2e3418782210c52 0x9940064025801a) (w 0xfe194800c8053 0x32023c1db0019 0x77c006406183c2 0x1e6091800c80df))) (q (q (w 0x32049c11f0019 0xbfc006409f8236 0x2ce089800c814f 0x32068c10d0019) (w 0xc1c00640f3822e 0x41e185800c81f3 0x32085c30d0019 0xcbc006410d8612)) (q (w 0x44e187800c821f 0x3208bc26d0019 0x9c4006411983ae 0x47e135800c8237) (w 0x32091c1d90019 0xcac0064125865a 0x4b647b800c824f 0x32097c9050019))))) (q (q (q (q (w 0x17d400641318bda 0x50e259800c826b 0x320a3cb110019 0x1b3c006414987f2) (w 0x55e1fe800c8297 0x320acc6490019 0x26dc006415d90ba 0x5d65e0800c82cf)) (q (w 0x320bbca610019 0x1bb4006417d90ae 0x60e391800c8303 0x320c2c7770019) (w 0x13bc0064191860a 0x686615800c8337 0x320d1c4ff0019 0x145400641a58cae))) (q (q (w 0x6f6294800c836b 0x320e2cd070019 0x24ac00641c99a26 0x7363bc800c8397) (w 0x320eacc1f0019 0x14b400641d78f8a 0x76e297800c83b3 0x320eecd170019)) (q (w 0x1d9c00641df90ca 0x45608a800c83c3 0x320f1ca9f0019 0x14e400641f18aba) (w 0x7de124800c83e7 0x32100c5870019 0x151400642098586 0x486090800c841b)))) (q (q (q (w 0x32107c7170019 0xa6c00642158d5a 0x86e386800c8433 0x3210ec5550019) (w 0xc400642218aca 0x88e38e800c8063 0x32101c2030019 0x246c00642258eba)) (q (w 0x8b650e800c8457 0x32117c7470019 0x1a8400642378abe 0x7f60fe800c8473) (w 0x3211dc5610019 0x6400641b38366 0x8f63e6800c8033 0x3211fcb8d0019))) (q (q (w 0x4dc00642418836 0x90e687800c826f 0x32124c66d0019 0xde400640e781ce) (w 0x94e481800c849f 0x3202dc05b0019 0x5a4006425585ce 0x95e479800c82d3)) (q (w 0x3212ccb230019 0x2efc00640238046 0x7b60f6800c84bf 0x32131c8ff0019) (w 0x214006426591a2 0x9a6210800c810b 0x32135c3310019 0x3c01d400d8886))))))) (q (q (q (q (q (q (w 0xdd426f8344801f 0x23b41de403b821e 0x1f7c10287e6821f 0x70c0378000840b) (w 0x1f6c69387d880df 0x2d04056426d8fbe 0x8c12940ad891e 0x70c1b542538232)) (q (w 0xc4412081590752 0x113c4118825021e 0x264c47c424184aa 0x113c12081550a76) (w 0x90612a809302d2 0xda463584370281 0x208c40a88250ffa 0xcd437989370fba))) (q (q (w 0x904227880d0ec6 0xe6c3cf424184aa 0x1bcc188839100b6 0x9544068335021e) (w 0x43e41587dd0482 0x1d8c41187fd06d2 0x9060498255101a 0x14ec0a78993099d)) (q (w 0x24c227824102aa 0xe4443b879e8483 0xb437b812f0f12 0x23b41b48077021e) (w 0x205441588250ffa 0x95440687dd1046 0xb622787630482 0x234c0a784c5025d)))) (q (q (q (w 0x1ce0aa824300e6 0x22087c15503e9 0x4b4262812f0a36 0xda437b83910f3e) (w 0x20ac3b187fd00ee 0xb40aa87dd1046 0x2aa016c255101a 0x95440687370eaa)) (q (w 0x4e441387fd0106 0x46016821d0022 0xcf4287860b06a1 0x6cc27b887b086e) (w 0x205428088250672 0x2ae406882306d2 0x1d8c41587fd089e 0x4601682550022))) (q (q (w 0x59a016c12911a5 0x10b40a0403b8076 0x5a40e182fb10aa 0x1f7404980250806) (w 0x20343fe8369104a 0x95403b86f71046 0x226c24a8090804b 0x52c2ea8125085a)) (q (w 0x4a4054882c8253 0x4e402d88270622 0x182403b86f7004a 0x208c049880d0022) (w 0x113c41285010ffa 0x15a012c2550ec6 0x1ec42a8263085a 0x1ff41b480250006))))) (q (q (q (q (w 0x24c4118763089e 0x292012c255101a 0x11202bc44f0a02 0x2f405f838f01ca) (w 0xcec37487050182 0x1dc20181eb076e 0x113c21b833d104a 0x1ff41b488150fba)) (q (w 0x46c26340459046 0x1d8c02285b500ae 0x182412a880d004a 0xc4405440578022) (w 0x209c2278107104a 0x2034022813900de 0x1d8c008860904aa 0x1160128057105a))) (q (q (w 0x344497844f059d 0x15c022805b81fe 0x74c012c0250ec6 0x16c0878024808b) (w 0x9403980450ec6 0x94c12f8152804b 0xafc0e58221099e 0x4640114045877a)) (q (w 0x1141888107037a 0x135a022c0250022 0xf40d140578396 0xef41c583110452) (w 0x94c15f80f3013e 0x11404f80f300ae 0x56a01ec011004a 0x55404b8063012a)))) (q (q (q (w 0x460088025007a 0x963f082050fc5 0x151a01ec26d0fc1 0x8fc0b74045837e) (w 0x15a4008405783fa 0x94416082a48023 0x6a40e3805880b7 0xdc202cc5e90686)) (q (w 0x218410b406382f6 0x1ce02e806f8672 0x402020c041069d 0x8441e0838b0356) (w 0x1c5465d893704fe 0x16c02081c7066a 0x1ee03f86b102f6 0xaa412d80150ccd))) (q (q (w 0x2e2c02c82c9114e 0x16c03d888f0466 0x73c03f86b10d46 0x1c5465d838d0082) (w 0x560bd834f066a 0x1661e680610fa1 0x16e16e818b0441 0x51c2bf83d10fa1)) (q (w 0x41a03dc023008e 0x2b1403c80590c76 0x11c132405980c2 0x7742908492808f) (w 0x1aa03cc0d90286 0x20c1ea86250e6e 0x64c1bf88ee80d7 0xfe01f8652812b)))))) (q (q (q (q (q (w 0x215426880510225 0x2405981068153 0x1f3c0e181910f6a 0xafc188822102e2) (w 0x441ea86250cb6 0x6640b589168167 0x76205fc22109c2 0x30600883c904b2)) (q (w 0x208c41383271055 0x21a06cc0830e6e 0x3e40e1800902fa 0x96400886250622) (w 0x2c041058008810f 0x202072c80d03da 0x3e60a7814d003a 0x1f74080c9390f3d))) (q (q (w 0x209c03f86cb0022 0x23e40f68008821f 0x4660088093046e 0x1e4004837f0069) (w 0x7dc53d8119101a 0x4662cb801100b6 0x43c006c1630019 0x39208cc119101a)) (q (w 0x16604984eb00b2 0x2bc072c3a70219 0x22057c0d70786 0x4410780af036e) (w 0x1fc36581008253 0x4e63ee8101904e 0x4e443b80cd1169 0x12b402c812901e6)))) (q (q (q (w 0x16608c8011101a 0x8c30d81251689 0x5dc13181f1015a 0x6d406f81450d4a) (w 0x46402c84ad101a 0x12402b40598022 0x129c0a98b590102 0x164008810f019a)) (q (w 0x9dc0ab4057901a 0x15c08cc003000a 0x15e2cb803f0022 0x4bc1bf80dd0069) (w 0x203402b809301e6 0x2425b816480af 0x165c00881f301f2 0x2c0a094c05b03ee))) (q (q (w 0x1e4004809500e2 0x15c02d81f7101a 0x8aa02bc0110b2e 0x129c0564071815e) (w 0x24c097813901ba 0x203402781c300e2 0x1b1c00440719382 0x594104803b00c2)) (q (w 0x37c06986a5029a 0x18600884ad03ca 0x240b286c702a1 0x18404f809301a2) (w 0x79440680df01a6 0x4402c805700e2 0x1a4281815280af 0x16621e800902c6))))) (q (q (q (q (w 0x1bc18881c303bd 0x54c02e82330c4a 0x1c4138157178a 0x4408c801100b2) (w 0x4bc43b810080c3 0x18407f80930d3a 0x1dc38284750022 0x9dc009810c80c3)) (q (w 0x2045e2815280e3 0x55c00280798022 0x2060088071000e 0xc440ef81c306cd) (w 0x18404080930162 0xc40cf40618022 0x440f981570012 0xafc44c88268103))) (q (q (w 0x4404080f319c2 0x20602d81f70b2e 0xc40e1807302a5 0x4409481570412) (w 0x25602d81f70b2e 0x254079843119c1 0x16c0fb80811382 0xfc03f86cb00c2)) (q (w 0x16e02b80110b2e 0x1f3a030c1c301c5 0x8ac0e188270c26 0x20603f86a30022) (w 0x88c039c1c300e5 0x12ec04ac311020e 0x1b2c04088270466 0x20602d801100fe)))) (q (q (q (w 0x5fc0e183e703bd 0x12ec1ea8311057e 0x1b2c0978877104e 0x11d4008808100fe) (w 0x44236805b00ae 0x54a02bc05b00ae 0x2060f080690062 0x1fc3518087104d)) (q (w 0x21c06d819e810f 0x16c02b84ad0102 0x1ec09740818022 0x85203dc09f0126) (w 0x4425680870026 0x4c02380228027 0x15c256807b0102 0x20b2009c01100b6))) (q (q (w 0x752023c233056a 0x11c3da81610be2 0x209a02bc011104e 0x15a023c7b5008e) (w 0x84c0a740578026 0x79a02dc06902a6 0x8ac13b807b82da 0x1e4072408183b2)) (q (w 0x3240ca40878022 0x14115807302a6 0x444e0820f010e 0x1e40ec408780ae) (w 0x3340ca40798022 0x1c115804902a6 0x21c02b801100f2 0x54c039822a815b)))))))) (q (q (q (q (q (q (q (w 0x2704056800501ba 0x2039c01100ae 0x8ac0e180510bc2 0x15c0098079000e) (w 0x1c2000c08700e6 0xc002822b00f6 0x4402b80870002 0x8cc04a86248003)) (q (w 0x15e2798824800f 0x11a038c3eb0c49 0x44000807381a2 0x8cc41340018026) (w 0x1a9402e80df0bee 0x5c43e7882680f3 0x4340e681c318f2 0x1a40a980310226))) (q (q (w 0x48c0ba407b9866 0xa8c1888107021a 0x1a8c365807b1382 0xafc3ff408780fe) (w 0x47c06a8109056e 0x54c4e0821e812b 0x223a056c0db033e 0x88405981710a16)) (q (w 0x1ec16e89c1105a 0x2543518009010e 0x4c000807f0d96 0x4403f80ad0022) (w 0x4400980730002 0x2092009c59d0003 0x42035c82d00d6 0x9dc08683110702)))) (q (q (q (w 0x1ee0008599007e 0x1ea43d2865b0f29 0x1142043c7ff058e 0x9404381611382) (w 0x83c12b81c3019a 0x44004822b146a 0x4c000807f0d96 0x196c3da402580f6)) (q (w 0x249427b87dd002a 0x140c0af8197123e 0x2451a820f04ae 0x1b2c02c89c10162) (w 0x4403d802500fe 0x42012c0130002 0x1e0128827000e 0x16640ec803f04ed))) (q (q (w 0xf7c031809c804b 0x1f7404381611382 0x1fc365822b0386 0x1f4064814f004a) (w 0x1c0018005016e 0x1e00080110026 0x21f2009c0dd1149 0x224432185630036)) (q (w 0x8340ef85fd03fe 0xf5418882bf1982 0x4443b88270c4a 0x24c009807d013e) (w 0x3cc2cc803f04ee 0x6e415087dc804b 0x22cc0e185dd06e2 0xf7c188820d03be))))) (q (q (q (q (w 0x9dc01289c10162 0x3cc2cc803f0b3a 0x440978013101a 0x9600080070126) (w 0x189441083230f65 0x94497882703a2 0x3fc0008013101a 0x1c097809301a2)) (q (w 0x70c08540078022 0x28d40b882b30f9e 0xc4415f80090442 0x4431283d50072) (w 0x209c03f86a30056 0xac09780070002 0x8aa000c001000e 0x8cc03780078386))) (q (q (w 0x209c0aa814f00ba 0x165c4aa88248027 0x944119882300de 0x22c0b9817902f6) (w 0x4b43cf82c70552 0x1ac4009808f104e 0x53405d87dd00fe 0x440aa814f00ba)) (q (w 0x4ba012c0010027 0x34443388d310ee 0x32c04b815a8057 0x554015814d004a) (w 0x18743ee40018002 0x4012c8271056 0x9400840638022 0x1e240658a2a80df)))) (q (q (q (w 0x209416a809b0f3e 0x72410a87fd1056 0x1ba435187370622 0x1fc04183d50c4a) (w 0x18c000801100ee 0x1664060407b904e 0x4401c800880fb 0x32c5008b7c8073)) (q (w 0x1e401c8a350176 0x4403b807f0dee 0x18c03d807d0002 0x1740814039904e) (w 0x36c0a9819f1382 0xe603180110072 0x36203cc43103e1 0x18ac670880d08f2))) (q (q (w 0xe2c0238705057e 0x44119807900ee 0x27c079800901fe 0xe404980d100c6) (w 0x62000c8270002 0x3cc004800101c2 0x18c01c809f0126 0x401580128003)) (q (w 0x2d8456c802c8027 0x4c016c1550033 0xb92000c0010056 0x4e04482470b76) (w 0x164401d84dd00cd 0x5944e380128073 0x110406681bb0072 0x78c0a9814f090e)))))) (q (q (q (q (q (w 0x10c02485e109a2 0x4115800900a2 0x1e7c30980f68027 0x11e03f86b10fba) (w 0x164445a80bb019a 0x18e00980010022 0x1e0c3c584f30f19 0x1c01e804f0462)) (q (w 0x24107805b0b22 0x18c40681a71352 0x1e00080110026 0x16441e1858f0285) (w 0x15c411401381ae 0x163c2c887fd0fba 0x440038013101a 0x83c00440078002))) (q (q (w 0xf62c880008027 0x543c480f50789 0x100c4128c6503d2 0xf441587dd1046) (w 0x1c03f86cb0022 0x1943fe40138026 0x8ac00481c300b6 0x4c03f86a30022)) (q (w 0x209402a88148027 0x1f74411858f0242 0x1c00985910ffa 0x2003c0010022) (w 0x1404080138b1e 0x1e00880070006 0x18ec4578b5b0b79 0x1a9469f80c3035a)))) (q (q (q (w 0x20aa027c59101be 0xc43cf83bd05aa 0x2640a982490196 0xc44092804f034a) (w 0x48400480e704d6 0x3c45f7404f8022 0x54c0a6824f02ca 0xc06d819f11f2)) (q (w 0x1c000803b009e 0xee00880130242 0x20b2027c591019d 0x594027882b06aa) (w 0x78c18884d30266 0x534075804b01ce 0x48406f86a50012 0x20b4082879e8097))) (q (q (w 0x92406580311056 0x39c02881530622 0x12c47c85e1034a 0x31fc08a404b8242) (w 0x86c01180390402 0x2d6c0d684d48073 0x217c25782ed13ca 0x59405180390682)) (q (w 0x11040148bef01e2 0x7640a9814d049e 0x36c0cf885511f2 0x48401d804b0006) (w 0x4c00380010022 0xee06f88b48073 0x70c4088041101d 0x5c405d825f023a))))) (q (q (q (q (w 0x9340dc880c8083 0x18842ee804110e2 0x2c7416e84950442 0x16440fb862b0a82) (w 0x12e055882a8083 0xec020804f8ffa 0x164400881f30012 0x9940fc82068077)) (q (w 0x12c0118221024a 0x24dc39684bf0832 0xd403b83350dd2 0x93402e8021003e) (w 0xc06d81d902a6 0x440f985910076 0x2054604835e8077 0xd41b287fd104a))) (q (q (w 0x6d2020c05d01be 0x4435280410b22 0x400380130072 0x5bc09181128083) (w 0x1cb2018c03114f6 0x93412c8069009a 0x24dc01884bd02a6 0xb6416e807f066a)) (q (w 0xec0088591017e 0x400380130072 0x164402740318082 0xe402080310077) (w 0xc600080070026 0xec11082bf0d99 0x54c010801f006a 0xc400280db033e)))) (q (q (q (w 0x4400380130072 0x164c00040078002 0x13dc00a4007800e 0x1f7431588251046) (w 0x5449782ce802b 0x5607f809301a2 0x5200fc47f1019 0x1c0088013007a)) (q (w 0x16140c38206802b 0x1c2c11a40218046 0x1b1c30186c10c82 0xaf401480a703e2) (w 0x240498035004e 0xa606f80f3013e 0x33c010824502c9 0x400880290046))) (q (q (w 0x5441bb81f101a2 0x9c15e80a70d8e 0x27c0048093006a 0x1eca010c0df01e6) (w 0x24946a884f105d6 0xef438286cb0256 0x84497807700fe 0x3fc00481f1057e)) (q (w 0x24c07980d1013e 0xf40098015000e 0x1dc382801e802b 0x24c07f8013002a) (w 0x60008593000e 0x159c3fe81111045 0x5540a7805d0fba 0x4c412803d0032))))))) (q (q (q (q (q (q (w 0xac00081550022 0x2e9400440078002 0x7403a886702b6 0x55412b814d029e) (w 0x4003802b0027 0xef426c87928003 0x5615f800784fa 0x3a00cc5b501d1)) (q (w 0x76a007c18f0642 0x34402d8571000a 0x400888d302b6 0x2fe453d823a800b) (w 0x78400881370b2e 0x80a00ec001022e 0x7e000809314f6 0x5c5ea85f10429))) (q (q (w 0x44c02e80608043 0x2840088153021a 0x209c11980170786 0x1cc00085970022) (w 0x209c00b80110042 0x8600085970732 0x8e23e80470021 0x86010880d0b2e)) (q (w 0x4400b85970015 0x165c09e400b8042 0x2c40680210022 0x4400b81388017) (w 0x6415f825c8043 0x140008011007e 0x1aa00cc00b0042 0x141c01140278466)))) (q (q (q (w 0x1400c8827004e 0x2034008800b0c12 0x5c1c540198042 0x643cb80110466) (w 0x1412e4021904e 0x2c00c87970042 0xb1c00740058022 0x1e7c3ee8613105a)) (q (w 0x1b4005c0010022 0x3e0008591002e 0x1f7430980bd01dd 0x1644007880d0f3e) (w 0x632007c0050022 0x6604981590cde 0x2d2010c5910009 0x9342e8808b0176))) (q (q (w 0x190c320820d0b06 0x4008802f0c1e 0x6402987dd0016 0x8428083bd0622) (w 0x1400080170b1e 0xe4a005c00f0f2e 0x1ac44068797137e 0x3c005859100fe)) (q (w 0x163ee8011000a 0x62c005c41d0305 0x222007c00103ee 0xfb40b5824b0066) (w 0x3c276833706ba 0x59450481810a02 0x78c0a784450266 0x141402183110152))))) (q (q (q (q (w 0xc09881fb00a2 0x7c124822d005a 0x1408b80110126 0x70c3e740038002) (w 0x624361808510c6 0x2409a889902e2 0x37c0f78537104e 0x4dc08b81e10022)) (q (w 0x165c2e785970002 0x3e0028011003a 0x3cc65281af044d 0x37c0ec8135056e) (w 0x1408b8011047a 0x62c0d040198002 0x97415f818304d2 0x3c00c81b30a02))) (q (q (w 0xc00080050022 0x20541e28428801f 0x98400ec6c50f6a 0x8cc07f80d1057e) (w 0x37c4138203056e 0x441681170022 0xafc00e87fe8043 0x80c15b80ff01a2)) (q (w 0x441681170022 0x760028003001e 0x784280851f0015 0x36c1128a7b0622) (w 0x3c01081b3003a 0xc0008005022e 0x234c068802c8007 0xe00280030017)))) (q (q (q (w 0x8b4028828f0999 0x524049801f0492 0x6428081810366 0x1408b858f0b22) (w 0xd5c40a400f8002 0x34449787b50646 0x7c53d820301fe 0x4416811703c2)) (q (w 0x1b7430d8baa8033 0x2465282390302 0x76409a82b701e6 0x45c008823d01be) (w 0x8a434c401d8002 0x31e40d8808902e2 0x5940e6835d07da 0x78c0a7813309da))) (q (q (w 0x14140218311088a 0x2a40e181fb00a2 0x24c00f8249045a 0x640088001022e) (w 0x7e0028003001e 0x7400f88ab0365 0x14001800f0032 0xe002800b0002)) (q (w 0xc1fb8219021d 0x1600185930002 0x1400980d111a5 0x15fc39440038006) (w 0x154407e889b0342 0x119c002c0030002 0x112005c0030002 0x4207400f874a)))))) (q (q (q (q (q (w 0x136c29e40198006 0xe0c2da8b05195e 0x760018001007e 0x1934255853f1221) (w 0x7e00180010baa 0x29425380370189 0x436f85d50236 0x32405b40218006)) (q (w 0xfc458289108047 0x49405287290a2e 0x16740b780c5100a 0x16d401f8caf0336) (w 0x40018011003a 0xf2401181da803b 0x4bc188815c8047 0xc43b80110c4a))) (q (q (w 0x182428380268053 0x9e0088597003a 0x21dc015c12f00b1 0xbe0af81d4805b) (w 0x9e0378027104d 0x400880930045 0x164401340238006 0x762cb801c804f)) (q (w 0x21dc097805b03b5 0x5c00180010022 0xbf43a588268063 0x20c39b8031105a) (w 0x4ba019c8250022 0x4e0aa80131a9a 0x4c00e85970065 0x762c88003004e)))) (q (q (q (w 0x44c12688ed0115 0x3e40a780bb0092 0xc443380d1029a 0x1f74009801d0b2e) (w 0xc008802702aa 0x11b40b1808c803b 0xb8c09d873b001e 0xfb41f984390342)) (q (w 0x2c14254880d027e 0x6400580050732 0x7400180110b32 0x82002c0010b6a) (w 0x1428084ad0046 0x44012801d0022 0xc0b18028800b 0xbc001400b904e))) (q (q (w 0x2afc0388010801f 0x140588311001e 0xb2002c0110016 0x140aa812d002e) (w 0x34457c400b8006 0x219c3fe82fd0bd6 0x4c00588231382 0x140aa85670fba)) (q (w 0x1600e80030022 0x21dc015800d0005 0x292005c003038a 0x12006c001003e) (w 0x66c006400f8b1e 0x4008806d0b6a 0x3ec00d8d40801b 0x124405c80150c4e))))) (q (q (q (q (w 0x75c253837d018e 0x440058003019a 0x140400680010296 0x56002800f003a) (w 0x12543fe80911045 0x276c21685d10c46 0xcd43798093039a 0x17741e285d6802f)) (q (w 0x5c211892f0ca2 0x69c15f88e900be 0x52c0088003000e 0x54416880d0002) (w 0x140078501001a 0x702003c00b003a 0x150431380ed080e 0x49c0ce816f05c6))) (q (q (w 0x7540a6814f0622 0x52c00380d102be 0x4400280030002 0x1e00e800f0a02) (w 0x1c008800b0665 0xfea002c0050b26 0x2ec0248113049a 0x5ec0a680f9029e)) (q (w 0x5543ee801301a2 0x2c002882310ce 0x160018011003a 0x6cc28084130309) (w 0x2dd443380f1157a 0x8bc11c88770326 0xafc16d800902de 0x27c04980d101e6)))) (q (w 0x4d410182b704ce 0x400281170196 0x6 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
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
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h48 h55 h59 h61 h79 h95 h96 h97 h111 h112 h119 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u119 Z3250 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4109,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1113 82),Z1973,(R Z3013 u114 114)⟩,⟨Z349,(R u18 Z1297 18),(R Z2195 u59 59),Z3452⟩,⟨Z628,Z1481,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3737⟩,⟨(R Z940 u17 17),(R Z1794 u97 97),Z2789,Z3902⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4132,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u119 Z1168 119),Z2041,(R (R Z3119 u123 123) u128 128)⟩,⟨(R u65 Z440 65),Z1343,Z2253,Z3542⟩,⟨Z663,(R u32 Z1515 32),(R u119 Z2639 119),Z3800⟩,⟨(R u18 Z971 18),(R u98 Z1839 98),(R u127 (R u119 Z2852 119) 127),Z3934⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4162,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1212,Z2091,(R (R Z3226 u125 125) u128 128)⟩,⟨Z532,(R u32 Z1395 32),Z2309,Z3613⟩,⟨(R u79 Z751 79),(R u63 Z1568 63),Z2691,Z3833⟩,⟨Z1021,Z1886,Z2921,Z3960⟩⟩,⟨⟨Z310,(R Z1259 u17 17),(R u34 Z2134 34),Z3319⟩,⟨Z558,Z1436,Z2374,Z3680⟩,⟨(R u79 Z805 79),(R u98 Z1739 98),Z2733,Z3866⟩,⟨Z1069,(R u34 Z1917 34),Z2968,Z4045⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4113,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1121 82),(R Z1983 u55 55),Z3071⟩,⟨Z402,(R u18 Z1306 18),Z2205,Z3491⟩,⟨(R u79 Z645 79),(R (R Z1496 u95 95) u125 125),Z2598,Z3756⟩,⟨Z951,(R u34 Z1800 34),(R Z2802 u114 114),(R (R Z3909 u48 48) u112 112)⟩⟩,⟨⟨⟨Z139,(R (R Z4138 u48 48) u112 112),Z139,Z139⟩,Z1182,(R Z2059 u112 112),(R Z3123 u128 128)⟩,⟨(R u65 Z447 65),(R Z1366 u59 59),Z2265,Z3572⟩,⟨Z681,Z1533,Z2653,Z3806⟩,⟨(R u18 Z983 18),Z1852,Z2878,Z3939⟩⟩,⟨⟨(R u65 Z232 65),(R Z1229 u96 96),Z2103,(R u63 Z3235 63)⟩,⟨(R u79 Z543 79),(R u32 Z1401 32),(R Z2324 u111 111),Z3617⟩,⟨(R (R u79 Z771 79) u95 95),(R u32 Z1618 32),(R Z2697 u114 114),Z3840⟩,⟨Z1032,Z1893,(R (R Z2935 u59 59) u61 61),Z4024⟩⟩,⟨⟨(R u79 Z328 79),Z1268,(R u98 Z2152 98),Z3327⟩,⟨Z597,(R Z1443 u96 96),(R Z2378 u112 112),Z3686⟩,⟨(R u82 Z906 82),Z1763,(R Z2751 u125 125),Z3875⟩,⟨(R Z1074 u81 81),(R u98 Z1937 98),Z2977,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4119,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1132,Z1997,(R Z3093 u59 59)⟩,⟨(R u1 Z415 1),(R u82 Z1323 82),(R (R Z2221 u111 111) u123 123),Z3498⟩,⟨Z650,Z1500,(R (R Z2616 u55 55) u59 59),Z3784⟩,⟨Z961,(R u34 Z1811 34),(R u127 (R u119 Z2837 119) 127),Z3916⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4154,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u32 Z1190 32),Z2067,(R Z3199 u61 61)⟩,⟨Z471,Z1375,Z2276,Z3579⟩,⟨Z707,Z1545,Z2664,Z3813⟩,⟨(R u82 Z999 82),Z1867,(R Z2884 u55 55),Z3950⟩⟩,⟨⟨(R u65 Z239 65),Z1239,(R Z2112 u97 97),(R u63 Z3265 63)⟩,⟨Z547,(R u32 Z1407 32),(R (R Z2328 u111 111) u125 125),Z3635⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u32 Z1629 32),Z2719,Z3849⟩,⟨Z1043,(R Z1900 u97 97),Z2948,Z4030⟩⟩,⟨⟨Z333,Z1280,(R u98 Z2161 98),Z3335⟩,⟨Z610,Z1452,(R u63 Z2396 63),Z3718⟩,⟨Z917,Z1777,Z2757,Z3882⟩,⟨(R u18 Z1081 18),(R u98 Z1948 98),(R Z2991 u50 50),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4128,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1154 u55 55),Z2011,Z3112⟩,⟨(R u1 Z423 1),(R u82 Z1331 82),Z2231,Z3536⟩,⟨(R u79 Z657 79),(R u32 Z1504 32),Z2623,Z3791⟩,⟨(R Z966 u81 81),(R u98 Z1827 98),(R u127 (R u119 Z2846 119) 127),Z3924⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4158,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 Z1199 32),Z2077,Z3222⟩,⟨(R Z510 u66 66),(R Z1391 u123 123),(R Z2299 u61 61),Z3594⟩,⟨Z719,(R u63 (R u32 Z1557 32) 63),Z2681,Z3827⟩,⟨(R u82 Z1009 82),(R Z1875 u33 33),(R u119 Z2891 119),Z3956⟩⟩,⟨⟨Z287,Z1248,Z2117,(R u63 (R u32 Z3271 32) 63)⟩,⟨Z554,Z1424,Z2362,Z3652⟩,⟨(R u32 Z791 32),(R u34 Z1719 34),(R (R Z2726 u55 55) u61 61),Z3860⟩,⟨Z1057,(R u34 Z1906 34),(R (R Z2961 u123 123) u125 125),Z4038⟩⟩,⟨⟨(R u79 Z341 79),(R Z1286 u81 81),Z2179,Z3382⟩,⟨Z614,(R Z1471 u61 61),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3724⟩,⟨Z934,Z1789,(R Z2779 u50 50),Z3886⟩,⟨(R u82 Z1103 82),Z1960,Z2997,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4110,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1115 82),Z1976,(R Z3015 u114 114)⟩,⟨Z353,(R u18 Z1299 18),(R Z2196 u59 59),Z3469⟩,⟨Z637,Z1490,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3738⟩,⟨(R Z941 u17 17),(R Z1795 u97 97),Z2793,Z3906⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4135 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u119 Z1171 119),Z2044,(R (R Z3120 u123 123) u128 128)⟩,⟨(R u65 Z441 65),Z1355,Z2257,Z3543⟩,⟨Z664,(R u32 Z1516 32),(R Z2644 u123 123),Z3801⟩,⟨(R u18 Z972 18),(R u98 Z1840 98),(R u119 Z2855 119),Z3935⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4163,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1214,Z2093,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u79 Z539 79),Z1398,Z2311,Z3614⟩,⟨(R u79 Z752 79),(R u63 Z1571 63),Z2693,Z3835⟩,⟨Z1023,Z1887,Z2932,Z4017⟩⟩,⟨⟨Z316,(R Z1260 u17 17),(R u98 Z2145 98),Z3323⟩,⟨Z562,Z1440,Z2375,Z3682⟩,⟨(R u79 Z808 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2736,Z3868⟩,⟨(R Z1070 u81 81),(R u34 Z1922 34),Z2969,Z4046⟩⟩⟩,⟨⟨⟨⟨Z88,Z4114,Z88,Z88⟩,Z1126,(R Z1984 u55 55),Z3085⟩,⟨Z403,(R u82 Z1316 82),Z2211,Z3493⟩,⟨(R u79 Z646 79),(R (R Z1497 u95 95) u125 125),Z2604,Z3763⟩,⟨Z952,(R u34 Z1801 34),(R Z2804 u114 114),Z3912⟩⟩,⟨⟨⟨Z172,(R (R Z4139 u48 48) u112 112),Z172,Z172⟩,(R u32 Z1184 32),(R Z2063 u112 112),Z3177⟩,⟨(R u65 Z449 65),(R Z1367 u59 59),Z2269,Z3574⟩,⟨Z694,Z1534,Z2654,Z3808⟩,⟨(R u18 Z985 18),Z1854,(R Z2880 u55 55),Z3944⟩⟩,⟨⟨(R u65 Z233 65),(R Z1230 u96 96),Z2106,(R u63 Z3236 63)⟩,⟨(R u79 Z544 79),Z1402,(R (R Z2325 u111 111) u125 125),Z3619⟩,⟨(R (R u79 Z772 79) u111 111),(R u32 Z1620 32),(R Z2699 u114 114),Z3841⟩,⟨Z1037,Z1894,(R (R Z2938 u59 59) u61 61),(R (R Z4025 u48 48) u112 112)⟩⟩,⟨⟨Z330,Z1273,(R u98 Z2154 98),Z3328⟩,⟨Z598,(R Z1445 u96 96),(R Z2379 u112 112),Z3688⟩,⟨(R u82 Z907 82),Z1765,Z2753,Z3879⟩,⟨(R Z1075 u81 81),(R u98 Z1938 98),Z2978,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4120,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1141,(R u119 Z2000 119),(R Z3094 u59 59)⟩,⟨(R u1 Z417 1),(R u82 Z1325 82),(R (R Z2222 u111 111) u123 123),Z3517⟩,⟨Z652,(R u32 Z1501 32),(R (R Z2619 u55 55) u59 59),Z3786⟩,⟨Z963,(R u34 Z1813 34),(R u127 (R u119 Z2840 119) 127),Z3917⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4155,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u32 Z1191 32),Z2070,(R Z3200 u61 61)⟩,⟨Z472,Z1381,Z2281,Z3589⟩,⟨Z713,Z1546,(R Z2671 u50 50),Z3817⟩,⟨(R u82 Z1000 82),Z1868,(R u119 Z2886 119),Z3951⟩⟩,⟨⟨Z244,Z1242,(R Z2114 u97 97),(R u63 Z3266 63)⟩,⟨Z548,(R u32 Z1412 32),Z2329,Z3639⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u32 Z1630 32),(R (R Z2721 u55 55) u61 61),Z3854⟩,⟨(R Z1046 u17 17),(R Z1901 u97 97),Z2958,Z4031⟩⟩,⟨⟨(R u79 Z334 79),(R Z1282 u81 81),(R u98 Z2163 98),Z3337⟩,⟨Z611,Z1464,(R u63 Z2399 63),Z3719⟩,⟨Z922,Z1779,Z2767,Z3883⟩,⟨(R u18 Z1083 18),(R u98 Z1949 98),Z2992,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4129,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1155 u55 55),Z2014,Z3113⟩,⟨(R u1 Z424 1),(R u82 Z1332 82),Z2233,Z3538⟩,⟨(R u79 Z658 79),Z1507,(R u119 Z2626 119),Z3792⟩,⟨(R Z967 u81 81),(R u98 Z1828 98),(R u127 (R u119 Z2847 119) 127),Z3928⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4159,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u32 Z1200 32),Z2080,Z3223⟩,⟨Z512,(R (R Z1392 u95 95) u123 123),(R Z2300 u61 61),Z3595⟩,⟨Z721,(R u63 (R u32 Z1560 32) 63),Z2682,Z3829⟩,⟨(R u82 Z1010 82),(R Z1877 u33 33),(R u119 Z2892 119),Z3957⟩⟩,⟨⟨(R Z299 u66 66),Z1251,(R u34 Z2122 34),(R u63 (R u32 Z3273 32) 63)⟩,⟨(R u79 Z555 79),Z1428,Z2363,Z3665⟩,⟨(R u32 Z794 32),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u119 Z2727 119),Z3861⟩,⟨Z1058,(R u34 Z1910 34),(R (R Z2964 u123 123) u125 125),Z4040⟩⟩,⟨⟨(R u79 Z343 79),Z1288,Z2185,Z3384⟩,⟨Z615,(R Z1473 u61 61),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3725⟩,⟨Z935,Z1790,Z2781,Z3895⟩,⟨(R u82 Z1107 82),Z1965,Z2998,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4111,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1119 82),(R Z1979 u55 55),(R Z3016 u114 114)⟩,⟨Z362,(R u18 Z1302 18),Z2198,Z3471⟩,⟨Z638,(R Z1494 u95 95),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3739⟩,⟨Z948,(R Z1796 u97 97),Z2794,Z3907⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4136 u48 48) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u119 Z1174 119),Z2053,(R Z3121 u123 123)⟩,⟨(R u65 Z443 65),(R Z1363 u59 59),Z2258,Z3553⟩,⟨Z669,Z1525,Z2647,Z3803⟩,⟨(R u18 Z974 18),(R u98 Z1841 98),Z2859,Z3936⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4164,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1224,Z2096,(R Z3228 u125 125)⟩,⟨Z541,(R u32 Z1399 32),Z2320,Z3615⟩,⟨(R u79 Z755 79),(R u32 Z1608 32),(R Z2694 u114 114),Z3837⟩,⟨Z1025,Z1888,(R (R Z2933 u59 59) u61 61),Z4018⟩⟩,⟨⟨Z319,Z1262,(R u98 Z2148 98),Z3324⟩,⟨Z579,(R Z1441 u96 96),(R Z2376 u112 112),Z3683⟩,⟨(R (R Z829 u96 96) u112 112),Z1746,(R u119 Z2739 119),Z3873⟩,⟨(R Z1071 u81 81),(R u98 Z1932 98),Z2971,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z4115 u48 48) u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1129,(R u119 Z1987 119),Z3086⟩,⟨Z405,(R u82 Z1319 82),(R (R Z2217 u111 111) u123 123),Z3495⟩,⟨(R u79 Z647 79),(R Z1498 u125 125),Z2610,Z3765⟩,⟨Z953,(R u34 Z1802 34),(R Z2805 u114 114),Z3913⟩⟩,⟨⟨⟨Z173,(R (R Z4140 u48 48) u112 112),Z173,Z173⟩,Z1186,Z2064,Z3195⟩,⟨(R u65 Z450 65),Z1369,(R Z2271 u112 112),Z3575⟩,⟨Z700,Z1535,Z2655,Z3809⟩,⟨(R u82 Z997 82),Z1855,(R Z2881 u55 55),Z3945⟩⟩,⟨⟨(R u65 Z237 65),Z1235,Z2109,(R u63 Z3246 63)⟩,⟨(R u79 Z545 79),Z1403,(R (R Z2326 u111 111) u125 125),Z3620⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u32 Z1623 32),Z2700,Z3847⟩,⟨Z1038,Z1898,Z2946,Z4028⟩⟩,⟨⟨(R u79 Z331 79),Z1274,(R u98 Z2157 98),Z3331⟩,⟨Z600,(R Z1446 u96 96),(R Z2381 u112 112),Z3706⟩,⟨(R u82 Z910 82),Z1766,Z2755,Z3880⟩,⟨Z1076,(R u98 Z1942 98),(R Z2989 u50 50),(R (R Z4056 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z4124 u48 48) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1151 u55 55),(R u119 Z2003 119),(R Z3096 u59 59)⟩,⟨(R u1 Z420 1),(R u82 Z1328 82),Z2223,Z3521⟩,⟨Z654,(R u32 Z1502 32),(R (R Z2620 u55 55) u59 59),Z3787⟩,⟨(R Z964 u81 81),Z1824,(R u127 (R u119 Z2841 119) 127),Z3918⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4156,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1192,Z2074,(R Z3201 u61 61)⟩,⟨Z497,(R (R Z1389 u95 95) u123 123),Z2294,Z3591⟩,⟨Z716,(R Z1547 u96 96),(R Z2673 u50 50),Z3823⟩,⟨(R u82 Z1007 82),Z1872,(R u119 Z2888 119),(R (R Z3952 u48 48) u112 112)⟩⟩,⟨⟨Z276,Z1245,(R Z2115 u97 97),(R u63 (R u32 Z3268 32) 63)⟩,⟨(R u79 Z550 79),(R u32 Z1413 32),Z2339,Z3641⟩,⟨Z777,(R u32 Z1631 32),(R (R Z2722 u55 55) u61 61),Z3858⟩,⟨(R Z1048 u17 17),(R Z1903 u97 97),(R (R Z2959 u123 123) u125 125),Z4032⟩⟩,⟨⟨(R u79 Z335 79),(R Z1283 u81 81),Z2170,Z3339⟩,⟨Z612,(R Z1469 u61 61),Z2488,Z3721⟩,⟨Z924,Z1780,Z2768,Z3884⟩,⟨(R u18 Z1089 18),(R u98 Z1950 98),Z2994,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4130,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u119 Z1159 119),Z2017,Z3117⟩,⟨(R u1 Z426 1),(R u82 Z1334 82),(R Z2249 u48 48),Z3539⟩,⟨(R u79 Z659 79),Z1510,(R u119 Z2632 119),Z3793⟩,⟨(R Z969 u81 81),(R u98 Z1836 98),(R u127 (R u119 Z2849 119) 127),Z3929⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4160,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1202 32),Z2083,(R (R Z3224 u125 125) u128 128)⟩,⟨Z522,(R (R Z1393 u95 95) u123 123),(R Z2302 u61 61),Z3596⟩,⟨Z722,(R u63 (R u32 Z1562 32) 63),Z2683,Z3830⟩,⟨(R u82 Z1011 82),Z1880,(R Z2911 u128 128),Z3958⟩⟩,⟨⟨Z300,Z1254,(R u34 Z2125 34),Z3317⟩,⟨(R u79 Z556 79),Z1429,Z2364,Z3668⟩,⟨(R (R Z799 u15 15) u48 48),(R u98 Z1735 98),(R u119 Z2729 119),Z3862⟩,⟨Z1063,(R u34 Z1911 34),Z2965,(R (R Z4041 u48 48) u112 112)⟩⟩,⟨⟨(R u79 Z344 79),(R u18 Z1290 18),(R Z2191 u59 59),Z3446⟩,⟨Z616,Z1478,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3733⟩,⟨Z936,Z1791,Z2787,Z3896⟩,⟨(R u82 Z1108 82),Z1969,Z3003,(R (R Z4105 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4112,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1120 82),(R Z1982 u55 55),(R Z3017 u114 114)⟩,⟨Z363,(R u18 Z1303 18),Z2200,Z3488⟩,⟨(R Z640 u15 15),(R (R Z1495 u95 95) u125 125),Z2594,Z3741⟩,⟨Z949,Z1799,Z2795,Z3908⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4137 u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1176 u95 95),Z2056,(R (R Z3122 u123 123) u128 128)⟩,⟨(R u65 Z446 65),(R Z1364 u59 59),Z2259,Z3559⟩,⟨Z671,Z1532,Z2652,Z3805⟩,⟨(R u18 Z981 18),Z1850,Z2872,Z3938⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4167,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1227,Z2102,(R Z3229 u128 128)⟩,⟨Z542,(R u32 Z1400 32),(R (R Z2323 u111 111) u125 125),Z3616⟩,⟨(R u79 Z761 79),(R u32 Z1617 32),(R Z2696 u114 114),Z3839⟩,⟨Z1027,Z1892,(R (R Z2934 u59 59) u61 61),Z4023⟩⟩,⟨⟨(R Z322 u15 15),Z1265,(R u98 Z2151 98),Z3325⟩,⟨Z594,(R Z1442 u96 96),(R Z2377 u112 112),Z3684⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1752,(R u119 Z2742 119),Z3874⟩,⟨(R Z1072 u81 81),(R u98 Z1936 98),Z2972,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4118,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1130,(R u119 Z1994 119),(R Z3092 u59 59)⟩,⟨Z406,(R u82 Z1322 82),(R (R Z2219 u111 111) u123 123),Z3496⟩,⟨(R u79 Z648 79),(R (R Z1499 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3774⟩,⟨Z960,(R u34 Z1810 34),(R u127 (R u119 Z2834 119) 127),Z3914⟩⟩,⟨⟨⟨Z185,Z4153,Z185,Z185⟩,(R u32 Z1187 32),Z2065,(R Z3198 u61 61)⟩,⟨(R u65 Z452 65),Z1370,(R Z2275 u112 112),Z3577⟩,⟨Z701,Z1536,Z2656,Z3810⟩,⟨(R u82 Z998 82),Z1866,(R Z2883 u55 55),Z3949⟩⟩,⟨⟨(R u65 Z238 65),Z1236,(R Z2111 u97 97),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z546,Z1404,(R Z2327 u125 125),Z3632⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u32 Z1628 32),Z2710,Z3848⟩,⟨Z1039,(R Z1899 u97 97),Z2947,Z4029⟩⟩,⟨⟨Z332,Z1277,(R u98 Z2160 98),Z3333⟩,⟨Z607,Z1447,(R u63 Z2394 63),Z3716⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1769 u33 33),Z2756,Z3881⟩,⟨(R u18 Z1077 18),(R u98 Z1943 98),(R Z2990 u50 50),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4127,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1153 u55 55),(R Z2006 u111 111),Z3111⟩,⟨(R u1 Z421 1),(R u82 Z1329 82),Z2226,Z3524⟩,⟨(R u79 Z656 79),(R u32 Z1503 32),(R u119 Z2621 119),Z3789⟩,⟨(R Z965 u81 81),(R u98 Z1826 98),(R u127 (R u119 Z2843 119) 127),Z3923⟩⟩,⟨⟨⟨Z194,Z4157,Z194,Z194⟩,(R u32 Z1197 32),Z2076,Z3220⟩,⟨(R Z509 u66 66),(R (R Z1390 u95 95) u123 123),(R Z2297 u61 61),Z3593⟩,⟨Z718,(R Z1552 u96 96),Z2678,Z3826⟩,⟨(R u82 Z1008 82),(R Z1874 u33 33),(R u119 Z2889 119),Z3955⟩⟩,⟨⟨Z281,Z1247,(R Z2116 u97 97),(R u63 Z3269 63)⟩,⟨(R u79 Z551 79),Z1423,Z2361,Z3651⟩,⟨(R u32 Z789 32),(R u32 Z1632 32),(R (R Z2724 u55 55) u61 61),Z3859⟩,⟨Z1051,Z1905,(R (R Z2960 u123 123) u125 125),Z4034⟩⟩,⟨⟨(R u79 Z340 79),(R Z1285 u81 81),Z2174,Z3341⟩,⟨Z613,(R Z1470 u61 61),Z2499,Z3722⟩,⟨Z926,Z1781,(R Z2778 u50 50),Z3885⟩,⟨(R u18 Z1094 18),Z1958,Z2995,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4131,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1167,Z2021,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u65 Z437 65),Z1341,Z2252,Z3540⟩,⟨(R u79 Z660 79),(R u32 Z1513 32),(R u119 Z2633 119),Z3799⟩,⟨Z970,(R u98 Z1837 98),(R u127 (R u119 Z2850 119) 127),(R (R Z3931 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4161,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1211,(R Z2086 u33 33),(R (R Z3225 u125 125) u128 128)⟩,⟨Z528,Z1394,Z2307,Z3602⟩,⟨Z723,(R u63 Z1566 63),Z2690,Z3832⟩,⟨(R u82 Z1012 82),Z1882,Z2912,Z3959⟩⟩,⟨⟨Z306,(R Z1256 u17 17),(R u34 Z2131 34),Z3318⟩,⟨(R u79 Z557 79),Z1430,Z2365,Z3670⟩,⟨(R u79 Z804 79),(R u98 Z1736 98),(R u119 Z2730 119),Z3864⟩,⟨Z1064,(R u34 Z1916 34),Z2966,Z4044⟩⟩,⟨⟨(R u79 Z346 79),(R u18 Z1293 18),(R Z2193 u59 59),Z3451⟩,⟨Z618,Z1479,Z2525,Z3735⟩,⟨Z937,Z1792,Z2788,Z3901⟩,⟨(R u82 Z1109 82),Z1971,Z3004,Z4108⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
