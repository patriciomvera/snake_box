import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s2066881 : Store4 := (node (node (node (node (node (lf 90119) (lf 11745452171) (lf 1663119) (lf 3277117)) (node (lf 17043571204107) (lf 102816619585683) (lf 51133398212635) (lf 3424633)) (node (lf 83573018345606) (lf 106115288703129) (lf 2072813) (lf 1335363)) (node (lf 12953329809) (lf 106115490054304) (lf 3162371) (lf 15435874394))) (node (node (lf 2617434119) (lf 15906250925) (lf 6107603027) (lf 3211591)) (node (lf 82209907429036952849072136) (lf 12685090997) (lf 16980353229) (lf 95667175669776)) (node (lf 119309428072601) (lf 1414163272303001642) (lf 15839396016) (lf 11677491246)) (node (lf 1482915) (lf 12027736542807803314182) (lf 3293449) (lf 1482915))) (node (node (lf 9740205152083657170950) (lf 96218677297294) (lf 14832836821) (lf 3490139)) (node (lf 3422740499) (lf 101717107957911) (lf 6913024039) (lf 100065759117336)) (node (lf 12550627467) (lf 68723570860077) (lf 139104664330421) (lf 138550679928886)) (node (lf 127004935774343) (lf 14564335817) (lf 3440927) (lf 127004935774343))) (node (node (lf 11476770955) (lf 11879702673) (lf 66526963769431) (lf 3244397)) (node (lf 14295670933) (lf 35737953542169) (lf 136904835915945) (lf 548894)) (node (lf 1288047087694594070) (lf 139101174472877) (lf 136905574121688) (lf 136352327729216)) (node (lf 11342766217) (lf 6241755149) (lf 3244337) (lf 11342766217)))) (node (node (node (lf 1204359) (lf 3288703019) (lf 53331750395921) (lf 3408193)) (node (lf 25840603750407) (lf 3825639475) (lf 1558295504352788506) (lf 3187075)) (node (lf 1253401) (lf 136902151184553) (lf 16980484269) (lf 1335386)) (node (lf 319523) (lf 614467) (lf 3260675) (lf 15435874400))) (node (node (lf 11208302727) (lf 3288719399) (lf 1736915) (lf 3211601)) (node (lf 114908697059469) (lf 16443154581) (lf 1585320401323032608) (lf 9664225296)) (node (lf 7969822186296669536392) (lf 103916399648939) (lf 203417436569650) (lf 11677769774)) (node (lf 98967590600866) (lf 1646665) (lf 3457297) (lf 98967590600866))) (node (node (lf 92919001391241) (lf 35737416622097) (lf 16443416725) (lf 3318163)) (node (lf 10134659219) (lf 101167352135830) (lf 127008828350631) (lf 10201251864)) (node (lf 14832378011) (lf 106115557187765) (lf 138554908508340) (lf 12482986042)) (node (lf 127005875298439) (lf 8560262142083443769480) (lf 3178789) (lf 127005875298439))) (node (node (lf 13624270987) (lf 106114751733905) (lf 66526426882073) (lf 3211631)) (node (lf 17044108140551) (lf 66524816023577) (lf 1117020816129196200) (lf 827422)) (node (lf 1318945) (lf 9298023808194401697964) (lf 1121530463204868280) (lf 786499)) (node (lf 15637881001) (lf 15906513101) (lf 3359031) (lf 15637881001)))) (node (node (node (lf 1335443) (lf 4094009357) (lf 14027432081) (lf 3547567)) (node (lf 9731956871) (lf 4094107701) (lf 68725987057755) (lf 3416479)) (node (lf 84628054252200188107194376) (lf 9150449853405433594024) (lf 139104127393965) (lf 15435874339)) (node (lf 1368227) (lf 11953940565911115726914) (lf 3416479) (lf 16643981413))) (node (node (lf 11208417415) (lf 3154436111) (lf 6241820755) (lf 3408215)) (node (lf 7674638256168252850316) (lf 31339772796951) (lf 15436898466) (lf 9664503824)) (node (lf 32437673615379) (lf 103366643826842) (lf 8389599349) (lf 105565330604086)) (node (lf 56628540203047) (lf 7047094345) (lf 3375385) (lf 56628540203047))) (node (node (lf 1138699) (lf 106114751783085) (lf 1540279456911474710) (lf 3490145)) (node (lf 12013723795) (lf 35737953558581) (lf 127558852591782) (lf 136349643374616)) (node (lf 14832607393) (lf 12685107381) (lf 1693419988130267192) (lf 136351925076026)) (node (lf 1384489) (lf 13758980235) (lf 3309861) (lf 1384489))) (node (node (lf 7453250302387237781643) (lf 7084346957107568115856) (lf 103972048106303450790821912) (lf 3391859)) (node (lf 47832447000599) (lf 101717107974297) (lf 15235375275) (lf 11677319203)) (node (lf 35736342749201) (lf 35737953509409) (lf 1711436585663037500) (lf 737366)) (node (lf 32438747488267) (lf 15906480269) (lf 3522871) (lf 32438747488267)))) (node (node (node (lf 2617319431) (lf 11611234445) (lf 14027432081) (lf 3260741)) (node (lf 1187857) (lf 12416622771) (lf 68725987057741) (lf 83572547584016)) (node (lf 119307817394327) (lf 9150449853405299277976) (lf 15906709681) (lf 16912449571)) (node (lf 827437) (lf 14228750536) (lf 3547567) (lf 138555109113976))) (node (node (lf 13745036271623) (lf 96218744414351) (lf 7852499029) (lf 3293529)) (node (lf 1812111379) (lf 1396146674501828630) (lf 958565) (lf 10200793112)) (node (lf 50031738740763) (lf 35738222026805) (lf 112434676557187076642734132) (lf 12214599734)) (node (lf 96218610196615) (lf 7047028745) (lf 3244315) (lf 96218610196615))) (node (node (lf 5033287691) (lf 97318524493969) (lf 53332287348821) (lf 3195235)) (node (lf 10268876947) (lf 66524816023607) (lf 16712016103) (lf 11677319198)) (node (lf 990895282853200012) (lf 16980091067) (lf 136905641238745) (lf 12885639232)) (node (lf 7046832169) (lf 6241755211) (lf 3440943) (lf 7046832169))) (node (node (lf 13758505101) (lf 92484965266054652776169490) (lf 119311240331416) (lf 3342709)) (node (lf 47830836371463) (lf 136902151184567) (lf 15839346858) (lf 12482723875)) (node (lf 53330676293657) (lf 1441187618644951072) (lf 139104597410012) (lf 16643981398)) (node (lf 102815948431499) (lf 14027415695) (lf 3440955) (lf 102815948431499))))) (node (node (node (node (lf 155655) (lf 12550758539) (lf 1630351) (lf 3309885)) (node (lf 17043571204103) (lf 819754100241744018) (lf 1558296054712647754) (lf 3449251)) (node (lf 100065759912082) (lf 136902151184565) (lf 1941709) (lf 704547)) (node (lf 106113677861009) (lf 106115489988768) (lf 3187075) (lf 16643981402))) (node (node (lf 4764917767) (lf 15906349229) (lf 6107619411) (lf 3342663)) (node (lf 82209907429036952849055752) (lf 12416622741) (lf 138553297895628) (lf 100065222246416)) (node (lf 6789122479188201341064) (lf 1414163272303001626) (lf 15570960560) (lf 11677646894)) (node (lf 1417385) (lf 15503794375) (lf 3211535) (lf 1417385))) (node (node (lf 84122371432583) (lf 1450033) (lf 16443449557) (lf 3539291)) (node (lf 3422773267) (lf 100617327796375) (lf 6912794663) (lf 102264782405656)) (node (lf 102264984453258) (lf 68723839311925) (lf 138555110105300) (lf 105565599039546)) (node (lf 100617059360903) (lf 15638077641) (lf 3473695) (lf 100617059360903))) (node (node (lf 13624254603) (lf 106114751766673) (lf 53332287348761) (lf 3309933)) (node (lf 1237015) (lf 66524816023605) (lf 16712016073) (lf 704542)) (node (lf 1288047087694594062) (lf 16980123837) (lf 136905574121656) (lf 138551351017536)) (node (lf 15637749927) (lf 14832738507) (lf 3162419) (lf 15637749927)))) (node (node (node (lf 1335431) (lf 4094009387) (lf 53331750363153) (lf 3440961)) (node (lf 9961448974183116652550) (lf 4094074931) (lf 1810525) (lf 3219847)) (node (lf 84628054144109948558278664) (lf 136902151184537) (lf 16980484301) (lf 786467)) (node (lf 352291) (lf 680003) (lf 3293443) (lf 16643981408))) (node (node (lf 10134610055) (lf 3288719375) (lf 1728658) (lf 3244369)) (node (lf 97316511015049) (lf 9002857885867424759956) (lf 1585320401054597152) (lf 9664380944)) (node (lf 7969822190145161576584) (lf 102816351084699) (lf 203417436438578) (lf 136351119769646)) (node (lf 1368103) (lf 5436416071) (lf 3178773) (lf 1368103))) (node (node (lf 110511187435657) (lf 35737416605713) (lf 9003002018649834406036) (lf 3375457)) (node (lf 10403094675) (lf 101167352037526) (lf 127558852821190) (lf 10201284632)) (node (lf 14832328853) (lf 106115557187757) (lf 2039929) (lf 12483035194)) (node (lf 6715398561535624495238) (lf 1663051) (lf 3195173) (lf 6715398561535624495238))) (node (node (lf 11476885643) (lf 12953460905) (lf 66526963769429) (lf 3285391)) (node (lf 30238650343447) (lf 66524279021593) (lf 15906660555) (lf 15435874334)) (node (lf 18144022437905) (lf 1581121) (lf 2072701) (lf 15435874371)) (node (lf 15637749897) (lf 14027432077) (lf 3408183) (lf 15637749897)))) (node (node (node (lf 89070240874630) (lf 7315365933) (lf 1712329) (lf 3178821)) (node (lf 11745239183) (lf 7852204085) (lf 68725718605909) (lf 3506557)) (node (lf 88520954929301) (lf 9150449853405433594008) (lf 843823) (lf 15436374118)) (node (lf 1400995) (lf 1679561) (lf 3449251) (lf 16912449637))) (node (node (lf 13355901063) (lf 11142049619144025096206) (lf 7852433491) (lf 3424599)) (node (lf 7674638256168252850312) (lf 31339772698647) (lf 827491) (lf 126453501706256)) (node (lf 50029859659795) (lf 103366643761306) (lf 8121131093) (lf 12214362166)) (node (lf 88859811084653856798556166) (lf 5436416009) (lf 3424537) (lf 88859811084653856798556166))) (node (node (lf 1812045835) (lf 97318524526737) (lf 1540279456911376406) (lf 3514795)) (node (lf 12013756563) (lf 66524279136309) (lf 127008761233574) (lf 138548666662936)) (node (lf 846764701211852940) (lf 139100906021045) (lf 1693419988130136120) (lf 138550948364346)) (node (lf 3288670247) (lf 1663115) (lf 3326245) (lf 3288670247))) (node (node (lf 9731940491) (lf 1466419) (lf 136903762026649) (lf 3424627)) (node (lf 30238650327059) (lf 136901614297269) (lf 15839543498) (lf 11678277678)) (node (lf 53328528793617) (lf 1441187618913452080) (lf 1711436585662906428) (lf 786518)) (node (lf 10994466657705893576714) (lf 8707854109071898132620) (lf 3211577) (lf 10994466657705893576714)))) (node (node (node (lf 4764803079) (lf 15906218155) (lf 14027399313) (lf 3293509)) (node (lf 44533509398543) (lf 12685058227) (lf 12839492372788973043788) (lf 9663922192)) (node (lf 101715631349909) (lf 1531963) (lf 15906513073) (lf 16912769148)) (node (lf 10773348927599370633250) (lf 1630279) (lf 3383707) (lf 10773348927599370633250))) (node (node (lf 22541666230281) (lf 96768768688294) (lf 6241820693) (lf 3359067)) (node (lf 3422724115) (lf 1396146674501730326) (lf 1892455) (lf 10200834072)) (node (lf 50031738707979) (lf 35738222026797) (lf 139104933028053) (lf 12214640694)) (node (lf 127005338443943) (lf 14027399367) (lf 3326235) (lf 127005338443943))) (node (node (lf 5033385995) (lf 11879702697) (lf 66526426882133) (lf 3309923)) (node (lf 14295408787) (lf 31339772715033) (lf 15638257865) (lf 12214255646)) (node (lf 990895282450497676) (lf 12953559221) (lf 136905641238713) (lf 12885688384)) (node (lf 3825541129) (lf 6241787981) (lf 3457327) (lf 3825541129))) (node (node (lf 13758734477) (lf 102816619602099) (lf 136354006204568) (lf 3252619)) (node (lf 47832447049751) (lf 101717107875993) (lf 15168258218) (lf 12483584058)) (node (lf 53330676293649) (lf 106115557171377) (lf 139104597409980) (lf 16912449622)) (node (lf 12550774955) (lf 1712327) (lf 3473723) (lf 12550774955))))) (node (node (node (node (lf 9518817198302440800262) (lf 6862972516324592599178) (lf 114362766901390) (lf 3350935)) (node (lf 25840603766799) (lf 837768498751226002) (lf 1558296054712647706) (lf 3506553)) (node (lf 100065759912070) (lf 136901614280857) (lf 1941677) (lf 1335382)) (node (lf 105563922038928) (lf 106115221553312) (lf 3195139) (lf 16912449626))) (node (node (lf 4765048839) (lf 1433647) (lf 50033618214931) (lf 3162443)) (node (lf 79724190736521) (lf 16443187381) (lf 1585320401323098192) (lf 102264245534736)) (node (lf 7969714099905612644488) (lf 1414163272302936090) (lf 7852417075) (lf 11677679662)) (node (lf 1482921) (lf 15503777927) (lf 3244303) (lf 1482921))) (node (node (lf 92919001325703) (lf 35737416622125) (lf 14564368533) (lf 3244381)) (node (lf 5570256915) (lf 828762948696850582) (lf 128108608643239) (lf 105563317338136)) (node (lf 10805797013) (lf 68723839311917) (lf 138555110105268) (lf 12482797626)) (node (lf 127005875364007) (lf 15638143177) (lf 3490079) (lf 127005875364007))) (node (node (lf 10403045515) (lf 12953460909) (lf 66526426882121) (lf 3342701)) (node (lf 17044108140563) (lf 35737953443865) (lf 16712016041) (lf 737310)) (node (lf 1288047087694561294) (lf 16980091061) (lf 136905573990584) (lf 704579)) (node (lf 12416589993) (lf 13758980237) (lf 3277107) (lf 12416589993)))) (node (node (node (lf 1204363) (lf 4094042157) (lf 1513254010118275088) (lf 3506497)) (node (lf 9731956875) (lf 3557187605) (lf 53332555817045) (lf 3375485)) (node (lf 84628054252200188107210772) (lf 136901614182553) (lf 16980484269) (lf 1335392)) (node (lf 417827) (lf 811075) (lf 3326211) (lf 16912449632))) (node (node (lf 11208351879) (lf 3154468903) (lf 1744981) (lf 3293521)) (node (lf 7674566190327676371080) (lf 1499191) (lf 1859683) (lf 9664413712)) (node (lf 7969822190145161560200) (lf 846779546229620890) (lf 203416228479026) (lf 138550143057966)) (node (lf 30239724216359) (lf 5973286983) (lf 3277077) (lf 30239724216359))) (node (node (lf 900812294115631238) (lf 35737416572945) (lf 48934106587159) (lf 3408225)) (node (lf 12013707411) (lf 100617260679318) (lf 127558852821158) (lf 10201333784)) (node (lf 14832328845) (lf 12953559227) (lf 66528305946681) (lf 12483076154)) (node (lf 8486285992611741450374) (lf 1486229663507824650) (lf 3227941) (lf 8486285992611741450374))) (node (node (lf 13624369291) (lf 11879653521) (lf 66526963769417) (lf 3482023)) (node (lf 47830836387863) (lf 94300641405253634983526424) (lf 15906660523) (lf 16643981342)) (node (lf 35736342749209) (lf 35738222010417) (lf 68727329235005) (lf 16643981379)) (node (lf 1400875) (lf 15906611405) (lf 3424567) (lf 1400875)))) (node (node (node (lf 1105927) (lf 11879686315) (lf 14027399313) (lf 3195205)) (node (lf 11745222795) (lf 4094074901) (lf 68725718605901) (lf 3539325)) (node (lf 119307280507029) (lf 9150418326558640242840) (lf 24562679854) (lf 16643981347)) (node (lf 1466531) (lf 1745097) (lf 3482023) (lf 136354877866086))) (node (node (lf 13356032135) (lf 97318524510375) (lf 5704933397) (lf 3490135)) (node (lf 7674638256168252833928) (lf 11437233557518980268054) (lf 860261) (lf 136349106503696)) (node (lf 32437673615371) (lf 102816283967642) (lf 8389566517) (lf 12214517814)) (node (lf 88859811120682653817520134) (lf 7047159881) (lf 3490073) (lf 88859811120682653817520134))) (node (node (lf 1812062219) (lf 11879702701) (lf 1540278906820018198) (lf 3539297)) (node (lf 7748434236364146507923) (lf 35737953558569) (lf 1908841) (lf 286750)) (node (lf 990879889287708812) (lf 12685107373) (lf 1693419987324829752) (lf 12885450816)) (node (lf 3825606697) (lf 1679437) (lf 3309863) (lf 3825606697))) (node (node (lf 13758472331) (lf 3959873587) (lf 136903761928345) (lf 3506547)) (node (lf 47830836371475) (lf 106115288719529) (lf 15839543466) (lf 12214255651)) (node (lf 53330676293663) (lf 1441187618913452064) (lf 1711436585126035516) (lf 827478)) (node (lf 102816082665643) (lf 14027415751) (lf 3359035) (lf 102816082665643)))) (node (node (node (lf 2617368583) (lf 12685025453) (lf 1728595) (lf 3342661)) (node (lf 82208726765350394861289480) (lf 12148170901) (lf 12839492374438441812044) (lf 9663963152)) (node (lf 119307817394325) (lf 33539064487979) (lf 15839592656) (lf 100067235512366)) (node (lf 1384611) (lf 56630687899719) (lf 3178761) (lf 1384611))) (node (node (lf 40133852274697) (lf 96768768688270) (lf 7852433429) (lf 3391835)) (node (lf 5570207763) (lf 1396146124410372118) (lf 7047274595) (lf 10939990040)) (node (lf 10404369013426299748362) (lf 68723839311931) (lf 139104933028021) (lf 126456051843126)) (node (lf 100616656707719) (lf 14564270279) (lf 3359007) (lf 100616656707719))) (node (node (lf 5033517067) (lf 106114751783057) (lf 48934106603545) (lf 3342691)) (node (lf 12147957909) (lf 66524279136297) (lf 15638257833) (lf 12482723870)) (node (lf 990895282853150860) (lf 139101174472885) (lf 136905641107641) (lf 12885729344)) (node (lf 11879653543) (lf 7315529805) (lf 3506479) (lf 11879653543))) (node (node (lf 918828891648401546) (lf 100617462112403) (lf 136354006106264) (lf 3375481)) (node (lf 100615582834835) (lf 136901614297257) (lf 1941613) (lf 12885426211)) (node (lf 10805780625) (lf 869298094524989600) (lf 139104597278908) (lf 786522)) (node (lf 102816082649227) (lf 1712271) (lf 3506491) (lf 102816082649227))))) (node (node (node (node (lf 1138823) (lf 1417261) (lf 1712209) (lf 3375425)) (node (lf 25840603750411) (lf 1482805) (lf 1558296054712582170) (lf 3539321)) (node (lf 100065692762246) (lf 106115288604825) (lf 16980484301) (lf 737315)) (node (lf 1335331) (lf 581699) (lf 3227907) (lf 827488))) (node (node (lf 10134560903) (lf 3288719403) (lf 5839151123) (lf 3342667)) (node (lf 97316511015053) (lf 16443220149) (lf 1585320401323098144) (lf 105562780467216)) (node (lf 7969822190145161576596) (lf 1414162721943142426) (lf 203417436569682) (lf 11677728814)) (node (lf 1482925) (lf 126457260597382) (lf 3375377) (lf 1482925))) (node (node (lf 110511187370119) (lf 35737416622121) (lf 16443482325) (lf 3342685)) (node (lf 5570453523) (lf 101167352135846) (lf 128108608413863) (lf 10201096216)) (node (lf 12684894363) (lf 11658900734477227950124) (lf 136355885252788) (lf 12482953274)) (node (lf 127005338427527) (lf 15638012041) (lf 3522847) (lf 127005338427527))) (node (node (lf 11476787339) (lf 11879686289) (lf 48934106505241) (lf 3162479)) (node (lf 47830433718291) (lf 66524816023593) (lf 136904835670185) (lf 786462)) (node (lf 1288046537603203086) (lf 16980091053) (lf 136904768684216) (lf 737347)) (node (lf 15637815465) (lf 14832771277) (lf 3326259) (lf 15637815465)))) (node (node (node (lf 1335435) (lf 7315267629) (lf 1712333) (lf 3522881)) (node (lf 96216999387271) (lf 7852171315) (lf 53332555817037) (lf 3391869)) (node (lf 84628054252200188107210760) (lf 7084382990303170461848) (lf 15906480301) (lf 1335397)) (node (lf 811043) (lf 630857) (lf 3350935) (lf 15435874405))) (node (node (lf 13355835527) (lf 3154468879) (lf 5973385299) (lf 3359063)) (node (lf 7674638247921714299016) (lf 31339772796967) (lf 13060754226330580041762) (lf 9664462864)) (node (lf 1269787) (lf 103366643826858) (lf 2007157) (lf 102266795671606)) (node (lf 30239724199943) (lf 5973352521) (lf 3326229) (lf 30239724199943))) (node (node (lf 900812294652502150) (lf 11215841098488869093392) (lf 1540279456911474758) (lf 3440993)) (node (lf 10403111059) (lf 1515577) (lf 1044962122311188646) (lf 126454038577176)) (node (lf 12684894349) (lf 139101174472891) (lf 1693419988130267224) (lf 126456320278586)) (node (lf 8486322021408760414342) (lf 1679563) (lf 3260709) (lf 8486322021408760414342))) (node (node (lf 13624500363) (lf 12953460881) (lf 66526963769369) (lf 3359091)) (node (lf 47830433718279) (lf 106115288719541) (lf 15906463915) (lf 16912449566)) (node (lf 53328528793625) (lf 35738221944865) (lf 1711436585663037532) (lf 16912449603)) (node (lf 32438747504683) (lf 14832738445) (lf 3506487) (lf 32438747504683)))) (node (node (node (lf 1006706695) (lf 12684992683) (lf 1712273) (lf 3227973)) (node (lf 11745222791) (lf 7852171285) (lf 68725987057749) (lf 3383707)) (node (lf 101715631349911) (lf 9150449853405433495704) (lf 15906709713) (lf 16644333688)) (node (lf 1859747) (lf 1745101) (lf 3514795) (lf 138553901154406))) (node (node (lf 7305658333200028598407) (lf 97318524477583) (lf 6241853525) (lf 3539287)) (node (lf 1204243) (lf 1396146674501828646) (lf 893029) (lf 138548129792016)) (node (lf 50029859659787) (lf 1548349) (lf 68727597867061) (lf 12214550582)) (node (lf 100617059377319) (lf 5973286921) (lf 3522841) (lf 100617059377319))) (node (node (lf 2885804043) (lf 106114751783081) (lf 1777753) (lf 3162467)) (node (lf 1243039680132456466) (lf 35737953558553) (lf 13282128667113555558440) (lf 1335326)) (node (lf 990895282853200020) (lf 139100906021037) (lf 13872496542763149099064) (lf 12885606464)) (node (lf 3288670217) (lf 5436448843) (lf 3326251) (lf 3288670217))) (node (node (lf 11611021453) (lf 3691405331) (lf 136354006204616) (lf 3539315)) (node (lf 30238650327047) (lf 106115288719513) (lf 129757540335786) (lf 12215148598)) (node (lf 53328528744465) (lf 1441187618913386528) (lf 139104664527037) (lf 15435874390)) (node (lf 11745468587) (lf 1712331) (lf 3391803) (lf 11745468587)))) (node (node (node (lf 4764852231) (lf 11879686285) (lf 50033618231379) (lf 3162439)) (node (lf 82209907429036952849072140) (lf 16443154611) (lf 16980353237) (lf 10939924496)) (node (lf 119307817394313) (lf 33539064422427) (lf 15839592624) (lf 105564793733166)) (node (lf 1417379) (lf 56630687883271) (lf 3260681) (lf 1417379))) (node (node (lf 9740205152083120300038) (lf 96768768655502) (lf 14564368595) (lf 3440987)) (node (lf 1812127763) (lf 101717107957927) (lf 6913024071) (lf 95667712540696)) (node (lf 12550627475) (lf 68723570860085) (lf 136905641074869) (lf 136351656640566)) (node (lf 127005875314855) (lf 15638012103) (lf 3408159) (lf 127005875314855))) (node (node (lf 10403029131) (lf 12953460911) (lf 53332287348809) (lf 3342697)) (node (lf 14295441557) (lf 66524279136281) (lf 136904835915977) (lf 12885426206)) (node (lf 17044242358287) (lf 12953559213) (lf 136904835801273) (lf 126456722931776)) (node (lf 12416524455) (lf 7315628109) (lf 3522863) (lf 12416524455))) (node (node (lf 1171471) (lf 102816485367955) (lf 51133398278171) (lf 3408249)) (node (lf 100615582834823) (lf 136901614297241) (lf 1639370194458083372) (lf 12886237248)) (node (lf 12953329817) (lf 106115490054320) (lf 139104060407996) (lf 827482)) (node (lf 12550791339) (lf 1663175) (lf 3522875) (lf 12550791339))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16f23cdc3c10731 0x1e7630385bd8d2e 0x1a0c2ec479f82c2 0x1e8609c81608bb3) (w 0x1e0c376875102ea 0x183e2cc860e8f47 0x17141bc85970c19 0x1e9e34186808f4b)) (q (w 0xde42a887a98c16 0x1eb609c874a8f57 0x1a043d7c6830c9d 0x1ece2a984ab0f63) (w 0x192a3dac1750955 0x1a5c33e47b78b7a 0x1eee34b864a8f73 0x17a22fac6970be9))) (q (q (w 0xb3c16447b98f72 0x104420a83988f7b 0x1f063d885528f7f 0x9022e3c5990b8d) (w 0x70c16547c383fe 0x19b42e147c581fe 0x3ec3d047c78bb6 0x1b640ff86dc8f93)) (q (w 0x1f3607e82c88f97 0x58a3e7c0e30591 0x1f4e0ba87d18272 0x1f560ba81710d5d) (w 0xada2f1c6890bc5 0x131c27447d785b2 0xcf41b944c7877e 0x1f6e20783988fb3)))) (q (q (q (w 0x1a611e806909f1 0x1f760b780eb02c9 0xc843efc5f50c0d 0x5d419e83750fc3) (w 0x1f96280851c8fc7 0x5923f3c50109e5 0x6a23f4c3770f3a 0x1a4432647eb8602)) (q (w 0xd6419847ed8d1e 0x1fc638280128fdf 0x19423f9c59b0d19 0x1fd630686518ca6) (w 0x9ac1c247f78952 0x1fee2c985ec8ff3 0x1edc25447fd8576 0x1a3c34886088fff))) (q (q (w 0x18ee34b863a9003 0x165c2fe48038c96 0x201e34885f6900b 0x201432048098b7e) (w 0x1c263848012900b 0x202e3a4813f0282 0x4a406c63b0d19 0x1bfc009480f8e36)) (q (w 0x1c3638680128dff 0x187237dc6fb0025 0x20462e983910b1e 0xdda3f5c3070fd5) (w 0x16542ed48138fea 0x176e34b85e88b2b 0x181a40ac7a90aa5 0x206615d88178bb6))))) (q (q (q (q (w 0x17ba40dc2730645 0x1a0c319481d8b2e 0x114c410c5c1103f 0x18be34b862e9047) (w 0x1fec2e048258cfa 0x20a60678106904f 0x177a37bc6f70025 0x9441c145df8b32)) (q (w 0x1cd416c87789057 0x714166482d8eae 0x1cd4230873e905f 0x18bc32548318e72) (w 0x20d6348868e9067 0x1e2a2cbc5970b89 0x171639c875b05b2 0xd2c1a7871b0fd5))) (q (q (w 0x1c1638281a8906f 0xcba41cc6130721 0x20ee3f58193032a 0x135a38dc71b0351) (w 0x163c2e944d78a26 0x194120458f8336 0xcbc06982bf0026 0xcba2e9c1f50666)) (q (w 0x20f61a5837f042a 0x20fe198806b065d 0x210639381fd0e19 0x13e2421c1ff0475) (w 0x97c1bf484583fe 0x212640385ea908f 0x18f2425c2750645 0x213e318884d8d22)))) (q (q (q (w 0x1212428c4d90f2d 0x13643bb48538846 0x17662ec85ec90ab 0x13422f6c82302c9) (w 0x7141204857838a 0x216e211878090b3 0x4a3d2c7a502c9 0x7f411e485d8de6)) (q (w 0x6440e6485f812a 0x21860f18522839b 0x148428f83c309d1 0x219614f828490c7) (w 0xb22433c27b065d 0x148a434c0fd0502 0x1caa435c3c1078a 0x154a436c72308c2))) (q (q (w 0x164c340886f8a62 0xc5c0d283128b27 0x68c0d383148627 0x1a0633e886e862f) (w 0xde2437c3310e95 0x17dc19048718492 0x19ce341867290e7 0x1a5c33748758bf2)) (q (w 0x21de29885728d2f 0x1a3e30485910d1e 0x794138487986ea 0x21f6400837490f7) (w 0x1a442f5487f8ae6 0x1fcc33748818ce2 0xa6415083308fe7 0x221641a867e9107)))))) (q (q (q (q (q (w 0x16022ecc5d9056d 0x142e488878d12 0x13542a848898336 0x14ce29985529117) (w 0x1bb2446c46f0aa5 0xcdc198488f8a62 0x19c634886709123 0x14a2449c2430a41)) (q (w 0x181c139859b0cde 0x223e44786ee8cdf 0x16062c185810009 0x160e2cd85e90571) (w 0x166e15d87b90aa9 0xdd23dcc2750571 0x22561988607066e 0x225e16b82d90da1))) (q (q (w 0xe623efc7df0649 0x9d419348998826 0x16662cc85fe9137 0x12c22ffc2df1119) (w 0x1b427d44b1832e 0xb641bc488d80d6 0x227e28084f4913b 0x8f2450c52f0a51)) (q (w 0xcdc2be48a383fe 0x14042bc48a58a5e 0x22a613a852c914f 0x22ae245852f0af9) (w 0x15e2424c8490641 0x8f2456c57f054e 0x8f2457c217043a 0xbd41bf48b183ba)))) (q (q (q (w 0x22d626d851c9167 0x15fa45bc4fd0a39 0x14bc2a948b9888e 0x22f626a85549177) (w 0x15f245fc88f0aa5 0xb7c3b048c1869e 0x7b42c888729187 0x79c27445918bd6)) (q (w 0xc62274c51d0a42 0xa942a448738346 0x18c2462c5610ace 0x154a2fbc5f70d22) (w 0x232629888c788d2 0x4a465c1e70acd 0xa841c146bd8d7a 0x221c30948cd870a))) (q (q (w 0x4a443c391000a 0x79418a419d833a 0x66a467c3830702 0x110c2bc48119022) (w 0x234e40984a691a3 0x23562b081e90ac9 0x1a8a46bc81706f1 0x129a46cc71d010a)) (q (w 0x3b40b048db8f6e 0x237e13e82c891bb 0x43a348c6910b7d 0xc9201dc03b05d6) (w 0x209c0b242eb9012 0x20541ba48e18572 0x238e135851e902b 0x12aa472c4d90a45))))) (q (q (q (q (w 0xe02473c4531066 0x1a4431e48e982fe 0x4e424387a10c7b 0x1a2431283cc8d23) (w 0x164312c3910c26 0x107c44348eb87ae 0x135429148ed884a 0x23be1bc85550486)) (q (w 0xa9c19748f185d2 0x1edc25548f3853e 0x23de248848691eb 0x129a458c8b10481) (w 0x19d247cc4851006 0x23ee32085270ca6 0xf342c686050c4d 0x207431a48fd800a))) (q (q (w 0x209e41382b8903b 0x1ebc25348ff82c2 0x1fc20246338c66 0x240641081648f5f) (w 0x23d40b0490388a2 0x3ec411816091eb 0x6fc26e84cc9047 0x12441ac872c920b)) (q (w 0x24261678814920f 0x242e0de82fb0595 0xe42486c34d11d1 0x1eec2f4461d8c3a) (w 0x15d22f4c2b9094e 0x1fc0b247bb9002 0x243e20384a89003 0xe1231ac6530c69)))) (q (q (q (w 0x18442f847eb8fd6 0x2446135837e8be3 0x1012489c5f10579 0x115c25343a7874e) (w 0xb2401881cc922b 0x3ec0b04917858e 0x195c34486129233 0xe0c38f46138722)) (q (w 0x1faa48dc16902ea 0x1c7c35086bf04de 0x5a40ba817302de 0x207c22846f38de6) (w 0x13340ef85668fd7 0x6fc266491d89c2 0x185e30b8390923f 0x1582490c3a509a5))) (q (q (w 0x192c254492389b2 0x249e09c8486924b 0x1c7a30dc61b0721 0x9bc350492986ee) (w 0x24ae0ba81730e3e 0xae2320c6530c81 0x37c225492d81f6 0x24c626a854e925f)) (q (w 0xb1a499c4d90a39 0x159249ac2c90062 0x654142493785f2 0x72e0c881ca850b) (w 0x812141c1950505 0x6440e742058326 0x21960ca8864839f 0xf320f9c18b03e5))))))) (q (q (q (q (q (q (w 0x12e429c43cd8712 0x9e60c682788a73 0x6d227fc4b709fd 0x6240d941b58312) (w 0xe861c383a08367 0x135a0c7c18f095d 0x3fc48544af896a 0x20de41b883a89af)) (q (w 0x23b241dc38911f9 0x67c2e948ed8716 0x162e2c580048ba7 0x122c6c58d0009) (w 0x161c00245858b0a 0x162c480048b0f 0x66a2c4c5c90335 0x17340cd45c98b96))) (q (q (w 0x17362e7819a8b97 0xe420cdc5d10335 0x18641c845cf8c2a 0x174633485148723) (w 0x16ca28ac6670a29 0x19b42d445b38d06 0x16d632985b48b53 0x195a2dbc6110b6d)) (q (w 0x1a2430f46118d12 0x145634485148c2b 0x161230cc68b0cb1 0x1a2c2e445858d16) (w 0x173e34585ce8b93 0x172a2c3c67b0b0d 0x19ec30b45cb8cf6 0x167e335859e8c2f)))) (q (q (q (w 0x1732002c66b0009 0x19ac1c845cd8cd6 0x168632485a08723 0x18e230fc6490c59) (w 0x19242c5462d8c92 0x186e324861a8b17 0x16ea2d7c6050b5d 0x18142eb45bb8c0a)) (q (w 0x179e30285e68baf 0x4a2c6c6050b19 0x68400941918322 0x65e0cb80128343) (w 0x4a0c3c1870025 0x65400941938326 0x67e0cf8012832b 0x4a302c7010025))) (q (q (w 0x1b5c00946398e1e 0x194e38980128c93 0x4a32bc7170025 0x2c0d440138d3e) (w 0x3e00781a88017 0x63a008c0110351 0x131a0c7c4b3071a 0x116c30d41a983c6)) (q (w 0x2c0ca44b388ca 0x4e446e44c7801e 0x199e1f685208cb3 0x1142334c63d02c5) (w 0x66a335c553104a 0x1e9c2aa466d8966 0x3e407a858c8cf7 0xd142c7468382ca))))) (q (q (q (q (w 0x1a2e1af83828d13 0x21ea34fc7bb06ed 0x163432e46d78442 0xde43d485548e03) (w 0x148428e824309aa 0x44005885c8e1f 0xb9c4444713801e 0x1ef613987bc8e2f)) (q (w 0x148c27e82430d3d 0x1faa34fc4d90a3a 0x15fa3f5c5c108d2 0x3ec3d248fd869e) (w 0x15bc40684849217 0x12144278450901b 0x24e6211846901da 0x1212335c0f10cd5))) (q (q (w 0x13f4290493b8c7a 0x148249fc575127b 0xd642be49418a0a 0x1fae07687ea9287) (w 0x6424a2c0f108a1 0x9cc3e74947805a 0x19ae16f866a9293 0x240a4a5c52f0a4d)) (q (w 0x253623480ed02d6 0x154a4a7c0ed08a1 0x183c33e8375114a 0x198a4a8c6370c5e) (w 0x84c4a9c4ff0c36 0x255e380818e92ab 0x113c4acc4bf0a4d 0xae4292855292b7)))) (q (q (q (w 0x257e0b588dc92bb 0x16f43d3860711e1 0x9cc29449618b82 0x1b5e36b851c92c7) (w 0x24624b2c12f02c1 0x141428f4967825e 0x25ae297856492d3 0x151a4b6c573059e)) (q (w 0x23ec241496f854e 0x15e44b7857e91f7 0x25c61f184f292df 0x241e24589070afd) (w 0x25ce24f84a10731 0x110446849758afe 0x15cc10984fe91a3 0x198427f42138ade))) (q (q (w 0x25de26a88b68cc3 0x63a4bcc35f0e3d 0x9bc1c1497b8c26 0x25fe0c7852892fb) (w 0x1c7a4c0c4dd0a39 0xc04389498386c6 0xefc1dd851c930b 0x14841e1851e8777)) (q (w 0x261e1a2819a877f 0xde24c4c3790e3d 0x6fc165498b8486 0x263e173819a931b) (w 0x126a158c2b104f1 0xdda4c8c6170c8a 0x264e1a28571041e 0x129a4cac7ed094d)))))) (q (q (q (q (q (w 0x265e1ba87f58fea 0x84e30d86630425 0x6ce2c585d50365 0xa0a4ccc4070a39) (w 0x266e19a83330536 0x1f923ffc7ff02c1 0xde24cec3c1078a 0x504199499f8c0e)) (q (w 0xcca4d1c2031343 0x269e1a589a583f6 0x158a4d4c18f0a4d 0xdd42b982cf0a5e) (w 0x1954326860f106a 0x136434f84070952 0x132c01a81ca8d3f 0xa6414249ab899a))) (q (q (w 0x15924d6c2cd0596 0x140c27949af88ae 0x26ce27183989363 0xe624dac4df0995) (w 0x15224dbc47508e6 0xc2c1c249b9853e 0x248c22388c49377 0xf9c3cd49bd89b2)) (q (w 0x138c462479b8882 0x15242b249bf872a 0x270e0f287129383 0xdda4e2c33d06e9) (w 0xbcc2b149c7867a 0xd5c2bf49c98a7a 0xd4c2be49cb8a12 0x34c14149cd8a7a)))) (q (q (q (w 0x274619789cf8666 0x239e0b780ed11cd 0xf0e1ca83c31189 0x15924e9c2810599) (w 0xcc24eac53f05e6 0x15fa4ebc35104f6 0x252a4ecc50906ce 0x7942b3494b831e)) (q (w 0x276e28084e50a3e 0x9c24eec4d50fc9 0xd9c38949df842a 0x35c08549e186ca) (w 0x278e24589d88217 0x27961e5863b0905 0x1a7a4f3c91d1355 0xbfc2b249e9867a))) (q (q (w 0x27b6182871293d7 0x12942b78407116d 0x22de248864b0d1a 0x147429185051385) (w 0x27be286857a9387 0xe624f8c34b06fd 0xf3c1cc49f38a06 0x188c1c783a093eb)) (q (w 0x16c05f858d1076 0x113c24184850046 0x74c408438f88a2 0x27e629f856493ef) (w 0x7324fdc4b109e5 0xe624fec4e509b2 0xc2c4c449ff8a76 0x18644a54989859e))))) (q (q (q (q (w 0x252e25d85d11246 0x2806211864b0d2e 0xde41a2824d0b1d 0xb3c185871f06ea) (w 0x14d43148565081a 0x84c30e85cf0a5e 0x84e37887210e52 0x280e28282670a41)) (q (w 0x159446a83050e26 0xf74350856f0a5e 0x84e25482130812 0x279a4a2c4631289) (w 0xcc24f3c56705fe 0xe82502c29f054e 0x281e228844f0046 0x25be1cc850712dd))) (q (q (w 0x22da1c7c423071d 0x234423b48b79262 0x22da504c501133a 0x1a5c4ad48b78cfa) (w 0x108c29888b70c5e 0x1a5c30c89a892b7 0x14c44ad88b70ba2 0x12ec4fd45d18846)) (q (w 0xf3c4d846198796 0x1ec63d884a6916f 0xae24adc5cf0c41 0x3ec0b249a98a4a) (w 0x27ee1e589fa9363 0x108c1c786190905 0x23a230cc63b0c5e 0x103c44c430b8616)))) (q (q (q (w 0x267446883989133 0x79429148d18a02 0x238e26e88e29417 0xe3a506c39b08a5) (w 0x129c325862f0c76 0x19a63348484871f 0x1429685e504f1 0x8c25f80fb0a6a)) (q (w 0x113c22884fd0ade 0x18bc34b8619106a 0x4dc09c864b0c9a 0x23e4253838f0266) (w 0x14fc4e140058846 0x136449188c50ace 0x159446a89ec8a6b 0x86c27e856f0a5e))) (q (q (w 0x120c1e584fb09e6 0x192c326863b106a 0x270e1eb883a8bcb 0x120c07c80f5026e) (w 0x16f431d816502c6 0x181c346821293db 0x27b447584828427 0x179425482130c76)) (q (w 0x1afc39485350962 0x115c22f845908c6 0x108c39086f1000a 0x1b64392872d0e46) (w 0x280425885e48427 0x1afc10984070952 0x1c84002845708c6 0x1cb436c87270de2)))))))) (q (q (q (q (q (q (q (w 0x84e39187250846 0x174229ac4d913cd 0x1c9c109872b10da 0x84e39187250e5a) (w 0x5d437989791235 0x1b6439382131256 0x9a413189848427 0x1afc0b4891b0702)) (q (w 0x1c7c0b986a102de 0x186432545d182ea 0x252c4fd45e5894e 0x186631d86970906) (w 0x262445b89ff0ac9 0x136427182430962 0x12a420387e50a42 0x140430c86070c96))) (q (q (w 0x115c23186bf10da 0x1bc439085010bca 0x1c9c39287230846 0x260c2e845e58426) (w 0x84c2f285d182ea 0x1c92109c7270db2 0x1cb439382130922 0x18660e489208bcb)) (q (w 0x1afe0e483a509a1 0x812378c1dd09a1 0x13cc27a86f387a6 0x14044f189070e53) (w 0x24a2475c4b110db 0x19d2483c33706c6 0x90c483491b8c6a 0x137433b851f0c1e)))) (q (q (q (w 0x15fc29789e10a4e 0x21b428088a7095a 0x108c39382130916 0x23ac2f287250e46) (w 0x1c9439382130bca 0x138418685668427 0x21b61d189b48e4b 0x23d2475c1dd0395)) (q (w 0x108c2284907880e 0x17462e886d89243 0x1792494c423089d 0x84e39382130ba2) (w 0x20522e8c4230905 0x108c48145e58a62 0x213c22a492b81da 0x25e6211894b8906))) (q (q (w 0x5924c1c8050649 0x14f42b2498581da 0x15e43cd85609313 0x278607588e0936b) (w 0x278e1cc83ed0a39 0x14724f6c4d90995 0x15e628585790ab2 0x108c4fdc93b1231)) (q (w 0x283e22185489403 0x1d021f2c3e500f9 0xe3a508c49106b2 0x284e3a087350922) (w 0x164e1bc85930c15 0x1cfa50ac42311f1 0x7fc19a4a1785d2 0x12443fb89c69433))))) (q (q (q (q (w 0x286e0f6823c8fef 0x265a50ec5310e7d 0x16324cbc46f05d2 0xdd250fc131026a) (w 0x15ca510c2e30686 0xa4e1a183750526 0x288e12282470b11 0x1f7e19e87df138d)) (q (w 0x289609981370b15 0xb8619c82e106e9 0x91612282470335 0x289e199829b0669) (w 0x28a6008800f0ded 0x1cda515c5310a4d 0x26743a04a2d8922 0x8dc4754a2d945a))) (q (q (w 0x134429188eb805a 0x13ac28e4a2f8e7a 0x132c1e08a2f080a 0x28be39e83bd078a) (w 0x23dc0b183cb0f5d 0x18ec0ff8333025e 0x1954325872f0b8e 0x234c2538337067a)) (q (w 0x90c12f873102ea 0x1d0429186db0e6e 0x28bc289871d0fca 0xef41e28457145a) (w 0x28a21dec7390782 0x88c1838a298016 0xe0c1ad8521070a 0x1b04351873104de)))) (q (q (q (w 0x5a40b7817302ea 0x124436d8735000a 0x115c37a87330e72 0x25c445340058e6e) (w 0x156626c85590962 0x1f9428088d11412 0x2342002c0050e82 0x15fa2acc5010ab2)) (q (w 0x14c4498497186b2 0x2826130823c9263 0x284a516c1ff0665 0x105c3518173114e) (w 0x13ea509c6f50e66 0x146c11e4a2f8962 0x214a422c1ff108a 0x21143978a318272))) (q (q (w 0x1244255864b0c76 0x229c351874102e6 0x101c289871d082e 0xfdc1fe87351426) (w 0x143cd84570886 0x1f6a38ec7390db6 0x1cdc38e8005077a 0xef6298854e800b)) (q (w 0x1ed238ec2550479 0xa6c2be47db8c96 0x129624884a49427 0x17b2419c8330f69) (w 0x98411f45ed81da 0x28d6248856e9467 0x179251bc1bb0999 0x140c2904a39867a)))))) (q (q (q (q (q (w 0x129c40184829477 0x1224427844e9007 0x11ec1ca847c909f 0x9a4183838488f7) (w 0xd6c180838088fb 0x1a2e131868a947b 0x57251fc35b0701 0x73a065c1590196)) (q (w 0x6ec11d4a4183c6 0xccc069832e9487 0x291e32584a6948b 0x2482524c4d909a1) (w 0x14a2525c64b0c5e 0xa7c1414a4d84ea 0x149c44082ba949f 0x15842b3852f059e))) (q (q (w 0x13540d5859a94a3 0xde22cdc4cb09a6 0x3440ca4a539032 0x295e3d3855094ab) (w 0xb2a4cdc1fd1335 0x6441204a59838a 0xb5c5294a5b8326 0x92420b86ac94a7)) (q (w 0x297e13a82b694bb 0x298612484170d5d 0xb22531c3c509a1 0x9d42954a65850a) (w 0x13de25884f694cf 0xada534c26513e1 0x271a535c6070bb6 0x22142b84a6d8492)))) (q (q (q (w 0x29be26c84cc910b 0x2042531c3a314c5 0x14442bf4a71868a 0x29ce141832e8a23) (w 0x148a435c86b13e5 0xa6c14246d78dae 0x29d6271851c93e7 0x1a9a53bc0fb08a1)) (q (w 0x29e63ad86df02e6 0x238253dc50509e9 0x9440054a7d81f6 0x2c37d4a7f84ae) (w 0x64411d46fb801e 0x2a06007800b0326 0x8f411d8065128d 0x1bee00886fa928f))) (q (q (w 0x251a541c2830659 0x445404a85948a 0x2a1654283329503 0x1922543ca8103ea) (w 0x2a26008800b001e 0x2a2e2bd84470a8d 0x12c427a4a8d8afe 0x22164428550951f)) (q (w 0x2c00780110dfd 0x70c07f82cc9523 0x1ec63d885529527 0x2a5619a82170661) (w 0x77c14c82bf0621 0x2a661d28036952f 0x8ea54dc2a1065d 0x272a54ec1e503be))))) (q (q (q (q (w 0x2a2e1ab85091516 0x274254fc39b09a5 0x3741414aa186ae 0x22e42a34aa381b2) (w 0x22e60fb82408a8f 0x7dc552c50909e9 0x7d44578332954f 0x2a6e14c8a9a9553)) (q (w 0x214a2a3c5470a89 0x70c4d64aab909a 0x2abe280851e955b 0x1ada558c4910e81) (w 0x18cc4904ab38a62 0x2ad61a483808c67 0x1f255bc1ff1535 0x2ae60a9815707de))) (q (q (w 0xe1255dc1ff09f5 0x18bc3404abd8612 0xd2455b83808d03 0x29ae5358372956f) (w 0x29540158031047d 0x2b0616582c7157f 0x70c37585130db1 0x7dc53d46d98392)) (q (w 0x23cc03583309587 0x8ea562c29f054e 0x1922563c21b0442 0x2a22564c08d0122) (w 0xac2565c26704da 0x22b2144c2890182 0x136428f42b18a02 0x104c1b38974959b)))) (q (q (q (w 0xd4c2bd4acf8a1a 0x2b4e280853d15a3 0x25c256ac4e51415 0xbf42b349718a02) (w 0x2b66280857a95af 0x2b6e29e85690542 0x2b6c2718973114d 0x2b6e4ed8a890a7a)) (q (w 0x1e6c3f245598ab2 0x12aa56ec55915b6 0xcdc373817b1026 0xf04203845712ea) (w 0x9ac28d869b0dbe 0x2abc3f282431596 0x15662ac8adb1512 0x1564409c53d114d))) (q (q (w 0x1364375455995ba 0x2b7624886e495b7 0x13842664adf894e 0x19ae234866a95c3) (w 0x2b8e28184db0731 0x1482572c48b0afd 0x1b40a14ae7959e 0x11842b386ec80db)) (q (w 0xbe44f84ae988ae 0x1cfc23486c095d7 0x2bbe17c856695db 0x2bc623084690d99) (w 0x2bc436884630f15 0x1dcc23786c895e7 0x2bde17a838495eb 0x2bd43bc4af984ae))))))) (q (q (q (q (q (q (w 0xa7c1634af395e6 0x1fce3f9857095f7 0xa1257ec0670475 0x2bfe16582c701a2) (w 0x88c11d81c510c5 0x2a22580c1a3042e 0x1a2581c35f06b6 0x2bf411f40698402)) (q (w 0x2c161f8807c95fb 0x55c0ae857f00be 0x9ac1328a88960f 0xc241818a889613) (w 0x158c221886a9617 0x246c296486b8ace 0x8fa48dc4231242 0x2bca586c1e703c6))) (q (q (w 0x129a587c4570ace 0x7f452a4b119062 0x189a589c3310666 0x5ec37345d78bae) (w 0xe620bdc7d50d36 0x37409646278a7e 0x28523eac9b7060a 0xe5c23c4b1588ae)) (q (w 0x18c1f24b178726 0xf960bd8a7880c7 0x11f251ec17f1479 0x2bc457a41838306) (w 0x131e00884c688fb 0x1c7253ac41314e9 0x69c5454a7983ee 0x239e23188e69517)))) (q (q (q (w 0x412312c3890c49 0x266a081c1030012 0x5e44cb4105801a 0x1a063408928932f) (w 0xdfa4cdcb0d1501 0xdfa578c2ef06ba 0x2c665408af585de 0x2c6e17a82ef0e25)) (q (w 0x73245ec7a71179 0x218a58ec2850012 0x27ca431c1c5036e 0x27ce16582c701a2) (w 0x13ca58fc1bf15fd 0x77457f46f38de6 0x158a591c1a51643 0x2543244b25854e))) (q (q (w 0xa7c1644b27812e 0x2c0c1c04b298ac6 0x2cb60088a5a9657 0x94412b8a7f001e) (w 0x3c008865694ff 0x24843b94b2f8016 0x13f427b4b318efa 0x2cce298877a89ef)) (q (w 0x2a1259ac2b10ec5 0x14345734b3783fe 0x2ce60fb823a95cf 0x352027c3c7009d) (w 0xd245404b3b883a 0x9945754b3d8696 0x2cfe067833095d7 0x22ca5a0c50111f9))))) (q (q (q (q (w 0x13b428f48b384d6 0x295e2978a569687 0x2d16286854713dd 0x203a5a3c21b065d) (w 0x3c00886570a62 0x440cb4b498016 0x131a5a5c00b001e 0x440c84b4d84f6)) (q (w 0x2d4612889f0969f 0xdfa300c5cd0c01 0x3b44904b5384ae 0x2d5e221854296ab) (w 0x19225acc3d309f5 0x12c25adc8690f8a 0xd545a64b5d90b2 0x9025afc3350666))) (q (q (w 0x115c577408f811e 0x6f45a682c896c3 0x7142584b638062 0x2d9e297857a96cb) (w 0x2482450c6971141 0x2a6c4e84b6988d2 0xb401582ca96d7 0x2dbe13d854896db)) (q (w 0x2d325b8c1c30481 0x70c5b682c7161a 0x2dd60e282c696e7 0xb2416581bf1699) (w 0x158c507856696ef 0x2dee18484e116f3 0x14a25bec3090ac5 0x2a745a547f38fe6)))) (q (q (q (w 0xc0c5a54b7f9536 0xcc25bec56316fa 0x1a3c1bb4b8186a6 0x3c00886bc8d1f) (w 0x11644084b838016 0xf8410881db076e 0xddc1bc87b50952 0x181c325809f0142)) (q (w 0x2862e185bd0b52 0x76e17d81b70595 0x64a1dbc1f51489 0xb1a5c2c0110016) (w 0x13644d54b8784fa 0x2c0c9889e9713 0x2d2c5c5c011001e 0x244456c853d171b))) (q (q (w 0x24461b1837f04ca 0x194a5c7c34f065d 0xd3c2bd4b918a26 0xc0c0058b909727) (w 0xc2400789110612 0xc2400889110606 0x8945c489110606 0xc0c1848b4b05f2)) (q (w 0x97c5404b919222 0xc0c5c88713172b 0x27ba5c8c9110612 0x994488851f0ab6) (w 0x27be2808b9106c2 0x2e4636489e10e69 0x2e5e07d80eb0d91 0x1b3a5ccc5130eed)))))) (q (q (q (q (q (w 0x144c3c04b9b8a26 0x2e7e2898794973b 0x3c008800b0e19 0x55c02f807c9743) (w 0x3b43a3405f82ba 0x1cd25d1c6c30dba 0x2e5e5cb86c101da 0x2e960b5816f0d5d)) (q (w 0xdda5d3c4170a45 0x1d6c35783e50492 0x2eae07d82ba9753 0xdd2552c1fb1549) (w 0xb2a5d6c2d702da 0x25cc4b74baf96c6 0x1ce442b827092df 0x22d41dd82750836))) (q (q (w 0x25cc29484db077e 0x227c15884ad0962 0x1d2c0d381a50a02 0xa9c14f852f065e) (w 0xf4c26284f28777 0x140444c82050a3a 0xb1c0d385410776 0xa940d2829f122e)) (q (w 0x131428e43bb8cea 0x7b427e841709ea 0xcf419285711752 0x1df409c83bb0f1a) (w 0xb1c393852f0dce 0xa940d2829f122e 0x1d6c34985fd0c1a 0x2cfc0c843bb8e96)))) (q (q (q (w 0xb2401882a7158a 0x215e14f82a5058e 0x2d8459843bb8776 0xf643124b6189b2) (w 0x119422d84850912 0x1dcc3c38b310846 0x7c45b0878b0efa 0x9bc35780850466)) (q (w 0x16fc2e0884d103e 0x1b9c3be81390f42 0xe041bf81690486 0x1c9c15385dd0776) (w 0xb1c0d581a5122e 0xa9414f82c901c6 0x214a1ddc8570e96 0x1c34039815d0916))) (q (q (w 0x1d6c0b686cd01fa 0x5a404283810d5e 0x1df409c87a102ce 0xaa415386e70ee6) (w 0xb1c164803101c6 0x165c320829f054a 0x1c9c42b874b0776 0x140445a896e8777)) (q (w 0x1c9c28987891132 0x1c022eec53d0a82 0x224043818f04ee 0x59c293852b0a26) (w 0x190c31f85c70ce6 0x1f545ab812c8e03 0x5744148079004e 0xa9c0b483e502ae))))) (q (q (q (q (w 0x9e08182a50552 0x63c1d6c3ad0c25 0x207c2938b3108aa 0x16fc2e085130ce2) (w 0x124c24a802702c2 0x1da438084850916 0x38c39c870b0f0e 0x1df43b984230f1a)) (q (w 0x21ba013c52f0dce 0x1df4373812f0272 0xc9411682ba8c27 0x16fc2e088070ff6) (w 0x54c03c84a290df 0x9c393496f82ae 0xa9c30985dd0776 0xa9c08188e9053e))) (q (q (w 0xeb2013c3bb054a 0x2cc422a818f086e 0x19c440f83d90a4e 0x170438084850912) (w 0x3ec48c84230b7e 0x184c28987730efa 0x14bc38587870ed2 0xeec39c8727053e)) (q (w 0xa9c152838102d2 0x201c44d43ad8dce 0x24cc28189b68bbb 0x136444c85671137) (w 0xb5c2e286cd0a7e 0x1d6c1dd8739054a 0x1c9c2898789075a 0x19d431a8b3096af)))) (q (q (q (w 0x12b42b3852708ae 0x1dcc2118b8909b2 0x2143d24b618efa 0x5f43578bb18492) (w 0x1b3409381691767 0x1e2c2a1866b0886 0x121424582b116c2 0x1c2c3b484230e02)) (q (w 0xa94154852f034a 0x1d6c01383bb0e72 0x184c2898789075a 0x1dcc373829f054e) (w 0x9e5ab87270efa 0x1ce401380fb0ee5 0x299a013c6e70776 0x22643f242a98846))) (q (q (w 0x11fc2b943ad8a86 0x19c441a83230a56 0x14bc4d743bb900e 0x1f622a1c573094e) (w 0x9741c146138f76 0xcbc15f823a8e03 0x299e13183828f77 0x121a439c1a710e5)) (q (w 0x6c44449839306 0x43c229855503b2 0x16dc31787a706f2 0x1954325864f0c1e) (w 0x2d5e4cb84a70676 0x43425585b30c9d 0x16ac24d80d707b6 0x4e450f85810c8e))))))))) (q (q (q (q (q (q (q (q (w 0x16c224dc1350262 0x7c08781650b7a 0x114c218849b0036 0x122c3c2895108a2) (w 0x1d9c38380ed16ae 0x4c409a81390efe 0x126e0b68a3902da 0x182c14b85b30219)) (q (w 0x126c19c82e1102a 0x4e43b8877d01da 0xa5e084847d02da 0x584071881b0599) (w 0x181c0ef85bd0bea 0xa1c19c82e10632 0xdac084831302da 0xecc06b81108627))) (q (q (w 0x16342c0861d0b56 0x58c19284ab00ae 0x16f42fa85b30ca2 0x182c306848f091a) (w 0x5b41ba89970c0e 0x2042088c0e901ca 0x155c18c83b103a2 0x12342be852f054a)) (q (w 0x129c255848b091e 0x182c30687a70ca2 0x126e1b5854b059e 0xb3c24588bb0af9) (w 0x168c126808a8aaf 0x16042c285891446 0x249c07280e900b2 0x171c31d816102c6)))) (q (q (q (w 0x5b425386550c96 0x160404387228b0b 0x3a403f8589047e 0x58c0e881df01ca) (w 0xa942e3831902c2 0x122c2ab857d0d0e 0x126c1bc82430b0a 0xcdc19e833b0ef6)) (q (w 0x4241b5854b059e 0x1c0c3ba876502da 0xdd4088879e81d3 0x1c0c3b9877101d2) (w 0x11f40b687650eea 0xb3c14b83130212 0x102447a40e98a96 0x17341c8803f0e16))) (q (q (w 0xcec06b85ad0b3e 0xee400d80bd0716 0xde425a81d9087a 0x434228845306ea) (w 0x181c2aa8553021e 0x16f43d385b3103e 0x3a407688dd0b82 0xb3c23e82970626)) (q (w 0xfe0b681090a96 0x58a05ec1b9047d 0x44609c80e9810a 0x186a0dcc0850dc5) (w 0xd0c3444297892e 0x15543d483728627 0x94c12c87048937 0x126424b861c84b3))))) (q (q (q (q (w 0x161624887708aaf 0xb2a14bc499052d 0x168e0e4859f81fe 0x163a2e6c27f0661) (w 0x1fc2169c2dd05a6 0x4fc1984647827e 0xd5c1a987048d13 0x1ea65998a4c8f3f)) (q (w 0x221240ac0ff024d 0x8f21b7c36f06e2 0x258c1974371812a 0x2543f8481b8d2e) (w 0x14a443a83209177 0x258e107895290eb 0x15d421783d7075e 0x1a3424284a9094e))) (q (q (w 0x17f42fa86410ca2 0x4e43ef83251306 0x260e0ba833d0922 0x158a4cbc1350b01) (w 0x101c51d4a4d89b2 0x159422b89b70f6a 0x1f8c1bb882d0486 0x1b242fe865102ea)) (q (w 0xc842fa8607175a 0x28ee39a8757067a 0x19820ddc1bb15c1 0x15cc10784990b96) (w 0x28ec1bb852f0ae2 0xb5416886070d1a 0xc843f185f5059e 0x1c0c3ba817504ea)))) (q (q (q (w 0x7b43ab833d0e6a 0x1c12330c6e30ee6 0x1d1a3f1c25b04aa 0x4e447b46618cc2) (w 0x13e251dc3cb0ee2 0x1c12570c503079e 0x28ec3b94b578a0a 0x4e419185fd0c82)) (q (w 0xcf425884fb0ee2 0x287c32e4b6184ea 0xc8c3d48021031e 0x17d434b87d70f72) (w 0x15ac38187650bb6 0x254a010c275067a 0x83c21b83b507be 0x154c2a888770ae2))) (q (q (w 0x181c33e868d0fb2 0x1de44168b330042 0xcf42b587750eca 0x1a7a010c7350eae) (w 0x1dcc19e81750b0a 0x1d5c5b084bb0042 0x1d1c33086e30e6a 0x10de1af8704876b)) (q (w 0x23a41c1830114fd 0x1f445cb807f02fe 0x1fc50d46618f42 0x1c123ecc163064a) (w 0xe0c1c2835f060e 0x29fe03f823e9437 0x286e0bf8a3d1435 0x2d862e385990fb1)))))) (q (q (q (q (q (w 0x3cc07b80591385 0x1e843e888f70952 0x17f42cb86410ca2 0x2ed624881390646) (w 0xf5c21083af0c49 0x121425384a900ba 0x2134325832711ee 0x19842df85bd100e)) (q (w 0x1dd42488bb5066e 0x4e439a82750e06 0x1eca330c7470ee6 0x1dc25dbcaf305be) (w 0x94438246618cc2 0x286e50d8a3d04ae 0x10da330c6610dc5 0x19841da443786b6))) (q (q (w 0x5bc50d86c88cc3 0xc9440481669773 0x5ac51e86c89013 0x97412886ab0e0a) (w 0x16443dc4bbb84ae 0x286c21b8b97153a 0xcdc3a3873504ea 0x2eec1c282cf0706)) (q (w 0xed433081690dc6 0x164607b8580876b 0x19861b283670e09 0x1f662de85f50fb1) (w 0x25ca5ddc4dd155d 0x2efe2bf8bbd877e 0x14045df4bc18a1a 0x29060168a40977f)))) (q (q (q (w 0x15425e1c04b0165 0x1c125e2c67d03b2 0x2f1e12a825b0562 0x1dea219c4330a71) (w 0x4e43b84539978e 0x139428f47d98fb2 0x229c5df86610aee 0x1f643038375105a)) (q (w 0x1d5c1da877b0e8e 0xed4280877a8aef 0xcdc1da877b0afe 0x26dc2b345778aee) (w 0xc3428584e50fb3 0xed429c8576978f 0x9d43a345398dc6 0xf5c44345778e6a))) (q (q (w 0x3dc02c8bc9885e 0x121425384a901e6 0x19443d087d1124e 0xc8c2fe85970c82) (w 0x1dc41d487730272 0x1c0c3ba876512e6 0x2f2e39a848b0dc6 0x3cc07b80571791)) (q (w 0x249c24284a70952 0x19440b08163064e 0x18342de85f50c76 0x249a5e4c1390c0e) (w 0x15c02c8327100a 0x58c07980f70b02 0x11c202bc13902c2 0x192c24284a70842))))) (q (q (q (q (w 0x15c2df85bd109a 0xb542c4819b0c5a 0x1c0c3ba876505b2 0x4e41d481090e6a) (w 0x106c5e140598eae 0x162412686ab02fa 0x1d940b1805700fe 0x90c09c87030eea)) (q (w 0x18a4126840c80af 0xf5c30d85cf0336 0x121425384a9085e 0x16f4426864b124e) (w 0x1641bc80570b7e 0xea43b981391792 0xcec19c89730ee2 0x1c0c3ba87651796))) (q (q (w 0x122c37187570e6a 0xcec21789f680af 0xf5c24282b5094e 0x192c5d682e106f2) (w 0x2f243ff884d0ff6 0x1a442df85c10b7a 0xea43b981390f42 0x1dd43b289730ee2)) (q (w 0x2e5c16b848b0e06 0x15dc29c80570d92 0xed43bd87350e8e 0x1dca02bc6e30eae) (w 0x1d5c371805702ea 0x16629788a680af 0x1c1215ac501077d 0x97c02b43a9861a)))) (q (q (q (w 0x10be152857c8843 0x10bc38281e9155d 0xd8c50d837f062e 0xc5e02b83b50ef6) (w 0xc5a217c90f0a41 0x142438243178842 0x1dec1b1805688e3 0x1e843b84539876a)) (q (w 0x2bcc25386550b8e 0x15de3b9848b172e 0xc0418384711519 0x2ee429c837f0aee) (w 0x15c1da877b0e8e 0x1b8c3b983170842 0xed43bd805713de 0x86289802080af))) (q (q (w 0x144c3bb858513d1 0x13f42038932862f 0x14bc22b85710f6a 0x1ddc42a8a4d0ace) (w 0x14bc22b8922876b 0x21544358acc8843 0xc5c01044718eee 0x1d5c391877302ea)) (q (w 0x15c3a386e30ef6 0xc5e26a8ba68043 0x26dc28184191265 0x14e625d88550ace) (w 0x9d42bbc849056d 0x9d447046298e6a 0x20163d3888a8c5b 0xc8425685f9099a))))))) (q (q (q (q (q (q (w 0x1cd4599827510ea 0x1c8c28987770e8e 0x12ba424c77900ae 0x6ac42444af88da) (w 0x1dc2314c7470c52 0x9d452f85eb0776 0x8b43bc877b1666 0x1c8c3a387350c52)) (q (w 0x3cc2c543bb80ae 0x8cc15e80870112 0x17e432d85950ff6 0x21d4190818f0bf6) (w 0x1c0c3b28b3304ea 0x1c8c28987470e6a 0x1ea22fdc77900ae 0x287c339865d031e))) (q (q (w 0xacc19088090bf2 0x17ec0d78231055e 0x144c3a387030eca 0x1b8c1dd80570e46) (w 0x15ca2fdc7350ef2 0x1a5c27f868d0932 0x2ccc3d482750fe6 0xb4c32e8665031e)) (q (w 0x1dd41dd85fb03de 0x1dcc3a387350e06 0x15c39185130ef6 0x21431641ef8ef2) (w 0x1b245cb86ab05be 0x1cd40b4817f0302 0x176411943bb8ef2 0x154c25785508bb3)))) (q (q (q (w 0x63c3d486970cfa 0x1dd42c7865d0cbe 0xcfc1a085130e06 0xc5a257cb330ef6) (w 0x19f4355855104de 0xadc2ec85db010a 0x2ccc13a84af035a 0x1b8c01087350e8e)) (q (w 0x1de402b87230ee6 0xacc0b241ad83de 0x19dc2ef85c70466 0x1aac04281730f52) (w 0xdf432e826f031e 0x1dd40d682cf05a6 0x144c3b987350e06 0xeec1a083370ef2))) (q (q (w 0x84371877b03de 0x6b63a380570e46 0x1ea407980f712ad 0x17ac2cb867102ce) (w 0xace38187650bde 0x3cc07b82dd1111 0xc7415982bd14be 0x8bc11681f1063e)) (q (w 0x7bc1a0833f035a 0x1d1c38187750eca 0x144c371877b0e6a 0x6b63bc80570e46) (w 0x15dc2ed8bc5095d 0x2ccc114822714be 0xeec1c241ef84ea 0x6b412181ef059e))))) (q (q (q (q (w 0x843a387350ef2 0x15c39187730dc6 0x7be1378ba6835b 0x1dec3818bb50ee1) (w 0x1aac0b9873504ea 0x1c8c289885503de 0x1974297897e8567 0x16fc2c78a4d0ce2)) (q (w 0x2e443ee82db059e 0xd0419f830b0d92 0x5cc3918085066e 0x9d43b981ef0d56) (w 0x1c0c3bd87350eee 0x6b442a82b30eea 0x15c39187470a26 0x863b986e30042))) (q (q (w 0x265a0d6c855174d 0x3cc2c841318262 0xade13289408567 0x15ca169c3030701) (w 0x18440c742db8922 0x144c39142dd8b12 0x89c2bb430b80ae 0x1d1c13a831794d6)) (q (w 0xc7e02b87230e6a 0x8a411687e106e5 0x1d1c18f8275067f 0x20b402b87230e6a) (w 0x14ec44c431f8eae 0x140449989b50683 0x14b21bec77710aa 0x19e40c785290866)))) (q (q (q (w 0xb442c4858f0c22 0xdf401043bb85aa 0xeb2185c30b063e 0x15ec24f897309b6) (w 0x1ddc18fc5010afe 0x1c8c219c513075b 0xc2c19b802100ae 0xdf6289837c8617)) (q (w 0x8402b87230616 0x841b1831e8617 0x1c8c28987770616 0xc2c01089ef00ae) (w 0x224043858a8043 0xc2e280852080af 0x2d82257cb970dc5 0x21dc34786950486))) (q (q (w 0x5d419e84910272 0x164627e87f28aef 0x1d1c3b985770ee1 0x89c34745778ef2) (w 0x5d419e84911306 0x1d942bb87230ee2 0x1de43a387730eea 0x1c122bbc77b0dc6)) (q (w 0x13e22ecc2f305fa 0x88427c45eb83ee 0x143c4d945fb842a 0x1efc308c5210a46) (w 0x15d427e842e8c53 0x182430688350ca2 0x9b41338704885f 0x20c060883a8c5b)))))) (q (q (q (q (q (w 0x15d419183dd00ba 0x260c3e887a1124e 0x1dc424881390fee 0x16f42fa863b106a) (w 0xddc35586070c12 0x1dd43b2824304c2 0x1dec19e87730e06 0x161421740c18e8e)) (q (w 0x15d2217c33d0ee6 0x190c34a8a3b09ee 0x4e44c18b6103da 0x1dd43b287710922) (w 0x11c425d833d0ee6 0x3042178375059e 0x15dc3a3877b067a 0x2c2060c6e30e46))) (q (q (w 0x2bf455f442f80ee 0x13de0e28a59058e 0x564258848b13d1 0x2140b1812f14f6) (w 0x87410f86ab030a 0xbfc2ec8267042a 0x1b8c06085770042 0x90c1bb86070b7a)) (q (w 0x1dcc3a3877b067a 0x144c1da421f8eae 0x183441a8651043e 0x1dcc12183770c12) (w 0x15dc3a3877b067a 0x87e37187570182 0x17642828acd1731 0x11c21dac5770042)))) (q (q (q (w 0x15dc10f83b50a26 0x1b8a060c7570182 0x1d5c060821f82ea 0x95458040c18ee6) (w 0xbc417d8705168a 0xed401f86c8876b 0x1b8c3bc80210e8e 0x1e844a48322807f)) (q (w 0xddc30385bd0bea 0x1a456043b58272 0xed43b8406990c6 0x227a238c0210e8e) (w 0x2dd416384b1046a 0x11c419b857b053e 0x90c12a825b0e0a 0xfc010850100d2))) (q (q (w 0xa842bd403f8dc6 0x263c1bc4471854a 0x197657e8ac08aef 0x1d5a32fc4b1113d) (w 0x25ca01fc0c1007e 0x1f8c4e482b109c6 0x19844ba46658042 0x199455783bf09ca)) (q (w 0xfe060803f0a02 0x1c8a330c0fd0fe1 0x8745a2403f807e 0x11c40f286658e0a) (w 0x122c45346798a02 0x19442a884a90a5e 0xdd4305860d0f4e 0x101c26a8975066e))))) (q (q (q (q (w 0x19e41858aaf077e 0x19e616787790a02 0x1dca347c1e9123d 0x1bcc44f46798cf2) (w 0x140411281a70962 0x2d12379c03f0182 0x13cc0378205042e 0x89437984b1113e)) (q (w 0x1be0608501007e 0x25cc379c41b1169 0xac45de850104e2 0xfc11281a5034e) (w 0x2c823d4c0c10a02 0x199633280210cf2 0x85c44f84c515fd 0x2eec1df870512ea))) (q (q (w 0x1bc3d48665155e 0x30433c80210a02 0x30401f837d0eae 0x1be3798974807f) (w 0xbfc26f84750acd 0x1dcc10f803e8183 0x6dc57f403f8eae 0xa6c15082c6877f)) (q (w 0x19e60d686aa8ccb 0xda23d4c37d0e45 0x236c08847e181ba 0x21ac28f47f38922) (w 0x10dc53387048fef 0x8401f82ef05ea 0xe1413484369013 0x202601f88090702)))) (q (q (q (w 0xbe426c825f122d 0x218e16c83749093 0x2482435c24911a5 0x1d64398887581f6) (w 0x222e325862f0dbe 0x1e64487c4910f05 0xcc419b85e4923f 0x25060148128924f)) (q (w 0x129c3268835127d 0x9fc0e88a28927f 0xd1419883b70336 0x3e42c5893f066e) (w 0x58c0b280b7026e 0x1ccc39b86db0dee 0x28842e3873b0dea 0x24fe25386550c1e))) (q (q (w 0xb641ba8337166d 0x217c03f893f12af 0x1954307809707fa 0x26c4398493f894e) (w 0x19542e3893f0dbe 0x225249fc07f094e 0x26c453e85bd04e6 0x1cdc372889585b2)) (q (w 0x1fc49f84910eb2 0x1d0444a86ee927f 0x225603f893f0ec6 0x16f4325890f094d) (w 0x1e6439f86ed1362 0x24fe24888da921f 0x202c37b897f9362 0x4fc04b8b27101e)))))))) (q (q (q (q (q (q (q (w 0xc6c48788950282 0x2c140ad489580fe 0x13f42ba8337076e 0x124432b80d90a42) (w 0x1e0c42f83fd012e 0xb54125819a876f 0x263e1ba837705a2 0xd0c2c7824d0141)) (q (w 0x155c14b898f068a 0x16f432586070952 0x4fc32b49979362 0x20d442f8097076e) (w 0x1e6437689b10b7e 0x1fc44a84611062 0xe3a1dbc1691146 0x26ce24888958a26))) (q (q (w 0x26d637a87330e6e 0x16f432889b115bd 0x22724e4c6070c1a 0x25fc3ac489d8492) (w 0x25fe4e4889d0dbe 0x26d636d8085136a 0x1b7c24887f51139 0x1fd64bf80850dca)) (q (w 0x214485497f936a 0x1bbc485c24905b2 0x25fe4bf87630e82 0x25fc3768085121d) (w 0xb4416a8a7092ff 0x265c3d287e90812 0x92404289b581f6 0x1c543b087990dda)))) (q (q (q (w 0x1164418876d0f22 0x84c4bf846108be 0x14aa1dbc169076e 0x9cc50e89e98846) (w 0x192c19b86970662 0x90c24884a711a6 0x20444449f78e6e 0x171c1bc816305ce)) (q (w 0xd141a184250c1e 0x129c46988f90caa 0x1bdc39b80150922 0x27dc0978141027e) (w 0x1bd439987310db6 0x4f2212c2430e76 0x246453b85bb018a 0x1d9c372861d0102))) (q (q (w 0x10e424c84910816 0x154c25384ab096a 0x18bc3d386510aaa 0x182c30689c90b7a) (w 0x10e616c83790c0e 0x1d64248888b094d 0x90c18d84250872 0x129c23f8784884b)) (q (w 0x18bc328891914ee 0xde4303860d0b7a 0x1d8c3a086ef05b2 0x4cc07c88888873) (w 0x58c0b282e7026e 0xd0c30785c706f2 0x129c4358655068a 0x10e22ddc0850922))))) (q (q (q (q (w 0x66a212c243084a 0x246416a886b944a 0x183c2e383791117 0x234c32a83450686) (w 0x20c3c18491094e 0x1e6439f86ed121e 0x1db43c887150ec2 0x21aa212c243084a)) (q (w 0x246414982d5068a 0x171c41a837906ee 0x272632a864d0c1e 0x23b42c6813313f5) (w 0x272425484090c3a 0x20c3c1849113ef 0x1e6437689b50102 0x1db43c887150ec2))) (q (q (w 0x118422f84591062 0x5a41db8243084a 0x2d7c0fa8b4c876f 0x4bc07182c903b6) (w 0x2dca4fdc16302ca 0x148429181c3158e 0x12ac24884070e12 0x27ec2de864b094e)) (q (w 0x8ca4fdc86910be 0xb2c0f68a1b8356 0xcdc09780e30666 0x171c1bb816302ca) (w 0x148a50ec60f0bbe 0x1a1c25584071262 0x84c1248a1d0caa 0x217c5ad493193f6)))) (q (q (q (w 0x225644a82129477 0x1b8437284911476 0x228c1094a3b8daa 0x28ec498807f010a) (w 0x1bf44fd88949263 0x22563ac84910eaa 0x217c11f81c30dfd 0x225403f80850e3e)) (q (w 0x225649886df10d2 0x27ec10982491439 0x8fc0e186569263 0x1fc042872b10be) (w 0x124425386551262 0x1d8437688690f06 0x70c32e472b912a 0x2bf40db8b5e912b))) (q (q (w 0x203c498c1fd0282 0x12fc29649fb912a 0x24844948289140e 0x20e430a85e30846) (w 0x13543c28555091a 0x101c20583db0a46 0x19dc34384a70956 0x92450e86370caa)) (q (w 0x1bbc4fd8213010a 0x1dbc3c987630f32 0xa26434831b0e56 0xb1c405823516bd) (w 0x95412d8b4d1526 0x178e18d84a70922 0x2482395c1fd1341 0x8d44d0c2cb01c6)))))) (q (q (q (q (q (w 0x4bc42949fb8666 0x1c2424889fb140f 0x27ee3e288690e56 0x7f407188010481) (w 0x1b7c37f81dd03b6 0xd4410e83771522 0x18bc31d89fb066e 0x1954325860f0b8e)) (q (w 0x1f1412188690bc6 0x38c03f87e88bc7 0xcdc0ee81db0482 0x7f40a0872b16be) (w 0x203c3b186ef1003 0x90c43487c50bc6 0x8541108a8e8bc7 0x135c16582710392))) (q (q (w 0xb9c4c349fb81fe 0xde41bb8a21130f 0x14434185bd0c0e 0x155c14b89fb0e12) (w 0x1dfc3b387070f06 0xa5e248824310d2 0x28ee138821516bd 0x129c255840b052d)) (q (w 0x90c0428a1d0caa 0x26cc3724a5f8426 0x297c535c6e10daa 0x297e14485e30426) (w 0x50451d81dd1341 0x18dc3c289fb101e 0x297c3778085143a 0x178c109824310d2)))) (q (q (q (w 0x26cc3ac49a18512 0x26843b187550dfa 0xa2614485e30426 0x6dc0fe814116bd) (w 0x178e44a865d0cae 0x120c242805b0c49 0x124425484090846 0x1e4422c845f0f06)) (q (w 0x268632a864308c2 0x84c1248085143a 0x178e23086ed0bc6 0x21a43e288010cad) (w 0x281c51d49fb8486 0xa4c1764a5f89ae 0x16f40e8860706f2 0x1440a086831476))) (q (q (w 0x18742f98a5f0cae 0xa5c25484090b9e 0x21a415681090f06 0x190c38a87910eda) (w 0x90c50e86950caa 0x1d844fd8213010a 0x1e6437682978bc6 0x118422f84590ec2)) (q (w 0x5a41db88690512 0xdd42b684a685db 0x181c32585e38aa6 0x17ce2e085bd0f4e) (w 0x1944303867d0bc5 0x249a2f1c5ef0bb6 0x246415c812f04e6 0x17cc2f1869b01f6))))) (q (q (q (q (w 0x1adc0b486a305b2 0x4a341c4610d4e 0x1ab244ac8951262 0x24c634e86a91366) (w 0x225644a89b38d42 0x21a43e288010025 0x1a6c44a89b30486 0x200643486a702d2)) (q (w 0x1adc35a84610d06 0xa4c0cd42ed85da 0x93441a86070c36 0x16fc2de84090496) (w 0x12444d88997136a 0x1e443b68783112b 0x1a0c35a49978e2a 0x64a1dbc3b70d07))) (q (q (w 0x274c11d823f012e 0xafc493485f90be 0x164a42fc2cf10be 0x2a1a2c9c2cf0486) (w 0x5a42c9885f028e 0x135420386d68b27 0x1e9c32885550956 0x9241bc860b0c1a)) (q (w 0xb3c0b485930426 0x7d41aa87ba8b27 0x64416646d79502 0x2d34008800b001e) (w 0x1b5e12a86d690bf 0x13542038a3b0a45 0x58c2aa84ab025e 0x18342de87a70ca2)))) (q (q (q (w 0x2141bc86070c16 0x217c36b82130492 0x5a423085930dde 0x25c1204593859e) (w 0x7d42e981c30daf 0x8640ad45d386aa 0x4bc4e9cb5f1367 0xde430385bd02c6)) (q (w 0x174c1098249010a 0x164c3768b2f06aa 0x274a4fdc2cf02d2 0x24fc3ac49d386aa) (w 0x2144e9812f02c6 0x2a4423085d30426 0x27ec36f87630ec2 0xbec08d811702d2))) (q (q (w 0x27ee17683b705e2 0x118449885d30d41 0x27ec35b86b510be 0x45c1db82fb05e2) (w 0x2e9a176c16905da 0x6ac3e143b789ba 0x1e9c30388ee8d43 0x23d42e085bd080e)) (q (w 0x16e409e48ef82c2 0xf742ba49fb8b0e 0x91616882450c36 0x1fc164832b0479) (w 0x4bc0b0816301c6 0x297e0fd8b4c9477 0x29c6111821b0665 0xbb216ec4bd05b9))))))) (q (q (q (q (q (q (w 0x93444442ed82fa 0xde451080c5068a 0x181c48c8a7706ea 0x20404185970c6a) (w 0xae453e85ef0bb6 0x1c2c3c3892704e6 0x12f637380fb0ed2 0x1e2c198833710f1)) (q (w 0x21ac3be48798f1a 0xde45108345049a 0x165c303891906ea 0x29f42f785db0106) (w 0x1da438587870572 0x1df2435c6e701f6 0x30c2c6861d092a 0x26c448c80810106))) (q (q (w 0xcdc1ba86070b7a 0x116c232833110f2 0x1da43858787097a 0x1e3443582730dce) (w 0x25c11f445b8f16 0xde40d582130486 0x1fec3038bab113a 0x246438685c10b7a)) (q (w 0x116c0978141027e 0x1b9c3c587390b8a 0x80c386445b8eb6 0x2e8417d84d710d2) (w 0xcd4198835106aa 0x14ac211877c897b 0x10243cc69710d7 0x14c04e809f0766)))) (q (q (q (w 0x59407c80f50b16 0x2102029c5a102c6 0x214109809f8f8a 0xdb4199819b00a6) (w 0x21dc493c337068a 0x42443c85a70d1a 0x9cc3b4870b0f0e 0xb8c25e85310502)) (q (w 0x21e433e4a8785ce 0x84c12180689527 0x15c45d4837709fa 0x1a634686070eb6) (w 0x42443c85a7124e 0x9cc3b4870b0f0e 0x1b9c25e85310502 0x1d6c17382e30d5e))) (q (q (w 0xd1416e49278f16 0x16f433880690a52 0xb8c17389270b7e 0x1e1c54985530a9e) (w 0x12f429882730e16 0x2e82034c78b0eb6 0xb7608d82fb13a6 0xddc1ef820f0cd9)) (q (w 0x181c510868d0ae2 0x20c02080a287bf 0x12cc02983db07c2 0xd141b6819b0b42) (w 0x4241738a8707be 0x11943b4870b0f0e 0x21e43038a210b4e 0x14e25e82730a62))))) (q (q (q (q (w 0xcdc109809f0665 0x181c029837510e2 0x14c4140827310f2 0x19c44354053897a) (w 0xb7403480530b7e 0x12f4139827b0a62 0x1b9c357878b02d2 0x287433b40538eb6)) (q (w 0x108c12480850a56 0x1f1413987270a62 0x58a034c0ff0592 0x1c9c04288710f3a) (w 0xb3c1788ba10ba6 0x1c343be84d700d2 0x14c0978141027e 0x1d6c0b486e708b6))) (q (q (w 0xbb4357878d0f16 0x266c109405382fa 0x90c034c22b00fe 0x234c051c9b1013f) (w 0x15942b18457000a 0xbb62728a2885bb 0x159c17680691361 0xddc253824308ae)) (q (w 0x1a54349860f0ca2 0x1a616e852f0ae6 0x192c2df88350a85 0x24f42b842dd8b7a) (w 0xe1c1c5845487bf 0x6340c482bc87c3 0x109c09e85b90b0e 0xf842298055003e)))) (q (q (q (w 0x3ec4d8891914ee 0x11962ed862f0e6e 0x1cdc4d8809b0d59 0x181c32583770956) (w 0x30c295446588ca 0x185c2dc813d084e 0x182441a8571096e 0xf8402a809f06ee)) (q (w 0x1cdc07d89b11232 0xbb204fc62f0d2e 0x27c30383770146 0x117c2b285670a5e) (w 0x125c248846508ae 0xe82034c0690932 0xaf430a80250986 0xf7c25c85251072))) (q (q (w 0x29dc22984070756 0x90c24b84990956 0x258a04fc0fb07c2 0x15942978571096e) (w 0xf8404f845708be 0x12441bb873701f6 0x181c3258499092e 0xb7441a87fb103e)) (q (w 0x1a42df85c10b7a 0x27e04286ac80d3 0x1a2051c2490425 0xcc419b835106aa) (w 0x1394291413d8636 0xf7e0ff821285db 0x56c08e80df1381 0x1a41aa83330432)))))) (q (q (q (w 0x11960b4817d0636 0x18bc259ca0d0809 0xddc3f4860700fe 0x150c07d80048a87) (w 0x115c1f883eb1126 0x1594031806100fa 0x37414f833302b6 0x4f423281a706a2)) (q (w 0x11960b4805302fa 0x17222d0c4e50acd 0x130c1d086210efe 0x114c25583ab004a) (w 0xaf40c485a108ae 0x16f43fd881f0c96 0x3ec0b489b10b82 0x2c345bc45a783a2))) (q (q (w 0x169c03f809f0426 0x169e263827302fa 0x16842de8457148d 0xfac25945b99362) (w 0x18c030807d0c5e 0x474253815b0c96 0x16e403f85a108ae 0x5a426385a70922)) (q (w 0x3ec199805302fa 0x1ab43bf89b48967 0x6241d584970922 0xf8422984a70956) (w 0x1fec40f864b057a 0x3ec4d885c10b7a 0xb4f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14564114486),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(16,12483739734),(19,134702322532448),(29,693282995252667918627511648273),(31,12886425686),(39,1049431082355728518),(41,623996741318079951933791215703),(43,122406174417886809864421391),(44,16980344949),(47,66498447197157976790171792),(49,111611974123661),(52,186340730038484301571303381775300309862832814382383135),(54,111612913737874),(55,1139540463600500881),(71,788223404419457159),(79,648567827518971919),(80,214768032062890090241803503869556212477074084810858510),(81,95661874094097),(94,792729753027199111),(96,1121523314298642585),(101,990895282853142668),(116,10551749296938616569873),(129,12215058583),(130,842273197621723275),(133,46528578015425499687714604745322807304),(136,86441553675605619815735313),(152,117570471193471488694116358),(158,22746704601116304879173633251996781424953350422559),(189,9664208929),(193,106114214731921),(195,80273610948643),(199,23757373539),(200,91819019944070),(201,94018043199622),(202,98416089710726),(203,124804368777350),(205,14905419600110310195234),(206,92918531571846),(207,95117554827398),(208,99515601338502),(212,136355079839911),(214,1121493073970118742),(217,2068969201561778894192116961984518),(218,10847144912192706764806),(220,47282154250255),(221,1121523315976298665),(229,819750800968704134),(230,1035923583082487942),(231,1035927981128999046),(237,824254950418882710),(247,15570837649),(249,1342097980676988938),(258,837765199746654346),(265,1425454),(271,53332085841953),(290,2329486767356351424437063343924869841002446768916767563810),(300,810745251450986582),(316,11289668611578937106450),(321,100067639189650),(322,102266662445202),(324,23021416341734270991076298265759597591289523339281),(329,114859759342597481028821024),(331,6847179491672829962912458932470935675772374408779872450946472226834341905),(340,13651113082135461191735),(344,16980345013),(345,117570471175457090184601610),(346,16980189360),(347,13960224941),(361,1121502422705283232),(365,14020088509750865256508),(366,710652844971044110869247524896),(368,11806208973589042167833),(373,1292566082363932698),(374,136903157743785),(389,16980246704),(393,123617277192009961460531234),(395,160950341171361687691292172326),(399,139104865804476),(415,19647258443769736931434535),(416,139104933028049),(439,309521584107519482296655028257),(440,96768768688267),(446,139104931725359),(455,2069045967748743301938436611784736),(456,14794739153262386675778),(464,1468229558448218118),(467,8486439133692984148102),(468,9187311813606010724438),(470,1139547057783881814),(474,3732416480631746550397719739105311),(475,127005405552785),(477,503638508511065314553582920288931169009698),(478,1693422187489067096),(479,6863017558368784343209),(481,1135044009792250057),(486,181424519471114),(495,12550758446),(496,188022327369750),(498,12886081569),(528,136904700764249),(530,343045835818860992051610452696044402901009),(535,7674638263316085088398),(537,1139547057783750703),(539,106115557032022),(540,41874576540516406582026757224691793952),(557,5111781296415045738944739626188817),(562,1544920146277349940254883154699114312656743172644174004255),(568,139104060121269),(573,16644776088),(574,10201538649),(589,36573843362462369485094960),(594,12987070831177367224400),(599,100065759379479),(600,1884387),(601,6957701795091895599200865001221571049069879937414820420879804095386714143),(606,6899906540166051995744),(611,98968060395688),(619,100616656593031),(628,1117022465396703432),(635,1040432681274704047),(639,200118431744044),(648,1139531665762648237),(650,26106183726),(665,1693419986251063352),(666,9187519004480590168217),(668,9187518981386617888854),(673,34564025155051493782075139429155201046),(675,1117027413601517748),(683,123315045737123898500644930),(684,139104932429854),(699,67132504457823135167041255073621753888),(700,9335174018565091754189),(704,14351864145614343323654),(705,1860017436120989718),(706,68725987057750),(707,14647012050793696149510),(708,14315123789751604543522),(709,14942159955973048975366),(710,15089733908562725388294),(711,15089887040847405711394),(712,8744319704670000349234),(713,1544899193733135600658080461423056843377945858897630208017),(714,3481903),(715,3514655),(716,3547451),(717,571996609764109550677930729494),(719,828762947891437703),(720,136903694680233),(721,1040432681274515591),(723,1605823811596339851780743618482325912931262478),(724,3481873),(727,3350805),(729,3449113),(730,3514649),(731,3547417),(732,41375953750625631575665941687709196302),(733,766338322517847296614438874161603742754959523008118775825),(734,3383583),(738,1116998272918749241),(739,3547423),(741,14647165183078376472610),(742,846779546430816403),(743,14499591248083033849922),(744,1558296054712688714),(747,2711851),(748,1121498024323154006),(749,3383607),(750,1878033483897847834),(751,3547439),(753,770036487831918451533405421600),(754,37783396371375504784556064),(755,3350835),(756,240188176162094098593387642902),(757,129755929501869),(758,26599578080260235488075790),(760,3547447),(761,710615365946220198338247458848),(762,3383611),(763,2810171),(765,13557440685),(767,13872496542762679066649),(768,11695686131284848214050),(770,80273610948675),(775,3547457),(776,1121512869407883437),(777,309517654212968340240143417392),(778,3187015),(779,14647165200672710262850),(780,127008761110663),(781,14942313105852063088706),(782,15052993570294320398402),(783,3318097),(786,3689727158897085054986),(787,1121531011081502901),(788,1121512867260375185),(790,98967925956694),(791,3383639),(793,29319845736440270485192726),(794,3514711),(796,80273610948709),(797,3383643),(798,2842911),(800,3514715),(803,842258351731556438),(804,80273610948638),(808,3514721),(809,1035908187906162790),(811,1116972981198831736),(812,86441553801713006451875865),(814,828762948562706598),(815,16980426922),(816,6752197464743073595478),(818,103916131229862),(819,121509995192496),(820,27808651527870649867649038),(821,4464634531228745654297),(823,176483629695074),(824,3416435),(825,3449203),(828,1121493071084306448),(829,1896081970556502072),(832,37783396384898949862441016),(833,41875712380232054693728072333961912336),(836,103366643826835),(837,106114483224721),(839,1040455771153162409),(840,27808651491856696322809878),(843,3383667),(847,616563959642325039907743432736),(848,102816082411559),(862,684627416971264024),(863,127558852468871),(875,96218677297287),(876,100616522227742),(888,1044962120431968425),(889,129757875871889),(891,819735405792378934),(893,837768498281513018),(895,864771402066083904),(896,869298093920878737),(898,98967590600790),(900,80273610948698),(902,80273610948704),(903,71334297747781722267123744),(905,810743601982406702),(907,164713282278481511039913544070692832624646),(909,1135006073687965820),(910,96218878656654),(914,1121523315305160857),(916,1062973769357050028),(917,103366643802251),(973,14832836817),(975,1139514622124294230),(976,10551947470165694996502),(977,86447346525242053827764246),(978,19647110820264355939139598),(979,3449209),(980,139104932446294),(981,36574286156377732283760672),(982,837722313356206107),(983,114362766901263),(984,36574286124867380446691360),(985,36574286124865180886564896),(986,12986944725439260139551),(987,2892063),(988,1396148323836420118),(989,56826413437437686773571754),(990,100615380738099),(991,14228791441),(992,1589837196700614712),(993,102816082608270),(994,828762948495417479),(995,2482463),(996,86441553801713007995387935),(997,94012136865822),(998,828762948696744083),(999,101167352135703),(1000,10551947470165694996494),(1001,86441775180659589822799886),(1002,9187397382547881271432),(1003,11437526296992653131814),(1004,1121523864255791257),(1005,15200554014284406333471),(1006,10551974489564368805902),(1007,37781330205425513064038426),(1008,76169411036728538172694677),(1009,98967926202454),(1010,16980443344),(1011,16980394186),(1012,19647258394216945615552526),(1013,10588976081698453446681),(1014,3121505),(1015,139100771729562),(1016,80273610948694),(1017,2535541388330389455694742132350993),(1018,31904007499649246613700844516400168977),(1019,136904768422064),(1020,106115221495968),(1021,3449143),(1022,1896046233139855382),(1023,29319845686869884500394006),(1024,2141126100845352666231572266573750998072483856),(1025,29319845736440270149992480),(1026,1896143544348737592),(1027,3416379),(1028,102265319989334),(1029,85221144477754),(1030,37783211994021605724012570),(1031,1134987379708313724),(1032,2028448957264014187371642338213922),(1033,139104932823221),(1034,65288783485255803557019783),(1035,2629943),(1036,1445686270402805782),(1037,15237857384429781942370),(1038,2810167),(1039,3449175),(1040,2810143),(1041,26599578080272879938953242),(1042,3088727),(1043,1292563883072307222),(1044,100065961238662),(1045,869298093920985248),(1046,1116998272918667321),(1047,1040432131183337622),(1048,136351656386614),(1049,12654903332112488210463),(1050,3416445),(1051,7121285487298574753916),(1052,14315123807345938333762),(1053,2804242887868810346502),(1054,869297544769192109),(1055,103366643826827),(1056,6899852479376994861102),(1057,102816149790886),(1058,941363385345630350),(1059,106115490054319),(1060,75264229323044360119787688),(1061,1414163272303042586),(1062,3416411),(1063,27506309415048039130251290),(1064,1135044010932404326),(1065,1558296054712688666),(1066,136904834859094),(1067,134702725259445),(1068,1040432130981970062),(1069,126450683011155),(1070,783706608773414958),(1071,6899906541266771706006),(1072,114361021833383),(1073,11806461178467179749408),(1074,134702658117778),(1075,846779546565255338),(1076,842274297670213779),(1078,136904701657289),(1079,710595718614070529746301829142),(1080,11806208971939372072977),(1081,1116998273120706712),(1082,12617982822367774564383),(1083,1711436585998450748),(1085,7084382987553988771984),(1086,1715907196183052320),(1087,37783211921949166198521888),(1088,3039543),(1089,102816753819802),(1090,37783396497499936803749944),(1091,2028448957264014187361744988487686),(1092,2028404384168011861222355525255174),(1093,214019743157674430025922052971258104918595119113035782),(1094,15167873163),(1095,138555109056542),(1096,102816283836477),(1097,15839395889),(1098,766322608178144250065939670140614936123505058641409613838),(1099,1116976274834137143),(1100,1736913),(1101,1121523315372589209),(1102,96718529974000387191210001),(1103,16980394154),(1104,227065593610290),(1105,102816149790862),(1106,139102985822269),(1107,16980541660),(1108,1666385743700254775),(1109,139100838338653),(1110,139104060407989),(1111,103915594293390),(1112,96218677321870),(1113,106115490046121),(1114,129757875929289),(1115,1851597),(1116,96218878623886),(1117,788210208736329814),(1118,1896143544348508216),(1119,113648325319747525983797278),(1120,1139544860908855483),(1121,9150449786876590481433),(1122,1135044010866049236),(1123,13872496542762007986201),(1124,13872514559909296537625),(1125,1121515066820534441),(1126,106115020226720),(1127,74960522106096258303393944),(1128,16980320460),(1129,29319845722916825407553568),(1130,136905573990569),(1131,1400655221998616608),(1132,6715398548333900587023),(1133,1292586425544015904),(1134,10551929440923711389721),(1135,828762948898046099),(1136,16926990841650492131688462),(1137,129757875806377),(1138,136904701509808),(1139,3579060207452397232153),(1140,106115490054297),(1141,100067437764751),(1142,2028466291749516060052333485178886),(1143,2454411749008239845541545320333334),(1144,931027631282565655659077173273),(1145,134702725243050),(1146,29319698112917294823981078),(1147,12765709902292852490266),(1148,29319845736440270149648410),(1149,4280086028447740739658),(1150,1139540462862344379),(1151,16926990841650492131721238),(1152,1544752266454679566),(1153,26599578134303431016497166),(1154,127008761110697),(1155,63169953139549035506647062),(1156,55917283791708376690819104),(1157,299607786041963098112555999249),(1158,106115422945433),(1159,5111781293390258943391923236503566),(1160,139104932602040),(1161,1950088878576943126),(1162,1585386372356341792),(1163,8486331036855090659496),(1164,10551929453568162258970),(1165,3615971714397513334806),(1166,1121523315976634537),(1167,1135043453593067613),(1168,1540281106246066198),(1169,136905574113496),(1170,1855536378965262368),(1172,1540281106246066246),(1173,27506309415020548453507086),(1174,11437373169657520209951),(1175,9003002018649834406041),(1176,356564513825117191231429148688),(1177,136905037242576),(1178,101167352135815),(1179,1121530462130938039),(1180,36573400654127492019470361),(1181,1292583676697788442),(1183,10588994101595125514272),(1184,65288783413194361027068039),(1185,139104597278907),(1186,12618009843415447429145),(1187,792729753094414482),(1188,101167351095319),(1189,27808651550416138681237526),(1190,36573216146123571549315086),(1191,12617969311018800898073),(1192,849303339624973870246088081440),(1193,32946918311657541894422572),(1194,32946918311657541894422589),(1195,792338148918752470254725029920),(1196,1666395640714379335),(1197,12064621030353373036610),(1198,931024605758134528723592339478),(1199,10551929440373620023313),(1200,86748101947868244244430873),(1202,1288114707726852118),(1203,10552235715936553009183),(1204,15570698413),(1205,136903694680181),(1206,114857140314784724117061689),(1207,76170148901973592068227217),(1208,16980345019),(1209,16980353224),(1210,139104060244156),(1211,13959536745),(1212,3394610784962370650134),(1213,30831298194890333564239938),(1214,106115489857681),(1215,41875712380230540400178267404634423313),(1216,129757875929257),(1217,2535548817784124609397872354738207),(1218,10551929440923711381518),(1219,8194403001458791881268203455152162),(1220,1139547609419415733),(1221,1441249191900151840),(1222,1040432681274646678),(1223,8194885791725961331992153062375441),(1224,307039356319764441765379637314),(1225,114859759342610675168288800),(1226,1715924790516842528),(1227,22654669338555558172380446664231545833190791979022),(1228,15839592529),(1230,16980320457),(1231,1855518784363036704),(1232,1069655151955507581047024123921),(1233,12617998475),(1234,103366643785882),(1235,106115422855322),(1236,11437508292489815449622),(1237,8560329705972183711912),(1238,837770147146154130),(1239,136905573728345),(1240,10551929453568162258958),(1241,8117414164281381044372),(1243,136903761952921),(1244,138554908508339),(1245,1121502421899804825),(1246,1135044010798981336),(1247,138555176976585),(1249,2988710328605905862662),(1250,11806479192865622130720),(1251,11806479192865622065184),(1252,264157379021342216462800895761574168494240968395186182),(1253,139102986395821),(1254,1139547609687875765),(1255,6936818044912748880042),(1256,846779546498138282),(1257,66497819985342022821298324),(1258,1121515068766740661),(1259,102816619602074),(1260,16980345005),(1261,139104932790441),(1262,16980246633),(1263,7084346957107501006992),(1264,16926990841650492131713038),(1265,1044956623813607624),(1266,1860098252708995154),(1267,75264192600716640590872729),(1268,1666395639909113906),(1269,1121530462130856089),(1270,136904701657286),(1271,16980582593),(1272,869297544769175725),(1273,851282596503937190),(1274,14228742344),(1275,421290309159756750064061043204420304126021924552405168214854187696134),(1276,1121515068766748853),(1277,222849156487367540645478612998),(1278,1121524411998199942),(1279,1139547611365736648),(1280,27808651550401292455370778),(1281,13960061073),(1282,134702725243034),(1283,1558330689396105303),(1284,96218677125262),(1285,127557308981417),(1287,138554908549300),(1288,57128644878783260614418486),(1289,1139544860908757171),(1290,29319845736440270485192730),(1291,9150404751430072582169),(1292,102816284008602),(1293,11142585548049773576206),(1294,71948258538071699694848073926311141390),(1295,123615100291544634567647238),(1296,11806479223652350337056),(1297,117269494144196338226946082),(1298,122407096840658888262115334),(1299,102816485294234),(1300,819754099772031030),(1301,1666400589724794962),(1302,103366643802266),(1303,15436693674),(1304,12765561280206345822239),(1305,96218408689806),(1306,14020088509751603503195),(1307,1044962122311000233),(1308,37783396371375504717447200),(1309,5801232191836410476805397959409695),(1310,12953493657),(1311,106115221594272),(1312,1049465169229701263),(1313,1040428282691272873),(1314,103366643761299),(1316,136904701427878),(1317,1589820702147141654),(1318,136905574113464),(1319,134702389682322),(1320,616564265231091863081573466134),(1321,19647073926779507122053142),(1322,98416425255046),(1323,1896150141418405944),(1324,1040432681274695830),(1325,788210208669253766),(1326,941301804506161199),(1327,842273747646111912),(1328,941305103041044527),(1329,127008157278374),(1330,6863017558368784138386),(1331,869298093786661009),(1332,106115422945453),(1333,37782510927672060481372190),(1334,96718677547955175890878481),(1335,136904701657254),(1336,130304678666394),(1337,6936818044912748806290),(1338,16712040649),(1339,12617969311018801094687),(1340,11745468558),(1341,15168020650),(1342,26296202859679909463449614),(1343,96768768655375),(1344,810744701695393960),(1345,56826413423925238221193362),(1346,846779546095444138),(1348,98967590600734),(1349,139104865444013),(1350,1139547061005811892),(1351,15839576234),(1352,864790096045736000),(1354,102816283992218),(1355,1116998273120755879),(1356,8523143442064859005063),(1357,102816753819818),(1358,101716571013289),(1359,127008760971335),(1360,9334894774494990540970),(1361,100067571867797),(1362,139103389049005),(1363,139103388950701),(1364,842269349196808334),(1365,1878051628255993882),(1366,6863013050369096958087),(1367,16980443312),(1368,9297978721614351261750),(1369,1134986279055695888),(1370,869297544769216672),(1371,869297544567840928),(1372,56825859922509540004855946),(1373,124258371461295),(1374,1121502421899878560),(1377,15168037037),(1378,134702725243019),(1380,80274080784414),(1381,98967925956638),(1382,136905037242544),(1383,16980254893),(1384,1139544861982548149),(1385,139104932552885),(1386,136903157817513),(1387,1121523865061089449),(1388,16980541628),(1389,136904834859038),(1390,68725987057694),(1392,1679530),(1393,130307766149332),(1394,139104060145757),(1395,16979984557),(1396,8560117965864955469854),(1397,1121502422638190765),(1398,9150404799260976144438),(1399,1121523865061171383),(1400,1139516820879220912),(1401,16644243545),(1402,869298094457921712),(1403,869295345208991904),(1404,869295345141883040),(1405,1103483076057931942),(1406,96768768655499),(1407,837770698043064486),(1409,106115557031966),(1411,76472675504789026187149456),(1412,106114953125918),(1413,1121502422503882782),(1414,128104850071694),(1415,127555698098265),(1416,106394622530856391981580320),(1417,6936818041062713122950),(1418,65587804796825131716706330),(1419,14564303000),(1420,58337607596433073048486056),(1421,7121276478999942758446),(1422,69520097627382948394500263),(1423,8523233532751855911081),(1424,6863017558368784359593),(1425,837770698043039913),(1426,1121523863249158325),(1428,9187523484988258820246),(1429,869295894427861022),(1430,54408119017795615619891334),(1431,1116991675178483832),(1432,188022931521558),(1433,138546586230870),(1434,990897483285495872),(1435,103366643810479),(1436,96768768712870),(1437,6567734527056520831059),(1438,7121294495597609738408),(1439,846779546229465235),(1440,139102986444987),(1441,127558583976107),(1442,1139547057784520877),(1443,1067456478330634413),(1444,9298276004824792498293),(1445,124806650757288),(1446,842273747646120104),(1447,6641602578041531351174),(1448,869297544769167533),(1449,869298094524981417),(1450,12617982822367774367769),(1451,130304208863318),(1452,15167996043),(1454,1022417732472488078),(1455,842273747042107546),(1457,6899911046515666509959),(1458,124806852108455),(1459,139104060145781),(1460,12618117932005862875158),(1461,846779546699481258),(1462,101167351849095),(1463,9298262511619103187123),(1464,824254950485901447),(1466,1040432681274720431),(1467,8523238036351483216022),(1468,1135044010865787060),(1469,9298280536463375761577),(1470,9187577554575019221164),(1471,8375664084311025746090),(1472,1139513522210095258),(1473,810742502202212376),(1474,810742502403670154),(1475,828762948898177171),(1476,9187519004478308466856),(1477,1139534962619678888),(1478,139100301918376),(1479,1139516821147631786),(1481,1139544861982597307),(1482,869293695874465960),(1483,100065758928919),(1484,15435743279),(1485,126454038126616),(1486,15435776047),(1487,136354877866031),(1488,98967590600800),(1489,102264782405655),(1490,79167052046361),(1491,15570698385),(1493,11437373169657520111647),(1495,6899911046515666370695),(1496,19647110815760756311769105),(1497,3265846784856558264327728827457558),(1499,5030413952051843145603268814831641),(1501,139103724503209),(1503,16980082864),(1504,139100838822061),(1507,1139547610828578969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2066881,get4 s2066881 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2066881 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d9c4fd84270a55 0x1540c484910ada 0x192c48c82bd094e 0x18bc2e385f10ce2) (w 0xe6c22986370c62 0x224c2d3807f080a 0xfc41f581a1002a 0x18c030807d08ae)) (q (w 0xa7c13f815b0aca 0x5a418d84b301ba 0xd14139817d00a6 0x3ec19b83330686) (w 0x56c06c828287d7 0x4f41f581a70432 0xccc0b4805302fa 0x16821f5c465066e))) (q (q (w 0x7ec2634427800a 0x109c0028565053e 0x119419b833307d6 0x14c0be8169027a) (w 0x9244a38212827b 0x102430e43eb8486 0x1196254845f08b2 0x12440fa80a30d59)) (q (w 0xc6c16e837700d2 0x155a034c5bd0c0e 0x28e25384ab0816 0x7442d0858f08ae) (w 0x1ab43bf87070016 0x214a259c31b1016 0x7ec09784b30922 0xcbc03483450686)))) (q (q (q (w 0x16f432585bf109a 0x24642e0881f07c2 0x84a034c0fb025e 0x6ac12182290476) (w 0x17261ee856e8967 0x11642ab861d0952 0xa0c03445d388be 0xdc4054069827e)) (q (w 0x169c248839b00fe 0x46408f84a708a6 0x15940d584b308ae 0x9cc195829f057a) (w 0x1fec07d817d0636 0x16f432585c1103e 0xde0b4812f1232 0x47e16a824d06f1))) (q (q (w 0x47c2c785d30145 0x936356877f0e0e 0x117c22c84b712a5 0x129c254856f07ae) (w 0x264c126849111ee 0xdc15585a78a5e 0x21340a3814502fa 0x192c30385bf106a)) (q (w 0x170440f83e10b7a 0x3ec0b4812f1232 0x5f40b48069050e 0x107c4a94037828e) (w 0x213441a84850ade 0x1ffc2df84090816 0xb72034c49102c2 0x12440b08069068a))))) (q (q (q (q (w 0x19b60fd832e80d3 0x14aa3ceca290506 0x187433985e704f2 0x121422f84590c7e) (w 0xe6421183d511f2 0x1143ce82870a7e 0x38c07a8129008e 0x142b2852f00d2)) (q (w 0x1a8c37b87370922 0x51c01b873b0e66 0x4bc0a0813f028a 0x5f40b4831b027a) (w 0x29ac3e5403780a6 0x2a242d0804588ae 0x29cc18d804783f6 0xa7c58a8564827b))) (q (q (w 0x15cc18985d284f3 0x183c325868d023e 0x23e424286430c76 0x9e4155852f0846) (w 0x51c3728491027a 0x5a4097813f028a 0x1a6c37486e10daa 0xcca09ec6db02fa)) (q (w 0x4a213cc31b008e 0x179e22b8ae903d6 0x90c11d81e30fed 0x179c53588d30426) (w 0xcdc1aa83291512 0xa0c06c80d104f2 0xcd213cc6e50922 0x11e18d8279008e)))) (q (q (q (w 0xcc414f80450ac9 0x4f402383510666 0xdc02981690636 0x3ec4138918806f) (w 0x121422684a6808b 0x18ec3288161008f 0xde4303860d0b7a 0x1a8c39b849107d6)) (q (w 0x4bc139832b008a 0x9e655585be827b 0x28a2226c4911401 0x7d454045e783f6) (w 0xde412182290426 0x16f43fd86071756 0x1bde2f389190b82 0x51c097813d065e))) (q (q (w 0x160a09ec169027e 0xdd4514860701f6 0x131a2c1c33706aa 0x160c199815b0432) (w 0x12e430e479d84e6 0x21fc22f84590812 0x124404584a70952 0x16342c389fb0b4a)) (q (w 0x1bdc06180550462 0x1834328818d0636 0x2eac1f0801d06ea 0x16f42ed862f1362) (w 0xdd4514860701f6 0xcc419b83550b06 0x5a409e879d066a 0x194402382b88117)))))) (q (q (q (q (q (w 0x181c30685db0c76 0xcbc1f5827306f2 0x4fc372849103f6 0xcca023c355025e) (w 0x2a241aa80471366 0x46c045869b0db6 0xdc1678305061a 0xde0be805302d2)) (q (w 0xd1a045c45711a5 0x256c1d040c38c02 0xf54205848d0986 0x26dc47a84a708a6) (w 0x293c2b2413d88ae 0x9cc15e8015027a 0x1fec07d87930ede 0x16f432585c1103e))) (q (q (w 0xfae3a0812f1232 0x16842c1c4571241 0x207c07d81fb0016 0x25ea2c3c9190b82) (w 0x117c22c848f097e 0x2484242852708aa 0x161c155852f0846 0x1e4c3b783eb065e)) (q (w 0x16fc338884d01f6 0x4bc48c85c1103e 0xa2c06143eb8e82 0x1141bc83750496) (w 0x181c08f83eb059e 0x246440787850b7a 0x50409f8145028e 0x1e4c0b4831b025e)))) (q (q (q (w 0x1bbc0be86b70e32 0x12cc1bb424b8e82 0x16f43fd8607057a 0x22c439643eb8b82) (w 0x26c2259c07f010a 0xd5426384b307d6 0x9cc07d8333066e 0x9423f813c8967)) (q (w 0xaf453b8453094e 0x16f43fd881f0c96 0x9622b80fb0b82 0x26c404281ff0e59) (w 0x7ec26385a1004a 0x1adc3c9876f02d2 0x12cc13986ef02fa 0x1bbc0be86b702d2))) (q (q (w 0xaf42608850804b 0x29dc48d86370be2 0x15942b1842308ae 0x3ec1398025053e) (w 0x102430d40258dde 0x263c255841f0756 0x181c3258a7708a6 0x3ec2e085bd103e)) (q (w 0x29dc23f84a6827b 0x181c306862f0ca2 0x24640418a25131e 0x168209ec13d1362) (w 0xd5438d813d08ae 0x94198833706a2 0x1e4c3b781690f0a 0x1bbc0be86b70e32))))) (q (q (q (q (w 0x14c01b824b0e82 0x1e7454a871a804b 0xb3c182830d0236 0xdc377824b004a) (w 0x2e72012c05302d2 0x1f1416582130392 0xde434870901fe 0x2d3208dc49104f1)) (q (w 0xb2c51d81b704aa 0x58404280e30426 0xda09ec12f02c6 0x4f409782ff0236) (w 0x2504165403785fe 0x4c40080ff08ae 0xbfc4348169006e 0x18e42978068806f))) (q (q (w 0x1594009880b0c0a 0xb24071811901fe 0x4bc0a08145006e 0x21a40be81690636) (w 0x7ec5af403785fe 0x22c2034c4d70016 0x274c5a64145812a 0x46408e82cb03c6)) (q (w 0x47617f85650ac6 0x92e26b89d30015 0x186199806102b5 0xd5413cc4e51699) (w 0x92c0ca841f80c2 0x2dbc50780df0ace 0xbfc434827b023a 0x78c007819288ff)))) (q (q (q (w 0xd5408c80ff0ace 0xcc416482c706a2 0x21a401b847f066a 0xde012805305fe) (w 0x192407f86d90595 0x2a2223fc8690282 0x1924030835509ca 0x283c06f85670496)) (q (w 0x21a413d811d16de 0x78c2b344b385fe 0xd5408c8a890983 0xcc416482c706a2) (w 0xbfc01b847f0966 0x1e5a01bc053004a 0x84c0e4847f8a26 0x203c07f87c50596))) (q (q (w 0x12ce17f88690282 0x203a2c3c0850fd1 0x37c2b3824b083e 0x9ec08e8b6f141e) (w 0x1c6a20fc2ff10d2 0xd441aa81190982 0x107c19882c9058e 0x9417f80370966)) (q (w 0x13943fb402580a6 0x107e4288566806f 0xd1425b858f0ba5 0x16fc41a82dd0ade) (w 0x129c22b85650a5e 0xc4a260c5bd0c96 0xae42b985d305aa 0x1a5c2f886510d1a))))))) (q (q (q (q (q (q (w 0x169629586770cea 0x131a047c1ff011d 0x1a7c37545d3934a 0x26dc2b246018a26) (w 0xe6427385668c37 0x88c10e8acc8c73 0x1bde46d89b08447 0x4bc0b0811b0eb1)) (q (w 0x4a40f5804c8e5b 0xe5406f800901a2 0x159c14f85490506 0x1d6431984570aca) (w 0x1e7639886df01f6 0x1fc0428aa90e3d 0xc141868a7d1522 0x9cc3ce8731059e))) (q (q (w 0x1d8c39880fb0e5a 0x1d623cec6df0d4e 0x1d8c3ce87ff8922 0x15cc3f680a28f3b) (w 0x159c2c6852f08ae 0x1d6458681330ac6 0x21404080830e3e 0xb742dc891900fe)) (q (w 0x1cc43aa86fd0eba 0xd5454887ff061a 0x1e74198833706a2 0x1a9c39880fb0e5a) (w 0x5a40be87630dbe 0x1e7601280530e5b 0x4f6097893b0279 0x1bfc2b9833700c1)))) (q (q (q (w 0x37c34b824b0d1a 0x4742978b6f0a56 0x9cc13d8423027a 0xbfc434876302d2) (w 0x2b144e98a9080c3 0x159437f81e30282 0x46408980ff0ace 0xbfc43482c9058e)) (q (w 0x1d8c24880608227 0x14c36f87590226 0x5f401286a70f3a 0x214c2b689e8804b) (w 0x16fc1f5884d0ce2 0x4bc19581610efa 0x18613986e701f6 0x1e24295852f1499))) (q (q (w 0x16fc16785130ce2 0x3ec04289b111c2 0xa0c1a88a2c8227 0x26c403f88b0827b) (w 0xcdc1aa83eb1742 0x9fc0ff80fb148a 0x84c1398739027a 0x5a43be84230226)) (q (w 0x9cc39c86e70d5e 0x18639c816900c2 0x1e240d583a51491 0x92404285130466) (w 0x170c0f6859507be 0x51c0b0870d065e 0x5a40978141027e 0x4f612485868227))))) (q (q (q (q (w 0xcd4198833707be 0x18437381690226 0x1d6c02986e701f6 0x9435787390f1a) (w 0x29343c4406182fa 0x108c29585130a5e 0x1c32089c67704e6 0x12f4164814101fe)) (q (w 0x44c3be414790d2 0x44e1248085143a 0x6dc50788cb0cb9 0x21040a08b5f023a) (w 0x44c10987c50e1a 0x5a4373814704f6 0xbfc43480250eb6 0x94357806100a6))) (q (q (w 0x293c526402582fa 0x118435a40538f02 0x47626c873c80c3 0x2d62125c26b006d) (w 0x2e82194c4b10652 0x5fc012432b83f6 0x2142dc8426804b 0x115c37b800487d7)) (q (w 0x131c14f8565084f 0x6ca1f5c08507d6 0x20406281890986 0x29dc1f084530106) (w 0x47c4d88919057a 0x183c2e385f10c5e 0x129c07d86550c96 0x26e20d9c457000a)))) (q (q (q (w 0x6cc25ec565088e 0x122c0fd827307d6 0x115c4b585a48367 0x9cc35686330846) (w 0x3ec358869d0d52 0x6ce0d9848b0d46 0x122c31984570979 0x6cc3a080fb0f0a)) (q (w 0x52419981690e5a 0x221a0d9c02502a2 0x27dc3c143eb8812 0x11643b687910e2a) (w 0x90c212846108be 0x1fc04180811146 0x2060b480250916 0x243c22f8459132d))) (q (q (w 0x5a40408a7d05b2 0x118431987588103 0xc4c23244258ec2 0x1db43c88715121e) (w 0x16f416c82d50c96 0x21409e89b114fa 0x3ec21280810426 0x206012848b02d2)) (q (w 0x204418897f07bd 0x524199827302d2 0x2060d9802502a2 0x3ec23082d90bd1) (w 0x2043b187410f32 0x9424582730366 0x5f40d9868302d2 0x13645748a6a8103)))))) (q (q (q (q (q (w 0xc6c3e585130dd6 0x5440a483330dde 0x20401281690367 0x90c4ab821287bf) (w 0x5f41bc869b0fea 0xb6425386550c1e 0x1b6c1ef86ed08c2 0x5a404086ef0dbe)) (q (w 0xcc2040c0250916 0x2041efc1510292 0x86c2904081804a 0xde42038243098e) (w 0x176c32886070952 0x9cc07d82b90bde 0x5440a483330bce 0x9424581690e5a))) (q (q (w 0x2041868305059e 0x182212c02507be 0x194410984a7010a 0xae403f85ef047e) (w 0x84a030c0fb14fa 0x1a8c418897f1086 0x122c0b4817d00c2 0x2a5c13982cf004a)) (q (w 0x109414c831103ca 0x183c4ab40618102 0x1fd425382130caa 0xc340f286ed08c2) (w 0xccc34d81fb1512 0x5a40a8817d0292 0x1b6c36f86ef0916 0x2041ef829900c2)))) (q (q (q (w 0x111c5b74061804a 0xb2c0f18a5e8103 0xbfc2b285630232 0x54419980610102) (w 0xa22212c0250292 0xa5c35a446588c2 0xa5e230845f08b2 0x1840b482891001)) (q (w 0xa5c3b044bd82fa 0x1840be84bd08c2 0x11943cc429782d2 0x5a414b84658d6e) (w 0x2cba14bc17d00c2 0x1f02261c27b03f6 0x11842c984a71566 0x9ec24581690986))) (q (q (w 0x5240a8833302fa 0xbec08b82cf004a 0x1841408425052e 0x45c0fd8a90822f) (w 0x5240a8833304f6 0x109414b82fb004a 0x941ef80610502 0x5a417f81b2822f)) (q (w 0x18608b802500c2 0x1e9c2a982cf0979 0x223c23084a70c9e 0x122c0b480610dda) (w 0x5fc01281170dde 0x293422089b880c3 0xaf40d88789137a 0x2144d885c10ff6))))) (q (q (q (q (w 0x7fc07d82730e4e 0x5f40a483330d5e 0x184373816902a2 0xc341954117804a) (w 0x52408b83331106 0x45e012806102a2 0xccc10981c31081 0x5440a481130596)) (q (w 0x5f42b286af0232 0x1ce4140808105fe 0x1d6c3738169022e 0x1aba040c02500c2) (w 0x1840b4845b02fa 0x1a44d1870c822f 0xa0413d81510292 0x940308081022e))) (q (q (w 0x960bf802507be 0x158c22083c508f1 0x124431940618aca 0x139413685228103) (w 0x94c11e4117882e 0xe620d8c1f502a3 0xa7c50741b380f2 0x225c50b86c0852f)) (q (w 0x225c46186c4884b 0x2e5c07886b888b7 0x130e0fd8a7a897b 0x171c1bc822b02c9) (w 0x15b625386550c1e 0x105c2c3c26711c9 0x169628987810b27 0x16e63ac80ed0101)))) (q (q (q (w 0x29342b3844316dd 0x108c3c145e989b2 0x8ac1bc468388a2 0x1c9e0078b848def) (w 0x4fc0a489cd0505 0x1e7618685a08e5b 0x15923e0c1fb098e 0x1fb629e87cb860a)) (q (w 0x141c03e47c18f82 0x86c00680d902b6 0xcca03ec57f0506 0x923e0c3590f82) (w 0x25cc03e472d8e5a 0x1f44b989cc80fb 0x5f419987c108ea 0x1f6396802506b2))) (q (q (w 0x18e223ac81f1241 0x141e28389b7061a 0x15f410d853b0e4e 0xf7c19789cd0afe) (w 0x7ec393463986b2 0x1f064fa84f28e5b 0x1f6012807d0c71 0x143431cca7512e9)) (q (w 0x159c13c87ff86b2 0x144c56d427985fe 0x1d6c08986ae9003 0x78c0ee8aae8227) (w 0x46416587ff169a 0x1f401282ff04f2 0x1ffe400856684f3 0x24d4197883f0325)))))))) (q (q (q (q (q (q (q (w 0x941ac82791003 0x1f603e82ff10d2 0x215452682970acd 0x12b445042798eee) (w 0x21c429a89230c0e 0x1ddc13c82cf0242 0x84c13981690a26 0x84c0be86ab06fa)) (q (w 0x286a090c07d0eae 0xe942e184d10b2a 0x4fc0f6819302c6 0xcc4197883f025e) (w 0x21543bb869f066e 0x1aac12480850a26 0x1244371816902fa 0x1dec3ab87730ee2))) (q (q (w 0x1ea4090807d0426 0x1404572407d80fa 0x1ad423086330243 0x108c5b3852a852f) (w 0x5942df86710a02 0xd6407d8297010a 0x15ec14f8a8c8a57 0xe823d4c3590a02)) (q (w 0x22ac25346218c42 0x1e9c32888278aa6 0x92420c60b0c1a 0x21c23d4c07d0f52) (w 0x9243078a1d059e 0x214e1e984f89087 0x1e5459784171301 0x21e6280857e90d7)))) (q (q (q (w 0x1c3a1efc3df12e1 0x140423082d9082e 0x1e0c39b87591127 0x1ea41ef8024912f) (w 0xbec178885e804b 0x1ea61ab8b4687bf 0x15ea429c20310a5 0xb22450c35310ae)) (q (w 0x122c3d843df87be 0x22ae2bd857f0a5e 0x230e20b8acb0615 0x1ce42e280fb1765) (w 0xfaa487c75b02d2 0x12a409b846b08da 0x16f43288163094e 0x181c30680f701e6))) (q (q (w 0x3ce042889d1762 0x3cc07bc17d0d55 0x1d940b48735105a 0x1de43ab87030eea) (w 0x254a1f5c77b0922 0x2ccc2b9856f068a 0x10243bd87750eca 0x129c254846b08da)) (q (w 0x21442186550d2a 0x3dc493c77b0922 0x1de43ab816907d6 0x182c52b857a81ef) (w 0x90c316837906a6 0x14043f2830b09aa 0xd6421943eb882e 0x1dcc3b886e301ee))))) (q (q (q (q (w 0x96109807d004a 0x1f60d3821b139d 0x3de5a5872709e9 0xb1a219c3571349) (w 0x2c007893d8322 0xbfc07f8bae9283 0x1adc24886ac92a7 0x256e56e86ee92af)) (q (w 0x3ca1d4c3050751 0x258e24880f385b2 0x27424b5c77f1321 0x2284546497b83f6) (w 0x9b443082ca9143 0x2d341ef486185f6 0x1a944c186b687bf 0x27c11786a90d62))) (q (q (w 0x3ec09e497f810a 0x1ab43c28981867a 0x11324c7c7490e6e 0xb3c2b349918272) (w 0x1a9407d84d91762 0x1f424c9c72f0e9e 0x109c4c981391276 0xcec1dd49978a26)) (q (w 0x16fc5d8813d0ce2 0x1d043e880fb04ea 0x12443c987530e32 0x25fc211899712ae) (w 0x84c289898f0a96 0x1abc4c0874a8777 0xeec4c0c78d0e72 0x266e012821302d2)))) (q (q (q (w 0x2ec420382d10141 0x3ec4d882491266 0x1ab404f85010f02 0x1cdc3bf87070ece) (w 0x17742df49a58a26 0x3ec35287a10272 0x177646c8085045e 0x264c2e0845708e9)) (q (w 0x11d639780fb1362 0x9d415e822d064d 0x2764514422d81f6 0x8b400287ed0f3a) (w 0x1fec21189970916 0x1f442df85c1100e 0x26942ee84750272 0x11d601f82130a26))) (q (q (w 0x4f428083370c71 0x11d439c86af01f6 0xfc4cd821302d2 0xcf430045dd804a) (w 0x1562300c6ef12b6 0x14043758933159e 0x180630086398a26 0x5a42ee86e70dba)) (q (w 0xdda2eec0250426 0x201c3038325044e 0x24ca4c9c5bf0b7a 0x1fec11649978a02) (w 0x1f242df85c1100e 0x5f42ee499b8272 0x90c57385588bbb 0x1d4c23087f49367)))))) (q (q (q (q (q (w 0x1fd639787510d4a 0xcf435b889d0f31 0x4e42de86071326 0x26d607d898f0f42) (w 0x1bb4377846114d5 0x1d0441887f29373 0x26e44c789b50d46 0x1b9a3fac03f0fea)) (q (w 0x1fd601f87f51302 0x1a924c0c2d91761 0x1cbc36e87511216 0x1e0c4c086ac9217) (w 0x8b609c822c9303 0x263e07d899b1301 0x194425584070e1d 0xb6444e860d0a02))) (q (q (w 0x263c376869b08c2 0x12342058810931f 0xce419d82e7091e 0xddc43884a70f6a) (w 0x4442de86070c96 0x1a8c39f88310492 0x1bd439987370db6 0x1b9a4dac98f0e76)) (q (w 0x1fd448589b5121e 0xfc2ee821302d2 0x1b7a2eec17d004a 0x5a439887591336) (w 0x177401f87430426 0x2ca42a445dd804a 0x159c487c11908e6 0x144c3a784d9149a)))) (q (q (q (w 0xd043f2499b85fe 0x1d3c4e0c4d9149a 0x84c17f899b0a26 0x1e024cdc0250bba) (w 0x1f424e7c51309b2 0xcf44e781391326 0x158a4e9c51310a2 0x25fc4e98567121e)) (q (w 0x243e10982ff02d2 0x293426c83410a39 0x27064e086b28683 0x1654119831d13d1) (w 0x6ac2df85c30ce2 0x14bc57f87d1076a 0x159c2b287ed139e 0x17ec138431d85fe))) (q (q (w 0x147456681bf07ee 0x144c2808781139e 0x122c2bc89b693a7 0x192c3da84a7080e) (w 0xb2c4e987d10b7a 0x21418e84570232 0x144c48789c10492 0xfc17f821302d2)) (q (w 0xc764cd85dd004a 0xc72487c99302c5 0x5a4300431d82fa 0xc76109899b063a) (w 0x23944cdc5130f11 0xcf41da824314c2 0x1df417f81690f1a 0x14041a0878893a7))))) (q (q (q (q (w 0x84c4e983418a26 0xc743a585dd05fe 0xc7618e86e7004a 0x16ee23082490b75) (w 0x5a42dd817d0d49 0x274e3a687450df2 0x1bec0df82fb15fd 0xe3c24582b113b2)) (q (w 0x1d3c4e9875313eb 0x1be410981690a26 0x274e23087490e8a 0x1d424fbc1e704e1) (w 0x1774012803f13a6 0x123440849d3863a 0x102443884a705ce 0x284303864b0816))) (q (q (w 0x1adc23087d10b7a 0x1e4c38c87990f0a 0xcf419c833b0ede 0x1adc4c186ac9023) (w 0x92411386a90d62 0x287c23080a28d63 0x1dfc38387670f0a 0x1f4c0b187830d5a)) (q (w 0x181c30685bd0ca2 0x20443f4837701f2 0x5f4358c97f0d62 0x1314557481182d2) (w 0xa7c3948271058e 0x15ec2a381a5034e 0xd9458f80f692ff 0x2d124bfc97f06ce)))) (q (q (q (w 0xbc407b8a0186ce 0x14043c0897f05f6 0x25fc3594a0d8a26 0x25fc3ca4a178a02) (w 0x129a50dc5130a02 0x286c2308a1d8242 0x285c08885bd0c96 0x84c28983b5066e)) (q (w 0x1c3c20387b4942f 0x44435a850108c2 0x181c30685bd0ca2 0x84c50b82cf06f2) (w 0x16f420387da942f 0x14043e884610a42 0x90c124822b0d6a 0x17740b48a0d142e))) (q (q (w 0xfc18e89d31022 0xe3a3edc0250426 0x274e2bf88118916 0x286e2fa822f0649) (w 0x90c2808a5d0a41 0x1f6e0be87da9477 0x1f44115822f0fbd 0x291e19e81391326)) (q (w 0x25fc2de82cf133d 0x84c0b486af0222 0x14043be817d0e96 0x9410985130f12) (w 0x90c530830a933f 0x1e34109899f149f 0x1f6c3a5877d148e 0x1774012821302d2))))))) (q (q (q (q (q (q (w 0x12d42a747db863a 0x24244bf44b98972 0x15fc29788c3066e 0xe3c24588a70562) (w 0x1b9428985010dd6 0x1bb423086e10daa 0x84c0b489b9114f 0xc742ee8025007e)) (q (w 0xc763ed86e70fb6 0x159a28fc1dd0a3d 0xb1c49a811913fa 0x2b8208cc2ff0592) (w 0x159c19389b703da 0x1d7c08c84d904e6 0x134a08cc2ff0a26 0x4e408c43ff87fe))) (q (q (w 0x1d6408885bf100e 0x84c0be86a702d2 0x9418e87430bba 0x1f9426e80f68233) (w 0x101c3af82b113b2 0x129c25585130916 0x16f43b1864b0a02 0x5a435381110fe6)) (q (w 0x84c3ac817d0eb6 0x4643b084610e86 0xc743ad8025007e 0x932012c31d0dbe) (w 0x181c3258a4d0a5e 0xd141a182cf106a 0x4f43d285bf0b7a 0x269407d89b10f0a)))) (q (q (q (w 0x27c3b381750e6e 0x1ab412485130f02 0x101c44d41198426 0x159c32a84570f6a) (w 0x1e0408c82ff1086 0x1dc404f86ad139e 0x466109851302ea 0x270452685a70d6d)) (q (w 0x2eac1bb82cf0522 0x20d43fd86070c96 0x16fc2e085bd109a 0x1acc35481751232) (w 0xddc1398890849b 0x16f43fd8607057a 0x2a8c55c431d8b82 0x268c198833303f6))) (q (q (w 0x1adc4ab869e8b4f 0x17762d3833706b2 0x1aac359824d025e 0x2364042822b0462) (w 0x936109851302ea 0x107a260c4910981 0x107e0ba8427089a 0x124442885830acd)) (q (w 0x170440f80fb083e 0x245220fc17502c6 0x21543bd85670922 0x58c2de864b083e) (w 0x484242441f82ea 0x107c1be84230243 0xb3c2df884d0a26 0x58c2de860710e2))))) (q (q (q (q (w 0x159a20fc1750426 0x1cf4002858389b2 0x144c43882cf083e 0x58c2de86070426) (w 0x294220fc33702ea 0x6ac211892108ae 0xe9426584d1095a 0x268c2d3813f0026)) (q (w 0x1acc35180fb09b2 0x144c19b841f0d56 0x170440f81190426 0x4e0ba824d02c6) (w 0x270416884c10d6d 0x1aac354869d0d46 0xdd41248247059e 0x16f4303801306ee))) (q (q (w 0x84c289817502c6 0x102009c24d0232 0x844050809d0816 0x180c2ce83470332) (w 0xf8451285810982 0x207c2d48189035e 0x26c42e085c3063a 0x4dc097831b01f6)) (q (w 0xb3c08f82490266 0x1060ba88710522 0xb3c020837d04f1 0x84c289817510e2) (w 0x10609783370662 0xdf413c81fb0751 0x10430385bd1362 0x42419b83310666)))) (q (q (q (w 0x4bc109851302ea 0x1dec248869e8083 0x1fa407d837d0eee 0x92428981750082) (w 0xd5419940418426 0x279c18285e71696 0x1426c879d0ace 0x27610985130e7a)) (q (w 0x27402085dd0d65 0x5d41268013025e 0x4e08c82130a26 0x1adc2b384571261) (w 0x1aac35989c109b2 0x1e5c2f483308083 0xcdc17f85130966 0x58c2de860706ee))) (q (q (w 0x84c1248175010a 0x28642d8120813b 0x24cc4e58bc704e1 0x129c203848b0a46) (w 0x13642b384570f6a 0x144c08d809d0142 0xcdc42186550c86 0x58c2de860706ee)) (q (w 0xbfc1248175010a 0x215c507409d8426 0xdf442a85670ac6 0xbfc08c8513013a) (w 0x268c329409d8426 0x9ec2f480690143 0x21a410985130662 0xca4329411b85fe)))))) (q (q (q (q (q (w 0x1a40718b770592 0xcdc1a883550fd2 0xdf2090c86902ea 0x284526852f13d2) (w 0x46c139827b00d2 0x27409781210662 0x92404288430cee 0x4c17f88690082)) (q (w 0x84c01285130232 0x3ec39b401382ea 0x5d439b89810ee2 0x129c22688308083) (w 0x10e2034c1750922 0x1a204ec79908c2 0x1a60ba81630f6e 0x11643b687911129))) (q (q (w 0x624230883108be 0x16543258233094e 0x9240ba85c30b7a 0x1cfa050c491010a) (w 0x1cec37a87330b76 0xccc0f680a11362 0x1040ba8069025e 0x20c450e4069810a)) (q (w 0xabc10582328143 0x14ac3c887150186 0xa44050889d023e 0x181c325887106ee) (w 0xc6c2e185bd0b2a 0x1a404e80850082 0x8ca08cc1750492 0x7b42ea82e7036a)))) (q (q (q (w 0xccc51288ab0bbe 0x4bc07c85010caa 0x1ccc418873f0142 0x26c40b181650dea) (w 0x5d4034809d0232 0x21412480410a26 0x124443c877a80d3 0x1cd43bc80f30916)) (q (w 0x1a43b287750e06 0x2c42034c04102ea 0x27604e80fb0922 0x1cd43bc89630ef5) (w 0x2743b287750e06 0x4f41bb860d0ca2 0x924034833706b2 0x255a020c04102ea))) (q (q (w 0xb642b6848b12e2 0x1a8c35a80fb08c2 0x1060ba80410d56 0x2ec428280e307bd) (w 0x101c16782fb0e1e 0x1e0c23087b50512 0x84c04288430caa 0x2684253406982ea)) (q (w 0x21442186550922 0x266204ec1750426 0x1c6c3da84d50a0a 0xbec17884610aaa) (w 0x2742328799059e 0x210c343865500d2 0x1a60ba8213010a 0xd6404ec5011141))))) (q (q (q (q (w 0xc7a034c0690143 0x1ddc3bc892706b2 0x144c0ba80690ee2 0x10610980130082) (w 0x1ad423089310d6d 0xd6428089d280d3 0x1a7435a846100d2 0x10435586ad0d52)) (q (w 0x4c0ba82130a26 0xcbc52280528027 0x2d2c2768351060a 0x105c08b89ab0a3a) (w 0x144c2d289cf0f02 0x103430f86628083 0xd142b783dd09fe 0x14e2df82dd106a))) (q (q (w 0x15bc2b983dd12a9 0xe841eb897880d3 0x3ce2c686230c3a 0xe1c1c4838b1295) (w 0x1a540c689128233 0x47e08c806901e6 0x4cc08f84d90f1d 0x14c08e80fb1232)) (q (w 0x159c2b288510a5e 0x116422f84570952 0x28a208fc175094e 0x176c5d5873d0b0e) (w 0xb3c18283790c0e 0x115c203879d023e 0x2640ba84a70952 0x8ac04380890a26)))) (q (q (q (w 0x222a08fc2130462 0x15bc08c818d096e 0x14bc1a280fb057a 0x159c2b28851023a) (w 0x48614882cf02ea 0x62622b88750009 0x20d41bb83790242 0x183c2e385f10c5e)) (q (w 0x47c32a864b0c9a 0x8ac044851302ea 0x23b208fc2130462 0x1214243818d07ae) (w 0x21343fd812f057a 0x4862df85c1063a 0xcba0c6c5d30661 0x63409f82830e5a))) (q (q (w 0x115c3ce87ed06b2 0x4720ccc175094e 0x1fb42b3818d12ce 0xb3c0c485130f3a) (w 0x183c2e3862f06f2 0xd640cc86550c96 0x84c1158175023e 0xcbc3d48726823f)) (q (w 0x26dc54d85668313 0x141428184ed0e36 0x105c08b8b890a3a 0x131a0ccc8510f2e) (w 0x141c03ec18900fa 0x27342bf857d0a76 0x122c248819906b2 0x16f402989248313))))))))) (q (q (q (q (q (q (q (q (w 0x159408e852f1362 0x2eaa029c1750ace 0x1e942e082290ff6 0x6be0ba80fb1362) (w 0x28a20dac5051265 0xc140d7873d0b26 0x632108c513059e 0x6641ac87ed140e)) (q (w 0x2134253845f00a6 0x26c42df85bd0c96 0x1e741088567023a 0x1040c4811f084e) (w 0x2640ba82130a26 0x14e40b8baa8083 0x1404185826701ed 0x1f44bd80f6823b))) (q (q (w 0x47e133842e80fb 0x1f20c4ca050ac9 0x1dda03ec7250fda 0x26da0c6c5130a72) (w 0x55c0a9856507de 0x3741828351140a 0x91e03c80ac8333 0x6340d683050c59)) (q (w 0x4c10980410a26 0x1e142f18baa8083 0x1e0c44b846105b2 0x4cc079418d82ea) (w 0x272425481211232 0x117c22c87910e2a 0x124408c817508c2 0x171c44540f381f6)))) (q (q (q (w 0x19541a287910e2a 0x129c46982d905a2 0x124408c80f30ada 0x21c04480fb02ea) (w 0x5d4029837881e7 0x14041ac806e80a7 0xb643ca87990233 0x8c40c680f300a6)) (q (w 0x3ce10985130456 0x4860ba82450fd1 0xc4c30e83d70ba1 0x3ec24884a90242) (w 0x192c2df8835109a 0xb540ba89b10b7a 0x1e52090c45908be 0x129a0d6c5130232))) (q (q (w 0x6b43cc84910242 0xb643c887150f06 0x26c42de864b035e 0x170440f83e102ea) (w 0x84c07d80f31362 0x28940b040f382ea 0x19541a285c70336 0x129c46982e705c6)) (q (w 0x4860ba84910ada 0xd1402b860f0aed 0x234c07a86550686 0x1d042488121094e) (w 0x144c115873d0232 0x1ccc37a873b02ea 0x6b610980890e6e 0x288c469898706f1))))) (q (q (q (q (w 0x4cc07c85810b16 0x28840b18165026e 0x129c32a860f0b8e 0x1cf2099c1750922) (w 0x4cc3a085130232 0x1cdc418873f035a 0x3cc39d86f50e66 0x3ce02080130426)) (q (w 0x11ac47b83d71071 0x129c1d7815f0566 0x18ec32884a90576 0x181c30684910bb6) (w 0x8c41f583790ef6 0x1dd43b281750456 0x6b63b880870e06 0x1e942e082290ff9))) (q (q (w 0x1a2122c17502ca 0x20d432884a91666 0x5d41bc86090c1a 0x11b43bd87750eca) (w 0x13745ab406988d6 0x288c5d38521050e 0x1ddc38187750486 0x220a126c4170a26)) (q (w 0x49409380430c8e 0x1414028870501be 0x148415984dd15c6 0x1a4121824d174e) (w 0x1cd4381876508ae 0x124420b85130eee 0x14607187710ef6 0x183c159824d06f1)))) (q (q (q (w 0x129c0b18655026e 0x124412280510be6 0x1d940ba83eb0ef6 0x1cd40d687710e06) (w 0x940798779105a 0x10602080130426 0x47c5a689531279 0x21a40a08417022e)) (q (w 0xf4c038405185fe 0x1c9c5af40698406 0x46c1a88355022e 0x65c4f640f380a2) (w 0x2345b684030ca6 0x45c08f8b4c8237 0x3cc1ac8331082e 0x84c289811b00a2))) (q (q (w 0x2b2028c2ff10d2 0x4ac03b89b70822 0xbfc02180ff12a6 0x14402040f38122) (w 0xcca028c0250026 0x168c3c0411b83f2 0x11841c741ad9016 0x1e54388876b048b)) (q (w 0x18140c38244849b 0x9342d181878cae 0x1e5c2d1880e84f3 0x6b413cc2790922) (w 0x24408f800a835b 0x2a62141c80b082e 0x10c07f80910392 0x61e12681870513)))))) (q (q (q (q (q (w 0x12443cb8289101d 0xbec1788283030e 0xc6c0a0813f035a 0x23403441878a26) (w 0x1e042d1870900e6 0x2d3448b406990d2 0x47c024800e835b 0x1cc0468417015a)) (q (w 0x275c434806904f2 0x275c3968b5e80d3 0x144c0c3806905f6 0x61e0a0864680d3) (w 0x148426e8a710e09 0x61c4eb862d174e 0x1a43bb84170512 0x5d410980a10a26))) (q (q (w 0x28620b8a0280d3 0x4c012805100d1 0x8640a940138082 0x46a020c3550666) (w 0xb6453e405186aa 0x46e14f84c680d3 0x50a10cc1750775 0x47a126c0070012)) (q (w 0x4409389b70822 0x105c08f428381b2 0xa460078142823f 0xf3c20242af8506) (w 0x144db88230736 0xabc06e812708ae 0x1fc20b8117023e 0x11cc31442af825e)))) (q (q (q (w 0xa0c09381230156 0x23408f40ab81b2 0xa42055c0ab0286 0x2ae05582838022) (w 0x18ac4c9874d0c2d 0xeac0ae840d066e 0xf5403c83870862 0x208c53b87b50916)) (q (w 0x115c0028427136e 0x45c05580dd024e 0x17042de881f0c96 0x93441482af02c6) (w 0x2640978175004a 0x84c009803f0432 0x47c0298a288157 0xc1403f822b0462))) (q (q (w 0x45c05582cf0422 0xfc10980250432 0x2e2432940ab8026 0x2c0088b4b001e) (w 0x10c12387d48423 0x122c04542478342 0x54c0aa8127066e 0x91c0038073020e)) (q (w 0x234a045c0dd02ea 0xcdc153848b135e 0x1592148c15302aa 0x1f544db804b0c4e) (w 0xa44157c079054f 0x37410981750456 0x1cc12180b08523 0x134a045c2470116))))) (q (q (q (q (w 0x100c0e58653032e 0x22e045808d0122 0x8140cbcae1054d 0x280c108808b001a) (w 0x84c2898117082e 0x45c5018211060a 0x22e1098513082e 0x862102c26712d1)) (q (w 0x4c01f80250116 0x1c40cf408b8156 0x56406f84a307c6 0x10c10a821d02a6) (w 0x1c603b80ad0162 0x2c0078a470e11 0x2ae0ba871b0df6 0x37418282af02a5))) (q (q (w 0xa9c25085788163 0x86614183050fda 0xa440ab848b084d 0xc1406e87ed06ca) (w 0x45c50182110432 0xfc0ba8475082e 0x4c01282130a26 0x12842be408b8116)) (q (w 0xc1429e8365054e 0xe6427185668433 0x1f840aa4247936e 0x26dc096429182b2) (w 0x440aa804900f2 0x13409642af81b2 0x26dc123839501be 0xfcc065806c809b)))) (q (q (q (w 0xb4603283a68567 0xb2c1598a5507c6 0x24cc4fe821d122e 0x1ec287851d0c22) (w 0x1341c98397081e 0x1ee12682ff0346 0xbfc4db85a10099 0x239459182708567)) (q (w 0x50c03682d085ab 0x34c3e642d1849a 0x103c16a83a681a7 0x93403d82b30726) (w 0x34c0a1806500da 0x111c251407b85fe 0x45c0cb828285ab 0x1ac032807b023e))) (q (q (w 0x4c01280d30286 0x2052035c08b05fe 0x26dc123804d01be 0x854570404d85fe) (w 0x1341cb840f0c22 0x135c026407b8346 0x27dc28e404d8566 0xfc414841978a42)) (q (w 0x134207819707da 0x12c05a404d80f6 0x37c10e8399082a 0xb5403b815502b2) (w 0x67a03dc9b70aca 0x1c6038808d16da 0x3644b7821d0c51 0x1ec1cb841100e2))))))) (q (q (q (q (q (q (w 0x131c48b407185fe 0x1ee17f80c109ce 0xe6406f844702ad 0xda42b3856500f6) (w 0x56617f82a7136e 0x245c263829b0161 0xa441f681171266 0x1c40ac841100f2)) (q (w 0x4c012806b009a 0x4aa026c08b05fe 0x3041e389170586 0x159c2b2853b0732) (w 0x1442035c2ff136e 0x2bfa038c3670942 0x69c0d1807100d6 0x1ec4ff406b85fe))) (q (q (w 0x26dc3f685670aca 0x78c57f407185fe 0x38c483407b8ace 0xa140df82c9074e) (w 0xa0c03d845715fe 0x194036824d025e 0x19617f80d30286 0x1b606e8365160d)) (q (w 0x2bfc007800b0321 0x131c4a0407b80f6 0x55408a8a648163 0x2c426b819d00ea) (w 0x1d625082ff00f6 0x4416581e10245 0x1ee03a80d901fa 0xe4c250806d00ca)))) (q (q (q (w 0xbfc0ba806b00e2 0x194157807480db 0x86403883930942 0x5d4036806b05fe) (w 0x22c0098025009a 0x1960ca893c809b 0x15b2036c2ff00f5 0x3ec248846105b2)) (q (w 0x1cbc3a987490ea2 0x291c3cc407582ea 0x22e0c682d900f7 0x14e0ba821300a6) (w 0x1ccc3a089830e6d 0x8c411780530e76 0xcf43cc40538426 0x3ec0d787e905b2))) (q (q (w 0x291c39b40c182ea 0x302069c1750e82 0x14e10980d300a6 0x8ac114808b035d) (w 0x84c03a80d300a6 0x5d410987f502ea 0x224c3a84053807e 0x1d60ba890b0e5e)) (q (w 0xb64280806f0f29 0x1bdc0d7408b8a26 0x264c30383370116 0x4e40ba87c90b7a) (w 0x28a424582b08117 0xc2c26e8267071e 0x20c439e84170fca 0x225c04586f50e66))))) (q (q (q (q (w 0xfc03a89b50a26 0x14e0ba821300a6 0xde407a83450e2d 0x183c09088d31442) (w 0x195404480870456 0x124423084a70266 0x1d343a987490ea2 0x1d60ba86f90e8a)) (q (w 0x1ee0ba807b0f05 0x9cc06c80fd1675 0xc843848451025e 0xf4c2fa862f0fbe) (w 0x1fa42a18607045e 0x1e0419e89c70512 0x22e28981750f0a 0x18ac1d5848f0819))) (q (q (w 0xcec2e58453094e 0xb8c173881f0c96 0x23bc2e085bd1326 0x1e8447a87190f26) (w 0x5d40458139148e 0x1f7a045c4610132 0xef2060c22f02be 0x58c50f85570762)) (q (w 0x1e9c32887b50182 0x181c305860d0b7a 0x1e1419e89c711a6 0x5d43bf87070ece) (w 0x572060c0f908c2 0x11dc13c844100e6 0x49c19b827d0096 0x3741da82c90246)))) (q (q (q (w 0x1c6a025c17505e2 0x304523804b1406 0x5d404580e310c2 0x12e03d84170a26) (w 0x11441b685250641 0x1e9c40f85550a9e 0x5942df85c1100e 0x243a045c46102ea)) (q (w 0x4405540c182ea 0x3040988a23050e 0x1d9c3c2833d0a0a 0x2ae115877f0e0e) (w 0x3042e0836d0cf5 0x218405581390fa6 0x135404580e301f2 0x8ac1138ba70a42))) (q (q (w 0x1ec230804b0486 0x84c03a86b1082e 0x11844fa404b82ea 0x1d143a487510e9e) (w 0xd9443540758df2 0x5d450b806f06ce 0x144c3ca85010f06 0x285c506407b8426)) (q (w 0x1ba045c1750426 0xc2c136811d06ca 0x144c2808781082e 0x34e42083788157) (w 0x7c43e987c70465 0x66c0d5858100ae 0xb3c17382cb0b12 0xcdc19d833901a6)))))) (q (q (q (q (q (w 0x286c303405782ea 0x4560ba83770182 0x123c30b862b0819 0x114c25384310756) (w 0x192c25c83e108a2 0x17042de87a7103e 0x4e423087a111ea 0x122c08d857c823b)) (q (w 0xc9c2fe8651094e 0x9cc03f822f023e 0x12e41c580568243 0x7c4247883b0912) (w 0x192c19384a70316 0x16f4403884d0f4e 0x4843e985bf0b82 0x3d4164886104e6))) (q (q (w 0x105c08e80e301f2 0x45419b80d3059e 0x22c04c80ab0272 0x1ec230821302ea) (w 0x144c012804b00ea 0xfc02680530426 0x1ad202bc1750026 0x144c280879500de)) (q (w 0x1ec230882680f7 0xcdc1b687a70c96 0x1f4c06085c10b7a 0x9241158a3b0272) (w 0x144c025807500ae 0xfc0ba8213004a 0x4e009804d00a6 0x12e2818305054d)))) (q (q (q (w 0x45c10289331742 0x283a026c4d9082e 0x14e5268567004e 0x1343578bb1059e) (w 0x15ea02bc4d90426 0x14041a0807d0aba 0x84c289878900ae 0x1ce407d878b066e)) (q (w 0x15e0098773004a 0xd043c484d900a5 0x21442140538a26 0x4c17f805280eb) (w 0x4c3c580570426 0x144c026878880a7 0x94029817b009b 0x14e009878b0426))) (q (q (w 0x84c09e804d0d5d 0x14c3c5802501f6 0x15e00987730e72 0x1abc08987cf0279) (w 0x1f6026821280f7 0x1dcc109802500f6 0x4c3c582ff00a6 0x4bc538405380ae)) (q (w 0x99c03f852102ce 0x1e2a02bc417023e 0x14c012817b00fa 0x8ac46b40538026) (w 0x1a607d80690572 0x16f405986071315 0x64c48c80910086 0xcc4197812f027e))))) (q (q (q (q (w 0x1abc4d1806904e6 0x1a610980fb1762 0x2e8203dc26d076d 0x1a4045c35506a2) (w 0x105c289878900f6 0x171407d8bb10d5e 0x4c10980250e72 0xbc419540698a96)) (q (w 0x12b40a3832f120a 0x14c44f4852704e6 0x19dc3be878d0846 0x1dcc289878900ea) (w 0x1d6109854b013a 0x2e8407182fb1319 0xcdc1aa8351027a 0x84c289878900ea))) (q (q (w 0x1dcc02980690d5e 0xa0434440758026 0x1ec04589a30e1a 0x84c28987890512) (w 0x14c03480750117 0x27a2034c0130ee6 0x9cc29882b91102 0x1d606e80270556)) (q (w 0xe6421584570895 0x13bc27886f30b36 0x2b42028079029a 0x6840488043074a) (w 0x1d44418a9b027e 0x1df439c87731346 0x37401381190f1a 0x1ec20b8a031742)))) (q (q (q (w 0x1ec5018ba106a2 0x84c2898789082e 0x1dcc39c80fb02f6 0x14c2a580250b8a) (w 0x1c32029c01300d2 0x5ea03ac141027e 0x14c00980690116 0x1d2c116877c80a7)) (q (w 0x16fc2e088070ff6 0x1df409c82131232 0x1dcc39c80530e96 0x20641b940698026) (w 0x21bc0b3822b0462 0x9419e804d0b8a 0x1ce43be81390426 0x1bc3c4404d8026))) (q (q (w 0x22e3c685130a02 0x3ec034817b009a 0x1d2c3b982130e72 0x1df2055c01300a6) (w 0x6fc16840c1948e 0x2bfc5d0806d0196 0x15fc01383e907e2 0x1c41c984a10afa)) (q (w 0x151a035c2ff00d6 0x1ac280857b004e 0x84c01280c10f1a 0x2ac00980530e96) (w 0x14c433989e880d7 0xaac13983230bf2 0x2e84178802701ba 0x1e2420b807b1406)))))))) (q (q (q (q (w 0x1f43c5877d0a26 0x4e43b98213067a 0x1ac0bd808b0efa 0x1d2c10980250156) (w 0x1e22035c01300a6 0x2e84036c51300f6 0x1343c6836706ca 0x1d2c109806902f6)) (q (w 0x1ce407d806b00a6 0xed2026c0130ee6 0x2e8417d877d149e 0x3043c6836706ca) (w 0x4c029874b0426 0x1a6026806b066e 0x108c19285f708a9 0xe6c26484fb03da))) (q (q (w 0x1c341e9808d080a 0x199416480e301fa 0xa245d082f10536 0x1b43c484171406) (w 0x1df43b982130a26 0x134034817b066e 0x1d2c3be813900d6 0x1b94009c01300a6)) (q (w 0x11240238040809b 0x231416783050422 0x115c574879d1246 0x1bbc1f2869b14d6) (w 0x144c37584d90db6 0x10600980250426 0x140c18288f30c35 0x2e244998acb09da)))) (q (q (q (w 0x10408b8417174e 0x84c28986eb09b2 0x279420240418026 0x1a042a9839b0cfa) (w 0x118420b84230a62 0x4fc2e68010808f 0x105c03d8ac91406 0x26e416c817b008e)) (q (w 0x144c37580410dda 0x4c10986e30db6 0x4c377804d0922 0x1baa023c0130dba) (w 0x136289850100de 0xb64069805382f6 0x1b8c31c86ed08c2 0x4c36d80130426))) (w 0x47808e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14564114486),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,864786796234940447),(16,12483739734),(18,105564794527897),(19,134702322532448),(27,136901547131049),(29,693282995252667918627511648273),(31,12886425686),(32,41875732662641658345457048024171339841),(34,26296202859679909463449626),(35,3894688164368436972888586354901040),(37,9187546001335584497809),(38,1139514069548916766),(39,1049431082355728518),(40,102815948292235),(41,9334899213764261060638),(43,86445095963940259560153110),(44,16980344949),(47,66498447197157976790171792),(48,1121530462466408600),(49,111611974123661),(50,828762946549137542),(58,102814740168800),(61,15503532177),(64,37782510941183411803652118),(71,842269348726972551),(78,1139547057784578231),(79,648567827518971919),(80,1417361),(81,8276094665860160089353457924046865),(88,6789226076824514396306),(94,792729753027199111),(97,307039355139028688265558687778),(116,10551749296938616569873),(121,75262532177540936505630855),(123,129754453082280),(129,12215058583),(130,842273197621723275),(133,46528578015425499687714604745322807304),(136,86441553675605619815735313),(139,16711491729),(140,139103724593297),(141,134702188298408),(152,117570471193471488694116358),(162,96218677321867),(168,788225053955334286),(189,9664208929),(193,106114214731921),(195,102814740168790),(196,9187451429043555442842),(199,23757373539),(201,94018043199622),(202,98416089710726),(204,9187320821354215981209),(206,92918531571846),(207,95117554827398),(212,136355079839911),(214,69520134538887693346373800),(216,842269349196734606),(217,116561655505037),(218,136904701509805),(220,47282154250255),(221,1121523315976298665),(229,819750800968704134),(230,1035923583082487942),(231,1035927981128999046),(237,824254950418882710),(247,15570837649),(249,1342097980676988938),(258,15570673809),(265,1425454),(271,53332085841953),(273,136904701354157),(290,2454424131129712075313416147058720),(293,136902151176361),(294,12483518599),(300,810745251450986582),(322,102266662445202),(324,1040432129505370247),(329,114859759342597481028821024),(331,42041865869788649774735372908692160528),(340,13651113082135461191735),(344,16980345013),(346,16980189360),(347,13960224941),(361,1121502422705283232),(365,14020088509750865256508),(366,710652844971044110869247524896),(368,11806208973589042167833),(373,1292566082363932698),(374,136903157743785),(389,16980246704),(395,160950341171361687691292172326),(415,19647258443769736931434535),(439,309521584107519482296655028257),(440,96768768688267),(455,2069045967748743301938436611784736),(456,14794739153262386675778),(464,1468229558448218118),(470,1139547057783881814),(479,6863017558368784343209),(481,1135044009792250057),(486,181424519471114),(495,6899906536868456636566),(496,188022327369750),(498,12886081569),(511,127008761274534),(528,136904700764249),(530,1116992773347090489),(537,139100771688602),(539,106115557032022),(557,1116998270905163831),(568,139104060121269),(573,16644776088),(574,10201538649),(575,138553901154351),(589,36573843362462369485094960),(594,12987070831177367224400),(599,100065759379479),(600,1884387),(606,819738700904062999),(609,15168135341),(611,98968060395688),(628,1117022465396703432),(635,1040432681274704047),(650,26106183726),(655,129757942718631),(665,1693419986251063352),(666,9187519004480590168217),(675,1117027413601517748),(683,123315045737123898500644930),(684,139104932429854),(704,14351864145614343323654),(705,136904701575352),(706,68725987057750),(708,14315123789751604543522),(709,14942159955973048975366),(710,15089733908562725388294),(711,15089887040847405711394),(712,8744319704670000349234),(713,136904701223057),(715,3514655),(716,3547451),(719,828762947891437703),(721,1040432681274515591),(727,3350805),(729,3449113),(730,3514649),(731,3547417),(732,3894532158230640210926681496739865),(734,3383583),(738,1116998272918749241),(739,3547423),(740,14020088509750529630285),(741,14647165183078376472610),(742,846779546430816403),(743,14499591248083033849922),(747,2711851),(748,1121498024323154006),(749,3383607),(754,37783396371375504784556064),(757,129755929501869),(758,26599578080260235488075790),(760,3547447),(762,3383611),(765,13557440685),(767,13872496542762679066649),(768,75259211232127380304953374),(775,3547457),(777,309517654212968340240143417392),(778,3187015),(779,14647165200672710262850),(780,127008761110663),(782,15052993570294320398402),(784,1765467133854670854),(786,3689727158897085054986),(787,1121531011081502901),(790,98967925956694),(791,3383639),(793,29319845736440270485192726),(794,3514711),(796,139104931405854),(797,3383643),(798,2842911),(800,3514715),(804,80273610948638),(808,3514721),(809,1035908187906162790),(811,1116972981198831736),(812,86441553801713006451875865),(814,828762948562706598),(815,16980426922),(816,6752197464743073595478),(818,103916131229862),(819,121509995192496),(820,27808651527870649867649038),(821,4464634531228745654297),(822,103366643826861),(823,176483629695074),(824,3416435),(825,3449203),(828,1121493071084306448),(833,12618689905101525147670),(837,106114483224721),(839,1040455771153162409),(840,27808651491856696322809878),(843,3383667),(848,102816082411559),(862,684627416971264024),(863,127558852468871),(875,96218677297287),(876,100616522227742),(888,1044962120431968425),(891,11806208971939372072975),(893,837768498281513018),(895,864771402066083904),(896,869298093920878737),(898,98967590600790),(900,80273610948698),(902,80273610948704),(903,71334297747781722267123744),(905,810743601982406702),(909,1135006073687965820),(910,96218878656654),(915,98967590625448),(916,1062973769357050028),(917,103366643802251),(973,14832836817),(974,136903694557337),(975,1139514622124294230),(976,10551947470165694996502),(977,86447346525242053827764246),(978,19647110820264355939139598),(979,3449209),(981,36574286156377732283760672),(982,837722313356206107),(983,114362766901263),(984,36574286124867380446691360),(985,36574286124865180886564896),(988,1396148323836420118),(989,56826413437437686773571754),(990,100615380738099),(991,14228791441),(992,129757540417736),(993,102816082608270),(994,828762948495417479),(996,86441553801713007995387935),(997,1121530462130839705),(1000,10551947470165694996494),(1002,9187397382547881271432),(1003,11437526296992653131814),(1004,1121523864255791257),(1006,10551974489564368805902),(1009,98967926202454),(1010,16980443344),(1011,16980394186),(1012,19647258394216945615552526),(1013,10588976081698453446681),(1015,139100771729562),(1016,80273610948694),(1017,2535541388330389455694742132350993),(1019,136904768422064),(1020,106115221495968),(1021,3449143),(1023,1121515066819469342),(1024,6936818046012461826194),(1025,29319845736440270149992480),(1026,1896143544348737592),(1027,3416379),(1028,102265319989334),(1030,37783211994021605724012570),(1031,1134987379708313724),(1032,4482665091494842210709194974445600),(1033,139104932823221),(1037,15237857384429781942370),(1038,2810167),(1039,3449175),(1040,2810143),(1042,3088727),(1045,869298093920985248),(1046,1116998272918667321),(1047,1040432131183337622),(1048,136351656386614),(1049,12654903332112488210463),(1050,3416445),(1051,7121285487298574753916),(1052,14315123807345938333762),(1054,869297544769192109),(1055,103366643826827),(1058,941363385345630350),(1059,106115490054319),(1060,75264229323044360119787688),(1061,1414163272303042586),(1062,3416411),(1063,27506309415048039130251290),(1064,1135044010932404326),(1065,15839223947),(1067,134702725259445),(1068,1040432130981970062),(1069,126450683011155),(1070,783706608773414958),(1071,6899906541266771706006),(1073,11806461178467179749408),(1074,134702658117778),(1075,846779546565255338),(1076,842274297670213779),(1078,136904701657289),(1081,1116998273120706712),(1083,1711436585998450748),(1085,7084382987553988771984),(1086,1715907196183052320),(1087,37783211921949166198521888),(1089,102816753819802),(1090,37783396497499936803749944),(1091,2028448957264014187361744988487686),(1092,2028404384168011861222355525255174),(1094,15167873163),(1095,138555109056542),(1100,1736913),(1102,96718529974000387191210001),(1103,16980394154),(1105,102816149790862),(1106,139102985822269),(1107,2821381859627354278522930420153429866735468574),(1108,1666385743700254775),(1109,626468993438280442822187745312),(1110,139104060407989),(1111,103915594293390),(1112,96218677321870),(1113,106115490046121),(1114,129757875929289),(1115,1851597),(1116,96218878623886),(1117,788210208736329814),(1118,1896143544348508216),(1119,113648325319747525983797278),(1120,1139544860908855483),(1121,139100301697054),(1122,1135044010866049236),(1123,13872496542762007986201),(1124,13872514559909296537625),(1125,1121515066820534441),(1126,106115020226720),(1127,74960522106096258303393944),(1128,16980320460),(1130,136905573990569),(1132,6715398548333900587023),(1133,1292586425544015904),(1134,10551929440923711389721),(1135,828762948898046099),(1136,16926990841650492131688462),(1137,129757875806377),(1138,136904701509808),(1139,3579060207452397232153),(1140,106115490054297),(1141,100067437764751),(1144,931027631282565655659077173273),(1145,134702725243050),(1146,29319698112917294823981078),(1147,12765709902292852490266),(1148,29319845736440270149648410),(1149,4280086028447740739658),(1150,1139540462862344379),(1151,16926990841650492131721238),(1152,1544752266454679566),(1153,26599578134303431016497166),(1158,106115422945433),(1160,139104932602040),(1163,8486331036855090659496),(1164,10551929453568162258970),(1165,3615971714397513334806),(1166,1121523315976634537),(1167,1135043453593067613),(1168,1540281106246066198),(1169,136905574113496),(1172,1540281106246066246),(1173,27506309415020548453507086),(1174,11437373169657520209951),(1175,9003002018649834406041),(1176,356564513825117191231429148688),(1177,136905037242576),(1178,101167352135815),(1179,1121530462130938039),(1180,36573400654127492019470361),(1181,1292583676697788442),(1183,10588994101595125514272),(1185,139104597278907),(1186,12618009843415447429145),(1187,792729753094414482),(1188,101167351095319),(1190,36573216146123571549315086),(1191,12617969311018800898073),(1192,849303339624973870246088081440),(1195,1134986277444886544),(1196,1666395640714379335),(1197,138544975421470),(1198,931024605758134528723592339478),(1199,10551929440373620023313),(1200,86748101947868244244430873),(1202,1288114707726852118),(1204,15570698413),(1205,37480131907821365445066818),(1206,114857140314784724117061689),(1209,16980353224),(1210,139104060244156),(1211,13959536745),(1212,3394610784962370650134),(1213,846779546498138285),(1214,106115489857681),(1215,42041865988657191188017766789421580432),(1218,10551929440923711381518),(1220,1139547609419415733),(1223,42041865760835721070189446368644685856),(1224,309514329630169990504271577119),(1226,1715924790516842528),(1227,139104932913360),(1229,15435825199),(1230,16980320457),(1233,12617998475),(1235,106115422855322),(1236,11437508292489815449622),(1237,8560329705972183711912),(1238,837770147146154130),(1240,10551929453568162258958),(1241,139104931422238),(1243,136903761952921),(1244,76171476657679193709215774),(1245,1121502421899804825),(1246,1135044010798981336),(1247,138555176976585),(1249,2988710328605905862662),(1250,11806479192865622130720),(1256,846779546498138282),(1257,344404971363210954617522851748163382165536),(1258,1121515068766740661),(1259,102816619602074),(1260,16980345005),(1261,139104932790441),(1262,16980246633),(1263,7084346957107501006992),(1264,16926990841650492131713038),(1265,1044956623813607624),(1268,1666395639909113906),(1269,1121530462130856089),(1271,16980582593),(1272,869297544769175725),(1273,851282596503937190),(1276,1121515068766748853),(1277,222849156487367540645478612998),(1280,139104865386669),(1281,13960061073),(1282,134702725243034),(1284,96218677125262),(1285,127557308981417),(1287,138554908549300),(1288,57128644878783260614418486),(1289,1139544860908757171),(1290,29319845736440270485192730),(1292,102816284008602),(1295,123615100291544634567647238),(1299,102816485294234),(1300,819754099772031030),(1301,1666400589724794962),(1302,103366643802266),(1303,15436693674),(1304,12765561280206345822239),(1305,96218408689806),(1306,14020088509751603503195),(1307,1044962122311000233),(1308,37783396371375504717447200),(1310,12953493657),(1311,106115221594272),(1312,1049465169229701263),(1313,1040428282691272873),(1314,103366643761299),(1315,37782289463144991374442527),(1316,136904701427878),(1317,1589820702147141654),(1318,136905574113464),(1320,616564265231091863081573466134),(1321,19647073926779507122053142),(1322,98416425255046),(1324,1040432681274695830),(1325,788210208669253766),(1329,127008157278374),(1331,869298093786661009),(1332,106115422945453),(1333,37782510927672060481372190),(1334,96718677547955175890878481),(1335,136904701657254),(1336,130304678666394),(1338,16712040649),(1339,12617969311018801094687),(1340,11745468558),(1341,15168020650),(1342,26296202859679909463449614),(1343,96768768655375),(1344,810744701695393960),(1345,56826413423925238221193362),(1346,846779546095444138),(1348,98967590600734),(1349,139104865444013),(1350,1139547061005811892),(1351,15839576234),(1352,864790096045736000),(1354,102816283992218),(1357,102816753819818),(1358,101716571013289),(1359,127008760971335),(1360,9334894774494990540970),(1362,139103389049005),(1363,139103388950701),(1364,842269349196808334),(1366,6863013050369096958087),(1367,16980443312),(1368,9297978721614351261750),(1370,869297544769216672),(1371,869297544567840928),(1373,124258371461295),(1374,1121502421899878560),(1377,15168037037),(1381,98967925956638),(1382,136905037242544),(1384,1139544861982548149),(1385,139104932552885),(1386,136903157817513),(1387,1121523865061089449),(1388,16980541628),(1392,1679530),(1393,130307766149332),(1397,1121502422638190765),(1398,9150404799260976144438),(1399,1121523865061171383),(1400,1139516820879220912),(1401,16644243545),(1402,869298094457921712),(1403,869295345208991904),(1404,869295345141883040),(1405,1103483076057931942),(1406,96768768655499),(1407,837770698043064486),(1409,106115557031966),(1412,106114953125918),(1413,1121502422503882782),(1415,127555698098265),(1417,6936818041062713122950),(1419,14564303000),(1420,58337607596433073048486056),(1421,7121276478999942758446),(1422,69520097627382948394500263),(1423,8523233532751855911081),(1424,6863017558368784359593),(1426,1121523863249158325),(1428,9187523484988258820246),(1429,869295894427861022),(1430,54408119017795615619891334),(1431,1116991675178483832),(1432,188022931521558),(1433,138546586230870),(1434,990897483285495872),(1435,103366643810479),(1436,96768768712870),(1438,7121294495597609738408),(1439,846779546229465235),(1440,139102986444987),(1441,127558583976107),(1444,9298276004824792498293),(1445,124806650757288),(1446,842273747646120104),(1447,6641602578041531351174),(1448,869297544769167533),(1449,869298094524981417),(1450,12617982822367774367769),(1451,130304208863318),(1454,1022417732472488078),(1457,6899911046515666509959),(1458,124806852108455),(1460,12618117932005862875158),(1461,846779546699481258),(1462,101167351849095),(1463,9298262511619103187123),(1464,824254950485901447),(1466,1040432681274720431),(1467,8523238036351483216022),(1468,1135044010865787060),(1469,9298280536463375761577),(1470,9187577554575019221164),(1471,8375664084311025746090),(1472,1139513522210095258),(1473,810742502202212376),(1475,828762948898177171),(1476,9187519004478308466856),(1477,1139534962619678888),(1478,139100301918376),(1479,1139516821147631786),(1481,1139544861982597307),(1482,869293695874465960),(1483,100065758928919),(1484,15435743279),(1485,126454038126616),(1486,15435776047),(1487,136354877866031),(1488,98967590600800),(1489,102264782405655),(1490,79167052046361),(1491,15570698385),(1496,19647110815760756311769105),(1499,5030413952051843145603268814831641),(1501,139103724503209),(1503,16980082864),(1504,139100838822061)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2066881 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ec07989a30c91 0x1b8c3ff845714d6 0x1a637782ff10d2 0x280c32480fd07bd) (w 0x1bac20b807b0512 0x1bbc535817b0a26 0x268c37186ed08c2 0x18e404e406980d2)) (q (w 0x94009821300d2 0x11e00980470dba 0xe6418289b713f1 0x14842718a890a06) (w 0x105c5d381171406 0x4c02086e280d3 0x13f4447836e8083 0x105c5d3852109aa))) (q (q (w 0x92434d82431372 0x104035c6ed0dde 0x4c10986e300db 0x140420d897480df) (w 0x1b7434d806f0616 0x84c02382490486 0x12443cb406f8026 0x1f629f87ca80e3)) (q (w 0x1b8c121806900d5 0x84c02382490d36 0x26cc04e40698026 0x11c03780690dba) (w 0x1e9c45f40478026 0xb6423083730c16 0x1b6c19b80410dda 0x2a22020c0130dc6)))) (q (q (q (w 0x102034c35506a2 0x84c37186dd00da 0x552020c0470026 0xd44382406d8f36) (w 0x4c1ac86dc80df 0xb1a020c041008e 0x158c23981dd16de 0xbfc272879d0fee)) (q (w 0x4c020804700d2 0x5ec03d86ea8083 0x11843778a6b0a26 0x10403486e30dda) (w 0xd6402380130426 0x10600986dd008e 0x105c565804b0a39 0x180426c817b174e))) (q (q (w 0x25da023c5130dd6 0x5ec24d8613082e 0x1b944dc849100d6 0x1bb423086ef067a) (w 0xfc02386ed05b2 0x263a025c6db0636 0xfc36d804d07ca 0x84c02586390636)) (q (w 0x12e02080250026 0xaa2026c5031265 0x108c29640698a5e 0x1592035c4ad04ea) (w 0x11c109406980d2 0x11e02080250026 0x8c05f813b1385 0x24842428483094a))))) (q (q (q (q (w 0x18bc31d86511252 0x21dc211868d0d26 0x118436a86e50922 0x8e37786ed067a) (w 0x22e2fa868d10ed 0xfc00980470045 0x229a011c0410636 0x4c109863900a6)) (q (w 0x12c020831b007e 0xcfc18b40478046 0x230a025c2d904ea 0x1b6c453817b06ca) (w 0xc6c31c86ed0096 0x105c290404b866e 0x4c025821280a7 0x11c020831b007e))) (q (q (w 0x4e00986e70046 0x4c3af85130e3d 0x10608b8b888047 0x2942023c1ab153d) (w 0x14742568503136e 0x8c426c8041082e 0x1d5c398871f0846 0x140456840418eb2)) (q (w 0x149c29785310ec6 0x1d0c548865b031e 0x9dc13a8a030b16 0x8c415e807b082e) (w 0x18dc31885f10ce2 0x1d5437e84231242 0x11843ac87570976 0x1d5c07d80410ec2)))) (q (q (q (w 0x1a9c04380890e62 0x10638f86df010a 0x12e29a88b7136d 0x19dc044c5c702cd) (w 0x1ae07d806b0272 0x45c10281991521 0x26c40b383e5025e 0x23636f875701f6)) (q (w 0x207c293842108a1 0x2342df85c10ce2 0x12b426c806b0e86 0x3ec3ac84230096) (w 0x1b7c02087310eae 0x94009875b0046 0xaac13989e88097 0x3741a888830a62))) (q (q (w 0x4645488763140a 0x4e403d874300ae 0x26c40b383e5025e 0x18dc31885c70ce2) (w 0x1cc407d87591242 0x9401186df0082 0x1d5c025876108c2 0x132012c0130eb6)) (q (w 0x10623989b71132 0x9417f84d90ace 0x21a4394404b8046 0xf4c18586ff042a) (w 0x140427a84f307ee 0x2524296404d8b46 0x108c40f86731242 0xac403d8a9080af)))))) (q (q (q (q (q (w 0x1214245897f13b2 0x108c36f87430272 0x1bfa035c7590eae 0x1404035886910a6) (w 0x13425680570c7e 0x1d843ab84610b46 0x2804548404d8eb2 0x13602682fb05e2)) (q (w 0x1ca409c84fd1019 0x50437f406b8e86 0x18fa046c86913ae 0x4e4256848500ae) (w 0x2a44046874300d6 0x1b7c20b807b1406 0xa243ac87570846 0xbc40508a9080af))) (q (q (w 0xe3c1f2805705f6 0x1343b185310922 0x1d6425d87550dfa 0x94011875708c2) (w 0x4c3ad804b0ec2 0x8e10a87268027 0xcc419a834b0e4d 0xc0401189d0804b)) (q (w 0x5fc1c18381060e 0x44058404b869a 0x3c4d58652809b 0x15e28c800b0022) (w 0x1ae137834d0705 0xdfa046cb210709 0x103c290409d9642 0x72c1ff86528143)))) (q (q (q (w 0x3c005801109f6 0x28f41af8b4b0e4e 0x2ae00982130a26 0x2d2c28980570e51) (w 0x28f40bf838304ca 0x15e05580130426 0x12e02b804b0025 0x9ac02bc17f0709)) (q (w 0x12e009804b060e 0x1baa055c9b90dc5 0xd7c02640b18a26 0xbdc51e88e9017f) (w 0x1fca060c0130096 0x243404640cb82e6 0x3040d282f702fe 0x15f2009c0130096))) (q (q (w 0xd94025c53d00c2 0x5d40b786c4811b 0x5d40bc86b88183 0x2eec0f28afe81a7) (w 0xac41ac8a91037e 0x22d2079c57f13b2 0x1d7c07989730826 0x25aa079c5130a02)) (q (w 0x129c20583db0862 0x5942de864b0956 0x3b404f86ad129a 0x2c38440f58ece) (w 0x2e0a07cc011001e 0x5cc0b7869904c6 0x456042892a8227 0x1e0a08cc0ed052e))))) (q (q (q (q (w 0x2bcc08c40f581ea 0x15ac07a82250026 0x3d6112801315e6 0x1b1c36588110561) (w 0x4c57980f50d76 0x99402683ad044a 0xe041bf818104d6 0x22aa07ac3630a26)) (q (w 0x2f0208ccb2f0a02 0x2bcc1b1811904ca 0xb3c17782f50026 0x244207ac22501ea) (w 0x1b544e9411985f2 0x1b9437186e10a02 0x4c08c8af301ea 0x3d61b18513044a))) (q (q (w 0xbbc17a81131611 0x4660b483810706 0x4c079836301ea 0x60453340f3844a) (w 0x476179898881eb 0x27a208fc727171d 0x3d434d41218a5e 0x44435541279512)) (q (w 0x1dea09dc0ab0267 0x16f432584a70922 0x3d409dc7470276 0x3d434c413d8e0a) (w 0x4e408888dd1706 0x124415b871a8287 0x192c25584a7080e 0x21435241478b7a)))) (q (q (q (w 0x2e8c07a815582ca 0x2ac0a381430df6 0x2bcc1128013027a 0xbe417782250026) (w 0x3e407a86ac827b 0x28c29b858e8287 0x16cc32585530076 0x5942e085bd0f4e)) (q (w 0x1dc40768207010a 0x1dfc07c87830286 0x1e1438386cb0ece 0xb3c11280130156) (w 0x2bcc09e82f905de 0xee17c82250026 0x44c35c8177024d 0xbbc01d81690706))) (q (q (w 0x1a6201dc2250026 0x44609c811111ba 0x4460888ba302a9 0x44e3cc80ed16d1) (w 0x192c25384910da6 0x4442e085bd103e 0x894009813b0156 0x49e112801315e6)) (q (w 0x4ce3a381330dc5 0x1bbc35c846314d5 0x19542e381330222 0x13209dc2250026) (w 0x2bbc1328849053e 0x55622b813d926e 0x1b8c3bd86ab0196 0x45436940cb8e8e))))))) (q (q (q (q (q (q (w 0x129c248895b12ae 0x49c09d80cb02aa 0x2612065c2250026 0x1b943658771013e) (w 0x89400986550b8e 0xc01c810a824f 0xa1c28984530742 0x16cc40f804d0c2a)) (q (w 0x125c2e082651072 0x5942d783db0816 0x3b405184ab094e 0x1ab43b8809f08c6) (w 0x1e1436587670efe 0x60406581270dca 0xe040b482250026 0x272001c03b06fe))) (q (q (w 0xe00181a505ea 0x2d344eb813f1001 0xdfc13280f90073 0xe601c871a8077) (w 0x129c22b813d15e5 0xdfc13280390922 0x1b4c231877a8073 0xc01c803a813b)) (q (w 0x148a01cc2250026 0x5942e08265117a 0x1e0c3b880ed010a 0x101c36580f90286) (w 0x8940098af30956 0xccc0a389648077 0x1dec38d80ed03f6 0x129c01d84910da6)))) (q (q (q (w 0xbbc17c80ab15e6 0x8940098039059e 0x24d408040398006 0x275c13d813f0592) (w 0x27e132804c8077 0x28e35580e90dc5 0x894009803b013d 0x2d24463403b86fe)) (q (w 0xb3c5c18b2f0e0a 0x32e09789a6813f 0x24c435540e982c6 0x21407a8af30d6e) (w 0xbe4055809f01d2 0x171c3d3803b05de 0x4c01c86550c9e 0x4644598003044a))) (q (q (w 0xd6c001c2250026 0xe405f80028073 0xee1af80f88073 0x1bec07681470f41) (w 0x2bcc1af84371706 0x89400980ab0076 0xe417782f9069a 0x5bc5c140398006)) (q (w 0xe41ad8b0306be 0xe600182250026 0xee13481811579 0x27e13481810709) (w 0x1e0205fc1110265 0x3a60d28513163e 0x124436981130ef5 0x16f440f864b094e))))) (q (q (q (q (w 0x2bcc07480bf0b82 0xd3404f824b0156 0xbd400182250026 0x5dc35c40038072) (w 0x5bc34c40ab82e6 0x27c055c0ab0d36 0x4c01c82f50006 0xbd43fc4003844a)) (q (w 0x1d5c23185b88073 0x1b143b186df0182 0x3cc00182250026 0x27e29f84788007) (w 0xa05fc18112f9 0x140439440e986d6 0x3d641087a081e7 0x2c7c258410b9242))) (q (q (w 0xd7c1bf4111834a 0x604404411384ca 0x1d4c09c87848233 0x4ce0c0868a824f) (w 0x4ee17c8aeb0359 0x4f6007800b169d 0x2bfa0a1c0fd11bd 0x1af20a3c917163a)) (q (w 0xf4c0324155827e 0x1b0c231874682b3 0x13e0f5804e82bb 0x1420afc2ad0979) (w 0x46401f40518282 0x5061798b288233 0x2dea0b1c0d1167d 0x5c45d84167834a)))) (q (q (q (w 0x62e17e8b1e82f7 0x62a0c6c3c10785 0x24a43b2418b834a 0x65419a418f870e) (w 0x65e10d87268323 0x2bda08fc4c7023d 0x3a44cd419984d2 0xd2c1a48b2e8337)) (q (w 0x6b61ad8ba08343 0x6520d7c3e10ec9 0x11843a541eb8502 0x34408041f18e8e) (w 0x81604a865681a3 0x84c12f88cd1501 0x11843bd40398072 0xd7c41542078f1a))) (q (q (w 0x8661af8ba08423 0x1b9a10dc1a5077d 0xbbc51f422781d2 0x8be17a821a845b) (w 0xe120f8c1f10ea1 0x8d4197423384ae 0x2bf2123cb4d058e 0x34c36f4263836e)) (q (w 0x53c05742678182 0x265416d414f8166 0xa040c942698922 0xcd213cc3330662) (w 0x642141c1ff0502 0x55a0c8c28303fe 0x96c1314283830a 0x96c0db823a84c7)))))) (q (q (q (q (q (w 0xa4628982128513 0xa1414bc29f1425 0x17e0c2805e854f 0x17f41ba87bd0645) (w 0x21f42b841858c1a 0x57e0af84ae855f 0x1212159c45b0e61 0x1e8431e82b78272)) (q (w 0x1b345d286e685a3 0xd6c16940ab8156 0xe4c1ca84a285a7 0x13942828a8885ab) (w 0x199a16dc5230a42 0x23345d042e387ce 0xf8c2fd82e285cf 0xc4e13788cc85c7))) (q (q (w 0x2b5a18bc2d31741 0x232c55e431d89ca 0x28f438d431f8612 0xc1c11941838306) (w 0x146028800e8467 0xdd412183371509 0x5d436d432186f2 0x14044ba43258e72)) (q (w 0xcae272851c8653 0x2dc2045c08b0645 0x57c36d43398056 0x208422a415f972e) (w 0x245c14d8146867f 0xb40e7413b8276 0x8ec520823c8683 0x6e60dc86aa8687)))) (q (q (q (w 0x1592187c2a5061d 0x2ba1a2c2f315f6 0x79410d40af80ee 0xbcc57d8a4c868f) (w 0x1c006810086bf 0x10c4062888686d3 0x10ec05c8886818b 0xdbe29d892286db)) (q (w 0x5821b9c5051599 0x2e6072810d0172 0x52c092879b0159 0x171c0b240ad829a) (w 0x11a44b088dc81cb 0xe6422185628297 0x1384266886d03be 0x77e2488482829b))) (q (q (w 0x1d621bec1c30f85 0x2540ca43939242 0x33c19a41958dae 0xe5614082c90502) (w 0x2da42988825118d 0xe001875a874f 0x207c15e804708a9 0x26dc3ce40478ff6)) (q (w 0xeb62ac86ec8753 0x2cb21d7c63d0911 0x29e4007c00f0016 0xc341828726876b) (w 0x14642ad857a876f 0x45436643bb8616 0xace21282b2877b 0xefe09c83af0fa1))))) (q (q (q (q (w 0x2d2c285886d0731 0x14f444c81b51266 0xdbe491836f13b6 0xf063f284e51719) (w 0x14841e082150cbd 0xa841dd43c18a02 0x1f941e0853d0aca 0xd9c5c543bb86de)) (q (w 0x15f21b3c36f0962 0x104c44c89730a76 0xd9e1dd836706df 0x14ec2b481e5155d) (w 0xeec1b384e51132 0xd9c1b2836e86cf 0x85c2bf43678776 0x85e286889f05c6))) (q (q (w 0xb8e075816d14a5 0x19721b7ca9b0ac9 0x7fc19043bb836e 0xf0e0fb87268783) (w 0x7ca1e7c469129d 0x1741ec83cd0bae 0xc8c15b84890416 0x19d42cc8641064e)) (q (w 0x17609c852d0cee 0x2d4a0a8c1f702a1 0x91c1bf41f385ea 0x82e1a48b5103e6) (w 0xcba123c1dd13e5 0xc8e3f181ff06a2 0x1ec3168b5700a5 0x13144b48704879b)))) (q (q (q (w 0x7fc3f1823b1486 0x1fc40c385cc87ab 0x4640b4806a87af 0x1d5c10f877280d7) (w 0x5cc371406b80d6 0x1ae03586ab0ee6 0x243208cc491094d 0xa94188421f860e)) (q (w 0x37c3df43078aba 0xf763df80b48623 0x2f2037c35500dd 0x61c009809304b2) (w 0x1b205ec1a50042 0x2ccc3d8406d8152 0x14c42e4861c8153 0x129c254846d08d6))) (q (q (w 0x55c061858f0916 0xdd419b828b041a 0x16f441a86070c96 0x59447087a50b7e) (w 0xb3c18680e30ef2 0x1c0c3ba812d024a 0xc6c39a806b0eca 0x8410f875703a2)) (q (w 0xf72096c07f0dc6 0x674095807303ca 0x4b406c80df020e 0x5f43b98049017a) (w 0x2d41e481b280e7 0x4ac0f281e90f7e 0x37c039802b005e 0x1243b9817d025a)))))))) (q (q (q (q (q (q (q (w 0x37c23b402f817a 0x1ce0f483c50246 0x1e603c84190169 0x1b60be831100d9) (w 0x155407180e50d0d 0x1b429184d500e6 0x1e44db8779105a 0x87c024817d00d6)) (q (w 0x115c03f80bd0042 0xbe13686e3005e 0x5f431684170165 0xbe0178049034a) (w 0x1260108031011d 0x1bc02481871625 0x2a2024c021005e 0x1dc4036c77b0922))) (q (q (w 0xc14056857d0ef2 0x115c1678883060e 0xf5c02181250246 0x6c438280dd0092) (w 0x1c043b9806b0e56 0x84017806f02fa 0x8a412740438026 0x8340e985cb0bc2)) (q (w 0x20b41bc83750576 0xe0c14387d50eae 0x1dc05380a50e0a 0x181c0ab815307de) (w 0x17042de80d90ff6 0xac0b28187020e 0x1ac381877501c6 0x1b8c0be87350132)))) (q (q (q (w 0x1fc010802f00de 0x14c406140498086 0xdd42aa820d03b2 0x193c30787a706f2) (w 0x1d5c25387b10caa 0xc0422b82cf0ef2 0x49409182870faa 0xfbc03b80a50e0a)) (q (w 0x1dd40ab81530916 0x5f418d806b0e06 0x84017806f0ee6 0x61a024c0490086) (w 0x1ce02180210122 0x2443f880671505 0x1cc02480d901ba 0x84017806f0086))) (q (q (w 0x10e1508b24805f 0x12612182490cf1 0x2a12033c02f0d91 0x1ce0fa834b04a2) (w 0x1de1a4834b0e09 0x1e62b0830f0acd 0x26611e83410475 0x2742033c2d700cd)) (q (w 0x100427d40a586b2 0x9cc0fe832e814f 0x6ac0e387d70fe2 0x90436b88ba8153) (w 0xd4c479857a815b 0x2d60ff889e8167 0x148a05ec4711519 0x8206cc1a907f6))))) (q (q (q (q (w 0x23cc52640df816a 0x2b0c0ff87051536 0x39601087790376 0xcdc03b882d1109) (w 0x8426a8519150a 0x228a083c4fd0a96 0x13d427d851b07f2 0x2a4056412583fe)) (q (w 0x20d42b88337148a 0xde430386090bb6 0x90c12f8757105a 0x13f42a5873500d6) (w 0x2a601081ff09ea 0x290c08381250a45 0x840ff84f50152 0x37c3bd80e51666))) (q (q (w 0x148c1fc84fa8153 0x97c056c343047a 0x82072c02103fe 0x1dc2083c0ad03fe) (w 0x4ae41a8773146a 0x7fc27a860909fa 0x20b4083824306f2 0x1ac2a580e50eae)) (q (w 0x2a406f877b0042 0x23cc28c856281cb 0x7fc3f184f51536 0x7fc05641078ef2) (w 0x84083c107015b 0x41a072c0e50152 0x1dec05480e50a62 0xc8a054c02101be)))) (q (q (q (w 0x1d5c41683790cde 0x12b4035824304be 0x1bc54240df8042 0x1de40d28b3301be) (w 0xf5454d88f3149a 0x8405481ff0962 0x37c28080b281bf 0x2a425883d503fe)) (q (w 0x2cc05240a98042 0xad2052c5010042 0x2ce4ba87bf04e2 0x147412184d50f55) (w 0x20b405980df8a42 0x1ac382853d0ef2 0x15fc223852f0eae 0x276a059c5010af6))) (q (q (w 0x14042bf8a8d0f36 0x12c426e87e5034a 0xd4c05940e586b2 0x2a407280210e0a) (w 0x29601080a503f6 0x2a3414f81491701 0x23f45c980bd0702 0x140405289ef069e)) (q (w 0xb7c3d840a58042 0x1dcc00986c915e6 0x1dcc2c2877900d6 0x1cd449987791666) (w 0x2943bd84b10152 0x19dc2e380a28167 0x9bc3bc8b330a52 0xdfc526812f04e6)))))) (q (q (q (q (q (w 0x2dac199832f11e6 0x2a4391806b09da 0x8405284b1095a 0x28f45db86c8817b) (w 0x2ccc2a5806b0ee6 0x4c23c40e5880e 0xc0c5be85830a7e 0x3943bc84d9031a)) (q (w 0x1cd40d380bd0166 0x2ce05284b10152 0x7ec27688e30e09 0x8425880b313a2) (w 0xaba059c021069a 0x1dec03582d91666 0x183c0248376817b 0x1dca072c06b0d2a))) (q (q (w 0x1de407285750b0a 0x12c425d84fd017a 0x2f619b87570ef6 0x3965268a0f0b05) (w 0x2b34111862d10f6 0x24bc23e41078ef2 0x1a5c293841d1132 0x21fc22b86070916)) (q (w 0x15142f280df06ea 0x41c2a582d91666 0x1c8c0358337017a 0x1d5c3bd84b1095a) (w 0x1ecc009847c817b 0xb64054806b0ee6 0x2ccc05987570e6a 0x2742083c407014a)))) (q (q (q (w 0x2ccc08380df09da 0x2f43ab806b05b2 0x1cd405480a50166 0x2744010412d8042) (w 0x13b443d8acc82fb 0x2cc05e817d03f6 0x39401087350152 0x12c4052812d0ef2)) (q (w 0x2daa05ec4b1079a 0x2b343fb804309da 0x9c401084b109b2 0x2a405e81a7034a) (w 0x2014305412d8166 0x2ccc083889d0a46 0x9c40968779105a 0x1c8c39a806b0d56))) (q (q (w 0x2cc3ab80a50152 0x4b605e81a7034a 0x5f62a8812b0cfd 0x11f42a9419d89aa) (w 0x90c1bc860b0f4e 0x13f4017819d0a46 0x20b4599810701be 0x2943bd806b0ef2)) (q (w 0xbe09680b30eae 0xde2052c81b0c0d 0x19e39a806b00ce 0x2942978b6b1499) (w 0x105c49984ed00ce 0x2cc3ab8021095a 0xbc26c8043025a 0xbc02480bd0962))))) (q (q (q (q (w 0x12c425d80b30eae 0x1582017c0a90e46 0x14c43bc89ab029a 0x13f428b856f0a5e) (w 0x144c3bb840f005e 0x20d43bd80a90e46 0x101c03584a90c9a 0x70426740498ee6)) (q (w 0x3843f8870509ba 0x5fc364406781b6 0x22742ff8757014b 0x1e6c4de87791666) (w 0x4bc033815302b6 0xfd40fd848700c6 0x13cc27a83cb07a6 0x183c31d87a70092))) (q (q (w 0x12a432a864b0c9e 0x1cd403587710922 0x1aac44c8407005e 0x144c3bb8773082e) (w 0x8420983290ef6 0x147a031c0a90e46 0x137424884cf0092 0x1dc41ac806f0ef6)) (q (w 0x1dcc017802107ea 0x2a439185130eee 0x16143bd406380c6 0x18c27985010092) (w 0x26aa024c02f0ee6 0x148c01780a904d6 0xde4095860880c7 0x1ac3bc8b33105a)))) (q (q (q (w 0x2472033c7570ef6 0x18c0338b89029a 0x144c3bb88b70fca 0x147429184fd0486) (w 0x12401780a90e46 0x2ccc3cf857a80c7 0x19e03580df0a5e 0x1be3bd8b3302f9)) (q (w 0x20b403384fd0a02 0x135402480210eae 0x18c26c877909ba 0x1de426a806e8167) (w 0x12429084fd09b2 0x137403b837f059e 0x1484280802100c6 0x15045c9406f8092))) (q (q (w 0x5940bf8b96817b 0xb7c05240db80d6 0x36c2e087a70aa2 0x8439a88830702) (w 0x23dc3b940a59666 0x4bc05185bf109a 0x1dc437181b9014a 0x1c8c03584f30796)) (q (w 0x1de43bd807709aa 0x99438280bd09b2 0x1bc28c826f09ba 0x2a401780630166) (w 0x14643e040778042 0x18c26d802f00de 0x2b8c033402f80ee 0x1dc0178757105a))))))) (q (q (q (q (q (q (w 0x8426e84d90ef2 0x1c8c5cc80630092 0x140423840218152 0xd541a88a80805f) (w 0x1ee42a682a88093 0x190c2f880fb14ee 0x108c31f8673103e 0x116422f861c80c7)) (q (w 0x181c33e88f080cf 0x1de0f2802280df 0x28e2318a4b0955 0x2222052c2b10e81) (w 0x75c00b820d052a 0x43c1bc80b9021a 0x102c41c40a982ca 0x2a41ba40b38812))) (q (q (w 0x2f621187ea8153 0x36e3a882d90e85 0x290a060c0c10eb5 0x2cf458c40df84b6) (w 0x41e177820a81c3 0x9440fa834b0f75 0x20743dc412b96a2 0xd9a0a6c453025b)) (q (w 0x80427d415391a2 0x79c3f2415b87a6 0x7743e1417d8616 0x27420cec1ff047a) (w 0x19820d4c57d11e6 0x20dc47441b181fe 0xbec17880f88367 0x6ee27784048373)))) (q (q (q (w 0x70607d833f1361 0x1f0a0e3c255098d 0xb040f58b6d0586 0x1e240b786ce83a3) (w 0x5b406041d78dd6 0x99c36686e70183 0x22dc0a9879683b3 0x2a0eec4b10a26)) (q (w 0x87e272820b8986 0x9ec0ee856b16f2 0x84c0f584b10582 0x24fc0b041d183a2) (w 0x246c0eec6e30ef6 0xb0c52481d08453 0x1a62019c1eb0066 0xe4c3ab41d188c6))) (q (q (w 0xf444688582849f 0x227c28084f90962 0x96616080330406 0x12c426381f914f5) (w 0x9645bc80e509ca 0xce01982c104f6 0x1b9a12cc09d0f19 0x4c080426792b6)) (q (w 0x98c38e800e84d7 0x7f613d81fd012a 0x73616580e50399 0x7e60fc84b114f5) (w 0x136426883fb0369 0x131c0e682bf03f2 0x736003803304f6 0x73417e84e516f1))))) (q (q (q (q (w 0x1df20e6c27b03fa 0x1b343b980ed074e 0x3a43c586e70f1a 0x29a416782130026) (w 0x2a2a0fcc12b15d6 0x27bc54641fd85f2 0x9ec0fe89f10442 0x1c4a0fcc1f90696)) (q (w 0x22cc12f8ba101d2 0xd340fc827b06fe 0x98e0ff84f483fb 0x9ec0fe82f5098d) (w 0x6dc02641f983f2 0x2172083c10703fb 0x20fc0b1870d01d2 0x9b60fc89350592))) (q (q (w 0x1340df819b0425 0x20f4083826d0692 0xcba083c1f9058e 0x4ac070872706f6) (w 0x2c6a070c2f505de 0xbd41778ba101d2 0x4ac1a5866c8257 0x38608381f901c2)) (q (w 0xb1c5ba8235151d 0x15ec2388af1053e 0x1972083c57b0a8e 0x4ae12b81b705ea) (w 0x66e540837b0099 0x66a083c363020d 0x66e1b0835d045e 0x2e5417780e1108e)))) (q (q (q (w 0x1424070819b03e6 0x19643c14107820e 0x584376419b8dda 0x2be41088b2e83e7) (w 0x236c0cd41f9845a 0x5fc368877915e6 0x1e0c24881f902d2 0x41c3cc80e10ea2)) (q (w 0x5a410880388337 0x237438240398426 0x19542e38a890272 0x7e65c1846f094e) (w 0x12440fc82f70099 0x7e611786fb0e36 0xbbc116c35b108d 0x66c01c81f904db))) (q (q (w 0xe60708213020e 0x41e12881f70479 0x71411c8401145d 0x41e08382511672) (w 0x1b2a01cc2130072 0x66e3728771130a 0x211c083812b0359 0x41c0958ba105de)) (q (w 0x108c24882d0835b 0x41c17c804c83f3 0x8bc07c425184da 0x41c11280e10072) (w 0x94201cc26d035a 0x13201cc0390256 0x1dca083c2f90496 0x44a095c7a101da)))))) (q (q (q (q (q (w 0x84a083c10705f2 0x2aa089c03901d2 0x25f20ccc1690332 0x5a405581990432) (w 0x2cc20ccc0390026 0x207c579877301da 0x89c3be812b0b82 0x3843a58213020e)) (q (w 0x66401c80130d9a 0x3a601c821301d2 0x4ec394851915e9 0x69452685630962) (w 0x1dca083c2ef034e 0x1abc0428af31256 0x2bd41c0826f02d2 0x1b3407482ef0426))) (q (q (w 0x1b9c1ad80390026 0x44c01381070efa 0xe6070803901d2 0x3860b483130155) (w 0x2a82019c0330595 0xcc16340e9834e 0x6f417d82c48067 0xbf4019410781fe)) (q (w 0x22431b4113837a 0x30608480c08113 0x6ca095c2f10285 0xc24125413b869a) (w 0x3161c580c48287 0x11420ccc4d90fed 0x11843d841ad92a2 0x8340e980c28367)))) (q (q (q (w 0x90c53f40c38516 0x74e29788c0837b 0x118c04e84910d95 0x131a106c4ab0952) (w 0x5a40ab4219852e 0x89e0bf821082af 0x1cba117c0130155 0x101c0da40db81b6)) (q (w 0x4cc108822e8497 0xb644e2422f82d2 0x9b603786d284a3 0x9020e3c25b038d) (w 0x29541008195832a 0x29645ba81c501fa 0x13cc0cb84fa850f 0x173c0008620832f))) (q (q (w 0x248422a84670c4a 0x1254426881f0912 0xb442df85c10926 0x192000c1390f42) (w 0xa2e178812b0f8a 0xa56220879b13c5 0xfe01f80390041 0xcaa150c25b05d9)) (q (w 0x83c2c442af8a06 0xdd40ea85750526 0x96c1dd41d586ee 0xa4e211866a841f) (w 0x86a15ac93b02c1 0x11a403742bf85f6 0x212c45282a88583 0x1d62154c671100e))))) (q (q (q (q (w 0xca161c6cb05ae 0x18542d541bf837e 0xa3401e80d70742 0x16cc086810f086a) (w 0x5944a685c1018e 0x16cc087403d88d2 0x59401e85c10036 0xb7c23480eb13c2)) (q (w 0xf60ed83de8037 0x1142063c3031569 0xa3631785db1352 0xbb639c80450dcd) (w 0x1d0a177c0990025 0xaec17ac07f0d42 0x171c2f887dd0f42 0xbe64ee876285ef))) (q (q (w 0x12ac08c8555080e 0x11bc17b86550d0e 0x3ac06082b30ec2 0x27ea17bc6c50e62) (w 0xaec3dc801d00aa 0x17c43ee81610172 0x154c34385c70b6e 0x101c3f287630a62)) (q (w 0x11bc37e87550956 0xbd2180c0eb0182 0x17c43ee82bb0f72 0xc0217ac0eb0b8e) (w 0x1954343855509aa 0x1d8423782f705ea 0xbd636282b30e62 0xbe217bc7e50ec5)))) (q (q (q (w 0x1a1c2ff85550a62 0xdb217cc40708de 0x7404383018766 0x584087810d0576) (w 0x171c2db85f10fba 0x12ac25383db05f2 0x11bc37e87550eba 0xaea043c0eb0182)) (q (w 0x171c2f887dd0462 0xbd410980870caa 0x1cc43b086c501d6 0xbfc2cf40878566) (w 0x108c03182b68183 0x84c0e18a3280c7 0x1bfc04880390006 0x18415342f58072))) (q (q (w 0x762153c033058e 0x4e424442f98072 0xc2601c8002860f 0xc2e01c81390dbd) (w 0x41c16282f10045 0xc9c362827301fe 0xe42e3859912be 0x124459a410783da)) (q (w 0x8c3ad8a310916 0x8fc3a1825b0072 0x1bfc0e186d7012e 0x1b7c08386430072) (w 0x1b5c3a186a70eb2 0x1bfc04b81c3047e 0xc2c3ac40238072 0xe43a180230072))))))))) (q (q (q (q (q (q (q (q (w 0x41e18482128047 0x25c1be40238046 0x8c37f8107058b 0x8e01c875705ea) (w 0xf92083c461089d 0x7a45a642f58072 0x1b9a166c2cb059a 0xc2e3198423056a)) (q (w 0xc36356817b0dc9 0xc3418581dd0ee5 0x2264097844b0916 0x220c01788570546) (w 0xe416781e90632 0x84c17a80070046 0x11ec004842b0d7e 0x776162801315e6))) (q (q (w 0x77449a84dd1699 0x13c420282cd01c6 0xe9430c86bf03f6 0x145c27c41dd8392) (w 0x52c36542a387ee 0x8a437287710f06 0x24d41998273025e 0x9c45458873043a)) (q (w 0x2bcc01c84dd0a42 0xef4373414b8026 0x8a6357877d0ee6 0xe416588730599) (w 0x1014275814a859b 0x38c01581dd0546 0x8c5798229059a 0x84c17a80070012)))) (q (q (q (w 0xe9435f82c50026 0x136430c84ad0392 0x12c410f414b8d7e 0x87e01981dd85e6) (w 0x12c40ee84c316c5 0x2a9450741dd843e 0x159c5b1856304f6 0x82a10fc9350066)) (q (w 0x44c258821f05e6 0x454367411383ba 0x1acc3c087770dd6 0x52c0898af30a26) (w 0xbd416282130026 0x1bb20eec4170297 0x1de43c186d116aa 0x1b440b686ec8417))) (q (q (w 0x108c1e780b0843f 0x2c4317806e8163 0xbe45798b9d1732 0x1c00480231736) (w 0x4c10981dd173e 0x2d3454d82c680df 0x13c403d8a030016 0xe9430c81dd080a)) (q (w 0x52c048806f0392 0x1bc0e1808e80df 0x23e089806f8296 0x23c048c4d90d7d) (w 0x22e4005406f80de 0x1bc1a380970386 0x23e04b81c3047e 0xe451980610505))))) (q (q (q (q (w 0xb1c14e829f0cca 0xbcc04b81c3049a 0x70c060806f011e 0x1d3a058c013011f) (w 0x2ab2060c5130122 0x49c46e41138012 0x1e02093c6d30dde 0x144c36c814b948e)) (q (w 0x18414b80c108fe 0x8c0488865050a 0x84c03780070012 0x24d405882f9011e) (w 0x216c00086ce80c3 0x1dac3c786eb0f02 0xa9c060847f0a26 0xfc004809110ca))) (q (q (w 0xbe4047821300de 0xb2c07189350162 0x52c375400180c2 0x304030c51308fe) (w 0x1c00480230122 0xbe4047821300de 0x157c28e414b8162 0x2c0a583670a1a)) (q (w 0x600082f305fa 0x266c01f84631735 0x54c53687968017 0x103c06085130d66) (w 0x12ac32a860f082e 0x84c17c800b1336 0x2401180b1011e 0x101c048806f000e)))) (q (q (q (w 0x3fc08940018002 0x4f45a58a6e8017 0x13945058566811f 0x58404181308123) (w 0xac3e1408382ca 0xc143ec402b8062 0x2a6c47985628163 0x7fc47940c183fe)) (q (w 0x44e17f82c881ff 0x20ba053c0a70479 0x5fc119414b8532 0x7260f386f08387) (w 0xd0a0eec21d16fd 0x77419741e78a32 0x7760e2823b16ea 0x7fc0e282810329))) (q (q (w 0xce444686fe849b 0x20bc50c81dd019e 0x77601c81ff049a 0xe442c80950dfd) (w 0x1d6421183be849b 0x94c1e586a702d6 0xa0e36f807f0bf6 0x1d6412781390111)) (q (w 0xbcc3b084690113 0x1d5c36282831522 0x1fc12680fd0dbe 0x71442c823b153a) (w 0x2dd401c81dd0e86 0x1d6a126c82f01c6 0xe43ab828388c6 0x38c0ee87430112)))))) (q (q (q (q (q (w 0x1bfc07e86c50dbe 0xe4417824d0402 0x55c3d0429780fe 0x18dc49c85c70916) (w 0x1b7c3ac824f0272 0x1d843ab86c508d2 0x79439382f30cca 0x3f40648297047e)) (q (w 0x7dc10086ff019e 0x7743a181c5049a 0x2dd441780e30072 0x1c004802282af) (w 0x246c3ac400782ae 0x2bfc18c868f095a 0x7740e2803904fa 0x3b4084800704e6))) (q (q (w 0x26b41b4802282af 0x1d5c0ee81c502ae 0x1b7c2a581090072 0x3b404441578072) (w 0x2a4445c807f0dbe 0x71413e8aff05fa 0x7743ab80070e86 0x22601c81570ec2)) (q (w 0x1d84044835f0509 0x77400381c502ae 0xe43ab82830072 0x1c13e81c68113) (w 0xa1a0abc0390e3e 0x1c0ab828505e2 0x77404486c50016 0xf0a0abc0390e3e)))) (q (q (q (w 0x13dc11d829905f6 0x71404486c502ae 0x1e01c871f000e 0x22619e896d1389) (w 0x20e20abc35102c5 0x1b320b1c48d091e 0xb4c5c140d381a6 0x28b20e3c03b0266)) (q (w 0x2adc460834f0292 0x47c07f8257023e 0x7fc5b5414984ae 0xd3c0a4837f0072) (w 0x5240fa80e88293 0x7ec07441498072 0xbc46740e98072 0xd3c01c838103bb))) (q (q (w 0x144c39e41f593de 0x95e0a48290849b 0xdfc0f4802f023d 0xbe1a7826f03de) (w 0x3a401782570d65 0x21400d85ec823f 0x144c37587950037 0x7d41098169023e)) (q (w 0xe401089ef15e6 0x122c0e9411f8292 0x84c08f8b9a83a7 0x934109411f8292) (w 0x47e08f80390292 0x192c253848b1681 0x1b6c46c81650b7a 0x2bb40a486a302ee))))) (q (q (q (q (w 0x27bc01c86c10042 0xe439c80e9005e 0x18ca017c03902be 0x1b9c372829303a6) (w 0x2e4a0bbc6b9075a 0x74e149852f0a02 0x6e0e9801b0d59 0x6c35a81150f05)) (q (w 0x248404289008037 0x5dc00d86cb0d32 0x3a40a480210426 0xbc08f84bb0072) (w 0x27bc579818102d2 0x2cc200dc03902be 0x772017c6cd01e2 0x6c1c089ef0072))) (q (q (w 0x15ac074813b069e 0x3a624582a88037 0xcdc0d083770ec1 0x181c15e8273065e) (w 0x4562e085bd0ff6 0x1bb208fc12f03e5 0x286209dc07f02ca 0xa6c30385bd023e)) (q (w 0x22bc1218b2f06ee 0x6843b08337047a 0x1fa41218048823f 0xcdc08f807f0dda) (w 0xed2024c1a10ec2 0x526024811f90ce 0x195c09f82810659 0x1240a48095012e)))) (q (q (q (w 0x1260248a2c8293 0x1cfc0d5811503e5 0x251c121812f0292 0x90208ac049027e) (w 0x4fc08a86d7040a 0x96c11d40498092 0x52607d8778822b 0x5a40b581230da1)) (q (w 0xaf42f785970276 0x9cc52a80cd0292 0x1ad43768a9d066a 0x4fc0f081ab0126) (w 0x51445880970cae 0x33608a81b70e7e 0x29145138355165d 0x67a08ac0cd027e))) (q (q (w 0x8744578371012e 0x3345138333165e 0xd445974097822a 0x4544a380cd043a) (w 0x3340a480488277 0x1d8412e86b48093 0x48c368821f02d6 0x1cac32b80310052)) (q (w 0xa7439f804902d2 0x3345978b4d0532 0x4ec1978195128e 0x1cfa018c115012e) (w 0x1ad40b88049023e 0xc403982530ec2 0x4ec1978195046e 0x45404b8947019a))))))) (q (q (q (q (q (q (w 0xa8410940318dda 0x1ce06986c48093 0x71c0b78b0b1655 0x5a4055822f0076) (w 0x3360498012812f 0x4562de86070781 0x83a08fc2551671 0x8241bb412385f6)) (q (w 0x4fe12f81988277 0x5163be84610f05 0x1d0205ec0bd11b9 0x5bc36d41498036) (w 0x8441198a2882d7 0x4c1928731147a 0x5ac39c417782d2 0x6ca0b5c1770d82))) (q (q (w 0x5de3a8874b01b6 0x6060d383571519 0x2820cac21702a5 0x33451940a18a16) (w 0x25f4055419f8026 0xb520d0c16906c6 0x6ce3cd82950fca 0x19aa0e3c43f0851)) (q (w 0x3c43dc41d38a62 0x1a0eec7390e96 0x74435740078006 0x18cc24581ac83a3) (w 0x7762f881dc835b 0x160c49182a5011d 0xba0f0c25b04aa 0x7be31a8651094e)))) (q (q (q (w 0x7ce26f8a6300f1 0xb5c21189450eb5 0x247c3c541f58586 0x118c0138564840b) (w 0x1a34044402788ae 0x20942aa40898c1e 0x4e41d7420988a2 0x81c3cc42118f42)) (q (w 0x85e3d18760840f 0x2ec210fc83308a1 0x1cdc35687590586 0x1cdc108872e8467) (w 0x89e1138a80846f 0xf6c0868301021d 0xe2c1c68a2a8477 0x2aa41a8813c847b))) (q (q (w 0x93651687c3033a 0x94e10982d70ded 0x1dbc2458b410ea9 0x118c08c84a704a6) (w 0x4bc12680130d8e 0x1f2448c807f0e8a 0x1d9c1c583870382 0x192c31b85c70c1e)) (q (w 0x1d9407d83e10c5e 0x1ec11380128383 0x1aa43638a3d04de 0x5d40b9816f0eaa) (w 0x28f411341c18382 0x28da0e1c25f0386 0x89e26e8a431686 0x2efa0e0c1c10ed1))))) (q (q (q (q (w 0xde44318243066e 0xe34454425385b2 0xe2418342558716 0x70437042578716) (w 0xe2c1c481de8383 0xa0e12b86e083bf 0x10043b680c10769 0xc843038697047a)) (q (w 0x1d5435486e102e2 0x148c12f825b04c2 0x98c05a81e70ede 0x30625881ff1576) (w 0x17c43b2892d0dc1 0x8f613a82550cee 0x70415680c10e8a 0x8f409287448183))) (q (q (w 0x30606081c10962 0x12c4131851b0159 0x4962898720815b 0x3060e0876b0182) (w 0x8f60e085130ed5 0xab41a180ad0a45 0x1f62056c1ff0382 0x98a12ac1ff15c2)) (q (w 0x9540ff81e70962 0xb6416b876d0d8e 0x1c84056825f0eaa 0xb3c0e082ad047a) (w 0x164427a40ad8182 0x159429784b104ea 0x7dc4fc8726847b 0x159c2718399047a)))) (q (q (q (w 0xb3c0e0838d067a 0x26dc05687450182 0x1d5412f8056847b 0x304167876d05b2) (w 0x97c0bf89ba80af 0x159c272823c82ff 0x26dc3b7817f0eaa 0x304167805702a6)) (q (w 0x7dc1ad8a8080af 0x97c42380370132 0xb7c16b876d0eaa 0x70415680570d8e) (w 0x84201bc0c1059e 0x5c43b3876501f6 0x98437087550d52 0x103c281852104be))) (q (q (w 0x1d141c58389006e 0x7043b58125015a 0xe2c1c38106806f 0x26628285ea80af) (w 0x26427d82891695 0x118c4f586c68133 0x2b601b873308ae 0x1db436382ff0b05)) (q (w 0x113c02b845708c6 0x1ccc1c583870eca 0x46c08940c1806e 0x1db436380ad063a) (w 0x63c02b80ed08ae 0x2b0c3b38765035e 0x1c8425886e10ed2 0xdc399876b0a26)))))) (q (q (q (q (q (w 0xa0c1e0874480af 0x5d41648767059e 0x1da401c87550dc2 0x14b413980370e66) (w 0x18c4307884d0ce2 0xe2c1c680570c6e 0x15e3b585130e42 0x12443a280b50edd)) (q (w 0x1d9c3b2821112f2 0x144c390805701c6 0x5d41c58389070e 0x1ccc01c87550dc2) (w 0x12c43b58769006e 0x18fc40f80c080af 0x1da43708257015b 0x41e3a2876700ae))) (q (q (w 0x1b1c4738407132d 0x1b843b483870026 0x9e2089c22500ae 0xd6409781259346) (w 0x44c3b68461109e 0x1da41c58389070e 0xdc399806f0ece 0x77a083c1070eca)) (q (w 0x1d9c083876f015a 0x302056c0570ed2 0x9cc29686750c6a 0x15c3b4838b071a) (w 0xde40de8164820f 0x302089c60f0b8e 0x38c16781130c6e 0x5d4083882f16ea)))) (q (q (q (w 0x1da401c87550dc2 0x1c8401b8733038a 0x1d6a01bc057015a 0xbda02bc78d0036) (w 0x18cc0518491080e 0x1d7c043846309b2 0x7643ad87570a26 0x84c001873101d6)) (q (w 0x93a001c7590d8a 0x170440f875708c6 0x3da043c7590f42 0x2efc566818106a6) (w 0x64a056c5011776 0x30610181fb16c6 0x41e3e1819d039d 0x57a089c2eb02c1))) (q (q (w 0x44a0b2c0e30596 0x10041da41718272 0x2b0c5b2811e82ff 0x60623184aa823f) (w 0xbf456b81e30065 0x1fc097824c831f 0x25ea0d7c9b11232 0x20c05941bd86aa)) (q (w 0xdc2c64083806e 0x70601b86168167 0x20e20e7c0370721 0xdc30e41df806e) (w 0x7de01b858083c7 0x287a0fdc037071d 0xdc2ab4203806e 0x4c601b8130847b))))) (q (q (q (q (w 0xdb2126c03713f5 0xdc0544255806e 0x19e01b80668153 0x9120b1c03702c5) (w 0xdc11d4245806e 0xd40168404806f 0xd618d803e805b 0x1a0c3c187007d)) (q (w 0x69c0de40078072 0xbe01787728477 0x95e07d833f1231 0x1b4c3b1822f0305) (w 0x5cc0b781750d6e 0x77a0b9c78d0dde 0xae4299827703ee 0x207c12c892082eb))) (q (q (w 0x5b40c881270b82 0x1b4c37780e3019e 0x3413e812b0592 0x1e1401c87630012) (w 0x2d72004c77b009a 0x36100815b012a 0x24006800100c9 0x1c6a004c20f023e)) (q (w 0x47c00482f305fa 0x19616c895c8013 0xc0c3b1817906f1 0x2b5431b871b0c1e) (w 0x1e145268929059e 0x115c4db84430da6 0x2394121878d036a 0x2561d183990736)))) (q (q (q (w 0x248c048853f0e35 0x6d41d18399012a 0x2740718902812b 0x23ac0a086ef02e6) (w 0x108c20280b100fe 0x7243c28b4b09d6 0x1e3404a84cb09a2 0x214449981b511ca)) (q (w 0x5c12640958976 0x2e602a810f0172 0xecc00b848f04a9 0x43c08684a70956) (w 0x1542f785b50ca2 0x5bc4f082b911fe 0x4dc01b412781d6 0x1f7425384ab002e))) (q (q (w 0x165c328810f02c2 0x5e075816f0b6a 0x4dc247852511f1 0x16ac2d681f7039e) (w 0x6405d843d01ae 0x5bc087810d0772 0xec40ba4019851e 0x12ac09b801d091e)) (q (w 0x19540b087dd094e 0x642d885b70b7a 0x17bc2ff85550576 0x3ac09380170d0a) (w 0xc5200bc46f02de 0xe14466852303d2 0x105c46682db04be 0x764055803904ba)))))))) (q (q (q (q (q (q (w 0x660b7810902d2 0x1ec28280e11511 0x2ac0eb826f00a6 0x84c289810903b2) (w 0x65a00cc16f0032 0x15fc133401d9696 0x87411080378916 0x2a240f282468177)) (q (w 0x122c01b88ad06b2 0xcca01bc0bb04ce 0x296206bc215043a 0xbf40df40e18296) (w 0x124404540eb8316 0x1b0c369813904ea 0x22e19b834d06c6 0x22e04580bf0155))) (q (q (w 0x90205fc13305cd 0x31203bc23f00ee 0x29dc25583ab003e 0x29f402a80fb029a) (w 0x17bc3288635008a 0x12aa00fc275125a 0x8f403384530756 0x14fc46240458932)) (q (w 0x215c2b240558ac2 0x19e010803f05e6 0x149c1e584ad032d 0x1b2436584230906) (w 0x12a432586970c76 0xd9c57940c58d9a 0x1b3404e810988ae 0x19040718184813b)))) (q (q (q (w 0x4e415b833d05a2 0x43e0e681ea821b 0x26c20380af0d31 0x192c1bc820d0486) (w 0x1fc321863b0c1e 0x2a540978669090a 0x13c16782f31706 0x1b242b0856511aa)) (q (w 0x1cc35c86cb0d9a 0x408780390d8a 0x1440aa8a9480ff 0x1fc42b831d1706) (w 0x1b14086815d021e 0x115c01c800100e6 0x1b34248856b15e6 0x1b2c3648423013a))) (q (q (w 0x8ec5c140518d72 0x115c2b288d51106 0x29c4290407f95e6 0x3145c1840701ae) (w 0x4bc03f8a050a5e 0x108c15a82d102ba 0x27436684910d92 0x1ae4365805102be)) (q (w 0xcdc167887e8137 0x45c272805f161e 0x14bc36281a315e6 0x15242238449072e) (w 0xad4097807f140a 0x57c168815d0ad6 0x1b24211809d0922 0x14436686b90d96))))) (q (q (q (q (w 0x2bcc04d81430136 0x14404b807280a3 0x622028c6cd15e6 0x61c219407f9106) (w 0xc0c013409b807e 0xc7c05f8ba104ba 0x2e8204ec0ab045e 0x26a057c31f045e)) (q (w 0x2a5204dc0210002 0x404d810f030e 0xfc033818f0e0a 0x2bcc22b84630042) (w 0x22dc1cc406780a2 0x9c0e284b1137e 0xbcc08e89d5068a 0x1dcc0288af308ae))) (q (q (w 0xb944e2849c804f 0x704170858f0c8a 0x16f41ec860703c6 0x3b410887a105a2) (w 0x181c09d81708137 0x1e8404d85bd0676 0x1e1c385875b03b2 0x1a204dc6e701da)) (q (w 0xbb42df82cf0ce2 0x1b9c09c87730f42 0x272034c73904ea 0x26c01c806902d2) (w 0x11742338af308ae 0x1b9c076877d0846 0x1a6033877300a2 0x42408780751529)))) (q (q (q (w 0x63c01380011742 0x1a43a58af308ae 0x1464131402780ce 0x144c2588213166e) (w 0x185402a83a10976 0x95c00a849503be 0xd440978075056a 0x115c569878d00fe)) (q (w 0x1174233878715e6 0x1b9c076877d0846 0x1a43a5877300a2 0x5603380270e72) (w 0x84a03ac115035d 0x7441fe817b033a 0x115c16b81170122 0x14437380ed15e6))) (q (q (w 0x6f45d087390ee6 0x19c034874b004e 0x50c3ad4051802a 0x540de8ba100a2) (w 0x19c034874b15e6 0x31c0574015804e 0x1d2c00a816903b2 0x2bcc22b806700d2)) (q (w 0x95c25f805c802b 0x7fc07f836e804f 0x61c1ac812480a3 0x1dc4036806f007e) (w 0xe43ab82e9007e 0x482033c7790ee6 0x8143f7894304e6 0x18cc10b812f0916)))))) (q (q (q (q (q (w 0x3b42e388dd0ce2 0x82c37686370c62 0x19c01c878b0f06 0x108c0d64069802a) (w 0x171c2db80a880db 0x195409a80918c1e 0x1c3a04dc18111ea 0x1d2404d84070a02)) (q (w 0x1b4383877f0dca 0x21c3a1409d85d2 0xe404e80878dbe 0x18bc203826c813b) (w 0x5449080a3074e 0x28e43c240af85d2 0x5417480af0e92 0x5404e8087017f))) (q (q (w 0x2eec544409d8072 0x122c28082b1006e 0x12ec122848b13b2 0x1c3a01bc6e50daa) (w 0x12c43f3850107ee 0xde01c86df006e 0xba401b8a390ddd 0x3b401c8ba30dbe)) (q (w 0x540338069013a 0x21144ef84f8806f 0xff41fb84170392 0x2b4280870f07f6) (w 0x2b601c8015013b 0x12c43c080b50521 0x54174806d015a 0x84c25880b4815b)))) (q (q (q (w 0x19c0568309000e 0x2b601b8069002a 0x16dc0cd80b911b9 0x1e1446486870b8e) (w 0xba405787070dca 0x2043b140af802a 0xe405680af0eb2 0xc6c034801500ce)) (q (w 0xfdc3f340ad806e 0x140404e870f0962 0x223c13387b0813b 0x3b436f82e9013a) (w 0x540338039015a 0x18da01bc03700d2 0xba422881370122 0x1d6c21180ed017a))) (q (q (w 0x1c2c3c3877d0dce 0x19c01c8069006e 0xacc0934037802a 0x1d443f7801b04e6) (w 0x81448c87a1025e 0x3c431b86330b8e 0x1c5439f820b0dda 0x8400a87830f22)) (q (w 0x101c1604067806e 0x1a63dc809b0bb6 0x1cdc034809d0e91 0x1b4383877f0dca) (w 0x2ba034c36b0042 0x109403480bf0636 0x1a60af8021002a 0x4e424881490e5d))))) (q (q (w 0x1b6c39b80bd0c66 0x57c01082df0566 0x8dc37c80168123 0x8242408139096a) (w 0x26e2118633017a 0x7bc0c083db003d 0x1d243dc85ef0ca2 0x26c383877f0e6e)) (w 0x1b740968920803f 0x7e00f86db0dca 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16711606407),(1,864786796167823391),(2,14564114486),(3,15503646784),(4,1135044007577378940),(5,837770147750158471),(6,12282355851),(7,810744151738220686),(8,98967590600851),(9,1425561),(10,1245273),(11,2454419179369517882660587839938585),(12,6509830169),(13,16980123835),(14,111062755410088),(15,253200324009308194217118380462051132907542),(16,1491030),(17,100615112966208),(18,7121285484550198460570),(19,140211456904651375882787954684854171590682),(21,102816082485383),(22,114362766647431),(23,1540314641887592503),(24,1116995523670524024),(25,1121499123901980838),(26,704571),(27,1116993323102634009),(28,1581239),(29,136902151053457),(30,6899906538517992513686),(31,1523798),(32,136904701583513),(33,136904768463029),(34,67797768039999964398932169738355474454),(35,1042415336882693115867868577814),(36,136903157686318),(37,9335174000970690896024),(38,828762948831117480),(39,128103306305670),(40,1121515067021893807),(41,15839133841),(42,1135044010866049205),(43,102812659482688),(44,16980344949),(46,29622040257307438311915551),(47,544755279586764162646139895952),(48,9298194876801996939296),(49,36573400654127493898756127),(50,931024605758134528724196319254),(51,9150269673680505405465),(52,614073271218696269270706552857),(53,704545),(54,42039289778447880263483007921274748950),(55,12550856839),(56,9298194897145512566875),(57,105563317084184),(58,463042468407366596429923745823),(59,833264898855452814),(60,75264192533143952200892568),(61,15503532177),(62,1121515068766724249),(63,1121515067021893786),(64,37782510941183411803652118),(65,389299645075102643614248539636182877913105),(67,58035301967181970713813014),(68,8783303496237146274366720655712288),(69,3914881423850300268976025895165976),(70,1139547607271907480),(71,1121523312889266344),(72,5030488237823559837878274142502937),(74,76171514154716222186291287),(75,1121502420288675873),(76,909827742123810986),(79,9187582049926497345688),(80,16980222128),(81,29319808824933322819051542),(82,990891985727356982),(83,124256626532522),(84,29233222134314316329594321042099601097795785900042),(85,10201727009),(88,1121523864255766681),(89,1841990940500246534),(90,139103389049007),(92,26127463994133958726140578880025575451288477548559),(93,97318389653534),(94,36573363742594709521121305),(96,6899911046515599401106),(97,307039355139028687716138410018),(101,106115422855195),(102,10268844175),(104,98416492470406),(105,83567246057496),(108,136352797950119),(109,9150449853955188408377),(111,127005338452137),(112,1040432131384664214),(114,1135044010798678196),(116,1032518460753602047669952765978),(117,136904701305001),(121,1139534963022348460),(122,12654876294568583880726),(123,129754453082280),(124,98967590600794),(129,12215058583),(130,842273197621723275),(131,8486344547104015368326),(133,27506309415035391927640086),(134,3711990470286728560539865455001631),(136,1022419382344016041),(137,18136064199188913963876374),(140,12987070831177367224352),(141,134702188298408),(143,12282355885),(145,100617059377305),(146,846779546565034118),(149,100617461899411),(152,14351832620417824284678),(158,98967590600871),(159,1121523313761779887),(161,16711688361),(162,136345482371159),(163,69520097645399546329940136),(167,7674696811759501688968),(168,96218878451854),(169,16980582604),(171,102816485138579),(172,914331891708084358),(173,15168037003),(175,12215058455),(177,14315123814493904920648),(178,101166211072023),(179,1135044010798751913),(181,12214255649),(187,5030513006902465600555706632060960),(189,2398328957001978265617),(190,16980246697),(191,111612511248552),(192,12986944724889504055321),(198,138555176919241),(200,6899906538516784431238),(201,94018043199622),(202,139104932872365),(203,124258371403944),(204,136904701313200),(206,102816082632846),(207,11141324945),(208,139101174169633),(212,9335043396581698486442),(215,86445095972907320600690719),(216,824242854582894678),(217,15571067097),(218,136904701509805),(220,833266547921461338),(221,1067467474185052302),(225,12953444505),(227,1777875),(229,819750800968704134),(233,4612231001816558919705),(234,64475265903537215234865257122017591328),(236,12886147105),(237,824254950418882710),(238,130873082981786942693638169),(240,1121523315305226415),(243,8744806156107557232810),(248,136351924822074),(249,616563962446658030561131806872),(250,103370241811370074846978073),(251,1751918947952836614),(252,309514329630169990502728065046),(253,252569087859954016349906550816),(254,6789226076824715755687),(257,15089702383366206349318),(259,138555109113945),(265,1425454),(268,1139531664017686696),(269,837770698043023529),(271,240186967199498103152007438358),(273,136904701354157),(275,127005405601961),(276,5608458769536509141024),(278,106115221594287),(279,12953428001),(281,3894673300019914812816879652167702),(285,12550848685),(286,15053106169082507141192),(293,136904701222993),(295,1540336631583080470),(296,96718677800160054364004384),(297,11807055684404653776928),(305,129757540212911),(307,16912195614),(308,37783211944481459865616416),(309,95667646251142),(323,8523224525002308264070),(325,824258249356419210),(326,124825907809688310046449686),(328,1425511),(329,4464634533428104454169),(343,136903157981353),(344,16980345013),(346,27808651527870649867649046),(347,12765561280206010277919),(351,837770147750289561),(366,710652844971044110869247524896),(369,2398324453952576544793),(375,8486322025807008301209),(395,9187347838004714799200),(404,16980181180),(419,837770147884556457),(436,10201784459),(441,136904701247661),(458,842274297670353043),(467,37783396384898398025883670),(468,136902889250969),(474,98967791927438),(475,1121498023584948377),(480,11806758476516061282336),(498,12886081569),(530,1116992773347090489),(568,139104060121269),(600,1884387),(609,15168135341),(611,98968060395688),(628,1117022465396703432),(650,26106183726),(684,139104932429854),(705,136904701575352),(713,136904701223057),(715,3514655),(730,3514649),(731,3547417),(734,3383583),(738,1116998272918749241),(739,3547423),(748,1121498024323154006),(749,3383607),(760,3547447),(765,13557440685),(775,3547457),(787,1121531011081502901),(791,3383639),(793,29319845736440270485192726),(797,3383643),(804,80273610948638),(833,12618689905101525147670),(840,27808651491856696322809878),(843,3383667),(893,837768498281513018),(900,80273610948698),(903,71334297747781722267123744),(909,1135006073687965820),(915,98967590625448),(974,136903694557337),(976,10551947470165694996502),(979,3449209),(982,837722313356206107),(983,114362766901263),(985,36574286124865180886564896),(988,1396148323836420118),(991,14228791441),(993,102816082608270),(996,86441553801713007995387935),(1010,16980443344),(1011,16980394186),(1012,19647258394216945615552526),(1016,80273610948694),(1019,136904768422064),(1021,3449143),(1025,29319845736440270149992480),(1031,1134987379708313724),(1033,139104932823221),(1039,3449175),(1048,136351656386614),(1050,3416445),(1071,6899906541266771706006),(1078,136904701657289),(1095,138555109056542),(1100,1736913),(1103,16980394154),(1115,1851597),(1124,13872514559909296537625),(1128,16980320460),(1134,10551929440923711389721),(1138,136904701509808),(1139,3579060207452397232153),(1148,29319845736440270149648410),(1149,4280086028447740739658),(1151,16926990841650492131721238),(1153,26599578134303431016497166),(1164,10551929453568162258970),(1165,3615971714397513334806),(1168,1540281106246066198),(1169,136905574113496),(1172,1540281106246066246),(1173,27506309415020548453507086),(1177,136905037242576),(1186,12618009843415447429145),(1196,1666395640714379335),(1197,138544975421470),(1212,3394610784962370650134),(1224,309514329630169990504271577119),(1230,16980320457),(1238,837770147146154130),(1240,10551929453568162258958),(1243,136903761952921),(1247,138555176976585),(1258,1121515068766740661),(1260,16980345005),(1271,16980582593),(1284,96218677125262),(1288,57128644878783260614418486),(1290,29319845736440270485192730),(1299,102816485294234),(1300,819754099772031030),(1303,15436693674),(1318,136905574113464),(1325,788210208669253766),(1329,127008157278374),(1338,16712040649),(1344,810744701695393960),(1348,98967590600734),(1349,139104865444013),(1357,102816753819818),(1363,139103388950701),(1368,9297978721614351261750),(1373,124258371461295),(1377,15168037037),(1388,16980541628),(1407,837770698043064486),(1419,14564303000),(1431,1116991675178483832),(1432,188022931521558),(1461,846779546699481258),(1466,1040432681274720431),(1467,8523238036351483216022),(1468,1135044010865787060),(1473,810742502202212376),(1475,828762948898177171),(1476,9187519004478308466856),(1483,100065758928919),(1488,98967590600800),(1491,15570698385)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2066881 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1bf4398875d002d 0x5a04dc6df0eb2 0xe9c3a087190f26 0x246405c89b0802f) (w 0x232434385c70b6e 0x5c38387370f0a 0x1b944478292802f 0x26c00d80170db6)) (q (w 0x1a4048801f0636 0xdc010801502be 0x2a402b401780ce 0x1d2c30385b10b8e) (w 0x4e409b828d0c6e 0x57c16f802f03a6 0x1ce421180bd0526 0x1e1c3be86e70f16))) (q (q (w 0x8400a80170e16 0x15c0ee4017806e 0x1df459883a70c6e 0x3b401c816b05be) (w 0x1b9c3c581d902da 0x5400b806b0032 0x1b7c0768086802f 0x49200cc03f0072)) (q (w 0x4bc361835900de 0x18dc2e381610f42 0x1b440368921084a 0x1b1400b80150d92) (w 0x1b4a00fc0170d96 0x1b2400a801f0102 0x3ca00fc0170d96 0x276410c81110436)))) (q (q (q (w 0x1b0c09c88f90916 0x5c3648423002a 0x5640608a2e805f 0x2a2c037828116ee) (w 0xb3c0b282c9005e 0x57c00b86b901c6 0x1ecc24f8058805f 0x140438784071132)) (q (w 0x1b143688015005e 0x2564494402f802e 0x1244211853103f6 0x46432586970c5e) (w 0x7c01786d3006f 0x1aec00a86cd01a6 0x1ae436286d10d92 0x114200fc0170d96))) (q (q (w 0x1e9c3fd881f00ca 0x16fa02bc5c1005f 0x1f2409c806301d2 0x1b4436486cb0d72) (w 0x6c36180390d82 0x7c0d08017003e 0x1aec045803680b3 0x1b3402c86d30da2)) (q (w 0x1b2c36486b9002a 0x5c00f80390d82 0x5c046804c802f 0x4408089ac803f) (w 0x2043a94059827a 0x3445ba40638e92 0x1ebc3f4406581c2 0x21b41d1833d09d6))))) (q (q (q (q (w 0x1efc23c80950a3a 0x90c1388443162e 0x13640cc8a4d0b06 0xbcc0008065002e) (w 0x8d427a4067802e 0xe7c10140698a32 0x207c3258453008a 0x542e085bd05ba)) (q (w 0x53c3564045802e 0x1dfc38384070106 0x4c411e81d480d7 0xe7c30788350166) (w 0x239c32a864d073a 0x4d4022806b0302 0x29c0f682390226 0x110c22282ab00d2))) (q (q (w 0x13c1cc842d13aa 0x401f80ed09c6 0x2419e88b705e6 0x1163bf8707002e) (w 0x10c13081b300bd 0x1143fb80c900aa 0x2dc5c3827d0592 0x22dc0fc87810e12)) (q (w 0xbcc00c80010012 0xfc0768063002e 0x19c00684b1002a 0xbcc00f801500c6) (w 0x6400b800100b2 0x84a004c03f01da 0x18c033800900c2 0xfc0768015003e)))) (q (q (q (w 0x402c82f30032 0x3cc5bc4009802e 0xbf4088821b09ca 0x3d43a54019834a) (w 0x540048b310efa 0x5c00c803f01da 0x1d2412580a28013 0x160c4ce83288033)) (q (w 0x643a5401f8446 0x7c00b40198216 0x12c45538146803f 0x3940d181a7003e) (w 0x7e00b8009034e 0x7c2588ac3028d 0x7e00481a3034e 0x71403b83fd0369))) (q (q (w 0x1ab2022c1a7002e 0x84c0bd80190b26 0x5c00a8007008a 0x1e167803f01da) (w 0x1d2c258819500c5 0x1e0456182908033 0x1c25880190216 0x3b400b8015003e)) (q (w 0x2a2003c009007e 0x16dc16b88dd026e 0x1be43a6860f0b8e 0x42c31b872f0e86) (w 0x2a2004c0ed1242 0x4d42da85970c0e 0x1ee447f85ef0bb6 0x1cdc3a482d704ea)))))) (q (q (q (q (q (w 0x24383877f0eb2 0x5401f800701da 0x2ddc0ab826a800f 0x5c00082f300ca) (w 0x44080885e8013 0x400480eb0023 0x17ec1b94009802e 0x2400cc1b507ee)) (q (w 0xe543f84009802e 0x144c10981ff02b6 0x7e00085d90eee 0xda408080cf0321) (w 0x4179827b0592 0x7f40194045802e 0xcc17e80108067 0x600b8001008a))) (q (q (w 0x54c008c0710c65 0x144c45b87890f02 0x3b400080338426 0x12c400b8015003e) (w 0x2425884c30012 0x7d41e04001800e 0x16f440f8607049e 0x14400281af0b82)) (q (w 0x840038017002a 0x160a004c001172e 0x35200fca4d013e 0x71c23c844504fe) (w 0x289c03f81050326 0x37c0474045802e 0x1c00b800903fe 0x2dac2768932809f)))) (q (q (q (w 0x7cc268801f07f6 0x5c26c8043034a 0x2e9c49586ac8087 0xb8c121822b0492) (w 0x1402181ab0006 0x5426c8b8900f2 0x40108007002e 0x252001c1a50426)) (q (w 0x101c24887e5055e 0x8a411980a30c66 0x1364001808f00f6 0x5c00a804f0426) (w 0xe0008b970042 0x2aec200819d001d 0x12c400380090087 0xc25880330006))) (q (q (w 0x2e5c0108017002a 0x4003823b0002 0x7ec2ac82668003 0x12ec0d386e70daa) (w 0x2840a940038dc6 0x5c0fd82670176 0x1b8c37286e70daa 0x5c0758a89002a)) (q (w 0x30c15d40078976 0xdd41bc87b90572 0x18dc248860f0be2 0x57c16b89450c66) (w 0x108c00180070db6 0x1b5436f86e50dce 0x5c00a86e30dd2 0xcf40ea40038002))))) (q (q (q (q (w 0x20d455d81f70dba 0x3bc1e5805b0c1e 0x23e432a864d01ce 0x99c08c86331006) (w 0x84c56185590dde 0x1b7c37584230a26 0x1b9c37186e90daa 0x5400184b10dca)) (q (w 0x60ec8001002e 0x5c1b183030095 0x1e4f780168007 0x26002807f0e5d) (w 0x112019c0630e95 0x137c2698213074a 0x158c25681ab0462 0x9cc08d891b057a))) (q (q (w 0xc0c00483490662 0x18dc2f88103002e 0x840af80151242 0x131c01240098072) (w 0x237409780330012 0x1c0b3892b0216 0x248431b85c7002e 0xe4010815f002a)) (q (w 0x256c31940098002 0x32c01940258dce 0x9408588dd0012 0x5449086370b8e) (w 0x1c01c815f0042 0xb40e540098002 0x63453a8a6309d6 0x4fc00f85831712)))) (q (q (q (w 0x5c18181670072 0xdca00fc001000e 0x2400f80f904ca 0x400b800702ce) (w 0x1e240088780800f 0x5c181822c8013 0x57c00485130426 0xc01c8021002a)) (q (w 0x2a02001c0070002 0x144c109825f1586 0x544f781430012 0x57c2588021002e) (w 0x1c00080030072 0x8bc01d83168007 0x400b80970156 0x1b4a000c00302d2))) (q (q (w 0x7ec24584911026 0x1b2425d86bb002e 0xe00a80010d96 0x240c04284070091) (w 0x1ec0af8699043e 0x1b2400b801501d6 0x2e0a003c0010d72 0x400b80070032)) (q (w 0x1b3436584230006 0x436480730d8a 0x4e455d86c28007 0x1e40188f90796) (w 0x22dc24881530da5 0x5c2898213000e 0x1b2c21186b90d9a 0x1b3c25880150d92))))))) (q (q (q (q (q (q (w 0xe00080730006 0x1244361801b0da5 0x1b2c36486330216 0x5435c809702be) (w 0xe400086cd002e 0x15c0d740018006 0x160c15283b48007 0x1eb43be40079246)) (q (w 0xfc0d8803c8013 0xbec37d40118002 0x26200ac00115fe 0x540ff87c30802) (w 0x714006828b023e 0x1d4a00bc0010026 0x1cbc01b80fb00da 0x1d443a186f901b6))) (q (q (w 0x66010874903e2 0x7ec01b848b0149 0x6e23087370dea 0x93a001c0fb0005) (w 0x6bc00185c1103e 0x6a43a0400381f6 0x7ec01b848b1422 0x118400187370dea)) (q (w 0x4c00c81ff0062 0x5c01084bb0002 0x207c0178682803f 0x72012c81f049e) (w 0x47c14582fb02fe 0x2c000800d050e 0x4c000800d8636 0x58c15a401d8002)))) (q (q (q (w 0x3ec21181390f22 0x20c40a2846108be 0x6c39f402d806a 0x94412987848037) (w 0x943c187590c16 0x9601a80fb0216 0x28a4017c25b044d 0xdc245874113b2)) (q (w 0x1cfc37a801b03f6 0x145401680250e6e 0x12ec0008013044a 0x6e00f801d006a) (w 0x108c3e480470b81 0x20c40a280fb04ea 0x12b402e401d806a 0x51400e82750846))) (q (q (w 0x400982251062 0x3400b401d806a 0x42a006c0010026 0x4c03a874b003a) (w 0x1ce407d877d0002 0x1d6c00685c50ee6 0xff4472400d8036 0x104017800703c2)) (q (w 0x4c00680078002 0xac4544400d8002 0x122c13389d9005e 0x12ec000801303f6) (w 0x1b8c23086e50daa 0x34376800d0dce 0x40038012801b 0x3640dd400d801a))))) (q (q (q (q (w 0x105c0cf80531412 0x4009809304c2 0x1c00683e5002f 0x82003c0010026) (w 0x6dc00a400d8022 0x3f40ed40118df6 0x41458a5b076a 0xa2c0918a80802b)) (q (w 0x138c313401b8002 0xc1400ec0b10aca 0x41d489b70df6 0x2a041db801c803f) (w 0x4c1d489b705de 0xd1c597401d8002 0x86000828b0036 0xb628082b101ed))) (q (q (w 0x56c3f384010029 0x41458010802b 0x203c095871a8023 0xcf437e402f8002) (w 0x1184298803704d2 0xbc1a3801a8067 0x132017c0010016 0x40dc828b0436)) (q (w 0x19240868022806b 0xbfc10d804d0256 0x2c01984910042 0xd421180110002) (w 0xd1c5d04011801a 0xbc008828b0036 0x2b0c0ad800b002a 0x400980070962)))) (q (q (q (w 0x1a4425f86ea8017 0x4621188fb12f2 0x1e0c39b82d90e1d 0x5dc0088759028a) (w 0x2b64094852f01c6 0x122c238836501ba 0x13a40168727078e 0x23440a9817d0fca)) (q (w 0x227c3f383cb07ee 0x2b0c00688b70a02 0x4c00384b102b6 0x1b72008c00b0002) (w 0x264437640158032 0x664188461040e 0x4e40128ab111f1 0x1bb401b86ee8037))) (q (q (w 0x108c00c801b0daa 0x51401287368033 0x3400a80190dca 0x1c258815b1586) (w 0x4400580010026 0x6613a8026802b 0x4e421187970e82 0x18ec04487308037)) (q (w 0x7e415b80fb0c86 0x4c112801b0922 0x6e21180070002 0x6c544807d0731) (w 0x3445b879d137e 0x1c258815b1586 0x10a00dc0010026 0x2b0c0ad800b0516)))))) (q (q (q (w 0x400980070962 0xe6403e80f88017 0xea44db89bf0036 0x22dc0088015003e) (w 0x4c00384b11586 0x62008c00b0002 0x1e243a587390846 0x443be86e70012)) (q (w 0x56c561800d044a 0x400980070962 0x99c50a40098016 0x1400186e50dce) (w 0xc406e812908ae 0x2c4097802b0052 0x79c51381070f86 0x10c05a8a9b0802))) (q (q (w 0x240ff8abb04c6 0x22dc561800d0016 0x12c4000801302b6 0xafc0004003800e) (w 0x65c200800e800b 0x41458043000a 0xf94066815102b6 0x1c25880010026)) (q (w 0x7400b40058006 0x24c0a888b704c2 0x141f280010026 0x70c00384b10006) (w 0x10026 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h57 h59 h61 h78 h95 h97 h103 h111 h114 h117 h120 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u47 := (R u111 Z2382 111)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have good : Claims4 f s2066881 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u117 Z1065 117),(R u111 (R u103 Z1999 103) 111),Z3602⟩,⟨Z302,Z1273,Z2285,Z3860⟩,⟨(R (R Z560 u79 79) u107 107),Z1432,(R u120 (R u117 Z2781 117) 120),Z3991⟩,⟨(R u78 Z817 78),(R (R Z1655 u95 95) u128 128),Z3317,(R Z4127 u109 109)⟩⟩,⟨⟨(R u1 Z102 1),(R u82 Z1115 82),(R u57 Z2070 57),Z3644⟩,⟨Z378,(R u82 Z1325 82),(R u78 Z2375 78),Z3900⟩,⟨Z610,(R (R Z1469 u31 31) u61 61),(R (R u120 (R Z2909 u119 119) 120) u128 128),Z4020⟩,⟨(R u82 Z903 82),(R Z1769 u39 39),Z3357,(R u82 Z903 82)⟩⟩,⟨⟨(R Z165 u2 2),(R (R Z1181 u95 95) u119 119),(R u98 Z2154 98),Z3739⟩,⟨(R u1 Z420 1),Z1370,(R u55 Z2607 55),Z3923⟩,⟨(R u78 Z652 78),Z1509,Z3010,Z4049⟩,⟨Z953,(R u98 Z1836 98),Z3463,Z953⟩⟩,⟨⟨(R u65 Z226 65),(R u120 Z1218 120),Z2229,Z3813⟩,⟨(R u78 Z504 78),Z1406,Z2682,(R Z3967 u79 79)⟩,⟨(R (R Z747 u31 31) u47 47),Z1541,(R (R Z3118 u123 123) u128 128),Z4077⟩,⟨(R u82 Z999 82),(R u34 Z1923 34),Z3547,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u18 Z1077 18),Z2026,Z3615⟩,⟨Z317,(R u18 Z1290 18),(R (R Z2302 u47 47) u61 61),Z3866⟩,⟨Z565,Z1438,(R u117 Z2788 117),(R Z3998 u109 109)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1666 1) 34),Z3323,(R Z4135 u112 112)⟩⟩,⟨⟨(R u65 Z117 65),(R u55 Z1136 55),(R (R (R (R Z2111 u97 97) u107 107) u109 109) u121 121),Z3690⟩,⟨Z383,(R u82 Z1334 82),(R (R Z2459 u47 47) u64 64),Z3904⟩,⟨Z615,Z1478,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4026⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1799,Z3395,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨Z184,Z1190,(R u98 Z2163 98),Z3756⟩,⟨(R u65 Z434 65),(R (R Z1390 u95 95) u123 123),Z2636,(R Z3929 u107 107)⟩,⟨(R u78 Z701 78),Z1527,(R (R Z3016 u114 114) u121 121),(R Z4055 u109 109)⟩,⟨Z963,Z1850,Z3488,Z963⟩⟩,⟨⟨(R u65 Z233 65),Z1225,Z2233,Z3820⟩,⟨Z517,Z1413,(R Z2697 u114 114),(R Z3973 u79 79)⟩,⟨Z777,Z1548,(R Z3123 u128 128),(R Z4085 u112 112)⟩,⟨(R u82 Z1011 82),(R u98 Z1943 98),Z3572,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1093 18),(R u103 Z2041 103),Z3620⟩,⟨(R u103 Z333 103),(R u18 Z1299 18),Z2332,Z3875⟩,⟨Z591,Z1442,Z2799,Z4005⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R Z1729 u2 2) 34),Z3331,Z4149⟩⟩,⟨⟨(R u65 Z128 65),(R u55 Z1148 55),(R u34 Z2122 34),Z3718⟩,⟨Z403,Z1344,(R (R (R Z2538 u97 97) u114 114) u121 121),Z3910⟩,⟨Z630,(R (R Z1496 u95 95) u125 125),(R u57 Z2966 57),Z4035⟩,⟨Z935,(R u34 Z1811 34),Z3432,Z935⟩⟩,⟨⟨Z194,Z1210,(R (R Z2193 u47 47) u59 59),Z3762⟩,⟨(R u65 Z446 65),Z1395,(R (R Z2645 u119 119) u123 123),Z3938⟩,⟨(R u78 Z713 78),(R u78 Z1532 78),(R (R Z3093 u59 59) u64 64),Z4063⟩,⟨Z970,(R u117 Z1888 117),Z3495,Z970⟩⟩,⟨⟨Z244,Z1229,Z2247,Z3835⟩,⟨Z522,Z1423,(R u117 Z2745 117),Z3981⟩,⟨Z785,Z1623,(R (R Z3199 u61 61) u64 64),(R (R Z4114 u107 107) u109 109)⟩,⟨Z1037,(R u98 Z1950 98),Z3579,Z1037⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z1108 82),(R u120 Z2053 120),Z3637⟩,⟨Z353,(R u82 Z1316 82),Z2343,Z3895⟩,⟨Z598,Z1446,(R u120 Z2898 120),Z4015⟩,⟨(R u18 Z896 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3339,Z4167⟩⟩,⟨⟨Z146,Z1167,(R u34 Z2134 34),Z3730⟩,⟨(R u1 Z411 1),(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),(R Z3919 u79 79)⟩,⟨Z634,Z1501,Z2991,(R Z4041 u112 112)⟩,⟨Z949,(R u34 Z1815 34),Z3445,Z949⟩⟩,⟨⟨(R u1 Z207 1),Z1214,Z2224,Z3767⟩,⟨(R u78 Z486 78),Z1401,(R u120 Z2678 120),(R Z3963 u79 79)⟩,⟨(R u78 Z721 78),(R u78 Z1536 78),Z3111,(R Z4069 u109 109)⟩,⟨(R u18 Z983 18),(R u34 Z1910 34),Z3539,(R u18 Z983 18)⟩⟩,⟨⟨(R u78 Z288 78),Z1256,(R (R Z2271 u107 107) u112 112),Z3849⟩,⟨Z530,Z1427,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3985⟩,⟨Z796,(R (R Z1631 u31 31) u64 64),(R (R Z3224 u125 125) u128 128),(R Z4122 u107 107)⟩,⟨Z1057,(R u103 Z1988 103),Z3593,Z1057⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u117 Z1069 117),(R u111 (R u103 Z2002 103) 111),Z3603⟩,⟨Z305,(R Z1285 u121 121),(R (R Z2297 u47 47) u61 61),Z3861⟩,⟨(R (R Z561 u79 79) u107 107),Z1433,(R u120 (R u117 Z2782 117) 120),(R Z3995 u107 107)⟩,⟨Z820,(R (R Z1656 u95 95) u128 128),Z3318,(R Z4131 u109 109)⟩⟩,⟨⟨(R u1 Z103 1),(R u82 Z1120 82),(R u57 Z2076 57),Z3651⟩,⟨Z379,(R u82 Z1328 82),(R (R Z2376 u109 109) u112 112),Z3901⟩,⟨Z612,(R (R Z1470 u31 31) u61 61),(R (R u120 (R Z2910 u119 119) 120) u128 128),(R Z4023 u107 107)⟩,⟨(R u82 Z906 82),(R u103 Z1778 103),Z3384,(R u82 Z906 82)⟩⟩,⟨⟨Z172,Z1182,(R u98 Z2157 98),Z3741⟩,⟨(R u1 Z423 1),Z1381,(R u55 Z2613 55),Z3924⟩,⟨(R (R Z670 u79 79) u109 109),Z1513,(R (R Z3012 u114 114) u121 121),Z4050⟩,⟨Z960,(R u98 Z1837 98),Z3464,Z960⟩⟩,⟨⟨(R u65 Z227 65),Z1222,Z2230,Z3816⟩,⟨Z512,Z1407,(R u120 Z2690 120),(R (R Z3970 u79 79) u107 107)⟩,⟨(R (R Z748 u31 31) u47 47),(R u78 Z1542 78),(R (R Z3119 u123 123) u128 128),Z4078⟩,⟨(R u82 Z1000 82),(R u98 Z1936 98),Z3553,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1081 18),Z2029,Z3616⟩,⟨(R Z323 u39 39),(R u18 Z1293 18),Z2329,Z3868⟩,⟨Z587,Z1439,(R u120 Z2793 120),(R Z3999 u112 112)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1668 1) 34),Z3325,(R Z4139 u112 112)⟩⟩,⟨⟨(R u65 Z125 65),(R u55 Z1139 55),(R (R (R (R Z2116 u97 97) u107 107) u109 109) u121 121),Z3691⟩,⟨Z385,Z1337,(R (R Z2460 u47 47) u64 64),(R Z3907 u107 107)⟩,⟨Z616,Z1490,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4032⟩,⟨Z917,(R u34 Z1800 34),Z3412,Z917⟩⟩,⟨⟨Z185,Z1196,Z2166,Z3758⟩,⟨(R u65 Z437 65),(R (R Z1392 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),(R Z3930 u109 109)⟩,⟨(R u78 Z704 78),Z1528,Z3071,(R Z4056 u112 112)⟩,⟨Z964,Z1852,Z3489,Z964⟩⟩,⟨⟨(R u65 Z237 65),(R u120 Z1226 120),Z2235,Z3823⟩,⟨Z518,Z1414,(R u117 Z2732 117),(R Z3975 u79 79)⟩,⟨Z782,Z1606,Z3177,Z4091⟩,⟨(R u82 Z1012 82),(R u98 Z1944 98),Z3574,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u18 Z1094 18),(R u120 (R u103 Z2043 103) 120),Z3632⟩,⟨(R u103 Z336 103),(R u18 Z1303 18),Z2335,Z3878⟩,⟨Z592,Z1443,(R u63 (R u55 Z2824 55) 63),Z4006⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1735 98),Z3333,Z4151⟩⟩,⟨⟨(R u65 Z129 65),(R Z1150 u31 31),(R u34 Z2125 34),Z3719⟩,⟨Z404,Z1349,(R u34 (R u18 Z2551 18) 34),Z3912⟩,⟨Z631,(R (R Z1497 u95 95) u125 125),(R u57 Z2968 57),Z4036⟩,⟨Z940,(R u34 Z1812 34),Z3434,Z940⟩⟩,⟨⟨(R u1 Z199 1),Z1211,(R (R Z2195 u47 47) u59 59),Z3763⟩,⟨(R u65 Z449 65),Z1398,(R (R Z2646 u119 119) u123 123),Z3939⟩,⟨(R u78 Z718 78),Z1533,(R (R Z3094 u59 59) u64 64),Z4064⟩,⟨(R u18 Z971 18),(R u117 (R u103 Z1894 103) 117),Z3496,(R u18 Z971 18)⟩⟩,⟨⟨(R u78 Z275 78),Z1235,Z2265,Z3837⟩,⟨Z524,Z1424,(R (R (R u117 Z2747 117) u119 119) u125 125),Z3982⟩,⟨Z786,(R (R Z1628 u31 31) u64 64),(R (R Z3200 u61 61) u64 64),(R (R Z4115 u107 107) u112 112)⟩,⟨(R Z1046 u53 53),Z1955,Z3582,(R Z1046 u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u82 Z1109 82),(R u120 Z2056 120),Z3639⟩,⟨Z363,(R u82 Z1319 82),(R Z2354 u14 14),(R Z3897 u79 79)⟩,⟨Z603,Z1447,(R u120 Z2901 120),Z4016⟩,⟨(R u18 (R Z900 u2 2) 18),Z1746,Z3341,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z158,(R (R Z1177 u95 95) u119 119),(R u34 Z2135 34),Z3733⟩,⟨(R u1 Z414 1),(R (R Z1366 u31 31) u59 59),Z2594,Z3920⟩,⟨Z638,Z1502,Z3003,Z4042⟩,⟨Z950,(R u98 Z1826 98),Z3449,Z950⟩⟩,⟨⟨(R u1 Z212 1),(R u120 Z1215 120),Z2226,Z3773⟩,⟨(R u78 Z492 78),Z1402,(R u120 Z2679 120),(R Z3964 u79 79)⟩,⟨(R u78 Z722 78),(R u78 Z1538 78),Z3112,(R Z4070 u112 112)⟩,⟨(R u18 Z984 18),(R u34 Z1916 34),Z3540,(R u18 Z984 18)⟩⟩,⟨⟨(R u78 Z293 78),Z1262,(R (R Z2272 u107 107) u112 112),Z3854⟩,⟨Z531,Z1428,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3986⟩,⟨Z797,Z1643,(R (R Z3225 u125 125) u128 128),(R Z4123 u107 107)⟩,⟨(R u117 Z1058 117),(R u111 (R u103 Z1989 103) 111),Z3594,(R u117 Z1058 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1070,(R (R u103 Z2007 103) u119 119),Z3613⟩,⟨Z308,(R Z1286 u121 121),(R (R Z2299 u47 47) u61 61),Z3863⟩,⟨(R (R Z563 u79 79) u107 107),Z1436,(R u120 (R u117 Z2783 117) 120),(R Z3996 u107 107)⟩,⟨(R (R Z828 u79 79) u112 112),(R (R Z1657 u95 95) u128 128),Z3319,(R Z4132 u109 109)⟩⟩,⟨⟨(R u1 Z104 1),Z1129,Z2077,Z3661⟩,⟨Z380,(R u82 Z1329 82),(R (R Z2456 u47 47) u64 64),Z3902⟩,⟨Z613,(R (R Z1471 u31 31) u61 61),(R u57 Z2922 57),(R Z4024 u109 109)⟩,⟨(R u82 Z907 82),(R u103 Z1791 103),Z3385,(R u82 Z907 82)⟩⟩,⟨⟨Z175,Z1184,(R u98 Z2158 98),Z3745⟩,⟨(R u1 Z424 1),(R Z1388 u95 95),Z2624,Z3925⟩,⟨(R u78 Z698 78),Z1515,(R (R Z3013 u114 114) u121 121),Z4051⟩,⟨Z961,(R u98 Z1839 98),Z3465,Z961⟩⟩,⟨⟨(R u65 Z231 65),(R u120 Z1223 120),Z2231,Z3817⟩,⟨Z513,Z1411,(R u120 Z2691 120),(R (R Z3971 u79 79) u109 109)⟩,⟨(R (R Z749 u31 31) u47 47),(R u78 Z1545 78),(R (R Z3120 u123 123) u128 128),(R Z4081 u107 107)⟩,⟨(R u82 Z1007 82),(R u98 Z1938 98),Z3559,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1087 18),(R (R Z2034 u39 39) u56 56),Z3618⟩,⟨(R u103 Z330 103),(R u18 Z1296 18),Z2330,Z3873⟩,⟨Z588,Z1440,(R u120 Z2794 120),(R Z4000 u112 112)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1669 1) 34),Z3327,(R Z4140 u112 112)⟩⟩,⟨⟨(R u65 Z126 65),(R u55 Z1142 55),Z2117,Z3694⟩,⟨Z401,Z1341,Z2488,(R Z3908 u109 109)⟩,⟨Z617,(R Z1494 u95 95),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4033⟩,⟨Z922,(R u34 Z1801 34),Z3417,Z922⟩⟩,⟨⟨(R Z190 u66 66),Z1199,Z2174,Z3759⟩,⟨(R u65 Z440 65),(R (R Z1393 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),(R Z3931 u112 112)⟩,⟨(R u78 Z706 78),(R u78 Z1529 78),Z3087,Z4057⟩,⟨Z966,(R (R Z1875 u39 39) u53 53),Z3491,Z966⟩⟩,⟨⟨(R u65 Z238 65),(R u120 Z1227 120),Z2240,Z3830⟩,⟨Z519,Z1418,(R u117 Z2733 117),(R Z3979 u79 79)⟩,⟨Z783,Z1617,Z3196,Z4099⟩,⟨Z1023,(R u98 Z1948 98),Z3575,Z1023⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1103 82),(R u103 Z2044 103),Z3633⟩,⟨(R u103 Z342 103),(R u18 Z1305 18),Z2337,Z3879⟩,⟨Z595,Z1444,(R (R u55 (R (R Z2829 u39 39) u53 53) 55) u56 56),Z4013⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1736 98),Z3335,Z4156⟩⟩,⟨⟨(R u65 Z130 65),Z1156,(R u34 Z2126 34),Z3722⟩,⟨Z405,(R Z1362 u31 31),(R u34 (R u18 Z2557 18) 34),Z3916⟩,⟨Z632,(R (R Z1499 u95 95) u125 125),(R u57 Z2972 57),(R Z4039 u107 107)⟩,⟨Z941,(R u34 Z1813 34),Z3437,Z941⟩⟩,⟨⟨(R u1 Z205 1),(R u120 Z1212 120),(R (R Z2196 u47 47) u59 59),Z3764⟩,⟨Z455,Z1399,Z2647,(R Z3961 u79 79)⟩,⟨(R u78 Z719 78),(R u78 Z1534 78),(R (R Z3096 u59 59) u64 64),Z4065⟩,⟨(R u18 Z981 18),Z1905,Z3505,(R u18 Z981 18)⟩⟩,⟨⟨(R u78 Z282 78),(R u57 Z1248 57),Z2269,Z3840⟩,⟨Z525,Z1425,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3983⟩,⟨Z787,(R (R Z1629 u31 31) u64 64),(R (R Z3201 u61 61) u64 64),(R Z4116 u107 107)⟩,⟨Z1051,(R u103 Z1985 103),Z3589,Z1051⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1113 82),Z2064,Z3641⟩,⟨Z374,(R u82 Z1322 82),(R Z2355 u14 14),Z3898⟩,⟨Z604,Z1452,(R (R u120 (R Z2906 u119 119) 120) u128 128),Z4017⟩,⟨(R u82 Z901 82),Z1754,Z3351,(R u82 Z901 82)⟩⟩,⟨⟨Z159,(R (R Z1179 u95 95) u119 119),(R u34 Z2137 34),Z3735⟩,⟨(R u1 Z415 1),(R (R Z1367 u31 31) u59 59),(R u55 Z2595 55),Z3921⟩,⟨(R Z643 u14 14),Z1504,Z3004,Z4044⟩,⟨Z951,(R u98 Z1827 98),Z3460,Z951⟩⟩,⟨⟨(R u1 Z213 1),Z1216,Z2227,Z3774⟩,⟨(R u78 Z497 78),Z1403,(R u120 Z2680 120),(R Z3965 u79 79)⟩,⟨(R u78 Z723 78),Z1539,Z3113,Z4071⟩,⟨(R u82 Z997 82),(R u34 Z1917 34),Z3542,(R u82 Z997 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1264,(R (R Z2274 u107 107) u112 112),Z3858⟩,⟨Z541,Z1429,Z2753,Z3987⟩,⟨(R u78 Z814 78),(R Z1653 u95 95),(R (R Z3226 u125 125) u128 128),(R (R Z4124 u109 109) u112 112)⟩,⟨Z1063,(R u111 (R u103 Z1993 103) 111),Z3595,Z1063⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1076,Z2011,Z3614⟩,⟨Z314,Z1288,(R (R Z2300 u47 47) u61 61),Z3864⟩,⟨(R (R Z564 u79 79) u107 107),Z1437,(R u117 Z2787 117),(R Z3997 u109 109)⟩,⟨Z830,(R u34 (R u1 Z1663 1) 34),Z3321,(R Z4133 u112 112)⟩⟩,⟨⟨(R u65 Z116 65),(R u55 Z1133 55),(R u57 Z2080 57),Z3670⟩,⟨Z382,(R u82 Z1332 82),(R (R Z2458 u47 47) u64 64),Z3903⟩,⟨Z614,(R (R Z1473 u31 31) u61 61),(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z4025 u112 112)⟩,⟨(R u82 Z910 82),(R (R Z1796 u97 97) u107 107),Z3392,(R u82 Z910 82)⟩⟩,⟨⟨Z176,Z1187,(R u98 Z2160 98),Z3749⟩,⟨(R u1 Z426 1),(R (R Z1389 u95 95) u123 123),Z2630,Z3926⟩,⟨(R u78 Z700 78),(R Z1525 u14 14),(R (R Z3015 u114 114) u121 121),(R Z4054 u107 107)⟩,⟨Z962,(R u98 Z1841 98),Z3467,Z962⟩⟩,⟨⟨(R u65 Z232 65),(R u120 Z1224 120),Z2232,Z3818⟩,⟨Z516,Z1412,Z2693,(R (R Z3972 u79 79) u112 112)⟩,⟨(R (R Z750 u31 31) u47 47),(R u78 Z1546 78),(R (R Z3122 u123 123) u128 128),(R Z4083 u109 109)⟩,⟨(R u82 Z1009 82),(R u98 Z1942 98),Z3561,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1089 18),(R u120 (R u103 Z2040 103) 120),Z3619⟩,⟨Z332,(R u18 Z1297 18),Z2331,Z3874⟩,⟨Z590,Z1441,(R u120 Z2795 120),Z4003⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1719 34),Z3328,Z4141⟩⟩,⟨⟨(R u65 Z127 65),(R u55 Z1145 55),(R u34 Z2119 34),Z3716⟩,⟨Z402,Z1343,(R Z2511 u53 53),(R Z3909 u112 112)⟩,⟨Z618,(R (R Z1495 u95 95) u125 125),Z2965,Z4034⟩,⟨Z934,(R u34 Z1810 34),Z3420,Z934⟩⟩,⟨⟨(R Z191 u66 66),(R Z1205 u56 56),(R (R Z2191 u47 47) u59 59),Z3760⟩,⟨(R u65 Z443 65),Z1394,(R Z2643 u119 119),Z3934⟩,⟨(R u78 Z711 78),Z1530,(R (R Z3092 u59 59) u64 64),Z4059⟩,⟨Z967,(R u117 (R u103 Z1881 103) 117),Z3493,Z967⟩⟩,⟨⟨(R u65 Z239 65),(R u120 Z1228 120),Z2242,Z3833⟩,⟨Z521,Z1421,(R u117 Z2736 117),(R Z3980 u79 79)⟩,⟨Z784,Z1620,(R (R Z3198 u61 61) u64 64),Z4101⟩,⟨Z1025,(R u98 Z1949 98),Z3578,Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1107 82),(R u120 (R u103 Z2047 103) 120),Z3635⟩,⟨(R u103 Z345 103),(R u18 Z1308 18),Z2341,Z3881⟩,⟨Z597,Z1445,(R u120 Z2897 120),Z4014⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1739 98),Z3337,Z4157⟩⟩,⟨⟨Z139,Z1161,(R u34 Z2128 34),Z3724⟩,⟨Z406,(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z3917⟩,⟨Z633,Z1500,Z2978,(R Z4040 u109 109)⟩,⟨Z948,(R u34 Z1814 34),Z3439,Z948⟩⟩,⟨⟨(R u1 Z206 1),Z1213,Z2223,Z3765⟩,⟨(R (R Z484 u2 2) u14 14),Z1400,(R Z2670 u56 56),(R Z3962 u79 79)⟩,⟨(R u78 Z720 78),Z1535,(R Z3097 u64 64),(R Z4068 u107 107)⟩,⟨(R u18 Z982 18),(R u34 Z1906 34),Z3525,(R u18 Z982 18)⟩⟩,⟨⟨(R u78 Z287 78),(R u57 Z1251 57),(R (R Z2270 u107 107) u112 112),Z3841⟩,⟨Z529,Z1426,(R (R u117 Z2749 117) u119 119),Z3984⟩,⟨Z795,(R (R Z1630 u31 31) u64 64),Z3221,(R Z4118 u107 107)⟩,⟨(R u117 Z1053 117),(R u111 (R u103 Z1986 103) 111),Z3591,(R u117 Z1053 117)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1114 82),Z2065,Z3642⟩,⟨Z377,(R u82 Z1323 82),(R u78 Z2374 78),Z3899⟩,⟨Z609,Z1455,(R (R u120 (R Z2907 u119 119) 120) u128 128),Z4019⟩,⟨(R u82 Z902 82),Z1766,Z3355,(R u82 Z902 82)⟩⟩,⟨⟨(R Z164 u2 2),(R (R Z1180 u95 95) u119 119),(R u98 Z2145 98),Z3737⟩,⟨(R u1 Z417 1),Z1369,(R u55 Z2606 55),Z3922⟩,⟨(R u78 Z650 78),Z1507,Z3007,Z4048⟩,⟨Z952,(R u98 Z1828 98),Z3462,Z952⟩⟩,⟨⟨(R u65 Z225 65),(R u120 Z1217 120),Z2228,Z3800⟩,⟨(R u78 Z498 78),Z1404,Z2681,(R Z3966 u79 79)⟩,⟨Z735,(R u78 Z1540 78),Z3117,Z4073⟩,⟨(R u82 Z998 82),(R u34 Z1922 34),Z3543,(R u82 Z998 82)⟩⟩,⟨⟨Z300,Z1267,Z2283,Z3859⟩,⟨Z546,Z1430,(R (R Z2776 u53 53) u56 56),Z3988⟩,⟨(R u78 Z815 78),(R (R Z1654 u95 95) u128 128),(R (R Z3227 u125 125) u128 128),(R Z4125 u109 109)⟩,⟨(R u117 Z1064 117),(R u111 (R u103 Z1995 103) 111),Z3596,(R u117 Z1064 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
