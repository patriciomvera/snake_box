import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 128653464518686) (lf 141838208024582) (lf 141838208024582)) (lf 96218610196615) (lf 8560262142083443769480) (lf 139104396091627)) (node (lf 2080497675) (lf 15906218125) (lf 50033618231379) (lf 14020102025498824900668)) (node (lf 47832446984199) (lf 7852171315) (lf 119311441666201) (lf 3326265)) (node (lf 51131384602653) (lf 4094124061) (lf 1843297) (lf 3391859))) (node (node (node (lf 13355786375) (lf 117660227125306) (lf 13355786375) (lf 13355786375)) (lf 11342766217) (lf 5436448843) (lf 13577380161132188991536)) (node (lf 26940249612303) (lf 96768768655502) (lf 133605361344659) (lf 1056893)) (node (lf 7896026205551422750854) (lf 1499191) (lf 120960977617050) (lf 3293509)) (node (lf 18144022454287) (lf 139100905971869) (lf 194620672491619) (lf 3473791))) (node (node (node (lf 900812294652559497) (lf 128657491050586) (lf 900812294652559497) (lf 900812294652559497)) (lf 10994520702001000833034) (lf 5436432399) (lf 1666395641519685682)) (node (lf 5570224147) (lf 97318524493969) (lf 16443449557) (lf 3522823)) (node (lf 32437673615371) (lf 1515577) (lf 68725987057741) (lf 3490135)) (node (lf 53328528793629) (lf 1745097) (lf 1044962122311188646) (lf 1179664))) (node (node (node (lf 7453250302387237781643) (lf 133056611369066) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288703019) (lf 7583965201) (lf 1675407238955171892)) (node (lf 117108525703317) (lf 63225878437907) (lf 14430134471) (lf 3162407)) (node (lf 120409073885339) (lf 1414163272303001642) (lf 123709890863261) (lf 3424615)) (node (lf 6509830161) (lf 1646665) (lf 1630362445917274154) (lf 102265050841116)))) (node (node (node (node (lf 9799024774) (lf 138549069316126) (lf 9799024774) (lf 9799024774)) (lf 127005875364007) (lf 7181393995) (lf 139104127639725)) (node (lf 3154239495) (lf 26941189316623) (lf 63228026216531) (lf 139104664395965)) (node (lf 87421443301511) (lf 7852236853) (lf 977398781112287384) (lf 3506491)) (node (lf 121506572230805) (lf 68723570860077) (lf 106390194929471084095537184) (lf 3342709))) (node (node (node (lf 11208417415) (lf 128655343566906) (lf 11208417415) (lf 11208417415)) (lf 15637815465) (lf 7315529805) (lf 132507057660081)) (node (lf 114908697059469) (lf 3288719401) (lf 5973385299) (lf 3162371)) (node (lf 828746454143238280) (lf 30239992635415) (lf 1810525) (lf 3244363)) (node (lf 10551960966121102983182) (lf 1135011022027194524) (lf 15705358563) (lf 85771570872336))) (node (node (node (lf 5033287691) (lf 138553095848026) (lf 5033287691) (lf 5033287691)) (lf 129204361732267) (lf 1504253957957566478) (lf 16443662515)) (node (lf 10403094675) (lf 132503030800529) (lf 16443416725) (lf 3490077)) (node (lf 50031738707979) (lf 3825639449) (lf 123709890978005) (lf 3490139)) (node (lf 2214846481) (lf 5839069255) (lf 1621353597059530792) (lf 100065759117336))) (node (node (node (lf 95118293082253) (lf 1966192) (lf 95118293082253) (lf 95118293082253)) (lf 4094042157) (lf 62128917192721) (lf 138554908754100)) (node (lf 17044108140563) (lf 102816619602099) (lf 53332287348821) (lf 3457327)) (node (lf 120407194820747) (lf 103916399648939) (lf 8265136760400524181660) (lf 3309929)) (node (lf 1482925) (lf 5973352521) (lf 129758144512202) (lf 126454307012636)))) (node (node (node (node (lf 4764852231) (lf 117659958689846) (lf 4764852231) (lf 4764852231)) (lf 3288670247) (lf 12175328519691929477130) (lf 1080994218401956012)) (node (lf 87420906365063) (lf 1360113478899384334) (lf 12470404365078758055954) (lf 139104597278908)) (node (lf 118207768879239) (lf 16443154611) (lf 50033349713947) (lf 3375425)) (node (lf 846763051944411276) (lf 8389107757) (lf 123709823844560) (lf 3219847))) (node (node (node (lf 92918464454791) (lf 119861129461846) (lf 92918464454791) (lf 92918464454791)) (lf 1400875) (lf 14832738507) (lf 132506990543024)) (node (lf 936828446616682632) (lf 3288702993) (lf 7852466261) (lf 3293443)) (node (lf 972878684850667656) (lf 1396146124410372118) (lf 53332555816989) (lf 3457359)) (node (lf 87421510402190) (lf 3825606689) (lf 56631493189671) (lf 102264245534736))) (node (node (node (lf 11476770955) (lf 1835104) (lf 11476770955) (lf 11476770955)) (lf 129205167055019) (lf 6510223437) (lf 16309313715)) (node (lf 14161207443) (lf 1466419) (lf 48934106587159) (lf 3490079)) (node (lf 87421711769747) (lf 101717107875993) (lf 139103053766869) (lf 3375457)) (node (lf 2214830105) (lf 5839052807) (lf 132506789159081) (lf 123155503644696))) (node (node (node (lf 1171471) (lf 2064508) (lf 1171471) (lf 1171471)) (lf 11879686315) (lf 132505178579089) (lf 1990871)) (node (lf 47830836387863) (lf 133603213631667) (lf 48934106505241) (lf 3162419)) (node (lf 6862900449933387776138) (lf 846779546229620890) (lf 794719) (lf 3178861)) (node (lf 56628003282983) (lf 14564270279) (lf 1941613) (lf 1277980)))) (node (node (node (node (lf 79187223900077411688054791) (lf 128655075131446) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 7046832169) (lf 119860459298954) (lf 62129722695729)) (node (lf 96217938911367) (lf 96218744414351) (lf 133605361361107) (lf 1056863)) (node (lf 118208171532423) (lf 12685058197) (lf 12765570287405265141786) (lf 3547567)) (node (lf 8117414155484147122316) (lf 139100906021045) (lf 15101264080) (lf 3359103))) (node (node (node (lf 92919001391241) (lf 1753174) (lf 92919001391241) (lf 92919001391241)) (lf 32438747488267) (lf 15906513101) (lf 64329148555315)) (node (lf 936845489248239752) (lf 7583703057) (lf 14832804051) (lf 3482023)) (node (lf 50029859676187) (lf 12282388647) (lf 51133398229021) (lf 3342675)) (node (lf 87421510402190) (lf 1441222253261226016) (lf 1612345298024710182) (lf 126453501706256))) (node (node (node (lf 13624270987) (lf 133056342933606) (lf 13624270987) (lf 13624270987)) (lf 1053944579064430763) (lf 7583965257) (lf 2007157)) (node (lf 7748434236364146507923) (lf 63225475784723) (lf 12617996333166656897046) (lf 3227941)) (node (lf 102814874558611) (lf 33539064487979) (lf 139103053766813) (lf 3162467)) (node (lf 6509830173) (lf 118210990497927) (lf 59930564976683) (lf 1245208))) (node (node (lf 25840603766799) (lf 11879686285) (lf 132506252353681) (lf 1761463)) (node (lf 47832446984211) (lf 1089973376486105234) (lf 123709622509781) (lf 3424567)) (node (lf 8043618171440365453450) (lf 102816283967642) (lf 6376087583) (lf 3285391)) (node (lf 56628003266567) (lf 14027399305) (lf 68726792478765) (lf 117658348077086))))) (node (node (node (node (node (lf 1138823) (lf 131951999451166) (lf 1138823) (lf 1138823)) (lf 127005338443943) (lf 1663051) (lf 132507057873101)) (node (lf 3154239499) (lf 1433647) (lf 63227757764691) (lf 14020102025498824769596)) (node (lf 87421443301523) (lf 4094107701) (lf 123709622493337) (lf 3359035)) (node (lf 85837127663781805736280084) (lf 8389107771) (lf 53332555800657) (lf 3424627))) (node (node (node (lf 10134610055) (lf 119859250413626) (lf 10134610055) (lf 10134610055)) (lf 15637749927) (lf 6241755211) (lf 13577380161132188794928)) (node (lf 44533509398537) (lf 96218677297294) (lf 981902380739747986) (lf 8657969249)) (node (lf 1253401) (lf 31339772796967) (lf 120960977551514) (lf 3342661)) (node (lf 18144022421519) (lf 139100905906333) (lf 194621209362531) (lf 3506559))) (node (node (node (lf 1138699) (lf 131956025983066) (lf 1138699) (lf 1138699)) (lf 10994736874783114616842) (lf 5436399631) (lf 1666395090623021106)) (node (lf 3422773267) (lf 132503030849705) (lf 14564368533) (lf 3178765)) (node (lf 50029859659787) (lf 3825655861) (lf 53332555702301) (lf 3539287)) (node (lf 18144022437905) (lf 1745101) (lf 1908841) (lf 138548129792016))) (node (node (node (lf 9887797121271134789642) (lf 1917034) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 4094009387) (lf 62128917192781) (lf 139104664576213)) (node (lf 954862087250813074) (lf 11289668611578937106450) (lf 14430134423) (lf 3162411)) (node (lf 102815008776339) (lf 1414163272303001626) (lf 139103322218653) (lf 3457383)) (node (lf 160532187676712) (lf 5436416071) (lf 1630361895557480490) (lf 117658213859356)))) (node (node (node (node (lf 1105927) (lf 131953073193006) (lf 1105927) (lf 1105927)) (lf 127005338427527) (lf 6107521035) (lf 139104396091597)) (node (lf 3154370575) (lf 25841409253391) (lf 50033618214931) (lf 139104127525053)) (node (lf 100615985504407) (lf 12416622771) (lf 1794139) (lf 3522875)) (node (lf 121506572181645) (lf 68723570860061) (lf 106390194929471084095471648) (lf 3252619))) (node (node (node (lf 13355901063) (lf 131953878499386) (lf 13355901063) (lf 13355901063)) (lf 12416524425) (lf 5436448781) (lf 132506789224625)) (node (lf 114908697059465) (lf 3288719377) (lf 6241820755) (lf 3187075)) (node (lf 972861642219094152) (lf 1396146674501828646) (lf 53332555817045) (lf 3342667)) (node (lf 10551960966121102950414) (lf 4094107697) (lf 16242229475) (lf 86871082516496))) (node (node (node (lf 2885902347) (lf 126458870415456) (lf 2885902347) (lf 2885902347)) (lf 102815948431499) (lf 1504253957957533710) (lf 134706483716275)) (node (lf 14161191059) (lf 797232803100295312) (lf 9003002018649834406036) (lf 3359007)) (node (lf 85231410240267290920763402) (lf 3825541145) (lf 123709890977997) (lf 3244381)) (node (lf 53328528793617) (lf 6912811079) (lf 1621357445551554600) (lf 102264782405656))) (node (node (node (lf 112710479126669) (lf 138554572243056) (lf 112710479126669) (lf 112710479126669)) (lf 3288702989) (lf 101553901350691461164236816) (lf 134706416484532)) (node (lf 30238247673875) (lf 102816485367955) (lf 48934106603545) (lf 3506479)) (node (lf 120409073901723) (lf 103916399648923) (lf 9298154428528259072156) (lf 3342697)) (node (lf 12081004712) (lf 7047094345) (lf 129758144512170) (lf 128653330300956)))) (node (node (node (node (lf 2617434119) (lf 119858981978166) (lf 2617434119) (lf 2617434119)) (lf 3825541159) (lf 129207314784459) (lf 1135037413930401964)) (node (lf 96216999387271) (lf 1360112928808026126) (lf 12470512453668838203410) (lf 139104060407996)) (node (lf 100615985488019) (lf 12685090997) (lf 12765570287955625001034) (lf 3473729)) (node (lf 990878240020267148) (lf 8389107741) (lf 123709823844560) (lf 3375485))) (node (node (node (lf 110510650499207) (lf 123159664394326) (lf 110510650499207) (lf 110510650499207)) (lf 32438747504683) (lf 15906480331) (lf 132506722107568)) (node (lf 7674638247921714299016) (lf 7583703085) (lf 5973385237) (lf 3326211)) (node (lf 972878684850651272) (lf 12416639155) (lf 68725718605909) (lf 3490127)) (node (lf 10671571094) (lf 1441222253529727024) (lf 1612345848116297798) (lf 117657408552976))) (node (node (node (lf 13624254603) (lf 138553498501216) (lf 13624254603) (lf 13624254603)) (lf 129204361715851) (lf 7583965261) (lf 16309182643)) (node (lf 12013756563) (lf 32439284441139) (lf 48934106488855) (lf 3522847)) (node (lf 87421711769739) (lf 101717040857256) (lf 121510733455517) (lf 3490145)) (node (lf 53328528777241) (lf 6912794631) (lf 128108541313192) (lf 126454038577176))) (node (node (lf 17043571204107) (lf 12684992683) (lf 132506252353737) (lf 1990839)) (node (lf 47832447000599) (lf 133603213598867) (lf 53332287332377) (lf 3277107)) (node (lf 8043492070650799079562) (lf 103366643826858) (lf 6510338079) (lf 3244397)) (node (lf 56628540153895) (lf 13490512009) (lf 68727060930667) (lf 138548935098396)))) (node (node (node (node (lf 9597689991) (lf 131953610063926) (lf 9597689991) (lf 9597689991)) (lf 7046897705) (lf 128656552321162) (lf 62129722499121)) (node (lf 711647915559436422) (lf 792729753094504590) (lf 120410819158163) (lf 25636634718)) (node (lf 118209782210711) (lf 16443220149) (lf 121510733439131) (lf 3178821)) (node (lf 990895282651824268) (lf 103916399599773) (lf 123709823844560) (lf 3383707))) (node (node (node (lf 110511187435657) (lf 138552827412566) (lf 110511187435657) (lf 110511187435657)) (lf 58827831894059) (lf 14027432077) (lf 64329148424243)) (node (lf 1204243) (lf 91882494582086001678942224) (lf 16443416787) (lf 3514795)) (node (lf 50031738724379) (lf 12282388631) (lf 68725718605853) (lf 3408215)) (node (lf 18144022470681) (lf 630857) (lf 15638257891) (lf 128652524994576))) (node (node (node (lf 11476885643) (lf 1884262) (lf 11476885643) (lf 11476885643)) (lf 1053937981860438154) (lf 5436416017) (lf 68727329415253)) (node (lf 86321931657363) (lf 32439284424723) (lf 12617996333166656798742) (lf 3260709)) (node (lf 120407060603027) (lf 33539064487963) (lf 139103322218709) (lf 3309923)) (node (lf 2214797329) (lf 126458200129735) (lf 58830516477995) (lf 138548666662936))) (node (node (lf 2080514063) (lf 15906250925) (lf 1008921229187940496) (lf 133056343752886)) (node (lf 30238650327047) (lf 1482805) (lf 119311441764505) (lf 3506487)) (node (lf 8043618172539877081226) (lf 1548349) (lf 778327) (lf 3375473)) (node (lf 56628540137479) (lf 15638143177) (lf 13429734148749316948012) (lf 119857371365406))))) (node (node (node (node (node (lf 1204359) (lf 133051511095326) (lf 1204359) (lf 1204359)) (lf 100616656707719) (lf 6107537483) (lf 132507057873069)) (node (lf 25840603750407) (lf 26941189349415) (lf 63228026200147) (lf 14020102025498287898684)) (node (lf 100615582834835) (lf 3825639445) (lf 123709622395033) (lf 3391803)) (node (lf 85837127663781805736280076) (lf 33539064504349) (lf 53332287299617) (lf 3277173))) (node (node (node (lf 11208351879) (lf 123157785346106) (lf 11208351879) (lf 11208351879)) (lf 12416589993) (lf 7315497035) (lf 13577380161131920359472)) (node (lf 82209907429036952849072140) (lf 1450033) (lf 1089988771796639890) (lf 1056881)) (node (lf 48930482233367) (lf 31339772796951) (lf 990912328639266970) (lf 3342663)) (node (lf 17044242358287) (lf 851282596235411612) (lf 194621209395299) (lf 3539327))) (node (node (node (lf 1812062219) (lf 133055537627226) (lf 1812062219) (lf 1812062219)) (lf 10994736881380184383498) (lf 5033746447) (lf 16443662563)) (node (lf 5570256915) (lf 132503030849681) (lf 16443482325) (lf 3457297)) (node (lf 50031738740763) (lf 3825655849) (lf 68725987057693) (lf 3211609)) (node (lf 2214846489) (lf 14228750536) (lf 62129454243913) (lf 85772107743256))) (node (node (node (lf 86321394720907) (lf 138554169589866) (lf 86321394720907) (lf 86321394720907)) (lf 3020251149) (lf 62128917192777) (lf 139104664576181)) (node (lf 954862087519248530) (lf 11289920813158069854226) (lf 972895731106496662) (lf 3244331)) (node (lf 120407194820755) (lf 1414163272302936090) (lf 139103053717661) (lf 3178857)) (node (lf 1417385) (lf 5973286983) (lf 130307900137643) (lf 119857237147676)))) (node (node (node (node (lf 1543626759) (lf 1425454) (lf 1543626759) (lf 1543626759)) (lf 1035927981128999046) (lf 7181262859) (lf 139104396091565)) (node (lf 87420906365067) (lf 1360113478899417126) (lf 63227757748243) (lf 139104597410012)) (node (lf 118208171548823) (lf 12685058227) (lf 51133398278219) (lf 3277117)) (node (lf 121508719730837) (lf 4094074909) (lf 106390194929471083827036192) (lf 3449251))) (node (node (node (lf 7305658333200028598407) (lf 1523770) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637881001) (lf 7315628109) (lf 132506990739664)) (node (lf 114908697043081) (lf 7583703087) (lf 7852433491) (lf 3227907)) (node (lf 972878684850667668) (lf 1396146674501828630) (lf 53332555817037) (lf 3359055)) (node (lf 10551960965571011592206) (lf 4094107681) (lf 16242262243) (lf 95667175669776))) (node (node (node (lf 5033385995) (lf 128657893703776) (lf 5033385995) (lf 5033385995)) (lf 129205167038635) (lf 1504253957554880526) (lf 134706483585203)) (node (lf 10403111059) (lf 1080961229026328744) (lf 1761367) (lf 3408159)) (node (lf 85232590831888008332066826) (lf 11511025036863824265240) (lf 139103322218715) (lf 3342685)) (node (lf 6509830175) (lf 56630687899719) (lf 132506789404873) (lf 117657945423896))) (node (node (node (lf 918828891648401546) (lf 1982578) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315267629) (lf 132506252353741) (lf 138554908508340)) (node (lf 17044108140551) (lf 133603213615283) (lf 53332287348809) (lf 3522863)) (node (lf 120409073868947) (lf 103916399583387) (lf 6510338139) (lf 3391851)) (node (lf 1368103) (lf 7047159881) (lf 129758144315562) (lf 131951865233436)))) (node (node (node (node (lf 4764917767) (lf 123157516910646) (lf 4764917767) (lf 4764917767)) (lf 7046766631) (lf 120410282221707) (lf 1135039063399170220)) (node (lf 96217938927759) (lf 97318524510375) (lf 120410953392339) (lf 1139544861982818492)) (node (lf 118208171532435) (lf 12416622741) (lf 12765570287955625000986) (lf 3506497)) (node (lf 990895282651873428) (lf 95509714816837451367415836) (lf 15101296856) (lf 3391869))) (node (node (node (lf 92919001325703) (lf 128657222615126) (lf 92919001325703) (lf 92919001325703)) (lf 58827026571307) (lf 13758980237) (lf 1085497268139327664)) (node (lf 936845489248256140) (lf 3288670225) (lf 7852499029) (lf 3350935)) (node (lf 1269787) (lf 12416639143) (lf 51133398294557) (lf 3539279)) (node (lf 10671571086) (lf 1441222253529727008) (lf 1612345848116297766) (lf 119856431841296))) (node (node (node (lf 10403045515) (lf 128658296356966) (lf 10403045515) (lf 10403045515)) (lf 129205167022219) (lf 5436448785) (lf 133605898215603)) (node (lf 14161240211) (lf 63225610018867) (lf 47834326425623) (lf 3178789)) (node (lf 102815008792731) (lf 101716906541208) (lf 139103053766861) (lf 3514795)) (node (lf 2214830097) (lf 56630687883271) (lf 131957033337000) (lf 128653061865496))) (node (node (lf 17043571204103) (lf 15906218155) (lf 123709085524113) (lf 1892567)) (node (lf 30238650327059) (lf 837769598330101906) (lf 53332287234073) (lf 3309875)) (node (lf 8043618172539944263826) (lf 103366643826842) (lf 6376087639) (lf 3309933)) (node (lf 30239724199943) (lf 14564335817) (lf 62129722712141) (lf 100066161770526)))) (node (node (node (node (lf 10134560903) (lf 1490998) (lf 10134560903) (lf 10134560903)) (lf 11879653543) (lf 128657491845258) (lf 62129454063665)) (node (lf 783705509597364358) (lf 96768768688294) (lf 133605361377491) (lf 8658067569)) (node (lf 118209782145159) (lf 16443154581) (lf 121510733373595) (lf 3195205)) (node (lf 1302559) (lf 139100906021037) (lf 1859683) (lf 3408255))) (node (node (node (lf 900812294115631238) (lf 123159932829786) (lf 900812294115631238) (lf 900812294115631238)) (lf 58827026554891) (lf 15906611405) (lf 1666395641519816786)) (node (lf 1812127763) (lf 97318524526737) (lf 14295916693) (lf 3547567)) (node (lf 32437673615379) (lf 12282290327) (lf 68725987057749) (lf 3424599)) (node (lf 18144022470673) (lf 178126521466952) (lf 15638257831) (lf 131951059927056))) (node (node (node (lf 13624369291) (lf 138553901154406) (lf 13624369291) (lf 13624369291)) (lf 1053944578930204810) (lf 7584096337) (lf 68727329415221)) (node (lf 99516071190675) (lf 63225878470707) (lf 12617996332616565440534) (lf 3309861)) (node (lf 102814874558603) (lf 33539064422427) (lf 123709890928797) (lf 3342691)) (node (lf 53328528744465) (lf 117661167575174) (lf 1630362445917470794) (lf 86871887822876))) (node (node (lf 3154255887) (lf 12684992653) (lf 1080978823225868432) (lf 2072701)) (node (lf 47830836371463) (lf 3825639475) (lf 123709622509769) (lf 3522871)) (node (lf 1286173) (lf 4094124085) (lf 6376054815) (lf 3457393)) (node (lf 10847144907794660253702) (lf 14564270217) (lf 13429788191944845393964) (lf 123155906297886))))) (node (node (node (node (node (lf 1204363) (lf 1294366) (lf 1204363) (lf 1204363)) (lf 100617059360903) (lf 7181279307) (lf 139104127639757)) (node (lf 2080497671) (lf 26941189349391) (lf 63227623530515) (lf 139104664527069)) (node (lf 118207768879251) (lf 7852204085) (lf 1008925627905638600) (lf 3440955)) (node (lf 103914386186389) (lf 68723570860085) (lf 106390194929471084095537232) (lf 3309941))) (node (node (node (lf 13355835527) (lf 126456320278586) (lf 13355835527) (lf 13355835527)) (lf 11879653513) (lf 6241787981) (lf 132507057856721)) (node (lf 79724190736521) (lf 3288719405) (lf 1089990970819895442) (lf 1056865)) (node (lf 48932092911641) (lf 31339772698647) (lf 120410617757850) (lf 3162443)) (node (lf 10551960966121102983190) (lf 1135011022429913260) (lf 133606435250403) (lf 83572547584016))) (node (node (node (lf 2885804043) (lf 1785946) (lf 2885804043) (lf 2885804043)) (lf 102816082665643) (lf 1504253957957566534) (lf 16443662547)) (node (lf 10134659219) (lf 132503030833297) (lf 14832803989) (lf 3244315)) (node (lf 50031738707987) (lf 3825655833) (lf 105181121517887267174711324) (lf 3391835)) (node (lf 53328528793625) (lf 1630279) (lf 62129454243881) (lf 86871619387416))) (node (node (node (lf 112709673787531) (lf 133057014022256) (lf 112709673787531) (lf 112709673787531)) (lf 7315234859) (lf 53331750363153) (lf 139104664330421)) (node (lf 1237015) (lf 11289920815357093109778) (lf 1777753) (lf 3309867)) (node (lf 102815008776331) (lf 1414162721943142426) (lf 139103053652125) (lf 3211625)) (node (lf 1482921) (lf 7047028807) (lf 129207851638955) (lf 123155772080156)))) (node (node (node (node (lf 2617368583) (lf 102266795671606) (lf 2617368583) (lf 2617368583)) (lf 1384489) (lf 58829979607051) (lf 139104127393965)) (node (lf 96216999387275) (lf 1360113478899417102) (lf 63228026183699) (lf 139104597409980)) (node (lf 100615582834823) (lf 12148170901) (lf 51133398212635) (lf 3350935)) (node (lf 121508719730829) (lf 8389107765) (lf 123709890961617) (lf 3187075))) (node (node (node (lf 84122371432583) (lf 138550948364346) (lf 84122371432583) (lf 84122371432583)) (lf 8560118009301034123400) (lf 14027432139) (lf 132506990739632)) (node (lf 792713258540826760) (lf 62125695688721) (lf 6241853525) (lf 3285391)) (node (lf 7969822186296669536392) (lf 1396146674501730326) (lf 68725987057755) (lf 3440975)) (node (lf 87421510402190) (lf 4094042145) (lf 1892455) (lf 100065222246416))) (node (node (node (lf 5033517067) (lf 131956428636256) (lf 5033517067) (lf 5033517067)) (lf 102816082649227) (lf 1712209) (lf 16309313747)) (node (lf 12013723795) (lf 1080961228892078224) (lf 48934106587207) (lf 3440927)) (node (lf 85232590957988797898440714) (lf 101717107974297) (lf 123709890977949) (lf 3318163)) (node (lf 18143888220177) (lf 6912925767) (lf 132506789404841) (lf 119856968712216))) (node (node (node (lf 918828892453707914) (lf 138554706460786) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315365933) (lf 123709085556881) (lf 1990887)) (node (lf 30238650343447) (lf 102816619585683) (lf 53332287348761) (lf 3211569)) (node (lf 120409073868939) (lf 102816351084699) (lf 6510338135) (lf 3457387)) (node (lf 30239724216359) (lf 14027399367) (lf 129207784521898) (lf 133051376877596)))) (node (node (node (node (lf 4765048839) (lf 126456051843126) (lf 4765048839) (lf 4765048839)) (lf 3825606697) (lf 129207314768011) (lf 1974385)) (node (lf 96217938911371) (lf 97318524510351) (lf 118211795902611) (lf 1139544861982818492)) (node (lf 100615985488007) (lf 16443187381) (lf 12765570287955624935450) (lf 3522881)) (node (lf 990895282651873420) (lf 103916399665309) (lf 15101296848) (lf 3416479))) (node (node (node (lf 110511187370119) (lf 131955757547606) (lf 110511187370119) (lf 110511187370119)) (lf 58827831877675) (lf 14832771277) (lf 1990771)) (node (lf 936845489248256136) (lf 7583703081) (lf 14564368595) (lf 3449251)) (node (lf 32437673631771) (lf 100617327796375) (lf 68725718605901) (lf 3244369)) (node (lf 10671538318) (lf 1441222253529661472) (lf 1612345848116068390) (lf 123154966773776))) (node (node (node (lf 11476787339) (lf 131956831289446) (lf 11476787339) (lf 11476787339)) (lf 837765199746654346) (lf 6510223433) (lf 1099011914909499570)) (node (lf 14161436819) (lf 63225878454323) (lf 12617996333166656897094) (lf 3195173)) (node (lf 120407194837147) (lf 1531963) (lf 121510733389981) (lf 3539297)) (node (lf 53328528777233) (lf 12027736550504451858438) (lf 1925227) (lf 131951596797976))) (node (node (lf 1140973575) (lf 12685025453) (lf 132505178546321) (lf 1892535)) (node (lf 47830836371475) (lf 1089971177462849682) (lf 12691760790363645214744) (lf 3359031)) (node (lf 8043618172539944263818) (lf 103366643761306) (lf 778331) (lf 3342701)) (node (lf 56628540203047) (lf 15638077641) (lf 62129722712109) (lf 102265185058846)))) (node (node (node (node (lf 11208302727) (lf 138550679928886) (lf 11208302727) (lf 11208302727)) (lf 12416524455) (lf 1679437) (lf 13577380161132188991568)) (node (lf 1187857) (lf 96768768688270) (lf 120410953375891) (lf 8658067553)) (node (lf 7896026202252887867526) (lf 9002857885867424759956) (lf 120960977617098) (lf 3227973)) (node (lf 18144022454295) (lf 139100906021021) (lf 63229100089443) (lf 3441023))) (node (node (node (lf 900812294652502150) (lf 126458467762266) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827831861259) (lf 15906480269) (lf 1666395641519816754)) (node (lf 3422740499) (lf 132503030849709) (lf 14832836821) (lf 3383707)) (node (lf 50029859659795) (lf 828762948696850582) (lf 53332555767837) (lf 3473751)) (node (lf 2214846493) (lf 1679561) (lf 15504007335) (lf 133050571571216))) (node (node (node (lf 13624500363) (lf 131957099724906) (lf 13624500363) (lf 13624500363)) (lf 1417261) (lf 6510223377) (lf 1675403390463148084)) (node (lf 99516339658901) (lf 63225610002451) (lf 14564384979) (lf 3326245)) (node (lf 120407060603019) (lf 32439015923739) (lf 139103322218701) (lf 3359079)) (node (lf 6509830169) (lf 126457260597382) (lf 1630362445917470762) (lf 100066027552796))) (node (node (lf 25840603750411) (lf 15906349229) (lf 1728595) (lf 68727329366109)) (node (lf 47832447049751) (lf 4094074931) (lf 123709622509721) (lf 3211577)) (node (lf 51129505521691) (lf 4094124077) (lf 778271) (lf 3482023)) (node (lf 100617059377319) (lf 15638012041) (lf 13429788193594314162220) (lf 126454441230366))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eb615c82ad0f59 0x21ce22e8571088d 0x1d7a43ac3f50789 0x1e6c365475f8f36) (w 0x1c4243bc7110d97 0x21dc1db48798f36 0x21f60a281a690f7 0x201c416856d039a)) (q (w 0x1af438b487f908e 0xee435d87148e2f 0xae41dc48818da2 0x22160a288249107) (w 0x1632443c5010789 0x1a6a444c1cd0ae6 0x1d4235fc6bf0f32 0x1e6c3cc488b8f36))) (q (q (w 0x223e34d888d8ea2 0x1e6c38148918b1a 0x1d8e35c87628e07 0x10bc43a48938b72) (w 0x1e643cd877a912b 0x1b4e35e86d2912f 0x17f438f878b0ee5 0x9441514899877a)) (q (w 0x22760fb828c9137 0x1a6a44fc2ad0771 0x1b4435d88a18f46 0x1a6c35e87a49147) (w 0x229e1c087f0914b 0xa3a454c1450351 0x7243db48ab8476 0xbcc00448ad839a)))) (q (q (q (w 0x1b543c786f0915f 0x6e2378c1e305ca 0xe0c1d948b18236 0xa7c02c85ec9167) (w 0x22d612482bf0c0a 0xd8445bc7030e21 0x1a7c0e68383076a 0x22ee300862c9173)) (q (w 0x16542cb84b71129 0x153445ec5230a42 0x230630085e8917f 0xdd2461c5050b31) (w 0x4340db48c5873e 0x232608681b2918f 0x4aa465c0970011 0x4a2466c4ff021a))) (q (q (w 0x1d543a948cf86a2 0x23463bf87308ea7 0x1cca469c4730b31 0x1bae37587338eaa) (w 0x2235bc6b70df1 0x1c1237cc15b02be 0x235e36688d58f2e 0x23660ac815d0011)) (q (w 0x236e0a881530011 0x1b7c1de86b50e45 0x1e7e3cf869a91bb 0xf12452c8a50df9) (w 0x221a46fc55f0ab6 0x15ec41844fb89f6 0x1ae437448878aee 0x5dc003817491c3))))) (q (q (q (q (w 0x5de3cd86f682eb 0x238e19786f78e22 0xcbc472c6bb0df5 0x1e3439e48e78da2) (w 0x1b4447283308e7b 0x1ba43bf87a091d3 0x23ae14886e98d36 0x1cba376c6bd0dd9)) (q (w 0x15541e248ed8e7a 0x1e563cb879491df 0x1b5a35dc6bb0da1 0x1b460f186ff0f22) (w 0x1b6c17386af0de5 0x1bce38d83bc8d5f 0x1ad60f186b50dbd 0xc161de83050e46))) (q (q (w 0x6ca36fc0970369 0x23c60b186ff8206 0x22479c16b0371 0x6e247ac16702c6) (w 0x23e60b388f7812e 0x6ca47dc2510bd9 0x59400448fd82ca 0x1cb63cd872c91ff)) (q (w 0x1e5c3a3479b8ea2 0x2142480c73b0e8f 0x63407249038d4e 0x20fa0c6c319098e) (w 0x1fca42cc8590912 0x1e62482c3830702 0x21e634d83b710f2 0xe043f449078726)))) (q (q (q (w 0xe4c4324909904e 0x15fc403490b8fd6 0x220644081aa921b 0x392368c6d10699) (w 0x62606484c70312 0x2132487c59f1001 0x93c14f49118b3e 0x18bc1fb85d29227)) (q (w 0x4dc3f449158c62 0x1e8a48bc8270ffe 0x228c0d547a38eaa 0xfd41fd86329233) (w 0x1ae635c877c9237 0x1f9c429853b1079 0x247615583b88efb 0x1c1c3c1c78d0f05))) (q (q (w 0x14402b80ae8e0f 0x18bc21c861280a3 0x2486116891f8c66 0x20fa491c0570369) (w 0x1002492c81303ee 0xc4c1ba422d845a 0x22dc1b144018616 0x1e3c3544927876a)) (q (w 0x78c00086d51253 0x24b611a823d1257 0x5ac47a80910f69 0x1e063cb8780925f) (w 0xf2498c23b0525 0x19d441c493387fa 0x20e249bc85b126b 0x214249cc86d0ce2)))))) (q (q (q (q (q (w 0x1aa4000493b8ae2 0x55c0da46a98d56 0xa84138825c8d57 0xd1c3ec493d8546) (w 0xed445b8364927f 0x203245bc6990706 0x14824a0c82d0476 0x1af4385494382d6)) (q (w 0x1c2e0fb85b88d7b 0x251602d805d0bdd 0x18bc31883f708f5 0x15c02c85ee928f) (w 0x252e30085ea9293 0x249e34c8381124d 0x1a324a6c251053d 0xb74493494f8c02))) (q (q (w 0x254633b85aa924f 0x154447749538ce6 0x255606881b291df 0x13924abc4c10cd5) (w 0x1a424acc4fb020e 0x5b4290495b8cb2 0x1dbe3bf876e92bb 0x257e349831b0d19)) (q (w 0x258613a827b053d 0x258e1398277053d 0x8324b2c21d053d 0xa7c151821d0052) (w 0x24f402d82a292cf 0x25ae16e836292d3 0x12923b6c7970ed9 0x1af41b0496d8976)))) (q (q (q (w 0x25c62e6862c92df 0x6ca4b9c16b06f1 0x13143494975822a 0x25e627181b292ef) (w 0x1c9a4bdc5c30b65 0x23fc42347278f1e 0x25fe1fe80b892fb 0x1ef2441c6991105)) (q (w 0xab4405c80b0556 0x1eb440549818506 0x202e2f986848f5b 0x1d824c1c5f30c45) (w 0x152c1e247618f1a 0x261625f83c48f1b 0x174a167c1e9059d 0x261e31686310452))) (q (q (w 0xf124c4c4c10789 0x263627c898b89fa 0x13924c7c2770749 0x15243c64991931a) (w 0x264e12982a28f1b 0xa3a4cac76f0bc1 0x24a438d499791c2 0x24aa38dc3bd0002)) (q (w 0x19b2494c2d305b6 0x211a336c6890636 0x12e42ca46898aee 0x266e23983c49333) (w 0x1f3a4cec08d0369 0x10dc2ca499f8aee 0xf0c28489a18b32 0xbc41bc49a3877e))))) (q (q (q (q (w 0x237646e81e2934b 0x269e2cb83f50b29 0x1f4a4d4c4c10d19 0x11a42c649ab83ee) (w 0x26be2a68690935b 0x1482357c6af03c5 0x69a4d8c5270862 0x6a24d9c57d01e2)) (q (w 0xe0c0e4836311ae 0x26de2378596936b 0x1e724dcc88f0b11 0x1a6c28989bb8e8e) (w 0x19c433a85aa937b 0x1014205871a937f 0x147c02e841a9383 0xe4c1da49c38a42))) (q (q (w 0x193433549c58d42 0x10f4309464d8622 0x27260b58374938f 0x272e2f1835f0c85) (w 0x1174224879b0b0d 0x27362f985dc8f37 0x273e28285030789 0x145a4cdc46d1335)) (q (w 0x271a4e8c4090272 0x274e319862d04f6 0x2756188831b06e5 0x1f124ebc137034d) (w 0xfa4ecc7a7037a 0x276e05c80b50036 0x17a24b2c9650545 0x119430f49dd8c0e)))) (q (q (q (w 0x11742c549df8b8a 0x2296452832c93c3 0x1d024f1c08d035d 0x1a6a472c32d11ca) (w 0x1cc43bf87a18f42 0x279645181a68e63 0x187a4f3c07b1231 0x19403049e988ba)) (q (w 0x1a6c3d1874093d7 0x1a6a4f6c4db0f47 0x15144dc479d8f3a 0x27c629789b893df) (w 0x27b2391c7230779 0x1e4c34049ed81fe 0x1e64445858693e7 0x1d063aa87408f33))) (q (q (w 0x1a6c1b386bd0f49 0x1bf638c86fc9117 0xd8a4fac0590369 0x39c0d949f78716) (w 0x1e5e3cb879c93f3 0x135a4fdc44f0b2d 0x3fc0d349fd879e 0x10f421c859093ff)) (q (w 0x225e44b869a9403 0x1c1238fc71f0779 0x1e5e1b287058f2e 0x280e209854b0a3d) (w 0x145a502c0e7036d 0x1c841de4a07828a 0x28262bc869a8e43 0x16cc2dc82150b95))))))) (q (q (q (q (q (q (w 0x1e663cc869a842b 0x149a3a4c7550e91 0x3fc1964a0b82de 0x15462a8868c941b) (w 0x17ac2f4805f0831 0x1c163828362941f 0x1a322c9c44f0b25 0x284e3318a118ab6)) (q (w 0x14bc504888d0b15 0x2826447858a911b 0x26ee34d89bb0a29 0x28562cb84bf0b31) (w 0x111a50bc8df0d19 0xf3c4394a19879e 0x287603d81a89437 0x2222336c4c50cd9))) (q (q (w 0x15e443e48898d4e 0x264e04b899290fb 0x1e6a4d6c6a31359 0x15b44f8479b8d46) (w 0x241e350890693e3 0x2446c5731119 0x1acc00046b18d62 0x635680008d67)) (q (w 0x78a00cc6c10031 0x1b5c0f146ad8daa 0x1b5636c81e28d83 0x78a36bc6db03c5) (w 0x1c741de41e38dba 0x1a6e3d2869a877b 0x1b22362c77f0d89 0x1c6400c46c98eaa)))) (q (q (q (w 0x1b663c787588033 0x1b8a36dc78f0dc1 0x1e4436046dd8f1e 0xef63c883bc8d83) (w 0x1b52000c78b0001 0x1e2c38f46d58f16 0x1b5e3bc86d68dc3 0x1c82358c74f0d61)) (q (w 0x1c3c38046e38e9e 0x1ace38786b28e03 0x22ca326c4bb0c99 0x15f44ff470f8d42) (w 0x1c762b8879a8e33 0x27b238fc69f13e1 0x1a7c44647218afa 0x13740d2844c8e9f))) (q (q (w 0x1d1c39e88d10a32 0x1d563ce879f0f42 0x18ca3acc4091431 0x184c13d81e50ba6) (w 0x1dfe09d89f68ef3 0xed23c5c4090a31 0x1d1c3ce478f8702 0x1e6e20489bc8f23)) (q (w 0x96a3d2c023023d 0x9cc12d488d80b6 0x354459c37906ea 0x1afc38849bd800e) (w 0x27c644b862293db 0x1c624fbc6b10de9 0x182c4c349ff8272 0x18cc13d86129433))))) (q (q (q (q (w 0x9fc3084a1f8c5a 0x2844511c6911443 0x28960aa83749423 0x6ac07e80f70d65) (w 0x28a61c886b4944f 0x28ae1e883c90e35 0x274244bc8970c3d 0xc640714a2d8a76)) (q (w 0x6cc0c98197018e 0x38e359875c818f 0x26da398c7310891 0x15c12d4a2f8ac2) (w 0x28ce35987389463 0x6da51ac4610c45 0x8dc46e4a3780e2 0x27c62f989f09473))) (q (q (w 0x28ee09a847f0a41 0x10bc28f4a3d89b2 0x1dc1e9844a947f 0x290624789c080ef) (w 0xed2521c7170769 0x17c431849ed93da 0x1dfc31d8514948b 0x18ec341477f8d06)) (q (w 0x292613a8614948f 0x2702525c0250011 0x1da2526c3d10792 0x3dc4e04a4f8dc6) (w 0x294e07185a094a3 0x135c2ee876f0e7d 0x122420483cf0b3e 0x295623e85908e7f)))) (q (q (q (w 0x287252bc091036d 0x1c45024a599146 0x296e09a89f8940b 0x1a3252ec5f30c3d) (w 0x4d42914a239446 0x4ec3bf4a5f8806 0xc6c349477f8a76 0x1a4c18d866a94c3)) (q (w 0x10c42f44a638d1a 0x1e6622e879894cb 0x159e2b285670789 0x1ad43bb4a678d26) (w 0x26a625f89a894d3 0x77c1da4a6b94c6 0x17ee3b985fa94db 0x29be31883f70c5d))) (q (q (w 0x1132538c39103c5 0x29ce1e884db001a 0x29d62138423088d 0x111c024800d0d65) (w 0x10cc20d4a778896 0xb8e19282e294f3 0x1d2e370874b0a8d 0x17a253dc75b0b41)) (q (w 0x104253ec6030826 0x29fe22584470092 0x2a0621684230bb9 0x6ca541c6b50ed5) (w 0x5841ba4a8582d6 0x2a26227862c950f 0xddc545c30d05ed 0x22ea547c379151b)))))) (q (q (q (q (q (w 0xcb21fac3f507f6 0x18b2548c6fd05a2 0x5741bb4a9387f6 0xee254bc255152b) (w 0x3542524a998e22 0x104c5018a9b8a46 0x165a54ec3c30a96 0xe0c43c4a9f9336)) (q (w 0x2a8e07e89c09543 0x16524dec0d71379 0x287a552ca9f09f2 0x270250fc3bf0b9a) (w 0x182c5314aa787a2 0x2aae20d85229553 0x270c252800701aa 0x2abe35a8788955b))) (q (q (w 0x2ac62ab85530789 0x17a42f7843d1491 0x1b5437282429493 0x29fc39386f29567) (w 0x2ad652785c88e4f 0x137255bc47f0a3d 0x21d255cc48d01ee 0x18b243ac4bf086e)) (q (w 0x2a6c28f4abb8c06 0x2af61c183b49537 0xeda55fc15b0a41 0x104c4ee4ac18706) (w 0xddc06982f693bb 0x1acc3954ac386e6 0x112c53f8081010e 0x902395c3cf1572)))) (q (q (q (w 0x18f236ec6ad0dba 0x165a53fc79f0f06 0xb2a562ca9b112a 0x266c45d4ac784e2) (w 0x29062428a409593 0x2aea4fec48913f9 0x1e8c4fe4abb9336 0x2b3616386349597)) (q (w 0x147a567c27f0d21 0x2972568c43d0866 0x18343474a5d88ba 0x1dfe1c5877e95a7) (w 0x1bba56ac27504ad 0x148a15dc2bb0d82 0x181c53146ef9562 0x193434a4607878a))) (q (q (w 0x2b661e0856895af 0x2b6e15982b70d69 0x1bc256ec0ff0355 0x1e1c32f46f185fa) (w 0x10c44c247878dc6 0xfd44d483c495bf 0xf0c2834ae18c02 0x10cc3bc4507877e)) (q (w 0xbcc1bc4779930e 0x2b961b5852095c7 0x2afa573c3eb0b65 0xf0c5544abf8942) (w 0x1a3421c8a209553 0xf0c3084a218d22 0x2bae24484d895d3 0x135a576c1510361))))) (q (q (q (q (w 0x22bc1ba4aef8912 0x2bce08981b295e3 0x2406289890109b9 0x1652303c8df0c0d) (w 0x19943474af591be 0x2be62a6859695ef 0x6da57dc27b0d1d 0x10d40364afd8216)) (q (w 0x2bfe09d8514886b 0xc12580c24f06ed 0x85c135842b0966 0x220c1c1850306) (w 0xa0c04e418582a2 0xc16128837884d7 0x145a215c05b0011 0x117c2c544b38812))) (q (q (w 0x2c1612a83789607 0x2c1e09e81410d65 0xe3c1da83070d05 0xa9c15486ac9613) (w 0x4fc0a186b09617 0x15842ae83c4961b 0xdf41a483b4961f 0xa9c15481e29623)) (q (w 0x2c560b585269627 0x2c5e1bb830d06f1 0xa7258cc16106ed 0x24c1504b1b8b7a) (w 0x2c7e0ad8524963b 0xdda590c2c5053d 0xafc14f4b2384a2 0x59408181b8964b)))) (q (q (q (w 0x2ca61868690964f 0x2cae29180d50a3d 0xa82596c25d0539 0x5540da4b2f858a) (w 0x2cce20485e29663 0x2cd62d486570cf5 0x17bc2f584330831 0x2ce61798374966f)) (q (w 0xa7259dc6a71141 0x34c1b94b3d8406 0x9dc3184b3f86ee 0x65413e806c9683) (w 0x15e40d44b438326 0x7b41514b458272 0x2d264778520968f 0x188a5a5c31105ed))) (q (q (w 0x8c0044b4d8be2 0xafc48a4b4f819e 0x1bb41474b5183ca 0x2d564e6885296a7) (w 0xee25abc30d0751 0x33c00448e391c6 0x2d6e2fc868096b3 0x24aa47ec11511f9)) (q (w 0x93c5474b5d84c6 0x2d86103893c96bf 0x22471c34711c5 0x2d9608c8b63822a) (w 0xeda5b3c119036d 0x220a5b4c38103aa 0x5a447f4b6b83b6 0x2db621e861491ff)))))))) (q (q (q (q (q (q (q (w 0x2b562f78ad50bd1 0x24aa5b1cb630f99 0x18f20f8c1f903e2 0x1c1c3204b6f8b3e) (w 0x100c2f885ec8e0f 0x2dce3c0864096e3 0xcaa5bac6ed0519 0x9fc30a4b7785ba)) (q (w 0x2dee1558ac096f3 0x55c5bec5590a45 0x45c089800896ff 0x129425c85229703) (w 0x1c08f4b839416 0x12e42524b858006 0x2e260fb884a970f 0xe1e169838706c1))) (q (q (w 0xbe25c5c60f0d25 0x167c31f4b8d861a 0x17ac21985ee971f 0x1f404587aa9723) (w 0x2e561e7844a9727 0xa4a5cbc4610c49 0x22c48c46e98dd2 0x23ae0fb88ea9733)) (q (w 0x1eda5c4cb891029 0x3fc26c4b9b88c2 0x104c2a58522973b 0x2e860aa81b2973f) (w 0x11225d1c6050bd5 0xf3c2264ba588ba 0x1a8c4f44ba790ae 0x17ac5bc837693d3)))) (q (q (q (w 0x25bc34d4b799722 0x1b9a5d4c38312df 0x2eb61208bab8d62 0x4245d7c099036d) (w 0x2ece0b286fe9763 0x292a5dac0550135 0x292e14f829d00aa 0x292a5dbc16706ed)) (q (w 0x1ffa5dcc377167e 0x12e42534bbb879e 0x13143354bbd8a36 0x1eaa5dfc6930d1e) (w 0x2644b14bc188c2 0x40c0b181b89787 0x2f1e1778374978b 0x149a5e4c10b0365))) (q (q (w 0x254c59b4bcb81ae 0x2f3e1898372979b 0x87e112821f0539 0x128a5e8c39d1585) (w 0x26c420d44a38972 0x25dc33549b18a4e 0x2f4e01b812a92ef 0x24f2567cacf0d19)) (q (w 0x2d425eac2a30492 0x18242f54b518c1a 0x2640dc4bd78492 0x91c4b1837697b3) (w 0xc2e1858bce92c7 0x1fca334c9770cd1 0xa8a4bbc52f0a62 0x23d44124bcf840e))))) (q (q (q (q (w 0x2f764cd863297b7 0x18ba396c72d0891 0x10242234bdf8c02 0x2f8e02d896697c3) (w 0x9725f2c15112e9 0x58c4ba405b80b6 0x232e04c88ca92eb 0xdda5f3c49f1361)) (q (w 0x17c0044be982d6 0x1f942a2884897d7 0x15c1bb497792ee 0xdd25f6c167036a) (w 0x205a5a7c1b5169e 0x10ec0374bef8b3e 0x2d3a5f8c0af016e 0x10f43084b4f97da))) (q (q (w 0x2fce1cc837297db 0x6ca5fac1670369 0x47c0d94bf796b2 0x2fee1288b3697f3) (w 0x2cd25fec2510bdd 0x25544d84bff8cde 0xf042b54c01800e 0x25dc3be4c03877e)) (q (w 0x300e60189a68efb 0x1a42602c5f31001 0xc5c5f6c68f17da 0x30261008b1c980f) (w 0x302e049808f0011 0xb0410080930535 0x11bc23a83c4981b 0x8c01482a0981f)))) (q (q (q (w 0x237c47785689823 0x304e2628567086e 0x148a60ac2491745 0xec0954c1782be) (w 0x135c47684469833 0x2c661cf8b1891db 0xb8e17e80bf05c5 0x306e1e0899b143d)) (q (w 0x29863008a61129d 0x304e3478c130d25 0x1cc62bb84090e61 0x5c260ec071053d) (w 0x266c2c84c1f80ba 0x308e300868e9843 0x30963ce87470965 0xf12613c4090ff5))) (q (q (w 0x5842904c2988ee 0x1a742f988969857 0x30b61fd85d4912f 0x1a5a375c6eb0521) (w 0x1e82617c5670746 0x11f2449c59f1126 0xfdc2ea4c31812a 0x175613f891487ef)) (q (w 0x30ce3ec84ef10a1 0x11f261ac3cf0b6d 0x164461bc3c10786 0x30ee0b480089873) (w 0x20e261ec3c107bd 0x15c14e4c3f9866 0x156c30886969883 0xfe401e4c438786)))))) (q (q (q (q (q (w 0x310662082a0988b 0x311e1df89cf11a5 0x312611482230541 0xbbc0dc829906f1) (w 0xf2455a4c4b8226 0x1eac0f087fc956b 0x153c45e48ad915a 0x313e4c68598989b)) (q (w 0xf12628c08b0355 0x4240044c538cce 0x2ef262bc10318ab 0x14c21a4bbd81aa) (w 0x15463318550886b 0x281a560c6a11581 0x1a744c14a078af2 0x202e34e880a9307))) (q (q (w 0x2baa5cec57d1739 0x42452b4aeb8aea 0x2c961248b2498b3 0x1d624e8c57713a1) (w 0x15fc50e47598aee 0x28b62bb8a2c943b 0x27f2454c5791151 0x15f455c49fd8aee)) (q (w 0x2b762be8adc9573 0x278259dc5731675 0x1a9c53649e18d46 0x29763518a5c94db) (w 0x3002565c5771595 0xf3c55a4c0182ca 0x29ce2bd8a72956b 0x24023ccc6a30f31)))) (q (q (q (w 0x1a8458449018aea 0x23b62bd88ec9613 0x1d522bec57d144d 0x15fc39547558afe) (w 0x277e35189de8e57 0x2e92513c57515dd 0x15c44f04aef8ae2 0x2dee3508b7a93c3)) (q (w 0x1e625afc00716bd 0x15dc3cd45718ae2 0x1e6e3508aa08f33 0x1cfa550c6a11751) (w 0xe0443c473f8af6 0x2ea613a8610974b 0xf3c22f807d0895 0x19442d54c5b8ade))) (q (q (w 0x140b84c5d8b7e 0x14a429041718006 0x31862cf85b498bf 0x1ea2631c45f0f85) (w 0x9d412e4c6588be 0x184a633c5e500be 0x7b41504613877e 0x10bc20c4c6980e2)) (q (w 0x31b60b28af298d7 0x2452637c3cf10b9 0x2e32638c20903fe 0x14011833f0ce6) (w 0x174e30985d2971b 0x6d2309c15115e5 0x1ed2639c09702a6 0x12e452a4c758a62))))) (q (q (q (q (w 0x95a52ac3c10786 0x95e2f585e900be 0x6da63bca830b91 0x19e43fc4c79812a) (w 0x17ac5c8861498f7 0x20f4575883298fb 0x3206066817298ff 0xdd23bcc42f0ef1)) (q (w 0x18343494c83819a 0x18343348ad2990b 0x321e2a6869295a7 0x17aa644c5611319) (w 0xba40f54c8b84a2 0x1fc429d8846991b 0x324613186dc991f 0x106a386c6d70e19))) (q (q (w 0x5ca649c591085e 0x325659f837700ba 0x2f2e0b68bcb06e9 0x17c42f988fb1031) (w 0x32661288bb8992f 0x282a64dc1610a45 0x1ae44c14c9d882e 0xddc1cd8c8c993f)) (q (w 0x24c1514ca186f2 0xdc60ac83709947 0x301a652cadb0e45 0x2ef43484c0783d2) (w 0x2ba4335464d8c9a 0x3252574cbed177e 0x252444d4c958a3a 0x31f413d85ea994f)))) (q (q (q (w 0x2f065e086249953 0x317a2e9c5d3123d 0x1e8c5754c5f88fe 0x32ae0b68a4a8f47) (w 0xcb2656c3cf0b71 0x87c0f54caf85ba 0xe641ba4cb18616 0x32d62cc893a9967)) (q (w 0x2d8c0b489f50a4d 0x26463e689910232 0x1f1c4c8851b12f1 0x15241e283ef0afe) (w 0x1f344cf893b0a96 0x1f344c68cb50af6 0x24ec4cf857b0a96 0x11fc383836692f3))) (q (q (w 0xd9e291851f026a 0x1f92383c247167d 0x6a44548991826e 0x27d652785ca933f) (w 0x20f2527c59f107d 0x11c41e24b638812 0x26460a28990996f 0x32e607f80ef0f99)) (q (w 0x75e0eb81d30f4d 0x32ee09d81450fb9 0x1e2a5f0c57717c1 0x4e43f0478b8aee) (w 0x1fdc0788820997b 0x3c440848218f96 0x1f4a408ccb90f92 0x1a6a65cc1f701de))))))) (q (q (q (q (q (q (w 0x7dc42d4b7596ea 0x1a743d04cbf903a 0xf3c045844c9983 0x331607f832e9987) (w 0x1882663c0ff11d1 0x8c0d945fd8bfa 0x332e15683b69993 0x1852666c2db0661)) (q (w 0x444004443f887e 0x2ac01e4ccf820e 0x102442a40ab87f2 0x33462258449079e) (w 0x22ac40c81f710a9 0x1a944344cd38522 0x1f4c0e287fe99ab 0x3366260850899af))) (q (q (w 0xa8266dc0951641 0x14f43714cdd8402 0x28a61c78a2899bf 0x6ca670c2511631) (w 0x338e0aa8b4f969e 0x260a672c27f1771 0x339e35f877b08ba 0x14f62a0853d0e45)) (q (w 0x337a674c4170bdd 0xbac1ba4cdf8a82 0x7f600981fc99d7 0x1bfa676c1590011) (w 0x2540da4cef82a2 0x2266216889899e3 0x244a679c253053d 0x1dbc2ef4913811e)))) (q (q (q (w 0x33de10382a099eb 0x149a67cc1531339 0x179e25086570bce 0x224267dc1410d51) (w 0x1b542fd4cfd88ba 0x15cc0e689ec8bf7 0x16542ae8c0e8ae7 0x273c4f6c5990dab)) (q (w 0x40c5764cff945e 0x1a142ec851695db 0x340e03882a09a03 0xcc403881ed0535) (w 0x341e07d86a89a0b 0x23ba5efc5cf17bd 0x14c457f4d0994de 0x343625686609a17))) (q (q (w 0x166a36dc6db0d59 0x130c0cd4d0f981e 0x344e2cb893a9a23 0x16542cb8503181d) (w 0x345e16e87049a2b 0x1e6a68cc5311411 0x115c2e54d1b855a 0x16e41f385ca9a3b)) (q (w 0x10f41e24d1f8b6a 0x33ea690c6311236 0x348e3568cfb827a 0x1a0a683c0f51a0d) (w 0x8ec4b74d258a5e 0x18fc686864292df 0x349e3c485a11a1b 0x34a635686b50db2))))) (q (q (q (q (w 0x216042807f0d61 0x1a42695c2330519 0x1d746934d2d8cc6 0x34be30086309a4f) (w 0x1fe2698c4790b2d 0x12fc6904d339022 0x15ce35385729a43 0xef61de874509ed)) (q (w 0x13de138827b0bd9 0xd823a2c4711851 0x14bc4f04c298476 0x34de2cf86429a6b) (w 0x7fc596cc411659 0x34ee03e84489a73 0x17fa69ec47712e1 0x10942ff4a6994d2))) (q (q (w 0x173423b86329a7f 0x350e29489e09a83 0x299a6a2ca371155 0x1bb46a24a679a7a) (w 0x24640098cfa9a8b 0x1aec04582930352 0x351e3d088e11142 0x165a6a4c76b1a3d)) (q (w 0x22c4544d4b8a9e 0x353e0428b129a9b 0x1c4a6a8c5d10789 0x11d44614c9f993e) (w 0x35560ab81b29aa7 0x211a173c9f705cd 0x247a4fbc8710a5e 0x93c54a4d57848e)))) (q (q (q (w 0xde413983a8952b 0x29144344d5986ea 0x356e4f08868948b 0x53e00086c7029d) (w 0x35761e7889310c5 0x20326afc6bb1675 0x7b41448d618542 0xb9a144c2a500e2)) (q (w 0x2d4c34d42e78186 0xd1415a83b896a7 0xe5638683949ac7 0x1d84386c3cf0e15) (w 0x359e1a186ac9acb 0x35a60408087029d 0x1f02651c2511945 0x15144384b039606))) (q (q (w 0x35b65818d6b8fe2 0x35be22f845d0f79 0x246439984d30895 0x24726b8c8a11122) (w 0x213a6b9c6bf0e22 0x24fc40e4d758d3a 0x204407987c69aef 0x7fc15044cd899a)) (q (w 0xab443c4d798582 0x1d2426885149af7 0xf14305869289a3 0x18044314d7d8ace) (w 0x256c3204d7f90d2 0x13444f2495b8a52 0x1c6a268c9b91142 0xe746424d8188c6)))))) (q (q (q (q (q (w 0x361615587c09b07 0x179453c4d87876e 0x105c2f64a7980be 0x21b46ae885a9b13) (w 0x1f0c29787b49abb 0x1fb41c9886a9b17 0x1d3e22f874e9b1b 0x363e2a1853f0e45)) (q (w 0x13426c8c38d0d69 0x5144f24d93828a 0x7dc3758b949b2b 0x32161d18c849b2f) (w 0x1e5c35d82871151 0x5141c188a10f36 0x6a41ae8b529b33 0x4fc38d4b539abe))) (q (q (w 0x366e35d8b449abf 0x1344504813f1b01 0x145a6c0c4e909da 0x1e7450487470842) (w 0x1a40cb4d9d8a5a 0xc0028172832f 0x7ac6468cb29b3f 0x368e18881ea9b43)) (q (w 0x5ee001800502f5 0x64a6d2c145101d 0xe8c0cb4da780d6 0x154c0708192832f) (w 0x36ae06f81289b53 0x23726d6c52914c1 0x25044314daf8a5a 0x7343538b529b63)))) (q (q (q (w 0x36ce1c087a896a7 0x351a6dac2fd0da1 0x1aec58581a906ba 0x7343538b3b16a6) (w 0x1e1a5a9c37d0116 0x1a846cc4d4787d6 0x36de18386809b33 0x241a6bdc6a51af5)) (q (w 0x1b1c0a54db983b2 0x7843d4414b8002 0x316c42d4dbb83b2 0x30d60fb8c3498b7) (w 0x36f625f84c70255 0x7aa0d7c091035d 0x64a6dfc39b072e 0x54c4f14dc190ea))) (q (q (w 0x2e960ec8ba49b87 0x22426e2c5590d25 0x190a6e3c4ed08ae 0x2e926e4c2dd0912) (w 0x9fc48f46a78d4e 0x9f40c94ba58c5e 0x524358427d874e 0x14a42924149828e)) (q (w 0x26e2292c403074f 0x120c38d4d819b02 0x373629889d09b97 0x1224575819f0a29) (w 0x50c20785189b9f 0x374613881ea881f 0x7dc6304dd38452 0x20b411d88629bab))))) (q (q (q (q (w 0x1a8c34f886a9baf 0x20ac11d885e9bb3 0x20bc45488089bb7 0x377e20b80089bbb) (w 0x37860e681df0f8d 0x215a6f1c0f10fb1 0x31d46324de5879e 0x7743d44c7588be)) (q (w 0x21c20ebc1d70f8a 0x20ea0eecb030a5e 0x21a241dc7db09de 0x1f4a6f3c58b08ba) (w 0x74c3f64de989de 0x20e20e9c5710fae 0x28f22b8c7c118b6 0x3c43cf89e50e7a))) (q (q (w 0x13bc0e389b90a52 0x95e3008256947b 0x21220eec1dd108d 0x5144244c5b9bba) (w 0x19e441c4ddd905e 0x1d4422f872c9bd7 0x37b612a85ee8e5b 0x270a57dcafb17d9)) (q (w 0x1a4c335860f0976 0xc4417c460f8d22 0x37c62e7891e9bdf 0x37ce3f081391045) (w 0x260a6facb93051d 0x21f43f2498388d2 0x292454d4df793ae 0x31926fcc3c30826)))) (q (q (q (w 0x1f8a6fdcc630a8a 0x6d26fec7c509de 0x295a6ffc08d02d2 0x74c4dc4e01822e) (w 0x380e03e87c083a7 0x10fa055c01b0155 0xc8426642818502 0x13362bd8b94887f)) (q (w 0x342a5cac313180d 0x15e4207456d8ada 0x15e60128b8c881f 0x330a5c6c0cf1905) (w 0x1a9444f4c078af6 0x28462ad8a10913f 0x2952569c1e915a5 0x58c6254a55896e))) (q (q (w 0x320e2ba8cd09897 0xdda5ccc57f1731 0x15fc52c4c95992a 0x15be2b78d6c8aff) (w 0x34922bac5751b9d 0x15dc2594a598d3e 0x15de3318a108967 0x37e2331c69d13e1)) (q (w 0x117c22449f194fa 0x29f602c8b829423 0x129425c83c31555 0x2aae53e84b99362) (w 0x23bc3488aa918a5 0x33462f9884c9987 0x19aa53ec00714f9 0x15344d789571872))))))))) (q (q (q (q (q (q (q (q (w 0x342e07889d69873 0x212a2c9c5290b25 0x33e40044d258cee 0x166450a85089adb) (w 0x37e64d1847d1b9f 0x1652702c4190bd9 0x1ea2688c55d1a22 0x6f45a24e078386)) (q (w 0x21143f780791c13 0x1f1a3dfc8050f7e 0x6ec3f947ef93b2 0x269c6fc49d99012) (w 0x38364e785989c17 0x34542a4854b181e 0x1fbc0dd8e069c1f 0x38462818a9e9c0f))) (q (q (w 0xf3c41f4e138b2a 0x133270ac4db15d6 0x216c7018e1788c2 0x25fc4ed4e198f82) (w 0x9fc63e497f8b32 0x386e09a84b293b7 0x2270ece1910d1 0x357441c4e1f85de)) (q (w 0x174e2e989149abb 0x20b43f88d0b100d 0x174a710c8390fb2 0x171446e45d58baa) (w 0x4dc1b14e238b8e 0x1eaa713c38b1c4b 0x381c3f787dd039e 0x1fbe4518e20839f)))) (q (q (q (w 0x7aa451c531108d 0x23fc0da4e07848e 0x38a60ff8c409c43 0x1332679c08f19e5) (w 0x25c5fa4e2b88ba 0x44c625833e97eb 0x77c3e54c4b85de 0xddc1ce8da09c5b)) (q (w 0x38bc1258da09c5f 0x36861cf8ce28497 0x2782717ce1f06e9 0x94c6744e318a62) (w 0x944177837899d3 0x7640e687dc9c67 0x38de2ac85209c6b 0x38ba71cc1cd0ffd))) (q (q (w 0x24cc0944e3b873e 0x33b471a4933825a 0x2a5c67388629c7b 0x35ec6dc837b0fe2) (w 0x339e43482ad10e2 0x177c68685f7155d 0x95443688630b3e 0xc0c16882f10462)) (q (w 0xdec44f837506ee 0x35ec388876d0f02 0x92c10786bf0f3a 0x203442d8ce70cfa) (w 0xdec7174aaf90d2 0x21a44068aaf1af6 0x339e68d8870955f 0x12bc2e385c51b5d))))) (q (q (q (q (w 0x11a44d686251412 0x26b635f877b0ea2 0x20b44068d4d100d 0x26b43e0899d108e) (w 0xdfc45086bb108e 0xab44168d7b06fa 0x2dd24d6c80d10d2 0x36c443985e30b62)) (q (w 0x148c201841710c6 0x1db43f889ad0ab2 0x22843ce86a70e66 0x20b4434880d055a) (w 0x21a4406885b19ce 0x17f22d8caaf105a 0x78c14685c71282 0x1fc04281f10eea))) (q (q (w 0x201c0a288a91b3a 0x1dec68d80bb15e6 0x1bb445086bb0d7e 0x35ec1be837f0d36) (w 0x21640682ad105a 0x100c24f8a1b1071 0x211c2ac8b2b0a42 0x1ccc3f88871010a)) (q (w 0xab445086a71a36 0x16c4004882d101a 0x21642d8869155e 0x35aa2d8c67310d9) (w 0xa6c0ff824b1942 0xae43e0808f13c2 0x1afc43c8751054a 0x93c434837706f6)))) (q (q (q (w 0x1d44718429b810a 0x34d443845fd8d7e 0x21a42fe87f11c76 0x7aa2fec6bf0ea2) (w 0x41417d833f03fe 0x20e451e87d90da2 0xd046258679100e 0x21e41da82b3056e)) (q (w 0x38bc1bc837b048e 0x1afc38885fd108e 0x2417788690642 0x3292042c0850536) (w 0x1c1423284a905fa 0x15b41da89b91b3a 0x14c4353813b1a32 0x1d2435f87110702))) (q (q (w 0x14ac711429b9142 0x11744f086250a5a 0x1d4443c837f06fa 0x21a442d86bf0ef6) (w 0x15b64238085105a 0x1ccc6e38a511435 0x1d444f0852b1142 0x22a40068deb0d7e)) (q (w 0x1f0467c880710fe 0xa6c3f8856d0572 0x20b445086bb108e 0x15b6434885b010a) (w 0x148c2018a1b1bd5 0x36dc1da45fd8a52 0x1e6c1c185f315b6 0x29d43a587230e4e)))))) (q (q (q (q (q (w 0x1e4c3888dc7079e 0x12bc22e88a10e66 0x33f435f875113c2 0x15b42fe89e08e97) (w 0x1afc45087510e66 0x22c22b6c86910b6 0x15643f845fd812e 0x270400684dc8eeb)) (q (w 0x286c4f084e90a1a 0x33f46e383cf099a 0x2405d884708ba 0x1afc3a888390ada) (w 0x216c45087410e66 0xbf456d48b190d2 0x4dc6c785730e0a 0x201a4a0c3810d4e))) (q (q (w 0x30fc0388941164e 0x371c266874b13c2 0x22c4285845d19fa 0x1afc45087510e66) (w 0x21a442d85811072 0x15b40048085105a 0x3f46c040858cf2 0x14c433c883913ca)) (q (w 0x5bc40387f1108e 0x4d4434816702ba 0x22422b6c0850086 0x1c6a232c46509da) (w 0x364c07e80f70a56 0x1fc40a9880710fe 0x4d4423829b1b3a 0x119445086bb0086)))) (q (q (q (w 0xadc6da474b905a 0x1c142b988b18566 0x1fc44d983810d4e 0x1d2c0b4815f100e) (w 0x4d441c88a10d76 0x2142b68679105a 0x20e22b6c32110d2 0x14c433c84d189a2)) (q (w 0x5b440387f1108e 0x2409a816302b2 0xb923a5c0850ada 0x1e5c445848906fa) (w 0x1acc02480470a32 0x14ac37187230dea 0x21fc26888a901fa 0x1d243f88151100e))) (q (q (w 0xa6c6ce84650d76 0x2ec09a88391142 0xc8433c8847105a 0x2142b6800910d2) (w 0x48c458429b8e96 0x1fbc35385730e0a 0x20b43f88381100e 0xa6c0b2815b0cf2)) (q (w 0xc842b680090e96 0x216042813510d2 0x35b20b2c1670011 0x1f04403829b8c26) (w 0x7640f081cd0fe2 0x23c5904085810a 0x11962448d3685cb 0xf12268ce330011))))) (q (q (q (q (w 0xb0c714456d9432 0x252c1398ad28e97 0x10c420c47ef84ae 0xb0c0ff829c8863) (w 0x252c13982569163 0x26b65808e2e9283 0x2ca250cc68b1a11 0xfcc09743118622)) (q (w 0x1d2c1254a3d87e2 0x7840ef87a694a3 0x24085899d155f 0x38f2580caf30366) (w 0x2cca593ce3502ba 0xec65b4b298b3e 0x23c0288da9016a 0x2cae16282e500ca))) (q (q (w 0x1e8446886790ae1 0x15c6004899d101a 0x42c61f87a30b61 0x17f447b883901ce) (w 0x211c2c080090ae2 0x12346e547a395e6 0x13641ea83cd194b 0x26e43a0842709b6)) (q (w 0x216c43688a11122 0x30fc07388390086 0x17f42c088f70216 0x2c0400485710ce6) (w 0xf3463687a2879b 0x101427486f2879b 0x1aa46038acb1b8e 0x20e45cc80f701fa)))) (q (q (q (w 0x2284399886d0086 0x734423867910b6 0x20341e68009100e 0x2e0c2018c068ae3) (w 0x1ccc00486791072 0x1e8e42d880d1142 0xc1c16b84830c81 0x15f436884210e46)) (q (w 0x3c46038d711b8e 0x22c3cf87830e66 0x37ac45086bb18a2 0x15cc43c8217054e) (w 0xc843d1882d16a6 0x10c1e68807039a 0x21b442d880d0012 0x1f02241c6730ae2))) (q (q (w 0x294417288710e9e 0x15c642381cd049e 0x33cc1188b2910c5 0x28743e082c505ca) (w 0x22843ce86bb0eda 0x211c2b8882d028a 0xf3440381cd10b6 0x21b404284830012)) (q (w 0x1aa4007857c8ae3 0x85455c87650ed6 0x20e46ae8dc7079e 0x22843a086bb0b3e) (w 0x218c42d879f0ec2 0x15c4674867910da 0x201c0e686170b56 0x120c0048043079a))))))) (q (q (q (q (q (q (w 0x1372241c673010a 0xf3c27487551546 0x1d042448acb1b8e 0x216c4368deb1142) (w 0x2ec1e68807039a 0xf3633988470906 0xcfa241c57b1071 0x19e424145718626)) (q (w 0x220c6d987b08afb 0x5bc5c1474f876a 0x9fc3074765800e 0x1254531861103d2) (w 0x183e49d854d1386 0x1e8e1e184331535 0xde23a7c6990e9d 0x127c4ae48838676))) (q (q (w 0x270c20b851e91ef 0x263421c8a6a94a3 0x270a55cc5951547 0x28043074a3f947e) (w 0x183e4cd893b14c6 0x28064c684df1405 0x2d3a21fc43f1a65 0x7543d34a0382d6)) (q (w 0x295e08c8a569603 0x152e27c854b1315 0x262e68986891276 0xae45b58461193d) (w 0x262e4c58cb496a7 0x270a5b5cbbd0365 0x1ea25c1c3c30932 0x1f12603c1d103b6)))) (q (q (q (w 0xf642724b019602 0x2dc13c806e993f 0x179c57142798162 0x280e501890c8bcf) (w 0x28d24c5c98b0905 0xe4c4054a358572 0x15ee2bd87cc996b 0x2aa2f0c5f30bc1)) (q (w 0x231c466812d0456 0x24ec2c7890d021a 0x2dac27240ab9316 0x262c49d858f121a) (w 0x24ec27f85948f9b 0x21c45a9886296d7 0x2d4e2be81231aee 0x2a9265bc5951275))) (q (q (w 0x262c49d84730f1a 0x165426f8a3e99cf 0x1a2467388689a13 0x344e15c87b099cf) (w 0x4344bc8b530f81 0x1e3460783ef0f9a 0x262c486893b0a92 0x262c49d8d090d12)) (q (w 0x2d4e3388ce70d12 0x127424a8aa30c1d 0x24ec5a9854d147e 0x183e24186891316) (w 0x221a51fc78d1705 0x19c42414b538ce2 0x15244cd88689707 0x2faa673c98b1276))))) (q (q (q (q (w 0x1f342f585e90232 0x183c48689bf11fa 0x262c49d878d07de 0x1c4c15c86b9169a) (w 0x339c603874f0f82 0x262c2278699181e 0x153c2be8d7712f2 0x2e0c241893b0a92)) (q (w 0x22dc41646998d12 0x20bc493886e8e9f 0x8c43a7881f0fe6 0x303c21c85ed180e) (w 0x55c27c898d112a 0x24ec45e8595026a 0x1a24307898b121a 0x35dc5c184830d32))) (q (q (w 0x280465b474f8afa 0x183c49d874f0af6 0x179a2bdc6990d12 0x19c45c2811f115e) (w 0x6cc0da866d0046 0x24340b5857d1406 0x225465b45e78c1e 0x179c29085230932)) (q (w 0x262c4868b5302d6 0x25240da45e78af6 0x9540044699928a 0x183c2be8a8b06f2) (w 0x303c128809c8afb 0x15f400380cf06f2 0x280c0d981b50046 0x5ac4c5893b0a92)))) (q (q (q (w 0x5ac45e860f121a 0x243449d85e70d12 0x131c055409d8af6 0x24ec4c5899b154a) (w 0x268420c8a488157 0x6cc02a89bf16d6 0x24ec27f860f036e 0x221c055890d021a)) (q (w 0x2dac04e40ab813a 0x139401380088af7 0x6dc0d980550a36 0x13fc486810d1766) (w 0x27604e857b1276 0x4ac098831501c9 0x2ac04e84828a37 0x2ae3008a0e813b))) (q (q (w 0x27449d8ab91315 0x2e0c49d809d0a9a 0x2c0204ec4830d12 0x7443f04483980e) (w 0x27435f457b8f96 0x219425988488afb 0x183e34e88688bcf 0x1a260e481bf0f51)) (q (w 0x1afe3fd87991001 0x1d3e04e81450a29 0x1eea3e6c1cd1099 0x7343fd486f83c2) (w 0x1f363e68800910f 0x1e423cdc09d0f35 0x7443f24791813a 0x6fc3f248958f9e)))))) (q (q (q (q (q (w 0x7143e248b78ff6 0x24360ef87d4917b 0x2132493c8d3161d 0x1cb42c5486f90de) (w 0x1cb604e845f00fa 0x2abc3e881db0f6d 0x318c69d87c29277 0x7dc3744979813a)) (q (w 0x221c41e46e9813a 0x274612884c910f 0x280623a85989317 0x1eea501cc051005) (w 0x2745044a498966 0x22f60df88bc9413 0x210a557ccd1109d 0x10244e64ab988ba))) (q (q (w 0x2436486884c9603 0x38d43f381bf0ff9 0x2d4e1628d40969b 0x2dae06d81070255) (w 0x2b625c1c60114dd 0x7543da4ad9877e 0x30160ec87e497d7 0xd8a612c2ad0765)) (q (w 0x13f446f4cb79976 0x339e6bb83b899a3 0x21c243cc09d10f1 0x7443ee4d098d42) (w 0x1fca699c8bd0f8e 0x7dc3d74d35837e 0xbb47034d378f72 0x35360f28df09a77)))) (q (q (q (w 0xdd2578ca9515e1 0x2c7269dc3771a76 0x22bc4594b1d8416 0x35c61618cdc9abb) (w 0x2bc26c0c4ff0b31 0x214a54aca9519da 0x93c0044aaf955e 0xa941bd8bb895e3)) (q (w 0x32e43ff4ced876a 0x72450e4cb983ee 0x215c0fb881a9b5f 0x37646ba88529b6b) (w 0x1e7e04e879e9aeb 0x239e04e88e718a1 0x27403d82b91101 0x1f740ea87aa9b6f))) (q (q (w 0x33b667683b89b73 0x201a447c88f1bcd 0x223a6e3c851039a 0x2744dd488f813a) (w 0x309e61388009377 0x372e3008c13130d 0x69a6dcc6891b71 0x2740d541a7813a)) (q (w 0x135e04e84d68357 0x16222c6c09d0b19 0x2740d44589813a 0x6b604e81ac8353) (w 0x145228bc09d0a2d 0x2742894515813a 0x162e04e858a8a27 0x136a2c3c09d0b0d))))) (q (q (q (q (w 0x27426e44db813a 0x136604e84d889bb 0x112228cc09d0a31 0x2742254449813a) (w 0x111e04e84468897 0x2462226c09d0899 0x2744404919813a 0x241e04e89069103)) (q (w 0x26d24dcc09d1371 0x2744eb49b5813a 0x229604e88a493af 0x1e7234dc09d0d35) (w 0x274450479d813a 0x1e8604e87a09143 0x222a53bc09d14ed 0x2744f2488b813a))) (q (q (w 0x1dfe04e877e93cb 0x29d203bc09d00ed 0x2743934a75813a 0x2e9e04e8ba68e4f) (w 0x2a82448c09d1121 0x27457f4aa1813a 0x225e04e889695ff 0x29fa449c09d1125)) (q (w 0x2744cf4a7f813a 0x1c1604e8704933f 0x3402660c09d1981 0x2744b74d01813a) (w 0x198e04e866292df 0x346268dc09d1a35 0x2745ba4d19813a 0x364e04e8d9296eb)))) (q (q (q (w 0x365a475c09d11d5 0x2746ce4d97813a 0x1e5e04e87969b3b 0x2c0a4f3c09d13cd) (w 0x2743534b03813a 0x366604e8d988d4f 0x345a6bdc09d1af5 0x27470a4d17813a)) (q (w 0x284604e8a109bb3 0x342a6f3c09d1bed 0x2740ee4d0b813a 0x27be04e89ee83bb) (w 0x35ca0e9c09d03a5 0x2740424d73813a 0x33f604e8cfc810b 0x31426cac09d1b29))) (q (q (w 0x2741e64c51813a 0xf366cd88a0813b 0x1e4635087911459 0x1f4516c29f1019) (w 0x1d0426d4d9b80e2 0x204421f87f49be3 0x239647284d8887f 0x23926fbc3cf09b9)) (q (w 0x18ac2cc48e581e6 0xa7c012820c8c57 0x102464188349c0f 0x20fc26688309c2b) (w 0x69c43e8cbc9c47 0x38a603d81aa997b 0x13ce27984f50e45 0x4dc5b488770351)))))))) (q (q (q (q (q (q (q (w 0x21de690859889eb 0x1dec2c5842d0c45 0x112a231c4630ea2 0x14b42c54b698116) (w 0x4dc0d44e2f88a2 0x32860b08ca09c63 0x2d72719c45d0b19 0x2f402580130426)) (q (w 0x6ac0d48291051e 0x4e18186d30dda 0x31da5aec60d1681 0x4c1db4e3b8436) (w 0x6ca009c7170772 0x6166e18c59030a 0x78c1a1837d0765 0x7d411982390d62))) (q (q (w 0x1bb4148828f03de 0x2340044e3d8e2e 0x40c0848d6c9c7f 0x63e0c780b89c83) (w 0x6b4721c6d30d35 0x16540c4812a9c8b 0x2c160b38b048313 0x391e342857d0f25)) (q (w 0x612724c4390bd9 0x9444b241859c82 0x392e36981aa9c83 0x222a726c2a510f1) (w 0x19d41ef4e4f8476 0x273c2cd4e5189ca 0x39561c98cca9ca7 0x1b3e36786b71989)))) (q (q (q (w 0x26c272bcc950bd9 0x7aa72cc16d01a2 0x93c4b18e5b92ca 0x17ac3028b789cbb) (w 0x397e24489ba96f3 0x11b455d85cf0ad9 0x2b222b6c3bf0786 0x122428c4abb9aa2)) (q (w 0x398e18986909cc3 0x21b2592cb2503d5 0x11fc2448e658cae 0x39a61858ac29ccf) (w 0x20aa703ce070539 0xa8c4064e6b85ba 0x39be3b885fe9cdb 0x1d9612d805f0ec9))) (q (q (w 0x163c68489a9153d 0xb744724e719206 0x23966bb881d0fb2 0x20b2739c95f03d5) (w 0x80c0f5839911ca 0x122447683c70b82 0x1a4449b86771a12 0x139c68486370b5a)) (q (w 0x16bc481858f089e 0xe940038b4291cb 0x21b217ac2f501a6 0x18344728e758cde) (w 0x102426089cf0c4e 0x2a7c25b89c3108e 0x342430088630b1e 0x2396481846d1ce2))))) (q (q (q (q (w 0x201c21f81cf1c95 0x2422480970e6a 0xa7c14e8071004a 0xbd41cf82f306d2) (w 0x195c34883110ce6 0x18a43068479089e 0x130c26089cf131a 0x12dc4e188470812)) (q (w 0x11b4431858f153e 0x180447285a91206 0x20e20e7cd091ce2 0x216c0e7886d0e7e) (w 0x12dc4e1884711ca 0x18044318a9f131a 0x139c6848e710be2 0x73e481846d0b1e))) (q (q (w 0x380c15586eb0891 0x216c2e081ed0f82 0x11e42f886270e7e 0x23b41e381cf101a) (w 0x102422788390912 0x11b46848ae110c6 0x211c53584e71206 0x13e457085ad1386)) (q (w 0x21b4236858f1a12 0x266c48141cf9206 0xa7c25b81ce853f 0x195c4a98bfe839f) (w 0x39c0d9843e853f 0xdac397873d09b6 0x216c17a83cf0eb2 0xc44273866f0ce6)))) (q (q (q (w 0x1834423829f1a12 0x20e443189c30d22 0x130425b84c31426 0x2a7c4c689cf15c2) (w 0x163c2368479039e 0x73e4818d09089e 0xa7e3ec80f31039 0xbd648181cf1429)) (q (w 0x144a2c7c54d1559 0x17c43a38a6b0a52 0x27f439f84890e76 0x20e42c788470812) (w 0x139c684898d10b6 0x2aa2375c8631206 0xcbc40e472f8abe 0xa7c57587430dfa))) (q (q (w 0x211c33b81ed1aee 0xfc441c858f0b82 0x26344e785ad07f6 0x1cbc57086eb078a) (w 0x21b417a84e71a12 0x73c2cb42f59206 0x19bc17a458f9206 0x1d0c5488e668dd7)) (q (w 0x35dc14f84db1202 0x20e44238673103a 0x1cd4343862c8e6b 0x1bac2d4885b079e) (w 0x211c43188390812 0x334428283f507f6 0x163c29488df0a9a 0x139c68481cf05ea)))))) (q (q (q (q (q (w 0x303c2cb41cf9206 0x73e0e78cd485eb 0x2bd22c7c5630b29 0x226c40646eb9402) (w 0x1cee4698af48e6b 0x33540e78d091206 0x182c30089c2839f 0x234e4b3880c8e7f)) (q (w 0x113212cc76504b1 0x122441a47658806 0x23b6244893691cb 0x92a480c57d1531) (w 0x23ac407490382ce 0x14524feccd3104e 0x122426e4a018912 0x2424d84ca9523))) (q (q (w 0x32f441144cb8632 0x18046094a999bce 0x17a42178a0e95eb 0x32f61288cec97ff) (w 0x26ca669c6b90f41 0x1d0426e4cd5838a 0x379e15689009a13 0x12243c0895b0d7d)) (q (w 0x73c3fc88050f3a 0x12cc47287be8d7f 0x22844dd87470d76 0x11223dfc1cf0f3a) (w 0x2dcc3ce48e59c2a 0x14642078d5e92b7 0xf243a385370a66 0x1d543ce879907a2)))) (q (q (q (w 0x13721e4c4890812 0x6b628c81ad088a 0x1e8229bc1cf10f1 0x290c34d4b7391a2) (w 0x24c01780b69487 0x11e443b8d30816f 0x26564ca87a09c2b 0x384a6d3c5611b4d)) (q (w 0x233a725cc47161e 0x162201ac035021e 0x73c45048cf8a5e 0x69c738c6bb1ccf) (w 0x2a60548dc09cef 0x64a319c5cf0c65 0x73c4dc4dc181b6 0x39626380e49cf3))) (q (q (w 0xb360f381e90599 0x6a21eec02707b9 0x1dbc3d04e7b8116 0x1a742be89f29cfb) (w 0x5ac45f49f38be6 0x39fe06b82f6917f 0x3a0668a8d5311bd 0x1aba741c0bf0d5d)) (q (w 0x73c2be42ff85fe 0x260e15c89828d5f 0x27561cc89d50d1d 0xf72742c2511295) (w 0x18cc15085c107de 0x247a1eec5cf0406 0x347a2e7c62f19ca 0x10244ca4ce58646))))) (q (q (q (q (w 0xdd44468372932b 0x3a1e2978a08911b 0x173a744c1cf0d35 0x12243c545cf9aae) (w 0x355e40988190f17 0x1fec400878b1009 0x12a4024871a9d17 0x367457f8a070182)) (q (w 0x1aec0d4800d0e92 0xfa409b89e51142 0x24aa503ca091372 0xd94023800d046e) (w 0x228435d89e50352 0x1c8a57fc79d11aa 0x298a746c4e909da 0x148c24a841b0866))) (q (q (w 0x1d62219c54d1362 0x114c391475996e6 0x19bc4b3445388b2 0x17024b3c24f16be) (w 0x2822747c66f0b5a 0x832748c69f0a8a 0x21e2749c2a312ca 0xe0429b4e958572)) (q (w 0x228274cc1d51d2f 0x399a74dc3cf1be2 0x2ccc4094e9d8e82 0xa72750c59f1d3f) (w 0xae43cd4c5d98ba 0x3a960e7879e9d47 0x6ca753c1cf1121 0x2645b34ea991b6)))) (q (q (q (w 0x3a6e0e78e9a96cf 0x1e32723c3831c8d 0x180447d4eab88e6 0x147c60f852091f7) (w 0x3ab60df878e983f 0x7aa757c59f14fd 0x3ace1cc8eb1873a 0x21e275ac33906f1)) (q (w 0x2e545744eb78392 0x3ae60e7879c972b 0x1faa75dc1bf120d 0x178a75ec8650a76) (w 0x73c4804e7d9cfa 0x3b060df87f09d7f 0x3b0e42181451055 0x2a3658282551519))) (q (q (w 0x191c1ba866d0a41 0x8c455046498c92 0x79430689148cdb 0x3b1e16e888a9d8b) (w 0x389a146c2ad0519 0x1a744504ec991ae 0x3b2e1618b3c8d3b 0x1bde65786f71579)) (q (w 0x136c26e84a90925 0x1a0425a865e9d9b 0x15f43c983831c8e 0xdfc69181a89d9f) (w 0x1b4c07d8343068a 0x1a6c48c890110f2 0xdf43564ed1839e 0x3b4e0d28d0706c6))))))) (q (q (q (q (q (q (w 0x27944528cfb1acd 0x1a6c35e89291da6 0x3b4e0408087039e 0xee4768837f068a) (w 0x73c2be8711076e 0x5b44de89b09da3 0xdc09749bd800e 0x34bc11488ba9dab)) (q (w 0x3b662b185969daf 0x4a409683fd1309 0x3b6e1528bde930b 0x140e28185050c0d) (w 0x2eda282c39f1449 0x22c226460784aa 0x2ede43a8d20944b 0xa74690c2bf03d5))) (q (q (w 0x37d276ec2e91162 0x2f044014df59302 0x1f440e287fc9783 0x24444254edf9bc2) (w 0x3b8627787a69223 0x1cf44dc8c5f09b1 0xf3c5484ee38f3e 0x157c1ce8b8a9dcb)) (q (w 0x39262178e489717 0x3b72669ccd30c49 0x2e3c4204ee7849e 0x37c47334845908a) (w 0x19042448844971f 0x211612a8e568c83 0x2e6e6b78b9b109d 0x22a23d4c3930f51)))) (q (q (q (w 0xfac71d4d6f9c86 0x390e03d87ae9be3 0x187e1f183e70c3d 0x395e27780f309b5) (w 0x275a69ccd3903d5 0x4d40c94ec99d92 0x19e466c86909dd3 0x3bb61b68caa9dd7)) (q (w 0x2f421eec2c307b9 0x35445ee4bd183d2 0xf1448d8c2097bb 0xf0424a8b489aa3) (w 0x26408b81b89ddf 0x2b12779c16b1de3 0x165457c84c11546 0x2a8e5c681b88983))) (q (q (w 0x376a562c07b0f81 0x38dc5a64ef5855a 0x2a1e1cf8a869def 0x15da5d1c24d1745) (w 0x6ec68545778786 0x15562aa8aa88377 0x332a55ec6a11579 0x1a7c4674ccb8d4a)) (q (w 0x342e3518e32919f 0x39523d1c43d0f45 0x1a8c2314e338d4a 0x39560038e5888c7) (w 0x36da4f8c9dd13e1 0x6fc27a46a58d4a 0x1bde35086f689eb 0x39424f7c69f13dd))))) (q (q (q (q (w 0xc6c2654db7821a 0x132e0b38e5c8637 0x2112546c0071519 0x73c1db4845952e) (w 0x6ac3658711152f 0x1a960e486a49cb3 0x29f2350c6a11c8d 0x1a8c67e4a7d82de)) (q (w 0x132e04b84ca8d47 0x2de2595c15f1655 0x181c4224b7984a2 0x21ee43d81a8908b) (w 0x2f62324c6490cad 0x1d4c68546578212 0x37da5ecc89f0e2a 0xa946814cfd81fe))) (q (q (w 0xe261c48b5a9a07 0x1e8a5adc5d10c69 0x184630886730cf2 0x11b425b8ae11385) (w 0x1b8a3d1caf9153e 0x388a29ac5390a6a 0x18a45ff453991ca 0x2a7e27384da8c53)) (q (w 0x37f26fbc07d0f79 0x20ee448883b1d22 0x14e26fecb731c2d 0xf3c3b24e2396e6) (w 0x22446fd89b88ecb 0x1e0432088589bf7 0x38b4412464192b6 0x38b64a48e4090b3)))) (q (q (q (w 0x2fea723c31103d5 0x31ac2f64e2d9c5a 0x92445a82bf0c62 0x185450746058c0a) (w 0x18c46e9862c916b 0x180e5c8860317fe 0x2a5213ec27d0329 0x37cc0d4462d873e)) (q (w 0x1c04d499f933e 0x2abc4ca4a0f800a 0x2a566ba883d109a 0x2ffe0e5845f1411) (w 0x281a173c2fd05cd 0x180c0554a078a62 0x214435188688c07 0x228435d8e7a9aeb))) (q (q (w 0x200c15c87aa9ba7 0x397604588029be7 0x20ba06cc10701b1 0x241648287e10726) (w 0x135a690c2c31a41 0x2e1c2934e7b879e 0x18dc4a84b878a46 0x205c07f87fe92a3)) (q (w 0x205c07987d29df3 0x1eda77dce7b09b2 0x3bf66dd87e703aa 0x6da77fc45d1055) (w 0x1c9a780c1090036 0x1c9e22384238846 0x3be2781c0ff13ad 0x135e26c84d7079e)))))) (q (q (q (q (q (w 0x14f2782c7ad10f1 0x3c1e2c4858d08ae 0x1a14584826d0d59 0x3c261db83b5042e) (w 0xd8402582611565 0xe0465b4ab386c6 0xfa40c14cb78fba 0xaf416081ea8307)) (q (w 0x3c361cf8d329e17 0xa8a787c1611899 0x39c4524f118416 0x313c4c686d49e27) (w 0x269c4c446d5945e 0x3ae24c4c5630b1e 0xabc6cb4f158f2a 0x1ec6d942af80fa))) (q (q (w 0x3c5e3a38eb89b67 0x4aa78cc4090891 0x1f8278dc131062a 0x264441181391976) (w 0x1aec50e87ae9323 0x32ee4f288a101fe 0x29fa78ec23b0f2d 0x284c55d4f1f8b42)) (q (w 0xd1c3e74abb8c02 0x3c8e0e487b49e43 0x2a426d2cda51025 0x20163fd88051776) (w 0x21a2548c2c317bd 0x6fc3f64bdf9996 0x119442b4f259006 0x20dc433884310be)))) (q (q (q (w 0x3ca615686229e4f 0x7a456789570b29 0x9344228e049e57 0x15341ce8b8b0c12) (w 0x7a45df48459e56 0x7e45204b8b873a 0x145c148886110aa 0x24bc15689bb0966)) (q (w 0x1d24376846108b2 0x228434d880d1c46 0x6dc0388135039e 0x397c42144598cf2) (w 0xa7422c883710ce 0x5cc33c833b0672 0xdcc59f8529039e 0x1faa0b9c377026a))) (q (q (w 0x3a0404588bd168a 0x1d1c3df86bf0966 0x73c45086bb1d72 0x19e44b0880d108e) (w 0x4d41b982d10a52 0x5cc481837700aa 0x21145c5827b04ea 0xe7479585630a9a)) (q (w 0xe74569867703ca 0xfdc2cc41738ce6 0xc5c7314275985a 0x22242768d8e84f7) (w 0x3a04428433b8b16 0x7540ec87d90f82 0xe043cb43f783a2 0x7843e044598276))))) (q (q (q (q (w 0x22423dfc8510d7f 0x1ab241bc9b918ea 0xd0c1a28b0b1a56 0x8e404186e8908b) (w 0x219e07c8ccc90c3 0x222621084290bb9 0x84e10d82130b69 0x22f63ec893f14d9)) (q (w 0x1c3a2b2c5651a59 0x25bc5ba87110646 0x240e1c1823b0afa 0x1f163e281d90fa1) (w 0x1f140ef81d10fcd 0x20a42cf88268f8b 0x24be5f788188fa3 0x2b824b0c23b1139))) (q (q (w 0x2c3c2cb4a6d8aaa 0x2ec4081842a9717 0x10ae63c8cf119b6 0x2dca5f7c76b0b95) (w 0x176c6b24c2d839e 0x2dcc22686e90f3e 0x1b9c1224c75879e 0x333645783048dcf)) (q (w 0x2ae3008a650155 0x2ccc02583d30e35 0x22241f1848f090a 0x1e642cf84b3089a) (w 0x1dbc46884091e32 0x1c6e45087490f42 0x29963de81c91005 0x7140e48e4b0f4d)))) (q (q (q (w 0x34ae0e487c099b7 0x1aaa638cc710541 0x2172664c1571992 0x1e40094d2d8be6) (w 0x12dc09540798556 0x21344888b549acb 0xe4c3f44b55909e 0x3c8c3fd4e0590ba)) (q (w 0x1906320879c9cc7 0x3cae3dc84650f75 0x1ffc3fd84651001 0x3cbe79587b49e5b) (w 0x201a3d6c7ad1201 0x17a2798c7d9038a 0x1a6a140c4350502 0x33543eb407980f2))) (q (q (w 0x26ca21ac8031d86 0x33563ed88091bba 0xbe26d5c34f1b55 0x12f46b242f98ce6) (w 0xbe617c833e9acb 0x81c12382bf0539 0x1f7676087dc9bbb 0x1e6c504861b0d41)) (q (w 0x3cce08b81709d87 0x3cd61828b571645 0x17aa167c1e7059d 0x15343d149db93b6) (w 0x1d6c32d8f1e8f47 0x102c20486b11382 0x37a66f4884a8817 0x3a1a4a6c0711299)))))))))) (q (q (q (q (q (q (q (w 0x1e24767469f8d3e 0x2a8456d86391d0f 0x1dbc2f983870bbe 0x27cc34d86bd1982) (w 0x2b6c7434ecf8706 0x1c140cf832c9d0f 0x1c5c1a182d3157a 0x3c7e1c1869b0dfa)) (q (w 0x3b3c31c8d470c41 0x1ae41c385df1542 0x1a6c35e8cc10ede 0x109c1c189f3096a) (w 0x28e26a3c5f30d42 0xd142138d4707d6 0x1ae438786630c42 0x12d434d87171982))) (q (q (w 0x17cc350838313e6 0x1ccc2ed844687d7 0x112c00684da9473 0x143406284910d62) (w 0xfb451c8643139a 0x1d04399872307ce 0x1e04660876f1142 0x12d430b860f0f3a)) (q (w 0x17cc350838313e6 0x124639c882d047e 0xeec540859f18ed 0x33043b7861d0922) (w 0x17cc7438adb0d42 0x78c41686170c1e 0x225a1ddc2b70566 0xb744b583bb08a6)))) (q (q (q (w 0xfac7678adb1d0e 0x185c307869b0d7a 0x1a841c189f3096a 0xeee41688630be6) (w 0xcb43828a5b100d 0xeec1a182d31e3e 0x185c307869b0dfa 0x20e2169c82d0706)) (q (w 0x21b433c8893079e 0x7b4104885b0ce6 0xa9443181cf053a 0xcc21ddcdb10462) (w 0x4d414e81ed13f2 0x1a6c37e881d054a 0x4d467887c087d7 0x1f62248cdb1100e))) (q (q (w 0x21e40d981db0206 0x6d404c80970012 0x183c1dd83ea8c1f 0x8c440381cf0922) (w 0xd741af81351b62 0x1d467d43bb905a 0x310a03ac1ab034e 0x303c4c48d1100d2)) (q (w 0xfae2b18597145e 0x120629984810f31 0x3262248cb111a45 0x183e12889db1952) (w 0x6d22bfc1c90afd 0x2ecc004416582ca 0x311c3c68e128c3b 0x26262ac8c9a912f))))) (q (q (q (q (w 0x224429584570e45 0x1d4c71784f31372 0xd2c48048919142 0x21dc2cb49018552) (w 0x2794060851890ef 0x276e4508749027e 0x30640538ab10325 0x1872053c0db0256)) (q (w 0x60a517cc591bfe 0x3a445218a398d92 0x296e2a288a113de 0x27d610d83ed13e9) (w 0x310e01480231135 0x38c263bc5bf1829 0x3a4246bce2711ae 0x25340d44c9b88ba))) (q (q (w 0x1a6c43c86d3054a 0x344650c894e929b 0x2bd24afc51d12bd 0x304c3184af59706) (w 0x7b45964c1394de 0x143628684469a47 0x6b624580f70359 0x290a245c1d91a31)) (q (w 0x2b6c51489f3060e 0x2bd657a8d2e9a8f 0x328a63bcc770539 0x2cf46df4ca38416) (w 0x92415f8c769c27 0x2ede5db892698ef 0x1652713c563134d 0x15342914e878a9e)))) (q (q (q (w 0xb6424386429d23 0x1dc43b986a90dc2 0x86430c85ff14d2 0xf9c024801104da) (w 0x1bb4630829316ea 0x1e043d087630d36 0x167c73e84250f3a 0x121e338886c85b3)) (q (w 0x34ca2ffcb7317c1 0x7243cd46198b1e 0x35dc52147718572 0x167c5804773839e) (w 0xfd44d485088f3b 0x3c5c2594b018c02 0x14ac29686f296e7 0x143628685868a57))) (q (q (w 0x33e4296cbe50011 0x28ec4ad458794ae 0x206a51dc2dd1d8e 0x211a5f0c7d701e6) (w 0x2a92767c4dd0912 0x1cea78fc73b19a2 0x237c70847a38f46 0x1f62708cc470e76)) (q (w 0x8401e4f3781de 0x86272812f147a 0x3a7a01ec54d0a41 0x21b251ec819125e) (w 0x24a41b04a3f947e 0x2b561418ad49d3f 0xd8a79cc7831a51 0x20e21c2c38505ae)))))) (q (q (q (q (q (w 0x19144364c35986a 0x385e03d8e168c8b 0xeec79dc1370fe1 0x8fc20685e29e7b) (w 0x1b7e0b486de847f 0x1f02157c461055d 0x23c1528eb79d6e 0xddc1bd82a3053a)) (q (w 0x73c58b84cb100e 0x290c1588d669e7f 0x83c0218d0710f2 0x38a2107c1cf0392) (w 0xb440e4820f11d2 0x201c1bb837b06f2 0x7b440e8b170996 0x83410e89130f82))) (q (q (w 0x83679f89a50006 0x211a107c0ff1271 0x1cc60e788630e62 0x1a6c37e8d051231) (w 0xa9414e469b839e 0xa94107869a91d3 0xdec0e7863710f2 0xde4168881d100e)) (q (w 0x7aa34dc9a506ee 0x7241cd87c1181a 0xddc58b869b1d82 0x2f0c72d469b900e) (w 0x834457869b0132 0x8361bc8b1706ee 0x201c5e780931d6d 0x2a2c10388e91de2)))) (q (q (q (w 0x73c002820d06f6 0x2cfc004469b86ee 0x348460e48e98d36 0x1e7433f88690e36) (w 0xb443cf87830c7e 0x1dbc2cf84090bba 0x35da5e1c1cf0f42 0x290c4038071178a)) (q (w 0x14a41fb89d10e36 0x21c41cf868d0fe2 0x10242ee85f11786 0x1a6c00482eb05de) (w 0x22843a488e906f6 0x18fc32c87a10ede 0x834436885b0b3e 0x73c168879f0f06))) (q (q (w 0x27444d8884693a3 0x1a6c00480d710c6 0x1a2c342887093a3 0xf3c41c88f70a52) (w 0x7ac7208071089a 0x322c20185f104fe 0x1e4c4e88bfd17f6 0x216c450857d0e66)) (q (w 0x24175820d0b56 0x73c474837b0d36 0x38b4592860e8d17 0x21c45e188631292) (w 0x21c1e6469b908e 0x17f45d688071d82 0x177441c8267091e 0x10242328b330c86))))) (q (q (q (q (w 0x7fc65388630b3e 0x1a6c1cf824b0fe2 0x1e7c3d087830ede 0x16ac1418357108e) (w 0x2d7c1bb8b170086 0x83442d886d05a2 0x310234dc1cf0d16 0x7fc42881d91c9a)) (q (w 0x2c64125803d0fe2 0x92e0e7837706f6 0x149640585251399 0x5406082191255) (w 0x224c630825f10f2 0x7ac40381c913ce 0x1d2c26587c103da 0x149443482e51dce))) (q (q (w 0x11fc12588710cba 0x1e4c3b786430c7e 0x15f43d087610f06 0x33a4431859f0f3e) (w 0xddc5af837b0d36 0xb443458043162e 0x8342d5886d10b6 0x19fc53f420d839e)) (q (w 0x1e843b785dd0f32 0x17fa125c1cf0812 0x1b941e986e115ce 0x102473e8241175a) (w 0x9060e7879f0ec2 0xdda106c20d06f1 0x211a265cb171d62 0x149610685af11da)))) (q (q (q (w 0x211c43c82a51955 0x73c43887910726 0xb046d18afa8cff 0x19fc1b98bb9057a) (w 0x201c76087f10bae 0x1acc693467f8c2e 0x2794043878101ea 0x5bc42383cd1d72)) (q (w 0x16bc65180090086 0x391c64a85ef0b56 0x20744368ebb10e2 0x7ac64682fb05da) (w 0xa9415e82c105a2 0x218c64c8373167e 0x3b0409a87f10cfe 0x2532021c1cf100e))) (q (q (w 0x4d4128804306f6 0x10e0e788071d82 0x23ec7598c6b1dad 0x1a1413682ba8cff) (w 0x21c41d4853b05f6 0x33b41db82170cfe 0x1b3436587950e22 0x6a4423860506f6)) (q (w 0xb140388cab1932 0x3b0402188691642 0x1fc4128809f0506 0x10e0e78135100e) (w 0x1e7c3c188ed0c85 0xb4410685af108e 0x73c436825106f2 0x7846268850876f))))))) (q (q (q (w 0x2cf45ab82a510f2 0xdec1bc820d03ca 0x18160e7825106ee 0xddc0f5827718b9) (w 0x18141288b1706f2 0x8342d383b70f82 0x7aa1dbc59d04a2 0x94458b8e4112c6)) (q (w 0x20e46638adc8c0b 0x207440386751d82 0xedc0f68209012a 0x9dc1cd8b79053a) (w 0xddc10684cb03d6 0x9441bc82d1162e 0x2a2a104c60500e2 0x2fda1dbca0f0cee))) (q (q (w 0xddc1bc83b70132 0x2cf4160866f0c0a 0x8261288209041a 0x19bc104867716bd) (w 0x15fa104c251041a 0x1f044038209026a 0x2404c8093039e 0x34e104805501a6)) (w 0x292c15281c910f5 0x4d40388807141e 0x34c1b9837b0412 0x34e0e787c104a2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(9,130870942555965100591931406),(12,130868802688602808906743815),(16,4381532852081048213366829793575056),(26,824251650810216583),(30,1139534415481421978),(33,581888342203267793428283531402),(40,792727552393306248),(45,1053944578930204827),(58,117578587760862821385158673),(59,1504258905759424519),(60,576486592974413841),(66,8855473083909187567713),(78,69521278232500718107885665),(83,4442382540752707813305318328377487),(84,65591937160266257146192015),(85,9335137998015014084826),(91,7674638264415126954119),(99,66498742214450520209424524),(105,8670811983991679352975),(108,64987511238522682488291475),(113,195164521971718),(114,995394484165582994),(164,1824007880823758854),(165,17530531315172179787726854),(167,27202970889757340920266758),(178,842260551291748486),(184,837756402579759239),(185,1139534413333717165),(186,981886983952629915),(187,3383607),(189,981886983952621703),(193,47189460052425859396275059923991371802),(194,87421711753361),(196,68010047157495888950247560),(198,121508719665298),(199,66800826230520022209536136),(203,9335043388333347782801),(211,1288047087694594070),(212,1288047087694594062),(213,1288047087694561294),(214,856757880895007686583421976595),(215,716157013214765191),(221,10551929455767118389273),(231,129),(233,72541305245646266477281368),(235,702645114417979425),(238,106394770266964409182855200),(241,222104838832168),(248,31131758528153741401669642),(254,10847144907794660253719),(260,129205167055002),(262,1035930730377855130),(263,62675854024727),(265,1612345298024603689),(266,108816532138533191454097478),(271,101716571013289),(278,65289669010057027776749704),(287,1630361895557357579),(288,145657968840508864789447987494046799118346),(293,4612203991214985011282),(299,76473450479738993033724076),(300,73148646149317538956542123),(309,648596970684858415),(314,131957033541800),(316,62871669594184056575180936),(317,139102986379445),(318,76170444040882567483965588),(320,76171182131347187381174413),(324,3288653839),(326,1360149213027319846),(333,824246153520488582),(335,100065759387671),(343,4169428079252425007121),(349,33851841631294956146851856),(358,131953543487662),(359,131953543487632),(361,1053944575775612983),(364,21270163236108662985882585866734747686),(369,1378133375638200343),(370,1085463728873414795),(371,34456525938062699905761286),(378,123709823811729),(380,56221839838157080735432850),(383,34456636623030742931537938),(386,1058448728716075162),(389,102816753819818),(392,139102986346675),(397,544759813944144032382082695302),(413,8276094666766743728559590945841181),(435,544759813427198308464242081834),(440,6936818042713054355603),(450,11585073224685896048666),(451,11585118260682304167978),(452,114852675792886373519155245),(458,37478951172067865624117276),(467,986403780672307293),(477,1053944570272006171),(478,3283907800872843280408),(484,38690238431659348105814047),(486,4722776328030002585614),(494,8892371099301103132841),(501,76473413581746696365514897),(506,1139543212648243401),(507,16978812957),(512,102816753819802),(517,21270183518516150426978300462750646278),(519,12765628834200420605963),(529,6774587279018832520536410773061702),(533,1085463728135282833),(536,121510666264714),(537,626470808524578760987208007818),(538,708174246064032567532456902743),(543,963870386419859479),(547,183623811153990),(548,183623811153934),(549,183623811121166),(550,183623408467982),(553,224307956056145),(556,576510784042254365),(561,15200626076826045120544),(562,111829881547431942942285874),(576,4722929491653046231125),(577,85772108693537),(579,1761394),(581,576514084724932637),(584,53171716125916126625540839147479179270),(593,995415378779332754),(601,1558304301117038618),(604,73148646149317537614151818),(608,9335156016261747146971),(613,1139513521471815834),(614,1504258906229702670),(616,71031291808897980798419078),(619,103371643899066700337438802),(620,1540279456911474710),(621,1540279456911376406),(622,1540278906820018198),(633,1837521980254421017),(634,38687803159658657807998990),(635,129206173704365),(637,119311441690777),(641,9335142501614574313625),(642,1139513522008613021),(643,123159866687693),(646,7140235163120835929147448484298822),(649,1558296054712647754),(650,1558296054712647706),(651,1558296054712582170),(652,1558295504352788506),(653,65289816381322892860866696),(658,65893357039504261007695955),(661,1747449987975569480),(662,968361341596287110),(666,1824008982483238941),(667,4026925088),(668,100953940049995807582715918),(670,1837537373954220104),(677,1013431426891849943),(680,1139544312226996437),(682,1139543762806726861),(690,1139544310683238557),(691,139103053611165),(694,9335137998014946844841),(695,871585955739576174885965848608),(696,6973693518111768363158),(697,53330340937759),(698,7018560508610361091499881717309471),(699,9335147007963584798933),(700,6973707030560253272199),(701,837755302798901281),(702,3383424),(707,118208171581585),(708,12987084341976316444704),(709,12987084341976316379168),(710,12987084341976047943712),(711,139103322177693),(713,123709554401361),(728,1499250),(743,76171219020335034714685615),(745,76171219020333934464827560),(746,76171219020333935337275560),(752,13356005721448724906026),(755,104581381609640741120475162),(765,33853944816841031007174696),(766,7932924206644854997131),(767,576519582283071558),(769,9335137998015014060212),(770,1058448728514576526),(771,1058449279075737739),(775,9298240006267967332527),(776,8855504637149830373548),(777,100615985537171),(780,9335065929971051724833),(782,986375739837333638),(783,13577380161132188737607),(788,8892389113699881328817),(789,1085495618402189489),(790,9335146978822566682758),(793,1085494517749383337),(800,4908922549543367785345734207529010),(802,16443531378),(804,73450582456313818746601626),(806,9335142488417951441051),(811,788217356300263559),(817,563012083009585200),(820,1103514965451964596),(822,94016633266226),(836,85771570913311),(844,129207784169611),(846,28723617905),(847,563003285842821152),(848,68726725247035),(849,62128917250080),(850,508937546298998801),(851,53330273763357),(852,213856219643910),(853,120407194837134),(854,213308745809960),(855,413),(856,222652312666118),(857,224851335921670),(858,224853617901608),(859,3449143),(860,3481969),(861,3514655),(862,3547451),(863,9664471073),(864,216057524879400),(866,3481873),(868,3514653),(869,3383583),(871,10588822942266880737311),(872,2103172047373022330904),(873,3547423),(874,123709487816849),(875,220455571390504),(876,3187043),(877,162181455118376),(878,17531343052985563827470346),(879,120408268595339),(881,222656742391880),(883,14905446625006609326090),(884,4722830383870988599310),(885,139103322177681),(886,3547439),(887,986399382491603098),(888,34456489031063754745643026),(889,213310893555784),(891,37783174879837282938126358),(892,120407060603014),(894,3547447),(895,87421510426771),(896,3350841),(897,3383611),(898,576493741612089370),(899,846779546028318867),(901,13208332681418425950255),(902,13208332681419566800943),(903,1441220604195176496),(907,3547457),(908,10551929453568162258970),(909,38689869460746877939703822),(910,4169401060405654667278),(911,563003285842886688),(912,4722762847470307696671),(913,224306009833544),(915,826975986208353579167042306118),(917,56831271429371022594851252093598662687),(918,38689205310390284046303249),(919,1139543762806776013),(920,128657490837518),(921,3514703),(922,1058448727910498350),(925,139104395993304),(926,3449175),(927,9335137999114123043026),(928,3514711),(930,132505379938449),(931,3416411),(932,3514715),(935,12765561280206010277919),(937,3514721),(938,38688983926947801253593119),(940,4722848424660730306640),(943,3383655),(944,3449191),(945,3481959),(946,1504313882884890638),(950,3416427),(951,3481963),(952,563012079787958289),(953,100065759166496),(954,139103053766684),(956,76171219020333936411238600),(958,1135030266030686301),(959,7708172398800220013494626989596701),(960,3416435),(961,3449203),(963,4317051569790144544820),(965,12765664871794137030682),(966,123709890977992),(967,11806492700365767835677),(970,3416445),(971,576493741612023834),(972,576519582350270546),(973,68723436552224),(974,109412398879118454434881627),(976,3473536),(977,139104395993307),(978,7896026202252887867535),(980,702640715096104976),(982,8855220860889174835232),(991,15033565217),(994,123155772538913),(998,1053965468711075873),(1000,8634112156672665083962),(1006,86871887847452),(1015,76473487400253688703828142),(1026,846824135369770938588488515606),(1029,14020088508102268911676),(1032,963870386016215063),(1040,7896044219949998620695),(1051,65892213201737008997400608),(1053,623986463087249809726000201760),(1058,117276946601783268303298598),(1068,1008908581313396769),(1072,4722830386070548766731),(1075,11437373171306787553299),(1079,1053965467771551777),(1081,1504264404458881094),(1082,14832836817),(1083,132506252345520),(1086,10551947470165694996502),(1087,10552519497145815670806),(1088,38687692479194765440761870),(1089,842273747041992855),(1090,8264979067335235330075),(1091,1008926173902356513),(1092,1630361895557537869),(1093,576493191252230170),(1094,8633923006042299809964),(1095,1080934285823410208),(1096,15053119678231718658073),(1097,4722884455657577693222),(1098,981870490875019297),(1099,132506252435609),(1100,37480722275694266527842348),(1101,1058448728514674830),(1102,11142297321521979711530),(1103,1441214006924009504),(1104,3506304),(1105,119853277749277),(1106,576491542320398358),(1107,10469482555),(1108,10551947470165694996494),(1109,11142315338119512449038),(1110,123155906691105),(1111,1094477525801844870),(1112,1085468127255675049),(1113,8633918497494601515146),(1114,76171182131347190468673708),(1115,981871590655082529),(1116,37782510797050629058805791),(1117,1139543212648366288),(1118,1441235450152321079),(1119,1139534415481233567),(1120,1139543212648317130),(1121,123709018415257),(1122,1139513522008596634),(1123,118208171548814),(1124,118208171557017),(1125,96217938935951),(1126,8302003194510626160776),(1127,12987070831177367224352),(1128,3481935),(1129,8486322022507198136366),(1130,3416379),(1131,37781108803955435071840270),(1132,102814874558598),(1133,87421711769734),(1134,3099395317540793450536),(1135,139103322218696),(1136,3481903),(1137,38687655585709916623675414),(1138,100953940049993600305070094),(1139,16926990828142991851642902),(1141,4722830383871055749134),(1143,139103053766856),(1144,102815008759955),(1145,986391133402873998),(1146,102815008776326),(1147,990912328974688403),(1148,842269348257251467),(1150,120410952949907),(1151,120407194820742),(1152,576486593578401817),(1153,38690238395604160391544879),(1154,138550948626493),(1155,68722698223645),(1156,1035930179346415677),(1157,1135035759427665981),(1158,1053965468308422689),(1159,8633787858466026315806),(1160,8634112177563386011744),(1161,842269899086766219),(1162,1085497268004847784),(1163,8486340030308973068315),(1164,576478346570022926),(1165,132505715417264),(1166,11806492698715896414225),(1167,9298244509318241452204),(1168,76171219020309195453202601),(1169,94018915745931),(1170,8486484158686758821927),(1171,1085491220087242909),(1172,17833685210871661313736710),(1173,1918659564040838266886),(1174,32340684347767820887670790),(1175,8634112154473641828406),(1176,11142315338119445266446),(1177,55616786497414924738887814),(1178,1892438),(1179,835670),(1180,933974),(1181,123155504037921),(1182,8633913992245169733770),(1183,10201014327),(1184,76473450479738993235148974),(1185,990912328639144095),(1186,129207784136843),(1187,8892393616199057277072),(1188,129207784038539),(1189,1139543212648317098),(1191,1139544862318485724),(1192,15235211379),(1193,1859767),(1194,116009148301459),(1195,134706416525492),(1196,7933045819780329840787),(1197,576524531696025650),(1198,990912328639144083),(1199,9335115471219240378523),(1200,91277847448039477437923375),(1201,842269349196808334),(1202,96218677321870),(1203,56523997470041351514079371),(1204,8633913992245169840270),(1205,11585073225236054728730),(1206,1103514963975757970),(1207,4722848401019082522671),(1208,1085497268072218825),(1209,986391134678106271),(1210,118210050646163),(1211,1135026963334570077),(1212,100954603745421208274419759),(1213,1612416766616289350),(1214,716157562165182554),(1215,68009751991583457846370444),(1216,131951059410991),(1217,13577366650333239713809),(1218,8154379716068944035988),(1219,1085497268005109960),(1220,1139531115805499549),(1221,70730425165314363635752986),(1222,123709622509772),(1223,851282596235452572),(1224,8043618172539943247899),(1225,1058442130840871051),(1226,576520133112717354),(1227,1914056233065988110),(1228,123709555384531),(1229,132506252378321),(1230,87421510361227),(1231,86446239720617418101612558),(1232,15101264077),(1233,123709421101208),(1234,1094477526070542490),(1235,15101296841),(1236,139104060383445),(1237,8486186851289478258712),(1238,6936818045462168944774),(1239,1139544861244612796),(1240,1053962723422060682),(1241,10551929440923711389721),(1242,37781108803954884980383758),(1243,123709823754385),(1244,576514084792107040),(1245,576511335945879578),(1246,1053962721878720659),(1247,1859799),(1248,3357685765020355543046),(1249,1053963273782313164),(1250,1441220603993653277),(1251,1135037413930541228),(1252,986391685037965471),(1253,7505387856700126030729720984199195),(1254,13356005721448725102666),(1255,123709622419609),(1257,9298244509318241820880),(1258,1139540460647653546),(1259,10551803340134145040406),(1260,9297870667660967288857),(1261,4722776351119813894163),(1262,1139539913509396685),(1263,13577312604388663763017),(1264,1585329197751697440),(1265,716157013214765195),(1267,576478346570022929),(1268,1657386792527921249),(1269,61057026490673648194666635),(1270,123709554925713),(1271,563003285641101341),(1272,8929282601847367581901),(1273,563013732679901244),(1274,4132543599405718667321),(1275,138553095626845),(1276,10671570967),(1277,15101296721),(1278,6125867125761287662362824324538382),(1279,86441553801710807428620317),(1280,12765664863547799822362),(1281,8855491084563197567006),(1282,10670497807),(1283,38689205305878437075083293),(1284,576514084792041504),(1285,986403780672577675),(1286,11437373169657520209951),(1287,86871284777103),(1288,1504255606821888014),(1289,1139544312227045589),(1290,15101239504),(1291,1139544861982859464),(1292,9335137990317962666160),(1293,12322934004627232448586),(1294,1288047087694594065),(1295,9298244509318174605513),(1296,9335151511563212128465),(1297,9335151511563212128460),(1298,1504242962169978911),(1299,12618090910408166268998),(1300,224858516987944),(1301,3210111812980367835146),(1302,96768432914478),(1303,120407194804369),(1304,1053937981860438159),(1305,186368428949510),(1306,1657395039200706577),(1307,10671538191),(1308,71281717476027459592656562891572617242),(1309,544759810697080185555228483626),(1310,896339319089546933522122850346),(1311,8634089656823047585906),(1312,4243161010154053894150),(1313,70372771168288),(1314,114361021366381),(1315,940873120095320660024565923891),(1316,104580717121460849665589264),(1317,792729753094414482),(1318,3357699280767241740306),(1319,8486484121854260568154),(1320,990912328639283339),(1321,3911169165215450349574),(1322,1080987619922960528),(1323,118208171483271),(1324,14020088509750865256508),(1325,316950432567858900753363214362),(1326,13577366650333239771233),(1327,120960976511003),(1328,1139543212648267957),(1329,1139543762471190740),(1330,1080950781652107297),(1331,76473450484245341574242449),(1332,37480832969660159670714408),(1333,1139543762471190745),(1334,9335142504913780302041),(1335,132506990485680),(1336,1819522973028483112),(1337,12619077197077225750535),(1338,183624683593798),(1339,15090940898555117887506),(1340,15906463915),(1341,222108463186019),(1342,8929210537654111821963),(1343,576524531696156754),(1344,1630361895557636173),(1345,198465338834984),(1346,120409073901718),(1347,1139531114798792861),(1348,132506990739537),(1349,1089975025887764626),(1350,73148682898672905106964619),(1351,8929066404872709161106),(1352,9335137998015349252265),(1353,1085497267132694729),(1354,76171182126842491328790570),(1355,175925887369248),(1356,86446239720617418101612566),(1357,8929215044004330766538),(1358,8929282601297611768013),(1359,1540350375411367958),(1360,68723436568618),(1361,6936818032266620067982),(1362,132506252443863),(1363,27506272508045244404129810),(1364,1139543762806735053),(1365,599233709255209286277610487951),(1366,73148646153823890047664332),(1367,9298240005718076661856),(1368,121510733349021),(1369,6368939076971017257972522568499240),(1370,3874208114831176294440),(1371,120960977551443),(1372,1080983763846643793),(1373,76473524293741836055969961),(1374,1441220604195176480),(1375,1094495670428213395),(1376,1441220604195110944),(1377,8929070911221921120426),(1378,9663930383),(1379,797232803033186448),(1380,9335137998015416770772),(1381,4722884453457749278807),(1382,8892393620597372199057),(1383,139104597278893),(1384,130306826453197),(1385,1139543762806472877),(1386,8670987639222432776239),(1387,9335115471769533120691),(1388,1008927827197239452),(1389,224857711607857),(1390,10551929453568162258958),(1391,121510599155912),(1392,1139543212648243404),(1393,1094477525197996179),(1394,8117553796212002873523),(1396,76473487395749536770457772),(1397,12618090910408166268950),(1398,716158662683549838),(1399,1504264404458881038),(1400,842269349062525062),(1401,100615985512595),(1402,1139543212648005808),(1403,1139544312226742453),(1404,139103322202320),(1406,100615985504398),(1407,21269818298956882983922769333749760018),(1408,9335137998014410047640),(1409,12987156416613120180256),(1410,1058448728715944075),(1411,1842004685268148230),(1412,14020966716625668972576),(1413,213308745850927),(1414,1824007878944710662),(1415,123709890822301),(1416,11806492700365566509081),(1417,222104838873135),(1418,986403780672577695),(1419,102816485294234),(1420,1139531114798727325),(1421,1049465718582927530),(1422,1040428282691068039),(1423,8117553796212875042963),(1424,1085463728873414798),(1425,1058449279075868826),(1427,6899793937529641377825),(1428,13355960682153648021546),(1429,72845861093901949281116299),(1430,8633913992795529773222),(1431,1085463728604979342),(1432,102815008792718),(1433,1630361895557619754),(1434,73753109108664451860971698),(1435,1058470171877130378),(1436,1094478076094660755),(1437,28723388447),(1439,103366643761299),(1440,1085497266528559277),(1441,66498447057536491931697290),(1442,10551947455322220896270),(1443,96218677100583),(1444,1139531116342476954),(1445,1103514961828012178),(1446,123155906789409),(1447,103366643671194),(1448,1139543212312354989),(1449,1085494517279613073),(1450,7342856270845887814182767992504394),(1451,1135011021960085660),(1452,98416425255046),(1453,8892393607402762928297),(1454,1139543210836074669),(1455,8929066404873044705419),(1456,70729023460506175280332935),(1457,1008926170479853643),(1458,118208171532426),(1459,118209245339783),(1460,1504246260704862239),(1461,7969961800084342595720),(1462,1135039063399309484),(1463,13651113095330943262802),(1464,129204025663563),(1465,58830046847002),(1466,576487143736950822),(1467,11437499272096421175334),(1468,76170997623352613364146330),(1469,11806479189566281744401),(1470,1139531115805253786),(1471,1139531115805270173),(1472,100615985488010),(1473,1139543212648112304),(1474,963870386017198219),(1475,8929210537655118545042),(1476,8486511180284925698087),(1477,123709018407069),(1478,103366643605651),(1479,48384350666774),(1480,129207784546474),(1481,86871082655759),(1482,76473487395749536770498732),(1483,13577380161131920097297),(1484,576486592974413846),(1485,131956428898385),(1486,12617969311018801094687),(1487,1058469622188712090),(1488,102815008792726),(1489,1085496717980688557),(1490,9298244509318241558704),(1491,100954161410866409458188302),(1492,1080994218401956011),(1493,164378196393990),(1494,17531121683048928624328710),(1495,96217938968711),(1496,96217938993287),(1497,120407194804371),(1498,711653962940539014),(1499,1085491220086915229),(1500,846779546095444138),(1501,1035914781552861214),(1502,133055739748507),(1503,1139543762470928564),(1504,911196410293036476090521354270),(1506,842260551761551502),(1507,846779546565034131),(1508,100615985512601),(1509,986399381686542483),(1510,1058465771481809034),(1512,9335142475223409205418),(1513,7969898747490334834823),(1514,6862977020473640075402),(1515,1139539913509036205),(1516,4169401058204483706912),(1517,8264857502583775559738),(1518,8892344070006086434985),(1519,1441283826180808736),(1520,8855256894083166822423),(1521,69519950030899164897984651),(1522,118208171581587),(1523,8634062633022300250250),(1524,986391685037899935),(1525,981863889644036125),(1526,9335151511563211866284),(1527,1837530227665338408),(1528,53199082445646305766228104),(1529,1139513522210095274),(1530,102816082550923),(1532,64684246680382504472559750),(1533,8670987648018593210506),(1535,576514084791640081),(1536,128657558593683),(1537,1135030815786868892),(1538,981870487184031777),(1539,85771570913305),(1540,792729753027223687),(1541,96217066512527),(1542,788223404620783751),(1543,123709286916241),(1544,96768768532615),(1545,1139543212715114672),(1546,1085496717980590253),(1547,990912328102027403),(1548,7969898747490334834833),(1549,9298244509318174744777),(1550,96768768688143),(1551,66499000698567076326113426),(1552,1085491220020134100),(1553,1139544862318485692),(1554,11806492730052850417711),(1555,1053962170175938590),(1556,11585037196439035723823),(1557,990912328639144093),(1558,335),(1559,9335151509361906786461),(1560,72543260834744847966658703),(1561,123155503587415),(1562,13208832584277813551151),(1563,131955691233424),(1564,626470808745939689869910900880),(1565,986375739971616902),(1566,126458133012614),(1567,123159664853081),(1569,1058448728514551943),(1570,941344690761965702),(1571,132506252288153),(1572,128104850071694),(1573,6899911046515867771027),(1574,123709756252314),(1575,123709488234700),(1576,1288055334098952214),(1577,1139545409590984885),(1578,716156463526068362),(1579,87421443301514),(1580,87421443252359),(1581,708177872841491411418101317646),(1583,120406858768467),(1584,13208386729564038815782),(1585,1134986279256858705),(1586,702640713217220636),(1587,130305752514731),(1588,96768767614991),(1590,120408805466259),(1591,1135033558256771143),(1592,8892393593657189851278),(1593,96217939026059),(1594,38689574294818501500985358),(1595,1085496718316134573),(1596,96217938968721),(1597,100615917846558),(1598,9298240006267967209642),(1599,846818694760842776950768074774),(1600,8043492070650799120522),(1601,100953940049925980071526414),(1602,1139543211641249949),(1603,1139540463198101692),(1604,1013431426757615773),(1605,1062978719843836079),(1606,842273747646120104),(1607,119857237434461),(1608,18438258805648117498970122),(1609,8634089657373004750986),(1611,500184299868763656465291255862),(1613,563012082338103325),(1614,1058466323049701515),(1615,7969961829224621981831),(1616,8080516178031825715357),(1617,8671010148973494280327),(1618,34759827421229969580310534),(1620,9298240006267967250602),(1621,8080516174183870578843),(1622,1612345298024849446),(1623,11437499272096421175318),(1624,842274846889312426),(1625,1139513522210095258),(1626,14020088508102268911645),(1627,94906506713487256041439262),(1628,69519064483545852848431127),(1629,55011438031267439006965786),(1630,96722736381154323641860128),(1631,126456051392551),(1632,28455182449),(1633,76473487400244890865991861),(1634,11437373169657520111647),(1636,120407194837127),(1637,1441214007192444960),(1638,73450914353572713774268550),(1639,118207768879242),(1640,1139534415615697111),(1641,576522881690370096),(1642,5801393134317497642352485331558432),(1643,1035914785915191329),(1644,1103501220080320664),(1645,8892344039765488967711),(1646,792729753027199111),(1647,1824026575072108616),(1648,9335110967618539217053),(1649,103366643671197),(1650,7302553856236453104770742550421544),(1651,11806735945877768503328),(1652,1058470171944280203),(1653,846779546430816403),(1655,87421711753363),(1656,96217939001489),(1657,1058442681200550027),(1658,1914089222441812010),(1659,824255500577259655),(1660,87421711687819),(1661,1751932692720738310),(1662,12618036865013211652127),(1663,123705595469969),(1664,63145347830456800377835441619514777626),(1665,96218407903247),(1667,1751930493697449994),(1668,1932092074401251350),(1669,1585329197751664672),(1670,112443752373284640605503538),(1671,1013430876934668433),(1672,76473561187229983072297136),(1673,837748703111888945),(1674,123709823328401),(1675,4722884429816101527578),(1676,4722803382066648186909),(1677,563012079788089376),(1678,13282160193960013340712),(1679,108816532138533191453835302),(1680,132503232192687),(1681,8633913992795529773095),(1682,123157584068704),(1684,7504798597241389314228625806295080),(1685,9663946783),(1686,9298194903193631940710),(1687,1139543212648169648),(1688,132506252443793),(1689,86871888822305),(1690,1134992876326101023),(1691,8486322008206566809616),(1692,70729023460508926341406892),(1693,8965964399368870363290),(1694,1085497268072161425),(1695,13429788193594314154028),(1696,1085494517279621265),(1697,1585388572453380128),(1698,130872086713497819736834095),(1699,1012673642373863717013515730976),(1700,123323641973908741550309414),(1701,123709756670109),(1702,9298244509318174343337),(1703,1918682085888138297359),(1704,8892344074404670046384),(1705,123708548259985),(1706,120407194837142),(1707,856725237389530740534217719834),(1708,9298001285247925452954),(1709,1585399016740061216),(1710,73450877460084016599351430),(1711,225330477396380492665574211590),(1712,96768164479022),(1713,11806492698165737947153),(1714,959382729375531144),(1716,27202970903268690162237455),(1717,138548934877277),(1718,716158662213771398),(1719,4722776342873476685838),(1720,1085463728806281351),(1721,576491541783379985),(1722,131956428439584),(1723,12215058489),(1724,824254950418817166),(1725,62126433886240),(1726,9335137985368885264541),(1727,139104126632042),(1728,123709488234649),(1729,1139543211641364653),(1730,9664077871),(1731,11806564795893225480224),(1732,1062978719373934731),(1733,9298140877039728304144),(1734,1135039057962598461),(1735,1837521980522823709),(1736,1842005785652297757),(1737,316941969902793790093026131999),(1738,4722776342873476685846),(1739,31133049948863736691679246),(1740,4612095878432226017311),(1741,96768431890447),(1742,4722803382066446860314),(1743,981871590655615111),(1744,139100771573917),(1745,134702188298408),(1746,8043618185727237677083),(1747,8301958157414907936913),(1748,8080633257327412322444),(1749,6752323568832181616776),(1750,1139543212647948381),(1751,157232243359761),(1752,128655344123947),(1753,5756032702882785779727),(1754,8855473083357954695207),(1755,65289927305007554123473030),(1756,86871888756769),(1757,85771571437601),(1758,995412625906122888),(1759,103916399558813),(1760,8117274542246364078220),(1761,716158662482206859),(1762,1139540462795194525),(1763,15033679905),(1764,111829881506892948957519927),(1765,9335137998015282348220),(1766,12765628837499559469085),(1767,1013427577862815896),(1768,98967926169768),(1769,576486592974413850),(1770,108203104088588605979025455),(1771,128655343083563),(1772,103371644061172647422779414),(1773,8855491099955487432747),(1774,8892172917275381571719),(1775,1058466322579603590),(1776,86871619936289),(1777,83568722436119),(1778,1080990361923018823),(1779,576522878468874272),(1780,8486511163792654278743),(1781,1499222),(1782,1058470170803527819),(1783,1103514962096447634),(1784,3874275667175044186156),(1785,1080950781651591198),(1786,11142914371302220750890),(1787,1080943082922696719),(1788,8855450582957910327440),(1789,76168082668461356982403104),(1790,4722875446258225520654),(1791,120407194738827),(1792,100615985438855),(1793,9664061455),(1794,1135033560404377661),(1795,8486322025807343861928),(1796,10551947454772330766350),(1797,8855450586257384734864),(1798,123709018439833),(1799,123709756219537),(1800,139104395993241),(1801,69822439794274596136763549),(1802,132506252083345),(1803,12322934004626560901137),(1804,12323460948324696907823),(1805,1558330690402746459),(1806,12323506031602050981935),(1807,842273747645841542),(1808,120407194714246),(1809,70730646931632088215584782),(1810,11584825526706189361181),(1811,139103322054813),(1812,1288047087694561297),(1813,12322934004627232448526),(1815,12987084341976249245728),(1816,10551803340134145040398),(1817,11806479219253095694365),(1818,86871888371745),(1819,1139531116342124698),(1820,1035914782559707169),(1821,3874275662227241861164),(1822,1072094761824330511264897974286),(1823,716152614832693382),(1824,1058448728514699406),(1825,819734300642762767),(1826,576477796478664718),(1827,1139531664017686696),(1828,129206643695786),(1829,132506251927705),(1831,4722848400468722704410),(1832,7969961829224554872966),(1833,1013430876397731993),(1834,1053962721878532243),(1835,12618009843414642122777),(1836,2213825479221526577166),(1838,1080950779504091151),(1839,4722884447410435317786),(1840,12765664862997775466522),(1841,981871589849776161),(1842,1099002567986659442),(1843,428),(1844,8929070911222122463402),(1845,8855274888140710928435),(1846,93469629595694),(1847,14315231909132372639788),(1848,287),(1849,1139540462862172328),(1850,1892466),(1851,17594266632214),(1852,53332488683552),(1853,1540287703315832914),(1854,576519582752784426),(1855,1089987120515678387),(1856,139103321661585),(1857,34456525915544702910005271),(1858,9335137998015013806255),(1859,123709756735645),(1860,432),(1861,856727655831627933377357922330),(1862,1837521980254511180),(1863,1053969871657287846),(1864,1139534415481356442),(1865,8486322025257252274310),(1866,576522878737186833),(1867,32438814507037),(1868,32438814482449),(1869,56630755123222),(1870,343),(1871,6368825186185023938097789209231366),(1872,896334481614917131935196561450),(1873,563012079787966481),(1874,420),(1875,53332220182560),(1876,87421711728774),(1877,1085491220087267537),(1878,11806492700365767827485),(1879,4722888963655520280658),(1881,139100906021032),(1882,842273747042099354),(1884,416),(1885,68722698215453),(1886,9298212941231439978587),(1887,3758489632),(1888,10469253151),(1889,38690238422646651359813664),(1890,1139543212312363181),(1891,4722884429266077171738),(1892,37781108803955435071840278),(1893,1085494515534741673),(1894,846853145309220564801958363154),(1895,12618554794363857715222),(1896,265742617806110751),(1897,17833685179344264362188815),(1898,65289410679054060817121415),(1900,139103322112157),(1901,9335137998015349202993),(1902,72844680538322124993282214),(1903,123155906756641),(1904,5608458770086332391440),(1905,542264285573855104046893105174),(1906,12618090917005437362198),(1908,990878239617548315),(1909,76472675635408810423017624),(1910,8080525187430506422427),(1911,1139531116678127770),(1913,8080516178032161185927),(1914,8855491099951259574315),(1915,76472823218374094898806817),(1916,8486322015906839584791),(1917,103371643899063401802555474),(1918,123155772473377),(1919,1080966171660525626),(1920,87421443186823),(1921,86441406101657428185833501),(1922,8855220860889174868000),(1923,123323420685049545634807840),(1924,960756330244811219745385185312),(1925,98967926202513),(1926,9334903784441547784225),(1927,123709756498077),(1928,1040427732599685255),(1929,680113916235669554),(1930,381),(1931,347),(1932,1504261105521393678),(1933,972877035583225992),(1934,4722848401019082498074),(1935,139104395993303),(1936,981868287690743863),(1937,981863889644036127),(1938,1080950782457413665),(1939,7505090788874315469965556129333298),(1940,13577380161132188794927),(1941,7505070978808051422927532427984912),(1942,7505070978810781734718419558088734),(1943,7505070978810781671668024774901776),(1944,10604445729),(1945,6863013039924072079495),(1946,76170997447705630625464474),(1947,83566574952471),(1948,8539201487027624505849935621881896),(1949,85765866643483),(1950,8633913981792627810331)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10a1dbc09911e9 0x34c049800902b2 0x10e10483b700aa 0x265422784611489) (w 0x73c43188470e62 0x34c72a81b281a7 0xedc0388231052e 0x25c04c80090086)) (q (w 0x25ca069c0950f82 0x323a104c9b101ae 0x132c4388a1f1716 0x117c43488511d96) (w 0x1cc43cc844f08c2 0x21b410488470a4a 0x1c4069820d15c6 0x2402183b710c6))) (q (q (w 0x2543e080970132 0xcfc40e40d3839e 0x73c1da8add0682 0x369c4e780a68413) (w 0x8247608f311b8e 0xdec14c87110d76 0xdd41bc857d1142 0x127c06b80cb1072)) (q (w 0x5b450789b11caa 0x34c4038071000e 0x1fc2053c1cf0086 0x201c45681bd1e1e) (w 0x297c50e40cb8f82 0x14a446886bb1422 0x117c50487a11142 0xe4c7844209839e)))) (q (q (q (w 0x148c0a786a90a52 0x2c201840d10e2 0x93c0048e7d0866 0x216c106859f0462) (w 0x287409a80bd0cea 0x1c443c986bb10a2 0x15f445089e70412 0x1c41ab867110da)) (q (w 0x142c021880710c6 0x29c60580cb0f82 0x2aaa0a7c1cf01a6 0x228435d8a1d026a) (w 0x32c3e08043100e 0x53c06980a71816 0x19cc40e4209839e 0x20e410489e701fe))) (q (q (w 0x302c3e080cb029e 0x73c0698807014e 0x32e7258f36814f 0x1e6442d84b51d5d) (w 0x19cc43684850cee 0x1aa437980cb103a 0x287400a87f10286 0x21a4428844d1c12)) (q (w 0x117c22a88d10d76 0x279c4ed846108b6 0x102439887a11142 0x7240e78863108e) (w 0x10c069880700e2 0x2b8c43640cb814e 0xb1443b8dc6829f 0x8347098bb88413))))) (q (q (q (q (w 0x21c42f989950462 0x3b0479881591d02 0xdc21dbc1cf100e 0x7ac76082eb072e) (w 0x201c14b82bd0582 0x21421b8cc0b01a6 0x824434845d076e 0x218c0388731089e)) (q (w 0x10c053884701a6 0x32c3e083711816 0x1e6425489b88413 0x50c354852b0de6) (w 0x1aec22681a9002a 0x246422b845111a2 0x1c439887a11142 0x211c20480d3100e))) (q (q (w 0x2ec0218863014e 0x82406587c11816 0x1c6c2434371839e 0x1e6426a883907ae) (w 0x1e84468844d002a 0xfaa1dbc1cf0812 0x185c2998871073e 0xedc213846b0de6)) (q (w 0x1aa435987370e4a 0x540a187f10002 0x11340d48b4507c6 0x228448c88d10d76) (w 0x211c20487310f42 0x214405d87c110c6 0x302c1048371039e 0x1c405380cb0f82)))) (q (q (q (w 0x10e06988070086 0x36e2053cdf31d7d 0x2d34065cd331c1e 0x26ec3c98a4681a7) (w 0x8260e7857d0e0a 0xdc640381bf0fb9 0x1f621dbc1cf1ba5 0x1c3c3fb43d781e6)) (q (w 0x73c61244279012 0x11ae07886a48867 0x17ea242c1cf19a5 0x7143d344cb84da) (w 0x7243e345258f56 0x6b2292c52503b6 0x293422441ad827e 0xb741a18ab28a67))) (q (q (w 0x23c4f5457d842e 0x15fe0e78f12811f 0x21b224ec49d10d9 0x199443642ed85da) (w 0x169e2d3886c8bf7 0x21b2332c6370cd5 0x18dc2d6466b915e 0x192e325886c8b5b)) (q (w 0x21b232ac65510d9 0x1944436464f8c9e 0xee60e783b88ca3 0xbda1d9c1cf0765) (w 0x18dc25342f78c6e 0x16360e7858c894f 0x21b22c4c1cf0b11 0x18dc25244998932)))))) (q (q (q (q (q (w 0x1286250886c894b 0x188a329c65310d9 0x73c3424623839e 0x18860e786208cdf) (w 0x162a338c1cf0d01 0x73c341458b839e 0x19ee31b867a8ce7 0x21b2323c64710d9)) (q (w 0xbcc43642f185e2 0xed60e783b485e7 0x2462312c1cf0c49 0x73c440467f839e) (w 0x1a0e31b896c8d03 0x255a2d5c6370b55 0x73c45246858c6e 0x1a6e509886c8d17))) (q (q (w 0x21b2366c1cf0e41 0x18dc53145778aee 0x1b960e787548dc3 0x1e62379c1cf0f41) (w 0x73c4454721839e 0x15462a8886c8e4b 0x2ab239bc1cf0efd 0x18dc54d474b8c6e)) (q (w 0x1dfe31b8a9c8eab 0x29aa3c8c1cf1595 0x18dc55447998c6e 0x1e860e78b108f3f) (w 0x238a3d5cabf10d9 0x18dc5af47dd839e 0x19a631b866890f3 0x224a43dc6371779)))) (q (q (q (w 0x2ce44364881839e 0x224e0e78a7e9117 0x2822450c1cf172d 0x18dc56948a5839e) (w 0x238e31b8bbe915f 0x1932474c63715d1 0x73c382464d8c6e 0x23b60e78d008e0b)) (q (w 0x346247dc1cf12dd 0x73c5ba4919839e 0x255e0e78d92929b 0x23aa48ec1cf1239) (w 0x73c5cc48eb839e 0x25be0e78d9c92db 0x358a3cbc1cf0f2d 0x73c2b749b9839e))) (q (q (w 0x27460e78b028adf 0x30e24f2c1cf1a2d 0x18dc66149e78c6e 0x7760e781dc93d7) (w 0x27c20e9c1cf03a5 0x18dc53e49f18c6e 0x284e0e78d729413 0x1fba042c1cf0109)) (q (w 0x73c6ca47ef8c6e 0x155631b8554943f 0x1cb204ec1cf0139 0x73c374472d839e) (w 0x29160e78ce68dd3 0x2a2a523cd3b10d9 0x73c4dd4a4d8c6e 0x297e6ae886c9377))))) (q (q (q (q (w 0x38ba397c6370e5d 0x73c0094a63839e 0x29ae0e78e5e8027 0x9624d2c9a510d9) (w 0x18dc25c42598c6e 0x29f631b8e688973 0x38f253fc6371585 0x73c4fe4a8b839e)) (q (w 0x2a6e31b8b4a93fb 0x13d254ec1cf1d59 0x73c76344f5839e 0x2aae0e78afe9553) (w 0x361a3c7c1cf0f1d 0x73c1e44aad839e 0xf360e783cc8793 0x265255fc1cf1cf9))) (q (q (w 0x73c65e4995839e 0x2b2e31b8e8a9587 0x2a32503c1cf140d 0x73c3ac4a8d8c6e) (w 0x2b4e0e78ee28eb3 0x187a571c1cf1c89 0x73c41d461f839e 0x2b9e0e78bc09077)) (q (w 0x1302547c637151d 0x18dc28144c18c6e 0x2ba60e78dfa8a07 0x21b24adc1cf12b5) (w 0x73c6fe46498c92 0xe260e7838895f7 0x2e1a57fc63717a1 0x18dc7934b038c6e)))) (q (q (q (w 0x2c960e78e229623 0x32ea41bc1cf106d 0x73c4474b39839e 0x18b6316886c911f) (w 0x3c1255dcabb10d9 0x73c22c4b3d839e 0x2d160e78e9488b3 0x28d2521c1cf1485)) (q (w 0x73c7274a35839e 0x2d7e0e78d6e9697 0xcea5bac1cf1e0d 0x18dc402433b839e) (w 0x21860e78860900b 0x24022b2c56510d9 0x73c03c4901839e 0x2e1e0e78f1c80f3))) (q (q (w 0x379a4c5c1cf1315 0x73c3d64b8b839e 0x1c6e0e7871a8f5b 0x2ffa5cbc1cf1d85) (w 0x73c63a4b99839e 0x18dc0e78640977b 0x22460e788908c83 0x3ca25dfcccd10d9)) (q (w 0x73c2484bc1839e 0x102e0e7840a8923 0x39fa5e1c6371bdd 0x73c4814bcf8c6e) (w 0x296e0e78a5a9207 0x29b2240c1cf0901 0x73c4ed4a6d8c6e 0x122e0e7848a93b7))))))) (q (q (q (q (q (q (w 0xb625e8c1cf1a8d 0x73c2ff42d9839e 0x14360e7850c8bff 0x2e520e7c1cf1475) (w 0x2bdc43646378c6e 0x1724133889c90db 0xfb4371876903c6 0x23845e08625085a)) (q (w 0x3a92216c2ad0d72 0x102475e45c98d6e 0x228e45188508ed3 0xdda490c1e51241) (w 0x2d52445c88b15e2 0x14ec5b94a3b96c6 0x2dce5b388f495ef 0x2d9e4ba8b670011))) (q (q (w 0x20725cac3471485 0x25c4b34bf78cf2 0x2dcc5b385fd11f2 0xe2c47683648bfb) (w 0x3a4a1c5c13b0a76 0x23b6001809704a6 0x3afa47cc5c9065d 0xb7434549679aee)) (q (w 0x1a443058c5296cf 0x167c67a460b8d26 0x293c2ef4b738de6 0x293e379876f132a) (w 0x20625fec6ed1d11 0x1abc3884bff932a 0x20a44408826984b 0x30a4184895a9873)))) (q (q (q (w 0x30a674486bd05ae 0x18863118df10c41 0x20a44138dd5101d 0x314e52b80089883) (w 0x2d2a62ec7851a19 0x315c7544b4b85ba 0x139443d848698af 0x141e2af850698d7)) (q (w 0x147e28f84b70ea9 0x31a63ac0991019 0x2d0a063c3c50876 0x13e42618b850152) (w 0x6d40d980c70786 0x55c2a789a70b2e 0x31e74e8aea8153 0x22261c9bf0bd1))) (q (q (w 0xeca4dfc8db1b82 0x131c4c24b43984a 0x62c68744c78786 0xc4c1a9498581c2) (w 0x1ac0568e52984b 0x4aa056c03b161e 0x261603589cf130a 0x313260ecc1d1019)) (q (w 0x269c66c4c9582ae 0x329e1c18a429933 0x1a4a65dc487087d 0x10e61cf8ed90872) (w 0x36421ddc3bb06c1 0x1f047468a971372 0x1abc73c87110fe2 0x201a65ec5811dfa))))) (q (q (q (q (w 0x3a5c4168be900f2 0x3bf440687f10f82 0xb1c15f8dd104ee 0x15640f281e9054a) (w 0x1d8c3794be98a9a 0x18345f48a6e9987 0x39d47624be991de 0x1a4c666c277198f)) (q (w 0x2b325f4c60d17d2 0x36c41b04acd88ee 0x3a2435e882d05ba 0xdec2d58b510fde) (w 0x334e5f488af073a 0x279435e8f3d06c1 0xe8c1ce837b1d12 0x20b45f482dd115e))) (q (q (w 0x339e5f488af073a 0x18bc67385bb0bd5 0x22bc13b827319a6 0x20b22f5c60d17d2) (w 0x4b4073868b05ba 0x79419081e906a6 0x2bae57588468c5f 0xf5c65786fb0e82)) (q (w 0x20e43178859187e 0x2b661d18ad88c5f 0x18be39d85eb0c5d 0x18344578ad90dc1) (w 0x18c256cc5eb0782 0x30bc77e8471058e 0x18340f48665078a 0x2fa61fb87f08ccb)))) (q (q (q (w 0x2b6433284c9185e 0x132639d860d0c5e 0x22ba317c3a3115d 0xf141fd863504ee) (w 0x183443a84bf0a0e 0x7a42648685159e 0x7a41ce88e287f7 0xfee30683fb097f)) (q (w 0xfec3df82c7198d 0x13242b18be88993 0xfec666860d0d26 0x12f47808db687f7) (w 0x43427d812d0262 0x11c423b87c50e8a 0x183477e8b4d1682 0x7940f483530746))) (q (q (w 0x121a238c3211e3e 0xfee1fd8471115e 0x214460982c70d7d 0xfec306893f1c22) (w 0xfec1d18be887f7 0x1f840ec882487f7 0x20b44b0885a88e3 0x121c2e18c348993)) (q (w 0x25841ca4507959a 0x247415589b90686 0x1d842838aad0f82 0x3a2475287170dda) (w 0x2034431885b1afa 0xfec12f867d16a2 0x1834317856502fa 0x18bc73a43958746)))))) (q (q (q (q (q (w 0x1cb43e04395872a 0xafc201880d10a2 0xe5457a84f7058e 0x1a4c2b1852907f6) (w 0x1fc21cac60d0746 0x3432317c8a51146 0x1ad43c2876b19ca 0x19961a183450dae)) (q (w 0x7960f282471c0d 0x214235fc37b1485 0x1a342ad8529114a 0x18fc7248659078a) (w 0x3a943c1859d0b5a 0x252c79e472d889e 0x25ac1b08a6f0e5a 0xdec13b827316ba))) (q (q (w 0x18341ab82dd115e 0x3a2435e839507f6 0x1cb609d884684e7 0x183425f82731059) (w 0x12fe39687f084e7 0x20e2396c273198d 0x14da43ac487197a 0x1cb639682a507f6)) (q (w 0x216c2838a130f81 0x20341fd8ea50ec2 0x266c46f897116a2 0xdec349868f098a) (w 0xfee139860d0e5a 0x266c1fd88c3127d 0x1a4c34784c511be 0xfee306872d06f6)))) (q (q (q (w 0x107c294825f10e9 0x18c41638851054a 0x1a3c2628569086e 0xe5434985eb07f6) (w 0x9cc306872d06f6 0xd1415483b284bf 0xb7c1b9892d06f6 0x9ce11882d105aa)) (q (w 0xd0c1a2848f1259 0x20b4139832b0c86 0x2ccc2dc823b07a6 0x1bf438b859f03ee) (w 0x3a943c187611d12 0x216c139c6f30ede 0x7f419542c790c6 0x49c06341fd865a))) (q (q (w 0x31fa093ccaf1e42 0x1724093439583be 0x2a9a093c83907ae 0x137428a8513028e) (w 0x122473387410e92 0x13bc27884eb107a 0x14a42ac88390fb2 0x3a741ca41478ac6)) (q (w 0x158c2ac87d9028e 0x20f43c88d24828f 0x20740a3812503be 0x20e43ec8859024e) (w 0x3b7a092c5630ab2 0x4962b181251b42 0x314a093c57f1b85 0xd1c16e812717ca))))) (q (q (q (q (w 0x24ec6d0885917ee 0x158c0928edf0fb2 0x7543f8412597d2 0xf477b41278f82) (w 0x8c45a3832a828f 0x1adc4b58aa9075a 0xb7475c88d51d4a 0xf4e0638846872b)) (q (w 0xdfc69443fb81e6 0x10de04c8f10883f 0x22262cee10f6d 0x27dc42844dd9946) (w 0x2cfc14c8aa289d7 0x1e2c423429982c6 0x2f14084816489e3 0x141e21b800882cb))) (q (q (w 0x6d40b1816706da 0x181c14c85068a2b 0x22283c2511136 0xa665fa820b0532) (w 0x27222b4cbc518a9 0x2074345884705a2 0x35dc61f80c7818e 0xa8c12788390ad2)) (q (w 0x170431582748ad3 0xb444e48ecf078e 0x31c273881d0d16 0x20e4752873d1aee) (w 0x141c2d6856902ca 0x211a063c2a103ce 0x39c06341658812 0x22063c299036e)))) (q (q (q (w 0x93c0db8b8d0056 0x80c62489650b82 0x141c2d680c703d6 0x2802015c0430a2a) (w 0x3c5440540c78a76 0xa662fe880c8407 0x30aa283c5f316e5 0xb4455045158a9e)) (q (w 0x11a415c86228a77 0x15a65c5882a88d3 0x14e029805d0325 0x2d3202ecd091ccd) (w 0x129c243405380a6 0x1f641fd881c8327 0xf0c209875487f7 0x64606f81908787))) (q (q (w 0x174a209c2310f2d 0x28cc24945c19242 0x3a6c02e84a9018a 0x39dc0228087079e) (w 0x14cc22544938cfe 0x2af42be8ac08a67 0xdec57a45c98706 0x30b4226460d854a)) (q (w 0x153432985208c57 0x15341fa8c208e5b 0xe0471243f58782 0xee468181aa8eab) (w 0x223c5c7170da6 0x81c67484d102da 0x165c725847c89a3 0x158c4d38e810872)))))))) (q (q (q (q (q (q (q (w 0x21d634385908873 0x228e04081430351 0x18c2490c39719d5 0x14940d449658e8a) (w 0x3afa519c0710126 0xdca551c2b90392 0x153c2cd45718ae2 0x2b36228858a954f)) (q (w 0xbda567c119035d 0x147434943118622 0x2cfe36a852495b3 0x2d1e76f8b419a66) (w 0xcc4662804505cd 0x1b4c37e871915ba 0xab41548a6885cf 0x26dc4c64a6984da))) (q (q (w 0x214c36a87c2936f 0x20244ec81c70386 0x71e0ed891c8387 0x2476357871117bd) (w 0x2766744808b0025 0x1bcc4708cbf0521 0x1fc25e2c2ad16bb 0x346c719882d1662)) (q (w 0x2f7e6bb8e8110e2 0x11744f084af0859 0xd145ef88511aea 0x1c403e87c1103a) (w 0xc0c4ec8807178a 0x1d4c3798b8b055a 0x247435787111cce 0x22404186a8885b)))) (q (q (q (w 0xedc0258d0693b3 0x10b62168868978b 0x1b82055c0ab14c1 0x117c2624bdf94f2) (w 0x1632262c83b15d2 0x341c295458d89de 0x39e435d84571146 0x17fa41dce671d4e)) (q (w 0x2ba62c1852b07ca 0x1ccc5cc850f1421 0x2ac3014be59cce 0x1c409a86048c07) (w 0x2fca5facadd0e32 0x2da2615c1eb191a 0x8ac0964b69985a 0x8ae06d84ff16d6))) (q (q (w 0x110e5c784431d4d 0x22aa5c7c0ff0cfd 0x30b642f8bfd97fa 0x23844988d4f1299) (w 0x71437b494d8de6 0x2612077c34701de 0x126c1e240ad815a 0xf0e55885210786)) (q (w 0x217a4c2c6770109 0x1ccc2994c2f9e32 0xfcc27245339cce 0xfce27f88cd1b6e) (w 0x14ca0e3c347038d 0x157c2cb4533889e 0x36d447c455f989e 0x2642466c81b101a))))) (q (q (q (q (w 0x23d459348f9833a 0x64e0c984a29323 0x281a251cbd716f1 0x17f401541c18382) (w 0xd761ae828e8057 0x1c5c37681a9152e 0x17f67338e890d76 0x36e2503c47f00b9)) (q (w 0x1e5a593c8ad19b6 0xae43e04b79826e 0x12742904c358a6e 0x313e27f89a09893) (w 0x314e40481cd10a5 0x314c0e18c4f0fb5 0x7344f68852989f 0x1f6c27d88091a6a))) (q (q (w 0x139262acc4f0386 0xfe41f78b6b094e 0x38342a78b0f0aba 0x72c3f988530b2a) (w 0x13ec62a87c3037a 0x121c62781c30fb6 0x99c5d641bd9012 0x70e2048b330bba)) (q (w 0xa3a0e5c93d1019 0x36ba133c2ab00fa 0x330c630455d97ca 0x2eb60098e88927b) (w 0x29dc5f2ca751d19 0x19fa627c0f909a6 0x54c48244438886 0x9843784c5582ce)))) (q (q (q (w 0x1c4479883b88de3 0x33dc4064c618d5e 0x318663082a5055a 0x1fe2213cdf3084d) (w 0x24c5974805900a 0xc4a98bfa98ff 0x1fdc65b87fa9947 0x391c2b18be9133e)) (q (w 0x3a2435e86d305a2 0x158c4cf80a6996f 0xc5c1a786910a4a 0x32dc19f83410626) (w 0x66218bce890da6 0x109c292899f0ac2 0xd04189834f062a 0x209c70b88688333))) (q (q (w 0x1b4c62d8aa1100e 0x1f0473387331d12 0x14946d58db88627 0xcfc1688313062b) (w 0xc5c45a82810332 0x24c00d807103d6 0x20e42d5809902f6 0x2f3412482310cf2)) (q (w 0x1b4c35787110006 0x8c10386771d12 0x3c43d3417b9946 0x3afc05382b90cfe) (w 0xd041a88525086a 0x1b4c0bd81e705f2 0x26404980711d12 0x8c10386791072)))))) (q (q (q (q (q (w 0x3b92053cca3000a 0x2af441188271042 0x1c44369874119aa 0x20e43578e891cce) (w 0xd041a8852502f7 0x66633c81e705f2 0xd04416853b067d 0x267c403417b82f6)) (q (w 0x19e462d817b1c96 0x7ac18a8e890da6 0x92405386030332 0xc2d58bcd0462) (w 0x6c0388207000a 0x328c33b80990126 0x1a92053c5b10046 0x5ee3d888691042))) (q (q (w 0x1f0c435846b0fb5 0x87c118817b1542 0x6661a0883906aa 0x290a140cca90539) (w 0x664519817b06b6 0x1b4c0f583510a4a 0x1abc38884271d12 0x66604c80930682)) (q (w 0x14940bd8abd0f85 0x6645d3834f1546 0x92430a85e90806 0x1c410384270502) (w 0x1c4441c80990126 0xd0473387330d5e 0x7ac1a88e0a82f7 0x5ec5eb854d04f6)))) (q (q (q (w 0x19e42d589f10126 0x5ee2d88677014e 0x307a0ccca550949 0x66e04c80050336) (w 0x241429b83611a25 0x2e9c0cd854f1b72 0x185411885e90806 0xc3c4d78c7d00da)) (q (w 0xbe41688bc303d2 0xc0bd8579067e 0x29c2d589f100e2 0x1ccc74486bd1072) (w 0x66433b80991cce 0x16c401182070cf2 0x2c0a036c0050126 0x3c409a87d30eca))) (q (q (w 0x3a24369867f0352 0x14944038e670e66 0x6a20bdc0051c96 0x11345dd83cf122e) (w 0x5c458184030337 0x1b4c399817b1b72 0x20e40028e891cce 0x19dc33c806d014e)) (q (w 0x1c404980990b62 0x3b742b881ea80db 0x5ee1038ddd1162 0x7ac0b989510c1d) (w 0x5ec16785b1043e 0x94414e80930046 0x279a10fc20700da 0x183c0cc854d15ca))))) (q (q (q (q (w 0x19dc19f85ab0cf2 0xa740bd82cf043e 0x29c03682510b62 0x81c00280230126) (w 0xbe411281ea80db 0x318443440a78542 0xb3c63c8341069e 0x140018bd5014e)) (q (w 0x1e6a0bdc2070542 0x26bc438882d1e62 0x16c45e1830d1c1e 0x31e4152817b067e) (w 0xc5ea80a7059e 0x1b415080051136 0xbc4d1417b840e 0x22d41df83db005a))) (q (q (w 0x2f5405382cf0333 0x19dc15080050006 0x1b444d867912a6 0x201a10fc17b040e) (w 0x3b3c24488210e9e 0x1d043a483c7108e 0x237c0198e67005a 0x87c7408e470a52)) (q (w 0xcfc33c85b11072 0x29c1678c7903ce 0xa84002800317aa 0x81c036889b02f6) (w 0x9ec0928ebe8067 0x254c2d881990682 0x19dc019834f0cf2 0xa8415282cf02f6)))) (q (q (q (w 0x226c0018bd5014e 0xce002820700da 0x373c1fe83f10059 0x16ac314817b8b32) (w 0x16c433c82a10cee 0x666103806d0066 0x6dc6dc89050a6d 0x31fc15281991c96)) (q (w 0x81c019889b0542 0x2f5405380ab00da 0x16c433b85ab0006 0x1b444d80050066) (w 0x153453040ab840e 0x179454989868333 0x10210fc5910a3e 0x11cc1ed802d112e))) (q (q (w 0x31fc0f382a3043e 0x29c05586790cee 0x226c002800317aa 0xcc2d8820700da) (w 0xcfc1878ed48083 0x5ec103834f139e 0x1dfc0208eab0f1a 0xcc2d886790156)) (q (w 0x226c5ea8005014e 0xce103806d0006 0x1f6c0d3834b0921 0x20b43cd837f1012) (w 0x1c4436985371d7e 0x10600586af1d12 0x102053c4e71bb1 0x45c07382a1054a))))))) (q (q (q (q (q (q (w 0x1b444d8033021e 0x31343e74041840e 0xe0c3cb8135028a 0x201c0e287cb0fb6) (w 0xa8c11880411a66 0x226c019810f022e 0x3baa020c20700da 0x35e44d381eb0742)) (q (w 0x14940928d330c32 0x211c1ad83668157 0x287c73b865918ce 0x20b440386910d26) (w 0x8c42b1853706f6 0x1d0454c8804824b 0x5ee7448e670da6 0x69e34886830a42))) (q (q (w 0x69c10fc37b0a6d 0x4947998677000a 0x1040018bd50156 0x39c08b811d021e) (w 0xcc15182a1054a 0x69e103806d1136 0x19dc0d3854d02f5 0xc5ea80ab024a)) (q (w 0x45c08e810f0082 0xa84152803301ce 0x81c036889b0546 0x12c1b140338b62) (w 0x33fc3eb404186c2 0x29940e681c5109e 0x39da036c8031e4a 0x3c2a055c705064a)))) (q (q (q (w 0x1e0c332410f8322 0x3afc2cf837f0ec6 0x1e6c29b86f31d4a 0x734401411d90be) (w 0x5ee0e687f6824b 0x2d405b80650011 0x22b46058e351bc2 0x160445687450b02)) (q (w 0x32bc1d68360816f 0x3a9474486b70d7a 0x14a4535419185ba 0x92607f8e76834f) (w 0x2702140c2d916e5 0x6b437284ed09d2 0x1aec1e787910912 0xa8673387490e82))) (q (q (w 0xa8e1c98a5b0a6d 0x18aa16cc1ed1101 0x94c6c442f9879e 0xc4e735881a84a7) (w 0xc0c18ac3ed1c75 0x1d4454b83b91a16 0x28e429b43178e22 0x2cec73c88a50ae6)) (q (w 0xe842b3860a864b 0x188c13783168697 0xc241da434f8c4a 0x14aa184c6610692) (w 0x441f283518d52 0x4fc28784470892 0xbc78d413f9146 0xb1405b43558222))))) (q (q (q (q (w 0xd9e4ce8008816f 0xf1e3758cd1136d 0xf6e11982391255 0x24a21f6ca8f090d) (w 0xd8c3cb82330472 0xcba1b1ce890d7a 0x341c57143f19712 0x7bc0fa86ad19f6)) (q (w 0xa3c14882390466 0x2f4a1fece890dda 0x78a213c5010222 0x2ff4412443599be) (w 0x13fc0c4446b909a 0x129e6b284a68313 0x624287c0910f7d 0x62608c81b30036))) (q (q (w 0x62478d84ff0a1d 0x4640db801b0232 0x165443d81b28313 0x130a28fc11909ca) (w 0x263427e8adf087a 0x8c47248596887b 0x10f45528981051e 0x26340388e890dda)) (q (w 0x19e44fe443d9276 0x2a1404c880d00e2 0x4643c68aa51302 0x10f474486ed09fa) (w 0x9c28f8099101a 0x19d40c480911276 0x1eec13987b88987 0x19e40ed881d0f6a)))) (q (q (q (w 0x1f6428f843d0986 0x264013893b101a 0x6dc33a81890122 0x8b204cc4870232) (w 0x1a41e281eb07b2 0x19e41a9406980d6 0xd5409880b9044a 0x22b20c4c111005e)) (q (w 0x62604c81890b32 0x624116c5991dbd 0x26411641898132 0x2c3c0c58426845b) (w 0x384034418b8b36 0xbc1aa81310256 0x8b4088818b115a 0x2d32034c0990312))) (q (q (w 0x1a604c80690b32 0x20920c4ce391095 0x23ac40e417b82f6 0x203433a86790312) (w 0x2e40388093054a 0x22b4017806b0162 0x26427f84fb169a 0x1a604c8b4700d2)) (q (w 0x36e427f8b0f0b29 0xfe404c8525115a 0x1b54699406980d2 0x264034802f1dbe) (w 0x1ae04c8b4080d3 0x153c5878193193d 0x4ac00280e10b2a 0x1a403584ff0222)))))) (q (q (q (q (q (w 0x62c07285948317 0x44427f8f1b0256 0x371c034800500d6 0x19d40c440698132) (w 0x26624f8b1e80d7 0x1a404c8c170011 0xff44064099969a 0x2d9c04783070762)) (q (w 0x6840cf82310ce6 0x1abc3828aa10f26 0x2d343fe838305ba 0x1aa072c8ad02f6) (w 0x1c4152806b91d6 0x2dc05880b9101a 0x1a400480650e8a 0x22b476f803b169a))) (q (q (w 0x1c43368060816f 0x2d3403282ad00d6 0xdec0874061915a 0x23c118805106c2) (w 0x2dc0928061101a 0xb740728e890d7a 0x1a4004806502f6 0x22b476f803b169a)) (q (w 0x2ac42a9852917ee 0x240af8099090e 0x3062028cb4d00d2 0x41c06d8ab109f6) (w 0x2642ab805100c3 0x1464568b4d1dbe 0x127c0ad81470379 0x1ae5a68edf020e)))) (q (q (q (w 0x240af8b7d18a5 0x2d34034805100d6 0x894271813080a3 0xf140f5803b015e) (w 0x37c070819709f6 0x57c02c841514a2 0x242ac806500a6 0x3b7c034806b18a6)) (q (w 0x14e02888ad169a 0x1d14152866300d9 0xec05880af089e 0x10546d487cd078a) (w 0x3b7c032841700b2 0x182032c8ad169a 0xc3413e40618aae 0x127c06c8061032a))) (q (q (w 0x1a4032800901b6 0x19f44568b4d1dbe 0x2d3402880530df2 0x13fc743405180d2) (w 0x32c0288b3f00a2 0x2a42ca405180a2 0x303c60340538a9e 0x1f642ca85990a92)) (q (w 0x152c17a848280c3 0x46c029806109f2 0x1a447f81b3021a 0x1860868d5480a7) (w 0x14447e80690011 0x1846ff893a80cb 0x186028805300ca 0x3bf40868e3f0361))))) (q (q (q (q (w 0x23f403480610f8a 0x14447f805100a6 0x2cdc163405180d2 0x203460286750b56) (w 0x14409a8aa90462 0x43463c847117ee 0x14e24387c51dfa 0x2fda030c90513c9)) (q (w 0x1f9c1c0848713ca 0x6cc238813500a6 0x6da029c7c5021a 0x43477e8053011a) (w 0x1962c380538f8a 0x22035c0691d51 0xfa047cdb7092e 0xfe05880b5044e))) (q (q (w 0x1aa04cc0690a59 0x14c032893b021a 0xa94318898080a7 0x1ae0ed87b080cb) (w 0x23243ec81db0f81 0xfca04cc09902a6 0x1540bc80d50192 0x120c08688c70366)) (q (w 0x14c02880690132 0x11d40478c0e8133 0x13fc2cc84ff00d2 0x32240e887f0811f) (w 0x23c3ec85990b2e 0x45424b8e50811f 0x11d40348c0f0012 0x14c047846f131a)))) (q (q (q (w 0x19d45f1408f8132 0x19e40468c7919e2 0x1fb41568b428153 0x11e440e81d1068e) (w 0x19e467c89050fb2 0x2034237898d0dd6 0x14c04c808f0152 0x2a44cc8db68153)) (q (w 0x11bc23a8c0f131a 0x2a604c805300d2 0x13f44c68067007d 0x2340348d810b32) (w 0x14c04c808f0152 0x14e69a8808807f 0x19e01f86d506e1 0x3112047c2d310e1))) (q (q (w 0x1a40838b6b0456 0x268423e409989fe 0x129c27240a989fe 0x2a41f783f9090e) (w 0xeb45b340a989fe 0x39c24380af93ca 0x7243d881450152 0x26472580511cc6)) (q (w 0xfc03385251b72 0x371c5fb803f100e 0xfc5a34051807e 0x19c0288d8080cf) (w 0x203201fc03f1b8e 0xb14406405185ca 0x2a61ef8c6a80cf 0x1a433a84010b2a))))))))) (q (q (q (q (q (q (q (q (w 0x3c6c096803b007e 0x1a4004810701ba 0x303a01dcdc709fe 0xd4c0048107098e) (w 0x1a433c85950b32 0xee01d8dc709fe 0x240838dbd181d 0xe403485950b32)) (q (w 0xe66e384ff0076 0x36e400480990b31 0x371c03484ff0072 0x203201ccdc71682) (w 0x21e437682311bea 0x1b5433c8e89151e 0x121c1b8815d1c96 0x1c6e3803f168e))) (q (q (w 0x72440340398072 0x25d4004403b8f82 0x1a6034803f0072 0x6cc02b811b07d9) (w 0x25d40348167036a 0x1e1a01cc03f0072 0x82458484570962 0x14bc34f871f14b2)) (q (w 0x3ae43ca896f0706 0x2eb201fc6af0e22 0xc8c1b04069855a 0x276435688450466) (w 0xd141a183ad1516 0x1faa04cc6ed0762 0x243443781d9030a 0x1042058c5810f9a)))) (q (q (q (w 0x2c1a05bc0010e52 0x4444040b9810e 0x13455f400f801e 0x134c53b40d58096) (w 0xafc40640d981ee 0x37e123880c81bb 0x25ea070c9631019 0x390440640e58b3a)) (q (w 0x436249883e820f 0x2b9a087c3831729 0x1e4440b41118b86 0xdfc54b41159026) (w 0x4ae249885a8237 0x20320a3cbf51019 0x3a6c66b41538c0a 0x201c1e4887082bf))) (q (q (w 0x1a2a0c2c84710c6 0x7b4197418b9aee 0x3cc39e8dd88327 0x1aa208ac1151d4a) (w 0x13417c4197881e 0x39ec65280810352 0x1cf44688a7508ae 0x39e475380fd0da6)) (q (w 0x3a6c7448ea50de6 0x221441e41bd879e 0x8961d5857c8413 0x2a5a113c73d15d5) (w 0x564490422b883e 0xf3c53a872a845b 0x108a123c9e108ba 0x832139c4e909da))))) (q (q (q (q (w 0x9f6004824f02de 0x32920f2c2bf03c9 0xf3c043805d14ea 0x1abc3a8886913c2) (w 0x1142768e670e66 0x215a163c67f1cee 0x2f944f042d38d46 0xb1c22e84d301b2)) (q (w 0x1ccc357875110d2 0x102450d40d99cce 0xb1e434884710c6 0x14ac07b80fd032d) (w 0x201c431848912ae 0x13b4416884710fe 0xc4c58841979072 0xb4a172ceb90f02))) (q (q (w 0x1ac458942f5837a 0x2004244824a861b 0x1fe448787fb1012 0x1abc38885c88497) (w 0x346c189ceb911aa 0x67c0d3859a86a7 0x1d04513805d09ce 0x355a0d3c4891cce)) (q (w 0x11743ac43558e32 0x21a442d886307db 0xf3c28643ef908e 0x21a442d845d1cf6) (w 0xb144b243f3908e 0x103e152853687fb 0x1aec40e8ac515b9 0x1f02208c8391cce)))) (q (q (q (w 0x10564168807136a 0x1f02211c411100d 0x399c35d88071c52 0x201c562844a884f) (w 0x109c753873309a6 0x1b6c0fe44279cce 0x10f63678adc83fb 0x25b2071c0e30b49)) (q (w 0x3bd4148446f81fe 0xec466244a78526 0x1f7c0e088128987 0x110428b41c1901e) (w 0x14c43f84441914a 0x6a442888470882 0x3ae473387470d76 0x131e47c819d169a))) (q (q (w 0x2b120e0c1c11029 0xb2a269c071165e 0x308c533866903ce 0xb2e30088af15ea) (w 0xe8c54b8edb03d5 0xe86165837b0742 0x39ca1d1c1451059 0x29ac49a44f9990a)) (q (w 0x180454884f90a52 0x13ee6838ae889f3 0x228c40e88631076 0x24d227ece670d76) (w 0xe8c27c850d86aa 0x399c35d8eb90e8e 0x1102263c4c70cee 0x399c35d81a909d6)))))) (q (q (q (q (q (w 0x1d1c26383a310a2 0x6746e388471d72 0x1aec454882c8747 0xe8c406808b1cce) (w 0x39d4423819d1b8e 0x39dc27e84408747 0x110673386bb0352 0x3cda263c5651af9)) (q (w 0x19dc40e8ac51d02 0x20b41d18a1f16be 0x21c41c1896a89f3 0x235433b84fd903a) (w 0x20b40a284f91d72 0x14a4273857489f3 0x165c2cc87470e82 0x2c9c23c8eb91cce))) (q (q (w 0x67427c80391072 0x1f3a1d1ce750746 0x67445b81c51c96 0xe8e1d1884689f3) (w 0x147e3978ae10e75 0x4b401780d10241 0x13e4443402f8266 0x341c3564121833a)) (q (w 0xdfc1be8047056e 0x1c947688b5f143e 0x207443482dd0e0a 0x20b41d1812d828a) (w 0x2ba099c8470cee 0x20e407f882d028a 0x19dc40e88470072 0xc5c31241338266)))) (q (q (q (w 0x4cc73a431788ba 0x3cc467f87c08267 0x11442a0858a8747 0x13ce2798b7488a3) (w 0x13e622883490d6a 0x2d22295c2d70da2 0x2e0c1e28d110976 0x2e62296c55515ea)) (q (w 0x21443e081eb1b5a 0x13d43ba8a608a77 0xafc3e08ac503d6 0x251c152882d1522) (w 0xafe09985550c02 0xafc4068b930bf9 0x15543008947054a 0xafe4168133033a))) (q (q (w 0x1144361826500c5 0x1d4c6838361014a 0x1c540a087030d8a 0x105472c87110e26) (w 0x117c27a83831582 0x1f04562887105ba 0x1d2031c19d103a 0x1ab435d80a59a0e)) (q (w 0xac411283430e12 0x2eac1214265856a 0x1bdc45c80fb0487 0x10540a0813d04ca) (w 0x2b1443882dd0562 0x9960ce881d0f82 0x10560ce86750845 0x20b415f826500c5))))) (q (q (q (q (w 0x1f02031c5d70cee 0x2144031826580f2 0xafe54881ea80c7 0x20741db85eb101a) (w 0x298425d8521026a 0x34f447783c5129e 0xc4a211c5550c02 0x13d640e88710bae)) (q (w 0xc9c3768bc51089 0x25b47448a431542 0x21c416e838309ea 0x18c4168423103a) (w 0xc5a031c1330cee 0xdf452143278ef6 0x1af43c082251a52 0x3ae415682b3056e))) (q (q (w 0x21a416e8ed11d12 0x16bc33b8423903a 0x19f441680630bae 0x21a41a9887089eb) (w 0x175c33b8353903a 0x39d427a882d00c6 0x2c1c2288e8c80c7 0x1abc73b80870ea2)) (q (w 0x3b4a221c67f0886 0x3b4433f82b3056e 0x1c4408d832689eb 0x1a604580688237) (w 0x378a193c6010dc1 0x20e4132896d1c1e 0x21c456288d684cb 0x153c2a68b530fe2)))) (q (q (q (w 0x298415f454b8f1a 0x392c3f842bf8bd6 0x21c40778ec90fb2 0xb74406854b057e) (w 0x20b440e826501fe 0x4cc03186751072 0x19f41a940638cee 0x35a2077c82d0846)) (q (w 0x16bc077426585be 0x39d42eb867700c6 0x3be0e6885080c7 0x34c459342bf80c6) (w 0x34543e54353833a 0x152e2a78d148847 0x153c01d81c50845 0x18c09982bf0196))) (q (q (w 0x35dc5b34423833a 0x3fc01d84230a96 0x32c41c8677103a 0x4cc0318039033a) (w 0x1fc201dce75057e 0x399c35d881d1e06 0x19dc41686751072 0x21c407f844280c7)) (q (w 0x20e4416881d10a2 0x18c2ac86750cee 0x18e0ce8dc70266 0x20743f882dd0ea9) (w 0x3a2435e82bf905a 0x27c20a44238cee 0x85c1a182370576 0xe0c55e88fb1542))))))) (q (q (q (q (q (q (w 0x207443882dd1da2 0x1c444318617105a 0x105633b803b0d5e 0xa94319802f08f5) (w 0x14dc1a08d7703d6 0xd2c348837b1486 0xf0425e84b70976 0x155464289c30e96)) (q (w 0x19dc2118675082a 0x18c01d8133033a 0x13d407f8936805f 0x16bc416881d10d2) (w 0x39d4077802f0cee 0xe040558a9c805f 0x18e3578711026e 0x1a8433984290f0d))) (q (q (w 0x1abc3c98383114a 0x1e1c1c486b4882b 0x10a607d81aa8847 0x2e633f80b91ced) (w 0x2e407d80f50d65 0x1a603488688173 0x1e8c2608a2115f1 0x306c3c644c18a9a)) (q (w 0x152a1a9c3530a97 0xec01781330a9a 0x2ce479d882c8a97 0x20e425b859108f2) (w 0x155433a89c30e96 0xbc33b803b0266 0x18c721454b8a96 0x35dc3f88e311c1e)))) (q (q (q (w 0x399c52186bb105a 0x241433b802f0266 0x99473b454b8a96 0x5f45b3868b0cfe) (w 0x20747258d771e6e 0xbc099850b0a96 0x1304099417d8cee 0x2072132c03b005e)) (q (w 0x9942a5c869011e 0x39d433b803b02fa 0xbf405f8aaa82fb 0x85c09b875513ae) (w 0x241452185370fe2 0x3a2435e8e670d76 0x23e047886884cb 0xd4c33b84c10a95))) (q (q (w 0xec017817d0982 0x20f2017ce750266 0x2d8c73041339316 0xc5b0417d907a) (w 0xedc406817d013a 0x6740ba883910c6 0x1aec4cf807111f2 0x19e40178e670e92)) (q (w 0x21f442341758382 0x13c20e0ce670d76 0xd4217ec09d026a 0x2d7c513807f07c6) (w 0x3a9c73c8e670e82 0x1fc0de883e80ff 0x9ec19f407f901a 0x81c45881eb1c8e))))) (q (q (q (q (w 0xbf4001825d00fe 0x39e42948c8510c6 0x1d2435d819d032e 0x3dc07e80e71cce) (w 0x16ac30188390382 0x5f4426407f805e 0x20e403f8209032f 0x180c73387490cf2)) (q (w 0x110203fc02f0b56 0x1fc40988151b4a 0x399c3a48175105a 0x1fe01785ab0c06) (w 0xa941628db30a6d 0x1ccc0cd807118e2 0xbc0ce8e670d76 0x20e430085e90806))) (q (q (w 0xbc2d587ef0cf2 0x56c604800882eb 0x261c71b82c308f6 0x29841e084bb03d6) (w 0x5d42ac8327129e 0x18041298c150aaa 0x56e01785ab0fde 0x1e5a0bac38116f1)) (q (w 0x12ec1bd8e37026a 0x1564193894f0d26 0x20b40ad81750fbe 0x16ac300894b0462) (w 0x3a320adc07f005e 0x6f419d859f1112 0x1abc3a8885b0fe2 0x3dc04086b310c6)))) (q (q (q (w 0x3cec73b81a901fa 0x19e441c8e670d76 0x66e0178eb90eda 0x3a5c71882890b71) (w 0x244442587e7079e 0x1aec33c88390336 0x20b475287611cce 0x2c2a0cdc02f02b6)) (q (w 0x5435488631852 0x17f42918403144a 0x22c09a8141027a 0x399c399896d076e) (w 0x103a0dec9c308fe 0x1a4469c81c186f6 0x1d2c1e084bb0696 0x15644e18c850cf2))) (q (q (w 0x8240de880c8413 0x56c416819b0ab2 0x1fe40e807f0aaa 0x14740b8831b0749) (w 0x14b457a89470e8a 0x56e53686011a5e 0x56c16182c50a75 0x1fc12f89dd033a)) (q (w 0x17a430187ef04a6 0x56e01785ab0c02 0x253c0b8c659039d 0x8c4416815b0ab2) (w 0xbc2d5894b0c06 0xc8415f415b80fe 0x11020cdce890d7a 0x211c7338749028a)))))) (q (q (q (q (q (w 0x6f641688510642 0x1ad43718d8f1599 0x216a0e7c38d03c6 0x190c104c8630b3e) (w 0x1e0c4e1847f057f 0x15640cd42c59d4a 0x155441682dd058a 0xbc03f815b037a)) (q (w 0x4dc3ba852280ff 0xa846f5415b826a 0x21fc40e8b5f001a 0x1aec0ce884710b6) (w 0x211a0cdc02f1cce 0x1fc0cd8321025a 0x6a2096c82d10a2 0x1ab46838cfb0102))) (q (q (w 0xadc07d8a4306fa 0x3b4427a82250566 0x91c41c8679103a 0x21a4416885b00d2) (w 0x1ccc35d86af0ea2 0x3a2435e8e670e82 0x142c2eb88510337 0x6f6017807f025a)) (q (w 0x35d433c80d91071 0x91e03f802f10b6 0x2a042a380b90e99 0x27842578063047e) (w 0x21a46ba881d0b3e 0x1abc3a8885b10c6 0x1db433e8247105a 0xbc03f81bd1d72)))) (q (q (q (w 0x18e428812d0a16 0x211c4388145007d 0xfe0318851105a 0x19e40f68cad1071) (w 0x110c6f5407f867e 0x197455940b981ce 0x1d8403f82d10c7e 0x3a2435e8ea50f06)) (q (w 0x18e42658670825b 0x8c445841bd9566 0xbec16b81eb1542 0x305405c812d037a) (w 0x185c2eb85ab0506 0x216c74486bd0f26 0xd041c1875108a2 0x1abc3888abd042e))) (q (q (w 0x317c4ad40b98f36 0x1b4432e82d71612 0xedc153813509f2 0x1e6c10b80b9101a) (w 0x1d443888871157a 0x2e619086af0f26 0x2a844b68bc51615 0x1e6c16e83130686)) (q (w 0x1c44438881d157a 0x18c41680b90d5e 0x214401785d7007e 0x2e5c297819a807f) (w 0xbc416887110d2 0x214401f85d700c6 0x2e60318870807f 0x4b61c4852b0c7d))))) (q (q (q (q (w 0x66e11b85f90bbd 0x4b427c865d0da1 0xb5c0f8894c825b 0x2e1c47d8141027a) (w 0x4f6431880d1b62 0x3a943c183210259 0x1e6c1c18a43042e 0x1ab405282ba825b)) (q (w 0x207427e83430282 0x66c09e8283025a 0x1e4c35e876d042e 0x1e6c52186bb0ea6) (w 0x1abc2cf8e891d72 0x185c42d88631cce 0xfc41680b90706 0x14f2052c02f00c6))) (q (q (w 0x202c5e885f313be 0x1dec42d886310d2 0x2af410b86af0f26 0x1c4443883830f36) (w 0xbc41680a50d5e 0xfe428803f00c6 0x2b840ba858f0fe1 0x16ac4a5872f0462)) (q (w 0x177c69f8abe80c7 0x1ddc3c48d0d06b2 0x1e0c1be837f0d6a 0xf442340a59d4a) (w 0xb5c5558135028a 0x224c31f847f05c2 0x177a05ccea50f06 0x347a096c23704da)))) (q (q (q (w 0x4f43b58b511a46 0x2e4183812d0d6a 0x84c0528537054a 0x216c431859f0c2e) (w 0x21c40318ea50ec2 0x84449e4141905a 0x290c75f80a50432 0x1db40a0819b8b3e)) (q (w 0x185c03188631d72 0x20b4017885b007e 0x27ec311406390e2 0x1fc42b186930be2) (w 0x20b41bd83810756 0x1fc462688468283 0x26cc0dd8135028a 0x20747408deb0fb2))) (q (q (w 0x35ec15c82250f82 0x1dec41681410a6e 0x1af473386bb0d5e 0x1a420a0c5d71d12) (w 0x158c2c786d51932 0xdec3e087f11d02 0x5045218aa30f1e 0x5063578711105a)) (q (w 0x2afc00680490d61 0xd6c1ac8e770352 0x78c3c48d0d05c2 0x1aec1be837f0d6a) (w 0x12675287831cce 0x1d3c201815b108d 0x18ec25a8aab1396 0x1f64686830905c2)))))))) (q (q (q (q (q (q (q (w 0x1f0456d8e810f12 0x14dc05c82b9060e 0x1c4443882130092 0x1d8473387490d5e) (w 0x2e62cf8ea50f06 0x290c75f82b70091 0x504431859f0172 0x18c4348eb90eda)) (q (w 0xbc42d882d10e2 0x392c3e94049807e 0x1cc0d440638fd2 0x3b407484910d62) (w 0x78c35682bb00ea 0x1d627389ec80e7 0x11c00682e10485 0x38c43aa828704c2))) (q (q (w 0x399c35d817513ae 0xe9205cce890d7a 0x6646e5898f1d8a 0x98403940e987ea) (w 0x1aec0a28d9906ca 0xe0c74486bd1cce 0x1e8455e879b042e 0x1ca076c6af0e22)) (q (w 0x34c43e080790562 0x1e8407688470a9e 0x2e43f88e4b0fb2 0x20b43cd8abd042e) (w 0x1aec35787110c2e 0x175c01f80491cce 0x85c1a4807281db 0x1f64725826480e7)))) (q (q (q (w 0x4b409e828300e6 0x290c35d87110eda 0x399c357859f1d72 0x20b443183830f36) (w 0x19f401f802f10b6 0x1ce07686170092 0x3c424880870cfd 0x20b433c88391366)) (q (w 0x290c10b86af0e22 0x1c142948ee881db 0x36c16b8b09015a 0x3b43ec86d1020a) (w 0x20740198cf30012 0x175c05c83130fe2 0x1dc43e08d1b101a 0xa9435787930e22))) (q (q (w 0xacc1c18a43042e 0x2b6434882d0f36 0x1c8c2e2861f0b65 0x27cc5e88a810cb6) (w 0x218c2f9859f0406 0x1d8c3b78217015a 0x1e6c52186bb0d72 0x21a41c1869d1982)) (q (w 0x1cc01f885b105a 0x2aea01fc049005e 0x4fc4f040498ada 0x269c6e7407388ba) (w 0x158c74086d5181e 0x20b40a28846815b 0x207407f84928173 0x216c28585b101db))))) (q (q (q (q (w 0x1fc42ac8c491072 0x3c609b813510e2 0x20b2031c0631095 0xfc01780b901e2) (w 0x3c601f85b08173 0x22ea082ce811aed 0x2072072c60301ca 0x3c405c8e77041e)) (q (w 0xff440640b9807e 0x4f601f8486826f 0x2ae40e80ab1485 0x290c10b80f70de1) (w 0x1e6c73b87970e0a 0x2ac190813d1072 0x20b44238383028a 0x2032055c0b9007e))) (q (q (w 0x13405b40938126 0x3f4266844d0842 0x142c076885a816f 0xbc07884871072) (w 0x3bc01fc03f0156 0x216c77288468157 0x12bc0d185328173 0x3b940d68791034e)) (q (w 0x216c42383cf14d6 0x1d243a086bb1072 0x19ba076c0391cce 0xe8a078c51716e2) (w 0x2ac0ce83710392 0x3a04417403f807e 0x32a055c7b10f96 0x139c55340f7989a)))) (q (q (q (w 0x11fc24c84d9181e 0x20e409a819f0a42 0xee207ec54f0072 0x10a209ec345056e) (w 0x9c457a413f810e 0x5064a0894b04ae 0x51630089dd128d 0x167c0cd812d0cc9)) (q (w 0x5d6189886482b7 0x14da0cccaa110b9 0x68e357877b069e 0x1a320adc15b0239) (w 0x196423f8a2315a2 0x11aa0ddc63f0c86 0x256a101c8ab0162 0x269c23e420f8cb2))) (q (q (w 0x6841ae42138b2e 0x2c6058884c8343 0x148211bc47f074d 0x167c321847f1a86) (w 0x1e0c357875105ba 0x31a419842439d4a 0x91e75286b70cfe 0x24b212bc5070501)) (q (w 0xb7c16a825707aa 0x31041988c390b8e 0x20a4407882703ee 0x95e75287610d6e) (w 0x12c13086b10dcd 0x3ec0d286e911d6 0x134577404b81ea 0x208a026c0810352)))))) (q (q (q (q (q (w 0x20674e88271dca 0x6960808a531b91 0x2aa2132c5291149 0x52453d426d8472) (w 0xf3c39342719b92 0x13b4274845d13c2 0xade5d880088543 0xb160d980e715a5)) (q (w 0x1c0b484171605 0xb862758d5a85af 0xa8624382a11071 0x117439985d71232) (w 0xada17ece670ea6 0xe2c3f642b791da 0x278477f8ab910d6 0x1d4c3a48977114a))) (q (q (w 0x1e4c74486bd1cce 0x168432143078d5e 0x21c42a289d08613 0xb740dd431b8fe2) (w 0x28c08080188377 0x1c3426688eb01c6 0x37946fb87bd10c2 0x6637e81f710ce)) (q (w 0x3a2400c82af0f81 0x3a943b08e670e66 0x21c439b88468033 0x322449340a3905a) (w 0xdc28d42af954a 0x7fc40643278212 0x946128880c83ff 0x2032103c2071019)))) (q (q (q (w 0x804406420b8416 0xa7614e880c8403 0x96a161c2c31019 0x93c406425b8506) (w 0x25e04b880c849f 0x203204ac0951019 0xb044064297852e 0xaf615e880c8583)) (q (w 0x203214ac2951019 0x264c406433b92d2 0xd3e58d880c8697 0x20321a8c8791019) (w 0x2d4440643539762 0xd6e5dc880c86b3 0x20321aecc0d1019 0x2fec40643659496))) (q (q (w 0xe36465880c8713 0x20321d1cb211019 0x304440643a5992e 0xf5663c880c874f) (w 0x20321f1ccdd1019 0x1c1c40643f599c2 0x105e658880c87fb 0x2032210ccab1019)) (q (w 0xa0c51844299862 0x110e14187ee8883 0x2032235c8b11019 0xa0c0a0447b935a) (w 0x1246674880c8283 0x2032249cb2b1019 0x291c40644b59896 0x132e14188b28977))))) (q (q (q (q (w 0x2032278c28314bd 0xa0c56344f5963a 0x1476678880c8a37 0x203212cc28304b1) (w 0xc14406452b9646 0x128e251880c860b 0x2032297c2831119 0x2f5c40645339916)) (q (w 0x14f6742880c8a77 0x20321eec3dd1019 0xa0c4de45458b9e 0xb3614182cc8a8f) (w 0x20322a5cac31019 0x3b2c40645579ae2 0x159e779880c8ac3 0x20322b6ceed1019))) (q (q (w 0x195c40645719dba 0x15d6489880c8ae7 0x20322bcc2831679 0x3024406457d9a42) (w 0x166e63b880c8b03 0x20322d9c2830f59 0x2cbc406442b8856 0x173e5df880c8b93)) (q (w 0x20322efcc731019 0x3cd440645e98c1e 0x17ce621880c8bd7 0x2032106c20d1019) (w 0x18b440640438086 0x17f6578880c8bf3 0x20321cac3951019 0x137440641e583ca)))) (q (q (q (w 0x1816445880c89bb 0x2032305c8ed1019 0xac4064437886e 0x183e596880c8057) (w 0x203230ac78b1019 0xa0c46644d189a2 0x94e129880c8c33 0x203230fcc7f1019)) (q (w 0xcc4064625975e 0x9f613e880c8067 0x20321d0c2830741 0xa0c1654247848e) (w 0xade15b880c8507 0x2032165c4d31019 0xe441c44d38dbe 0x3a6c0848c328c53))) (q (q (w 0x6dc07380cd0012 0x18a42668071036a 0x22315ce670e66 0x12ca0ebc1d706a6) (w 0x4d4136462d8a62 0x39c07c81b30d62 0x6cc3d281b484db 0x30fc0e946338072)) (q (w 0x16746e485a683a7 0x18e601f88068b4f 0x3afc0f682a51ac1 0x18ee74486fd16ee) (w 0x18ec15c80950f81 0x171444c463b9d7e 0x14dc242862306fe 0x2294257863b044a))))))) (q (q (q (q (w 0x175c190842d1aea 0x21a4428845d10b6 0x3a2435e86af0ef6 0x3a3407c8a768caf) (w 0x211c1f980b9080a 0x286c1e7840316fe 0x1d0432b862917d2 0x117473387510e66)) (q (w 0x2144434885b0d5e 0xfce33e8639105a 0x4d429682970371 0x180c4168b651552) (w 0x252c30582310cf6 0xc842d583f30886 0x42446d43f38c72 0x161c28e81b7187e))) (q (q (w 0x10163f887c1012a 0x1714137c26f1131 0xae44508a35186a 0xbf42578405013e) (w 0x1abc6ba88a50ef6 0x21a4428845d0bae 0x216c31c83f30cfa 0x21a442d845d0c56)) (q (w 0x18e4190860b10a2 0xbf6190842c813f 0x1d8443380e30e19 0x20c7448ea50dfa) (w 0xbf43148d970112 0x216c65f845d055a 0x27c416885110d2 0x20e1f985d70642)))) (q (w 0x10ac1a98c571b75 0x111a04fc1df0fb2 0x117c75388a504e6 0x142c2a881370f82) (w 0x38e7338733079e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,218254266155014),(7,517972787932028935),(9,15975096566455256473614),(12,39881505184317505682533917999392809007),(16,4381532852081048213366829793575056),(21,69822365984778103064256558),(23,15503671327),(25,1058469619772219438),(26,824251650810216583),(28,1761313),(29,129208119935007),(30,1139534415481421978),(31,1523743),(32,1414163272303001611),(33,12550529070),(36,9335137998014946549874),(37,262474420308425731350280232983),(38,100955857984391784306040843),(40,1085460978416574510),(41,1134993977985957921),(45,1053944578930204827),(46,47834259308566),(48,76169189527141825707958298),(49,8892366527523834789912),(50,1062963870932803631),(51,132503030603822),(52,131944549711903),(53,837748699420696601),(54,131951999451169),(57,58492806847479776270408966346908098587),(58,123705595404377),(59,1504258905759424519),(60,25840670990353),(63,108205650081585034662043746),(64,69521278245990073358565398),(65,76473413586253047188111415),(66,1080990366688133217),(71,1135039063197696055),(73,79724190687278),(74,87420906364974),(75,87420772114478),(76,1072150976874951602569067372562),(78,8486484159240810315873),(79,8892046791741568040993),(81,940939013525975979601892892701),(82,7342539320412397334309219953238056),(83,103371644061228724327735318),(84,569519219192770458439476494470),(85,8301872570873602572304),(86,1139534415011225745),(87,4243016879569996300310),(88,128657893703713),(91,454634856566628982002297133503377056088078),(92,12618608894186114179094),(99,104576695600647841765367834),(101,1013430323286081569),(105,120407127719969),(106,58830448975883),(108,594245979274762629822481170463),(110,132503030833198),(111,102815948431406),(112,842268248410013742),(113,344405803104553664272904579205249171308576),(114,886441541578812011424235970630),(116,626470506330039866774273867932),(118,69521536644522289744044058),(119,15032655903),(120,7708172374925484602595248007774234),(123,1013430323286065185),(126,6937141223661031260738377006440475),(130,1139534412997861433),(131,1058448728111824942),(134,569518308734706944346763288598),(135,562982392705581081),(136,111230030891126848917733406),(138,69521278227975674916429849),(141,124523528843887955618955296),(142,4868357695575536308212293714706464),(144,1085487363003785247),(146,1080950779504500769),(147,10470162465),(149,69517440890861780690264086),(150,13355924648405873598509),(153,8634085152665811779610),(158,1441214006856851488),(159,1288059732145463303),(160,9335137998015013797935),(162,626470506330021851826008490128),(163,708172733762614003680923615263),(164,1824007880823758854),(165,17530531315172179787726854),(167,842266599142613106),(169,1058448727105191982),(173,33801262285482295043297148022294466283796945100832),(175,69519064483563997474594838),(178,14630608971),(184,74054824005140013426073642),(185,1139534413333717165),(186,623992506203507665308861448224),(187,3383607),(189,1008908581716049953),(190,856722215074679958388804870170),(193,47189460052425859396275059923991371802),(194,9298212975319790280791),(196,1035951070201561121),(197,819738698756538390),(198,121508719665298),(199,66800826230520022209536136),(200,4243016879570600337430),(201,1396207697464320022),(203,856725237611053799005921927194),(204,9298194897142962077738),(205,7342539320412397334311968598065184),(208,747734222024050808454564274203),(209,4169423581152033505312),(210,503637012845616319352831089184251855388682),(211,557135886064202096774431907871),(212,1288047087694594062),(213,1288047087694561294),(214,104584702257691367991140371),(215,716157013214765191),(221,61481926848964032129402066929933836343),(222,284378441922686214143768367949206506389699641397854248),(224,12685025312),(225,7342497225312351914061631659786246),(227,1441182120482643985),(229,8633913987295756763182),(231,7139648366243108170800358937067549),(233,72543814282078864727089244),(235,393712085986813761698077720609),(238,12987642854854053601312),(241,222104838832168),(242,8892366574258851520558),(248,31131758528153741401669642),(254,6287799533827022899667315317899304),(255,100616656707630),(256,92919940833326),(257,6125867123947898378954145863573518),(259,100616522227758),(260,128658296430691),(261,127004801294382),(262,1035930730042179630),(263,134697892593714),(265,1080987620392665232),(266,108816532138533191454097478),(271,12683968544),(274,777461105199508220569635397678),(275,15533140358010034118678),(277,4126073443763190756662075085896029602092220448),(278,102816485187731),(283,986399379404070995),(287,1630361895557357579),(288,145657968840508864789447987494046799118346),(289,36390740160451399516095738518593527840),(291,53194765430097064021450774),(292,391843406298734618),(293,623992510004023387682637668382),(295,102815813951534),(296,129205167022126),(297,1062978719373680686),(299,38884584291486334148847883814657450006),(300,70730241085224981237751855),(301,1053936882281431087),(303,139104395567159),(306,121502545084448),(307,166029410254865),(309,648596970684858415),(310,8214769589171246585758086666051590),(311,37480722275694266527842365),(312,61479127544630898358499888816437026822),(314,131957033541800),(316,62871669594184056575180936),(317,139102986379445),(318,8486488665038924070958),(320,307043890308155370335036063782),(321,626470506330044350028774793263),(324,3288653839),(326,1360149213027319846),(330,97318256042030),(331,97318255845422),(332,118210050646062),(333,824246153520488582),(334,96768433111086),(335,100065759387671),(336,58492806421628403088333592705849040928),(337,563003281882980378),(343,132506252402845),(347,71032878224375924032421934),(349,33851841631294956146851856),(350,97318390079534),(351,13651644583309428277298),(352,97318121644078),(353,132503030800430),(354,66194555382124061787873312),(355,100954161428939083157872727),(357,1085458772748656655),(358,131953543487535),(359,131953543487632),(361,8855473039376483287072),(363,8670956120620299018355),(364,752164366870962246),(368,106394770366087587489914912),(369,1378133375638200343),(370,4868357730336064831845895062315120),(371,71946777681972486200700469567958466566),(374,102816485367922),(376,102816619585650),(377,102816350888050),(378,594280736334798407630527397919),(379,819754100241612915),(380,56630687907854),(383,34456636623030742931537938),(386,1058448728715903022),(387,623994323392626707736784805920),(388,111838699127129623132520498),(389,102816753819818),(390,1918682085887265816582),(392,9335043393282626437235),(393,37783175091508114692096032),(394,3874275671573090697260),(395,1020173817715981473550837317664),(397,12987642820769193140256),(402,29319845596797891953008666),(403,534854177456031129846848569479),(413,8633913987296629211182),(421,1058437182568620078),(423,1049465718582886446),(424,6899902023371278147630),(425,87421443170350),(426,57494912166266087438690674832132268058),(428,1139543212312338478),(429,846779546095403054),(430,765704855117422638),(433,18136064257743956060880902),(434,792727003308638254),(435,716157012946329734),(440,10604478497),(450,11585073224685896048666),(451,11585118260682304167978),(452,8670987648018592907310),(453,940939013525403961419945697309),(454,87420973473838),(458,42921109613198906570842138),(464,6490997543674864579996103936958496),(465,1085460978416599086),(466,500184299868538469886584078382),(467,96767157788718),(473,175925887434800),(474,175925887434784),(475,25840670990362),(476,175925618933792),(477,777497073694125312279914463259),(478,3283907800872843280408),(481,581898015048859899945064489075),(483,139103322169489),(484,4612203991214515216415),(486,409845160357371918),(489,981847946591658006),(490,87421241925678),(491,83568722632727),(493,17833574512392270791196678),(494,8892371099301103083566),(497,792726452680319022),(501,76473413581746696365514897),(502,4169446102449846444119),(503,8855491124151857193047),(504,6288116497256650051988519800659990),(505,76473229096291010870140983),(506,9335110967618539069486),(507,16978812957),(509,8043600154840147886167),(510,846779545893888046),(512,102816753819802),(517,2535585957496460517387498265133062),(519,11878760480),(520,963870385479352351),(521,94012271190042),(522,2535583480105261574602358532767776),(523,842274846687969326),(527,61479310108601461262201439950154907688),(528,8080516174183534911534),(529,556765093148038592857324728298691208052776),(531,5829819698970712735776),(532,72543260834744846892785710),(533,1085454931639541806),(534,1080990366620311584),(536,121510666264714),(537,1441214007192518703),(538,37782510950181812616658984),(539,1040424983082360878),(540,1139534413333504153),(542,26296202859673312393682958),(543,963870386419859479),(544,1053936882281472047),(548,183623811153934),(549,183623811121166),(550,183623408467982),(552,1585335794821341216),(553,224307956056145),(556,50031738830877),(561,15200626076826045120544),(562,111829881547431942942285874),(564,1657386792527863825),(565,1085468126920122414),(567,391843407305375775),(568,1008908581581832225),(573,6936818045460759494702),(576,563008783401017429),(577,85772108693537),(578,62129386946608),(579,1761394),(581,53332421509149),(584,1058470171943985198),(585,72845861012834956428271662),(588,120410819158130),(590,120410953375858),(592,120410684416114),(593,8670987630975223283758),(594,963886882650996851),(595,91282754872004453815599118),(601,1558304301117038618),(602,6899911046514793930798),(604,70730241085215083955568755),(605,6936818037214422122542),(607,119857236893723),(608,1139539363686473843),(609,93694961001327506592374815),(610,5111721881941108215357835066400800),(611,9335137978771009937522),(612,91282385720906767338438703),(613,8633918497493259206703),(614,1504258906229702670),(616,71032730817071915744944174),(617,120407194689582),(619,103371643899066700337438802),(620,1540279456911474710),(621,1540279456911376406),(622,71032915140374922225860654),(629,138553499271261),(632,70729060223369592003510319),(633,123323420671523352180162585),(634,1040428280677720110),(635,129206173704365),(636,871547570167695750361046581273),(637,2170458016069233113447835254317066),(638,11585690285458971910170),(641,9335110970919087186035),(642,1139513522008613021),(643,4612203994514123972650),(646,57494912166270017776071752252234391578),(647,1008893737303072801),(649,1558296054712647754),(650,1013430326775996573),(651,1558296054712582170),(652,1558295504352788506),(653,797231153564221487),(654,87421510361134),(655,1139543212648308851),(658,86871620321313),(661,1058449279075696686),(663,8633923006042299793455),(665,1062978719843835950),(666,1824008982483238941),(667,4026925088),(668,100953940049995807582715918),(669,1139539913509019694),(670,9335137998015013806126),(674,76171219020335034714685486),(675,1053962721878499375),(677,11806974655894640771104),(682,1139543211574403187),(683,1085460428459401262),(686,10551974509355578040334),(687,139103322169552),(688,1085494515199189038),(690,1139527816330846322),(691,8080516178031087247406),(692,8855274856800871374880),(694,8080525187430506258478),(695,106394769987741230205427744),(696,72844680538322124657705006),(697,716157013416009774),(698,842269897073451054),(699,9335133493865563725938),(700,1080943079433035808),(701,837755302798901281),(702,132503232192558),(703,83016886444082),(704,792726452881645614),(707,118208171581585),(708,1585320401323098144),(709,1585320401323032608),(710,12986944724889504055321),(711,139103322177693),(713,123709554401361),(717,1085496718316118062),(723,916146661986501892092209881143),(725,15436898419),(726,15705333875),(728,1499250),(729,1080943079164600352),(736,76171219020333935068840108),(740,1085458779393343534),(743,71031291678273249297186862),(745,76171219020333934464827560),(746,76171219020333935337275560),(751,87421711638574),(752,13356005721448724906026),(755,104581381609640741120475162),(756,9298240006267967332398),(757,76170997447703980284264494),(761,1058448726903808046),(764,9334894760748007702574),(765,139104664068210),(766,842267148361449518),(767,58829979648070),(769,1139543212648317146),(770,6936818029516498550830),(771,1058449279075737739),(773,8671005642624014049326),(774,1139543212646965297),(775,8633913992795328397358),(776,8855504637149830373548),(777,100615985537171),(778,130872344544542949781004310),(780,72544035498868365467181078),(782,986375739837333638),(783,1085458779393286190),(784,911158025053400114022767263788),(785,1657386792527724592),(786,87421241843758),(788,704545),(790,12765628837499559452698),(791,8265123215509063073824),(793,6715330999843625779233),(795,76473413581726355199197299),(796,1523870),(797,393699693279294751833084772384),(800,70730646931578211273465906),(802,16443531378),(803,16443400306),(804,68312389427989571186147442),(805,134705409581170),(806,9335002864184515059827),(807,15235440754),(808,15235178610),(809,14161436786),(810,124808731189362),(817,563012083009585200),(818,61484056214734356912435675570136080428),(821,842271545871089778),(823,1711436585126035516),(825,1711436585662906428),(829,126458199982195),(831,17594266599438),(832,2066251526631850164238),(833,1103499570611110003),(834,134704738500723),(836,85771570913311),(837,30790016974870),(844,129207784169611),(845,1139540463198052466),(847,563003285842821152),(848,68726725247035),(849,62128917250080),(851,53330273763357),(852,213856219643910),(853,120407194837134),(854,213308745809960),(855,413),(856,222652312666118),(857,224851335921670),(858,224853617901608),(859,3449143),(861,3514655),(862,3547451),(863,12684034080),(864,216057524879400),(868,3514653),(869,3383583),(870,396364600662482975),(872,2103172047373022330904),(873,3547423),(874,123709487816849),(875,220455571390504),(876,3187043),(878,17531343052985563827470346),(880,1139540462862499955),(884,463901001343385614),(885,139103322177681),(886,3547439),(887,986399382491603098),(889,424),(894,3547447),(895,87421510426771),(896,3350841),(898,32989308665882),(901,13208332681418425950255),(902,13208332681419566800943),(903,1441220604195176496),(907,3547457),(908,10551929453568162258970),(909,4243233078744349106190),(910,4169401060405654667278),(911,563003285842886688),(912,58830046847058),(918,9335065931621728469106),(919,1139543211977056371),(920,128657490837518),(921,3514703),(922,1058448727910498350),(925,139104395993304),(927,9335137999114123043026),(928,3514711),(930,132505379938449),(932,3514715),(933,70730278001254219290083443),(937,3514721),(940,481941791085092944),(943,3383655),(944,3449191),(945,3481959),(948,9298212941230567546955),(950,3416427),(951,3481963),(953,100065759166496),(956,76171219020333936411238600),(958,1135030266030686301),(961,3449203),(966,123709890977992),(967,1441184320109936669),(972,1139540462862540915),(973,68723436552224),(974,109412398879118454434881627),(975,1139543211641512051),(976,1441184319908610073),(977,139104395993307),(980,702640715096104976),(981,990912325082046578),(991,15033565217),(994,123155772538913),(1000,8634112156672665083962),(1006,2029358041783033077782),(1032,963870386016215063),(1051,8043483056850581782560),(1058,117276946601783268303298598),(1068,1008908581313396769),(1072,463903200903553035),(1075,11437373171306787553299),(1078,1139540460714762354),(1081,1504264404458881094),(1082,9335156013512968044752),(1083,132506252345520),(1088,517972787932479526),(1089,842273747041992855),(1091,1008926173902356513),(1092,1630361895557537869),(1095,131947905646624),(1096,1837521980388278297),(1097,63779392733266),(1098,981870490875019297),(1099,132506252435609),(1102,11142297321521979711530),(1103,1441214006924009504),(1105,1288079523354763275),(1106,53332488618016),(1107,10469482555),(1109,11142315338119512449038),(1110,123155906691105),(1115,981871590655082529),(1118,1441235450152321079),(1119,1139534415481233567),(1120,1139543212648317130),(1121,123709018415257),(1122,1139513522008596634),(1123,118208171548814),(1127,12987070831177367224352),(1128,3481935),(1129,8486322022507198136366),(1132,102814874558598),(1133,87421711769734),(1134,3099395317540793450536),(1135,139103322218696),(1136,3481903),(1137,1139540460714754163),(1138,100953940049993600305070094),(1139,16926990828142991851642902),(1140,76473413581726354863652979),(1141,463901001410535438),(1144,102815008759955),(1145,986391133402873998),(1146,102815008776326),(1147,990912328974688403),(1149,481918149437308975),(1152,25841274978329),(1153,4612167936026800947247),(1154,138550948626493),(1155,68722698223645),(1156,1035930179346415677),(1157,1135035759427665981),(1160,8634112177563386011744),(1162,1085497268004847784),(1165,132505715417264),(1166,131945422250016),(1167,9298244509318241452204),(1169,94018915745931),(1170,8486484158686758821927),(1173,1918659564040838266886),(1174,32340684347767820887670790),(1175,8634112154473641828406),(1176,11142315338119445266446),(1177,55616786497414924738887814),(1178,1892438),(1180,933974),(1181,123155504037921),(1182,517972787999858726),(1183,10201014327),(1185,990912328639144095),(1186,129207784136843),(1188,129207784038539),(1189,1139543212648317098),(1191,1139544862318485724),(1193,1859767),(1194,116009148301459),(1196,7933045819780329840787),(1198,990912328639144083),(1199,9335115471219240378523),(1200,91277847448039477437923375),(1203,100065759068192),(1206,25840670990358),(1208,1085497268072218825),(1209,986391134678106271),(1210,118210050646163),(1211,1135026963334570077),(1212,100954603745421208274419759),(1214,716157562165182554),(1215,68009751991583457846370444),(1216,131951059410991),(1217,13577366650333239713809),(1218,131953677353057),(1220,1139531115805499549),(1222,123709622509772),(1224,842258351462817825),(1226,59380809293866),(1227,1914056233065988110),(1229,132506252378321),(1230,87421510361227),(1232,15101264077),(1233,123709421101208),(1234,842273747041992818),(1236,139104060383445),(1237,8486186851289478258712),(1239,1139544861244612796),(1240,1053962723422060682),(1244,1441182120080048145),(1245,50583642456090),(1247,66496786850569307779317894),(1249,1053963273782313164),(1250,1441220603993653277),(1251,1135037413930541228),(1252,986391685037965471),(1254,13356005721448725102666),(1255,123709622419609),(1256,1585346240181927968),(1257,9298244509318241820880),(1258,1139540460647653546),(1260,213858165866511),(1261,409868250168680467),(1264,1585329197751697440),(1265,716157013214765195),(1266,517946946456313882),(1268,1657386792527921249),(1269,76473450407667105478910067),(1270,123709554925713),(1271,563003285641101341),(1274,4132543599405718667321),(1275,138553095626845),(1276,10671570967),(1279,86441553801710807428620317),(1280,12765664863547799822362),(1281,8855491084563197567006),(1282,10670497807),(1283,116004315774998),(1284,8080637777418975797363),(1285,986403780672577675),(1286,11437373169657520209951),(1287,86871284777103),(1288,1504255606821888014),(1289,30789479956497),(1290,15101239504),(1291,1139544861982859464),(1292,9335137990317962666160),(1293,12322934004627232448586),(1294,1288047087694594065),(1300,224858516987944),(1301,3210111812980367835146),(1302,96768432914478),(1303,120407194804369),(1306,202317723697169),(1307,10671538191),(1309,60152678570769512973785292020720164960),(1310,896339319089546933522122850346),(1311,8634089656823047585906),(1312,4243161010154053894150),(1313,4026990624),(1314,1441251946517626912),(1316,104580717121460849665589264),(1318,851280397144834163),(1319,8486484121854327742506),(1323,118208171483271),(1326,13577366650333239771233),(1329,1585320401255899168),(1332,4575283464424284102703),(1333,517964540790104090),(1335,132506990485680),(1336,1819522973028483112),(1337,12619077197077225750535),(1340,15906463915),(1342,6936818046562150465651),(1343,6936818044912748806259),(1344,1630361895557636173),(1345,198465338834984),(1347,1139531114798792861),(1348,132506990739537),(1349,130868396936808676827742222),(1350,71031291804385585078034547),(1351,6899902032168378056819),(1354,76171182126842491328790570),(1355,175925887369248),(1357,1103481976277581939),(1359,1540350375411367958),(1360,68723436568618),(1364,517946396431958042),(1366,1441231049622675488),(1367,9298240005718076661856),(1369,6368939076971017257972522568499240),(1370,3874208114831176294440),(1371,120960977551443),(1374,1441220604195176480),(1375,58830449360938),(1376,1441220604195110944),(1378,9663930383),(1380,9335137998015416770772),(1381,856725237389422654143160631322),(1383,968361341395017863),(1385,66194370657973198062354454),(1386,8670987639222432776239),(1387,9335115471769533120691),(1388,9335115471219240435867),(1390,10551929453568162258958),(1392,1139543212648243404),(1393,17044175241230),(1398,716158662683549838),(1401,100615985512595),(1403,563008783400542234),(1404,139103322202320),(1405,508963388580306958),(1406,100615985504398),(1407,9334894774494520754291),(1408,9335137998014410047640),(1409,8080637785666051260531),(1410,1058448728715944075),(1412,14020966716625668972576),(1413,213308745850927),(1414,1824007878944710662),(1417,222104838873135),(1418,986403780672577695),(1419,102816485294234),(1420,1139531114798727325),(1426,8634112174271494750222),(1428,13355960682153648021546),(1432,102815008792718),(1433,1630361895557619754),(1434,73753109108664451860971698),(1435,1058470171877130378),(1436,6715263409007521685530),(1441,4026990640),(1442,62126433763345),(1445,4243233054552609906714),(1446,123155906789409),(1447,103366643671194),(1450,7342856270845887814182767992504394),(1451,1135011021960085660),(1452,98416425255046),(1453,8892393607402762928297),(1454,1035927973074952206),(1458,118208171532426),(1460,43985163116575),(1462,1135039063399309484),(1463,13651113095330943262802),(1465,517973337956999210),(1466,15054128499941815549984),(1467,11437499272096421175334),(1469,11806479189566281744401),(1471,1139531115805270173),(1472,100615985488010),(1474,963870386017198219),(1475,481918149437284378),(1476,8486511180284925698087),(1477,62126165450784),(1478,103366643605651),(1479,391843406298734606),(1480,129207784546474),(1482,32989040082969),(1483,4612194978517769216032),(1485,131956428898385),(1486,12617969311018801094687),(1487,1058469622188712090),(1488,102815008792726),(1489,1085496717980688557),(1490,9298244509318241558704),(1492,1080994218401956011),(1493,164378196393990),(1497,120407194804371),(1498,711653962940539014),(1499,1085491220086915229),(1502,3948067150367910387726),(1504,1657386792527724591),(1507,846779546565034131),(1508,100615985512601),(1509,986399381686542483),(1511,950359589014364275),(1516,4169401058204483706912),(1517,8264857502583775559738),(1518,8892344070006086434985),(1519,9335043409776911671411),(1520,8855256894083166822423),(1523,8634062633022300250250),(1524,16979820577),(1525,981863889644036125),(1526,9335151511563211866284),(1527,1837530227665338408),(1528,53199082445646305766228104),(1529,1139513522210095274),(1532,64684246680382504472559750),(1535,8633895941007986835498),(1536,128657558593683),(1537,1135030815786868892),(1543,123709286916241),(1545,1139543212715114672),(1549,9298244509318174744777),(1550,96768432128015),(1552,1085491220020134100),(1553,1139544862318485692),(1554,103916265455784),(1555,1053962170175938590),(1557,9334894775044209459368),(1558,72544182757539843632652302),(1559,100954161428880808236154894),(1562,79172420993056),(1563,131955691233424),(1564,70730646787462470421659686),(1565,986375739971616902),(1566,126458133012614),(1567,123159664853081),(1568,7261682063565781206096727329161263),(1571,132506252288153),(1574,123709756252314),(1575,826973266125254944301039149079),(1576,1288055334098952214),(1578,1134994527674785853),(1579,716158662683476102),(1580,87421443252359),(1582,120906233110587044828446770),(1585,1134986279256858705),(1586,702640713217220636),(1589,8154433776309922652310),(1590,120408805466259),(1591,1135033558256771143),(1594,87420772081710),(1597,100615917846558),(1600,8043492070650799120522),(1601,100953940049925980071526414),(1603,1139540463198101692),(1606,842273747646120104),(1607,119857237434461),(1608,18438258805648117498970122),(1609,8634089657373004750986),(1610,123709756268701),(1613,563012082338103325),(1614,1058466323049701515),(1616,8080516178031825715357),(1619,68723436617760),(1623,11437499272096421175318),(1625,1139513522210095258),(1626,14020088508102268911645),(1628,69519064483545852848431127),(1629,819742003801505815),(1631,126456051392551),(1634,11437373169657520111647),(1636,120407194837127),(1637,1441214007192444960),(1639,118207768879242),(1643,1035914785915191329),(1644,1103501220080320664),(1649,103366643671197),(1655,87421711753363),(1662,12618036865013211652127),(1663,123705595469969),(1669,1585329197751664672),(1674,123709823328401),(1677,563012079788089376),(1678,13282160193960013340712),(1679,108816532138533191453835302),(1684,7504798597241389314228625806295080),(1685,9663946783),(1686,9298194903193631940710),(1688,132506252443793),(1691,8486322008206566809616),(1696,1085494517279621265),(1697,1585388572453380128),(1698,130872086713497819736834095),(1700,123323641973908741550309414),(1701,123709756670109),(1702,9298244509318174343337),(1704,8892344074404670046384),(1705,123708548259985),(1707,856725237389530740534217719834),(1708,9298001285247925452954),(1709,1585399016740061216),(1711,225330477396380492665574211590),(1712,96768164479022),(1717,138548934877277),(1718,716158662213771398),(1722,131956428439584),(1723,12215058489),(1725,62126433886240),(1727,139104126632042),(1729,1139543211641364653),(1730,9664077871),(1733,9298140877039728304144),(1734,1135039057962598461),(1741,96768431890447),(1743,981871590655615111),(1744,139100771573917),(1745,134702188298408),(1751,157232243359761),(1754,8855473083357954695207),(1756,86871888756769),(1759,103916399558813),(1762,1139540462795194525),(1763,15033679905),(1764,111829881506892948957519927),(1766,12765628837499559469085),(1767,1013427577862815896),(1770,108203104088588605979025455),(1771,128655343083563),(1773,8855491099955487432747),(1775,1058466322579603590),(1780,8486511163792654278743),(1781,1499222),(1782,1058470170803527819),(1787,1080943082922696719),(1788,8855450582957910327440),(1792,100615985438855),(1793,9664061455),(1794,1135033560404377661),(1799,123709756219537),(1802,132506252083345),(1804,12323460948324696907823),(1805,1558330690402746459),(1806,12323506031602050981935),(1807,842273747645841542),(1808,120407194714246),(1811,139103322054813),(1813,12322934004627232448526),(1819,1139531116342124698),(1820,1035914782559707169),(1829,132506251927705),(1834,1053962721878532243),(1835,12618009843414642122777),(1838,1080950779504091151),(1840,12765664862997775466522),(1841,981871589849776161),(1842,1099002567986659442),(1843,428),(1846,93469629595694),(1847,14315231909132372639788),(1848,287),(1850,1892466),(1851,17594266632214),(1852,53332488683552),(1856,139103321661585),(1857,34456525915544702910005271),(1860,432),(1862,1837521980254511180),(1863,1053969871657287846),(1864,1139534415481356442),(1867,32438814507037),(1868,32438814482449),(1869,56630755123222),(1870,343),(1871,6368825186185023938097789209231366),(1872,896334481614917131935196561450),(1873,563012079787966481),(1874,420),(1875,53332220182560),(1881,139100906021032),(1882,842273747042099354),(1884,416),(1885,68722698215453),(1887,3758489632),(1888,10469253151),(1894,846853145309220564801958363154),(1898,65289410679054060817121415),(1900,139103322112157),(1903,123155906756641),(1906,12618090917005437362198),(1911,1139531116678127770),(1916,8486322015906839584791),(1917,103371643899063401802555474),(1918,123155772473377),(1926,9334903784441547784225),(1927,123709756498077),(1931,347),(1932,1504261105521393678),(1933,972877035583225992),(1936,981868287690743863),(1937,981863889644036127),(1941,7505070978808051422927532427984912),(1942,7505070978810781734718419558088734),(1943,7505070978810781671668024774901776),(1944,10604445729),(1947,83566574952471),(1948,8539201487027624505849935621881896)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19142278265129d 0x1d84071860301ca 0xf3c30085d71d4a 0x20e4428885b013e) (w 0x18e4190860b090e 0x24e2071c08307e6 0x216c75287610e1a 0x38c0a0859d07e6)) (q (w 0x28bc27540838106 0x21a44288b97186a 0x262071c8710706 0xadc0fb843310ce) (w 0x1fc4715807115da 0x22f4071862903b2 0x1c4437e86bd0e66 0x1abc7448e670706))) (q (q (w 0x2144434887110b6 0x20c31c8321105a 0x6c403886e881c7 0x27a072c13506be) (w 0x3941b1409f8c16 0x4de6778efc81cb 0x24e20d8cca710e1 0x27c43885d70626)) (q (w 0x20c416885101c6 0x10d2132c3210c72 0x3a9c73c82b108ce 0x1eac15b42738f36) (w 0x105429484eb1ad6 0x21442eb83210626 0x214427484ed10e2 0x1f0404a86aa85fb)))) (q (q (q (w 0x1c7c13987f1108e 0xd0c17e827393de 0x9940d8893f068a 0x38c31c8321013e) (w 0x20c438882d10a2 0x16dc68e844a813f 0x2f4143892b002a 0x279455083310082)) (q (w 0x1d9c68f85a505ba 0x211415386d90d82 0x290c3cd83450686 0x1af437e86ed0706) (w 0x1d8473387331d12 0xaa407241b19d4a 0x2d0c19580e70202 0x39674486fd065e))) (q (q (w 0x26631488670132 0x3a2437e86bd0362 0x216c1c1809f197e 0x185c416885110e2) (w 0xc8431c808301c6 0x163c1b840838bae 0xabc7258b00813f 0x104c07840e38b1e)) (q (w 0x21dc23c87b881e3 0x10a20d8c2a50556 0x157c4d0813107f2 0x24fc5b288c709fe) (w 0xc8431d867b0682 0x303c3e0413190d2 0xdec15c8ed90aca 0x1e3c5218ebf0fe2))))) (q (q (q (q (w 0x2bea132c6af0e22 0x1f0408182fd946e 0x99449f8e81056e 0x21a442d81311272) (w 0x1332098c3210c16 0x139c2278e9b140a 0x18a45f4858f1db2 0x201c41680830262)) (q (w 0x399c399885b007e 0x1e6405680188263 0x113c5e085f11352 0x2fa42c78ed90ac6) (w 0xc84098842d0c52 0x216c41680830bae 0x66357877b10d2 0x1dcc1ea8103056d))) (q (q (w 0xe0c4348321186a 0x3341d380088263 0xae43e083d50a3a 0x544093435f854a) (w 0xadc08183d50366 0x4c41af870f127e 0x1c4443483210c16 0xb742d241318d5e)) (q (w 0x40400883310e16 0x211443386d90d52 0x10cc14882390c52 0x32fc156828d1a36) (w 0x6443883830262 0x1c4437686fd0ec2 0xc843578e891d4a 0xfc403882d0bae)))) (q (q (q (w 0x285a008c86910b6 0x27943b98645188e 0x3a425f83810c06 0x35fc0718be90fe2) (w 0x20b404185d70642 0x211a00cc0110c2e 0x225c25f8c8f01e2 0x1dcc3c987491c96)) (q (w 0xe0c19086af1cce 0x133405087c081e3 0xa9443b844f08f2 0x392c09340a18c52) (w 0x1c3c49f842b0263 0x399c38887330142 0x6443880f10d5e 0xfc403882d0106))) (q (q (w 0x2b2200cc01110b6 0x16ac2da869b0b86 0x175c6bf81410b3a 0x3852050c85b0c2e) (w 0xe0c3cd8aad054a 0x21c41c1809901e3 0x1bf435e87610142 0x1abc7448ea50e22)) (q (w 0x20b41908019197e 0x4442d803f100e 0x2fc5d540118106 0x11c0068263048a) (w 0x22745bb832b065e 0x34a200cc1f711d6 0xdfc5bb837d03de 0x10cc00c882705ba)))))) (q (q (q (q (q (w 0x343544019855a 0x7dc47588670662 0xd841198d290d5a 0xeb41a283430082) (w 0xb7431482ad0032 0x1ec446d851c8033 0x216423881e106a6 0x4d41ca4083904a)) (q (w 0x24ec081838c8133 0x28628e81b3036a 0x1aa43ae848d0611 0x1ad20a8c6b50d5a) (w 0x1e845bb837f03e6 0x1c444488347172a 0x78674486fd0d5e 0x201a0f9c1011071))) (q (q (w 0x7f211cc0110076 0x2ddc1bf837d0422 0x3a2437e8a431d7e 0x89411541fd85ba) (w 0xc4c0fe83450686 0x3a9438886bd0f06 0x20b416e86af1d12 0x84600885af0bae)) (q (w 0x1efc04a80990a39 0x84411c80830133 0x27e431288da844b 0x5c0a4422b81ce) (w 0x8ac057833100ba 0x12246e485a10eb6 0x16bc2eb8c95108e 0x1e0c74486fd0c52)))) (q (q (q (w 0x147200bc2dd1d4a 0x49c27e8245826a 0x3a2435e801717d2 0x8e410880110642) (w 0x5e200bc82d044a 0xf5428e8b85019a 0x315a066c0390906 0x220bcc5df06a6)) (q (w 0x7543e142118dfe 0x2fac3f242258fe6 0xd0c1bf8f388473 0x346c6bd8ea5068a) (w 0x20b416e88691716 0x5c00885af0bae 0xebc1458a8a856f 0x6cc09a87051552))) (q (q (w 0x1bf407380f916ee 0xb743148e890d16 0x1ac424686428517 0xcc436c81f50b42) (w 0x8cc4fc81e30d5a 0x1c141b08041026a 0xd0c37e86bd0f06 0x3a2475283ad068a)) (q (w 0x18a441682dd0516 0x16bc2eb8807056e 0xade00b80110076 0xd141a182a71a51) (w 0xe843f8878f0d4e 0x1c442d785d70cfa 0xb7475287830d5e 0x19d40f983da8613))))) (q (q (q (q (w 0xd0c1428331017a 0x2b0455e8aa10552 0x2144184887109fa 0x3a2438886fd0d7a) (w 0xc8441682dd0d5e 0x7ce15b80170022 0x2b841c086eb1559 0x21c41d0872f0fe2)) (q (w 0x20b4357871101e2 0xadc00b801103e6 0x4040fa833081e3 0x1b1c1fb814c83e7) (w 0x1c1402081f30002 0x123432c8c2306f6 0x1e0c32185a70c7e 0x3a2475286fd0d7a))) (q (q (w 0x5042ce82dd0c52 0xadc078882d002e 0x542000c0110076 0xd141a180410466) (w 0x21c414583831542 0x1af43c181f3100e 0x175c7448ea50dfa 0x20b400082dd0c52)) (q (w 0xec07885af002e 0x60088e750022 0x107a008c08302f5 0x2e2c6bd813d0686) (w 0x3a943c181ba802f 0x14a46ad88508077 0x218c42d859f0076 0x441686af0ea2)))) (q (q (q (w 0xacc1be892a8077 0x3afc52181fb0182 0x3a2437e8b77195e 0x1063578711027a) (w 0x211c1de83cb0bfd 0x117411f8041068e 0x12b435787511a16 0x3a943c1863f0c86)) (q (w 0x3ae43b68a8105ba 0x21a41f7885b0b3e 0x214435787511ab6 0x161c5cd404190c6) (w 0x1d840ad88568107 0x3a943c18eb90eda 0x401d804081e3 0x55c030403b905a))) (q (q (w 0x100c11b4041826a 0x404740618c86 0x29741598314829b 0xb4c42e811b0686) (w 0x1abc3bd824303fa 0xfa403b411b82ea 0x237415d86a916ea 0x1ab435a84ad018a)) (q (w 0x8fc4f28343068a 0x4b422886430c7e 0x4742cf8383157a 0x1c4408d885710d6) (w 0x399c39986af0ea2 0x3a943c18eb90eda 0xb7431c804102ea 0x1de41680010076))))))) (q (q (q (q (q (q (w 0x24445aa80610d41 0x10403b8aaf10a6 0x3ae43b68ea50f06 0x20b416e86390002) (w 0x5e43ed40618076 0x2174424830703c2 0x279203bc00102ea 0xe0c5cb8d8b048a)) (q (w 0x1abc3bd80771306 0xec03081750c72 0x1a7a03bc82d0002 0x21ac42183070106) (w 0x18e4190807705ca 0x401d806102ea 0x1840ba8a3b105a 0x3ae43b6882d0076))) (q (q (w 0x39c057403b8002 0x12e40db8061826a 0xe42698c01071a 0x6dc03081b480ef) (w 0x2545cd853880c3 0x399c399806100e2 0xec00880770072 0x130201dc0010c72)) (q (w 0x324203bc03b0002 0xacc36e4083871e 0x20c52185370686 0x20bc28389cd009e) (w 0x20a4415813d00ee 0x1abc38888270fa2 0x20e0008eb90eda 0x46e42e8ea30f71)))) (q (q (q (w 0x190c23f84d31361 0x14740ba811b0b3e 0x1e0c16e86390082 0x20c00080771d4a) (w 0x87c34b404190d2 0x12cc22485290c36 0x196412080d5008e 0x190c31f84ad091e)) (q (w 0x1e0c73387490e66 0x17dc2f88b291d4a 0x1db420485dd0bea 0x12ac22940779d72) (w 0x11c25985190892 0xb5436e86b501aa 0x10242ee85f700ee 0x399c3a487331652))) (q (q (w 0x1f444138eb90eda 0x4f402088231052 0x435787111056 0x11c3ce882e808f) (w 0x209c414882b1046 0x1040008eb90eda 0x11e00088628083 0x1c4409e86d718b9)) (q (w 0x3a943c1859f0d5e 0x1de1bf837d05ba 0x3a2435e83bb13c9 0x1dc041c2dd0002) (w 0x10433e804710b6 0x217a03bc639033a 0x433e807701e2 0x30e2020c14d0082))))) (q (q (q (q (w 0x2041e784650652 0x441388291046 0x23942308f2a80ef 0x3cb40308071012a) (w 0x399c399803f108e 0x3a943c180390c52 0xb9403b82dd0002 0x3a943c183210982)) (q (w 0x18a401c803b0002 0xee000808f0082 0x24b436b82df18b9 0xa34131800f0083) (w 0x171c6658343094e 0x20a4415856903ee 0xc8441387d11882 0x3a2437686af0e22))) (q (q (w 0x475287830ec2 0xeac5bb40778076 0xb7447d81f712c2 0x5246e289248103) (w 0x18840f181f50be2 0xab45c5813d051a 0xdfc04088571212 0x2d2c47d837b06fa)) (q (w 0x1dc16e80470476 0x1abc3bd87110642 0xec74486fd0dda 0xc0444940778cfa) (w 0xa3426a892d0c86 0x1c2c2e3810101f2 0x20a4415825703ee 0xc8441387d11882)))) (q (q (q (w 0x1e0c3b08e890dda 0x3c601d80011d4a 0x1abc388801910bd 0x3a2435e86fd0dda) (w 0xec0008ea50f06 0x1dc31480f10cfa 0x4d44fc8ef88033 0x8ec5a580810322)) (q (w 0x1dc31480f10032 0x3a2437e86ed0642 0x111425340198076 0x20bc0fb870b139a) (w 0x209c3e888291056 0x3a943b08e890dda 0xec0008eb90eda 0x2040cc40778032))) (q (q (w 0x1dc02382dd0476 0x1bb437e803b0032 0x5e43f840199d12 0x20c49f88070702) (w 0xee2d781fd005e 0x52a023c019105a 0x2e74539804501f2 0x113c2738f1909b2)) (q (w 0x14a40bf85970b2a 0x10242448e610a26 0x20a400884c11046 0x1d243a087330c52) (w 0x201a008c0011cce 0x24ea017c019005e 0x1de04a838d026e 0x13c07c85db0349)))))) (q (q (q (q (q (w 0x1d2455480af1cc2 0x1e0c3148dc91cce 0x8440c5404f9d4a 0x211c027813513f2) (w 0x1304040c2dd0642 0x18463a809700ee 0x16bc0008011005e 0x460a680470032)) (q (w 0xbe2a68171135d 0x16bc156831710a1 0x24741bf86af0ef6 0x5c42f404790d2) (w 0x1e0c16e86af0e22 0x83c34740179d4a 0x1142f886a9018a 0x22ac356862103ea))) (q (q (w 0xab409e889f051a 0x1bb4357877b0e22 0xdec5a5823b1d12 0xb7447d837f06fa) (w 0x113c6fb8c2e815f 0xbc76c83eb1086 0x2bc1bd83810fda 0x11c00b823b11f6)) (q (w 0x1ccc00c85af0cfa 0xb7400080111cce 0x5e000808f105a 0x65425e80db0949) (w 0x24aa017c5591c6e 0xdf41bf80f903de 0x11e0228191051a 0x80c11d8b4b11f6)))) (q (q (q (w 0xb740f986ed0162 0x18a40008e890dfa 0x9c402740af855a 0x18a475287831082) (w 0x23ec02388aa809f 0x1304027823b1696 0x7cc37682ad015e 0x474486fd05ba)) (q (w 0x27e440140478c52 0x64409a83af0342 0x217c6ed8b4b11f6 0x16bc41682dd008e) (w 0x4474486ed0032 0x460a680170002 0xcea00bc4b10cbd 0x112200cc0e70326))) (q (q (w 0x28d403e84610bb2 0x4449c404784ce 0x100c55b805c809f 0xf3c50d8529189e) (w 0x35d41638d5b08ba 0x1d44027885b10a2 0x473387330d5e 0x1aac1f7404f90d2)) (q (w 0x371c03b8be910a2 0x1f602786290002 0x3a2437682ad0991 0x402780b100fa) (w 0x13e0088e7510d2 0x100c5bf8b33108d 0x1ad43ae85a30bc6 0x53203ec37d06fe))))) (q (q (q (q (w 0x640da404f809e 0x660008077036e 0x3a3427684e90845 0x211416d89d8815f) (w 0x3c60fa832e81b7 0xd4c5d984d30011 0x46e21d89be81f3 0x163c76c8563139e)) (q (w 0xfc40383530bbe 0x229c61a411d809e 0x20b408e8e8110d2 0x994434411d809e) (w 0x44416811d1aee 0x21c208ec04f0642 0x4740a6412d8706 0x4de13387c0823b))) (q (q (w 0x52e74486ed1d02 0x2e2c4c080ad0fd9 0x8ec0a58d77148a 0x1c4448e88630702) (w 0x4419085770d5e 0x408e804f105a 0x33208ec001011e 0x3a040568c0f15f2)) (q (w 0x177c08d82128297 0x46e1a985631db2 0x5463dd81d50fd5 0x1fa20adc7590f71) (w 0x18a40ad81d50eb2 0x5c646f859682b7 0x5440ad844f1186 0x39d407c811b0472)))) (q (q (q (w 0x120c7138df881f3 0x15dc0a580f90072 0x4740008011009e 0x1f6a07cc3210c72) (w 0x53208dc7c303b6 0x5e411240f981f2 0x15dc0568be88297 0xab470188aa829b)) (q (w 0x44416814d10c6 0x4740278e890dda 0x1fb20a6c0f90002 0x2b40bac7d703a2) (w 0x37dc616417b9d02 0x15dc0a6817b1302 0x13c41680110002 0x3c2008c0f9023a))) (q (q (w 0x44047404f8202 0x11b44e740118002 0x66a047c73b10ee 0x218c42d859f0cca) (w 0x19f430b808306fe 0x3ae43b68761007e 0x44168ea50f06 0x26401dc03b0022)) (q (w 0x20b204cc639105a 0x113c76c403b8076 0x16bc2cf8c8302a2 0x2544238dc90102) (w 0x1e0c0388c75012e 0x399c75280610e66 0x18e401d87a30c52 0x44000882d0132)))))))) (q (q (q (q (q (q (q (w 0x395c0bc87d88077 0x1d04428885b079e 0x121c41c8e751cce 0x27d2030c03b0c72) (w 0x2294753853f0a86 0x1f040f6845f0b6e 0x22f4521860f0856 0xe043888761054a)) (q (w 0x1abc75283cf0d4e 0x184428885b0fe2 0x97c30b8001105a 0x4424388391cea) (w 0x234a030c03b0c72 0x1dc0db81b500b6 0xc8403088071cea 0x4401f825f0002))) (q (q (w 0x8ac54f405b8076 0x23c49f40618b1e 0x1fc474b878f054a 0x20b442d83cf00c2) (w 0x1abc73387110e82 0x18e473a84871072 0x206008805b0076 0x5440ad844f02e1)) (q (w 0x3347408239188e 0x443d180010642 0x216c1e78060811f 0x39d47338741011e) (w 0x16c0408629100e 0x24c201dc03f0076 0xdf474f405b93b2 0x276443080891616)))) (q (q (q (w 0x32fc2c3883910ce 0xaa4153885b0642 0x23ea030c2ab0f82 0x1fc41c0878f01b6) (w 0x132465f893100c2 0x218c41686390642 0x1abc388803b1bae 0x3a2435e86fd0dda)) (q (w 0x161c09b40818002 0x2c4a044ce890dda 0x7cc75f8caf04da 0xb7474486fd1072) (w 0x78c0a48846811f 0x23c49f8345005e 0x4d4044883903e6 0x2d2c1bd837f06fa))) (q (q (w 0x18e401f808305ba 0xec6eb8863105a 0xbe0008e890dfa 0xdec1528d41098d) (w 0x284c5218ebf0f82 0xb6c191805a8113 0x1bb429b88fb1616 0x1f402dc3431d12)) (q (w 0x18e40178089068a 0xec6eb8863105a 0x440008eb90eda 0x39d2017c0810b5e) (w 0xbc3f883810106 0xbe01f882d0102 0x132465f80611261 0x1af437e86ed0642))))) (q (q (q (q (w 0x46eb882d1d12 0xb741d688fa80c3 0x18473a807d8516 0x2c4416806197d2) (w 0x18e401d8001005e 0x34c403587ca8103 0x2aa035c5631c96 0x1ac3f081d103aa)) (q (w 0x184431406b8cfa 0x18e4040802f00d6 0xbe00880010076 0x20a01dca830b95) (w 0xbc01f882d025a 0x1ae0a5811a80c3 0xcbc1c782a91d05 0x1c441da8ebf0656))) (q (q (w 0x20674486fd0d5e 0x20e2041c02f10e1 0x19cc2a08487015e 0xac436b8785002e) (w 0xd1421582730f82 0x2af442888bd0686 0x218c04183830f36 0x1e4c38880610022)) (q (w 0x18e441680010d5e 0x1fc41c58846802f 0x218c3ec8e4b112e 0x20c08780110002) (w 0x1af43578793002e 0x20b473387491d12 0xe0c02d8abc802f 0x1abc38888630106)))) (q (q (q (w 0x5e00b882d0002 0x6449f842b0f7d 0x1bf40088dc70033 0x39202dc0171d12) (w 0xec442d862903ee 0x201c04183831206 0x2c401f882d00b6 0x39202dc0170002)) (q (w 0x7dc1d780838762 0x226314885d12c2 0x23e23c806710ed 0xb4459a406b80d6) (w 0x16543458cd9096e 0xc847258bb70456 0x26643b899b08e6 0x262055c15b0471))) (q (q (w 0x28fc0558e4b1aee 0x21dc22784731336 0x23c43180390642 0x1c3c098893e8133) (w 0x1c440478099054a 0x4030882d0d5e 0x5c02d863900d6 0x20a030c011005e)) (q (w 0x218c04489610706 0x240a035c62903ee 0x1ac42a885d0362 0x444168e890dda) (w 0x16c00b8001005e 0x36e202dc63900c2 0x6400840619c96 0x76c72587d88033)))))) (q (q (q (q (q (w 0x6404787c1024e 0x4474486fd0c72 0x13c74f4019802e 0x2e1c36c85a301aa) (w 0x2c2c1d882a70552 0x240c1c1838700fa 0x20b443888071bae 0xfc02d85af0162)) (q (w 0xbc74486bd0dfa 0x6400b86290002 0x21dc23c87c0802f 0x218c48182a50556) (w 0x6400b882d10e2 0x60088001005e 0x1622008c8db0af5 0x14c409d848b0306))) (q (q (w 0x1b241c086a70f1e 0x1abc3888e670ea6 0x27442388db0fe2 0x1f04155828e802f) (w 0x1a1443a40199bae 0x2430987f0805f 0x236c5e4403f83b2 0x14dc1528876809f)) (q (w 0x1ae000881c80b7 0x11a43cd826f0a6d 0x42c1ea87c10572 0x30fc41684e909da) (w 0x1d443bd89e10d46 0x1ac33c88390d5e 0x72a03ec5d70c72 0x214001820718ea)))) (q (q (q (w 0x1f443440838cee 0x214431c806b0106 0x20e33c806a80fb 0x22622e82ad0345) (w 0x1c041a640998b5e 0x16340d18e8d0b8e 0x118c22e86a3090a 0x1abc5c58d7b0606)) (q (w 0x20e47338753055a 0x21a403e80010106 0x5a44f1407d90a2 0x2be74c87f08157) (w 0xb5c64a835f0f82 0x1ac33c882d00fa 0x3a8c43840cd8c72 0x20b406684c10f82))) (q (q (w 0x44c61d407d80fa 0x1f41ea851d022e 0x1f0203ec63900d6 0x33642d83d505fa) (w 0x20e406680e70171 0x1f473387410106 0x6da03ec8690c72 0x16c40354083812e)) (q (w 0x45c312407d80fa 0x148c02c826a819b 0x153c0ab86ab1992 0x396700829a81b7) (w 0x35ec41683810fe2 0x21a431c807d00d6 0x19e470c883881e3 0x1ac03e86f311a2))))) (q (q (q (q (w 0x1aa03ec0f110d2 0x1f603e80f18cee 0x380407cc08510a1 0x4043df807c8203) (w 0x40631c8001103a 0xf545c0833d0695 0x1bac26080a6821f 0xcf419d40a78c52)) (q (w 0xf5428e8095021e 0x43e000881d0c72 0xa3c1188a2f166d 0x2f2457e807100aa) (w 0x2463684188237 0xe44d1869915aa 0x46c000807d103a 0x38042d586f311c2))) (q (q (w 0x4041568001103a 0x20742d8810f0c72 0x3514008411b8002 0x29c07381b310c6) (w 0x440e8e011d02 0x1f473387411d12 0x2e1c62a80088023 0x44c03881b5026a)) (q (w 0x20b44318d451156 0x1bcc74488e10022 0xab4000881d1c02 0x46c08786390202) (w 0x46000881d0b62 0x29e5e488db024d 0x184c080c5df0011 0x207406680a70906)))) (q (q (q (w 0x4431c800100fa 0x1bcc4688e18814f 0x29c008807d0c52 0x21a4000881d0cee) (w 0x2af415384f88023 0x1144279407d8f36 0x35841038e20814f 0x18e4008809500ce)) (q (w 0x214400b882c821f 0x1ac103810f0237 0x18e404a80671ac2 0x257c0dc410f8022) (w 0xa5c5c082c303d6 0x23044a58253028a 0x18e41ac86010c06 0x15bc428411d8022))) (q (q (w 0x4c63578751025b 0x4de5e4835311b5 0x1ac09b81311bd5 0x13140ab82c48263) (w 0x19e441c8c3f10a2 0x2142098c13100d6 0x1abc09bc75103ba 0x16ac08e81318262)) (q (w 0x47631c810f00d6 0x3342698c6d0011 0x39b209dc63900d6 0xc1038c7504ba) (w 0x441ac813b0236 0x4c408e863900d6 0x1872087c639021e 0x2ae0858c590156))))))) (q (q (q (q (q (q (w 0x1f64438890100f9 0x1d4c055807d905a 0x50435787111cce 0x1f0208dc5ab0022) (w 0x148c201897916f6 0xc6c4e881570a52 0x1c44428811b105a 0x399c35787330ea6)) (q (w 0x1ac2d580110282 0x2a5a08dc639021e 0x178c052840714d2 0x167c5b989010f42) (w 0x216c3ec88631bae 0x4430b867d105a 0x1bcc3b786af0e22 0x1d4c055807d0156))) (q (q (w 0x1f635787111cce 0x12e200cce030031 0x1f400c40a58cf2 0x46c74486ed10a2) (w 0x1f631c810f00d6 0x1ac4168e01002d 0x440a08136802f 0x214400b86af0b56)) (q (w 0x1bb442880170032 0x18e4087807d1d12 0x241402d401781e2 0x4423c87a31a96) (w 0x1f6072863880b7 0x280405183c71071 0x20b442384bf0fe2 0x1e4c35e874900fa)))) (q (q (q (w 0x14a43578e891cce 0x34c4000881d00b6 0x18e202dc0170022 0xb64307407d992a) (w 0x44074835910c6 0x115426640ab90b6 0x6e403f8071037a 0x244be82d10226)) (q (w 0x175c01982d71566 0x1e4c28580110c2e 0x3a2435e882d0d5e 0x20e4379876311a2) (w 0xa2422d84cc80ff 0x218c2cf8881042a 0x1dac055887100fe 0x216c35a8839079e))) (q (q (w 0xac41a083490cf2 0x23443b182a5056a 0x1bcc74c8a430cee 0x1f6402d87c10c2e) (w 0x1ac64a87f10702 0x18e400b8011112e 0xaac057407f905a 0x20b43e0807f00fa)) (q (w 0x40203ec01700b6 0x1fe31c8613019a 0x1cc438d845b0a69 0x180c6cd81e310c6) (w 0x8c413082a5042e 0x116474c878f0146 0x1e4c35e8749070a 0x399c25f87f10e22))))) (q (q (q (q (w 0x216c03f86af1d12 0x20b4008806b0b56 0x16c3e0807d108e 0x6203ec06b0cee) (w 0x1e6c376887101c6 0x20b400b80111d12 0x1f402d87c10556 0x20b43e082ab015e)) (q (w 0x35b200bc05b00fa 0x16e49d80199c02 0x16c57e850f009d 0x5c40e86390c26) (w 0x643e0404f8002 0x13c72587d903b6 0x5c40e80110c26 0x214200cc6390002))) (q (q (w 0x2f2457e8055007e 0x18e477e87c51c02 0x6400b8001103a 0x1f6444b80a28003) (w 0x7443c987490d7a 0x1fc43578e671d12 0x5c00c800117d2 0x31bc44040018022)) (q (w 0x16c2008c85d10ca 0xd5c000c06b0002 0x86455a83bc802f 0x150c29f862307ce) (w 0x21cc35189e10246 0x21443f8845d13d2 0x23442a588691aee 0x1bcc38887510ef6)))) (q (q (q (w 0x100c5a680010d5e 0x17a42f785f11632 0x412885ab0a66 0x214415086a28033) (w 0x142c58c8b4d10d2 0x1abc3a882510bae 0xfe00086f311a2 0x5841528b4d0a6d)) (q (w 0xdcc1bc837b0ada 0x216a027c00104a2 0x17a201fc019007e 0x64027803f0ca2) (w 0xb045cd40198002 0x13c3bd8c8d0c46 0x415288690d5e 0x17a429d85f1053a))) (q (q (w 0x9442d5853309a2 0x642d880010032 0xfe54d8bec8033 0x2dcc2f88d430dc1) (w 0x3bbc42d86af0ea2 0x1b84294888e809f 0x216c1188b730be2 0xdb45f688e90cce)) (q (w 0x41188869009e 0xbd406c885a809f 0x21440278839100e 0x29e456b404f90c6) (w 0x262454385591c6e 0x1560008161073e 0x406f8019009d 0x13c02a8b4c809f)))))) (q (q (q (q (q (w 0xc445f981ea809f 0x9f43e0852906ba 0x4d40b68daf13c2 0x457f820d100e) (w 0x3a2436986af0ea2 0x2c645a6885110d2 0x21c2027c04f0002 0x21a402ac85b0a0e)) (q (w 0x1fc2035c23110c6 0x214443881611936 0x4035820d1b8e 0x13e00c804f10d2) (w 0xde41a88bcf1361 0x203ec001162e 0xbac000407f85d2 0x2ae17680008147))) (q (q (w 0x2057c3990001 0x93400040d9872e 0x39612a800081c7 0x2074c2510001) (w 0x5bc00040f18cd6 0x43e0b680008203 0x208dc1610001 0x59c000411d82d6)) (q (w 0x4de1b780008263 0x209dc36b0001 0x554000414182ba 0x5260b18000828b) (w 0x20a5c1590001 0xddc000414d86e6 0x5561ba800082a3 0x20abc39f0001)))) (q (q (q (w 0xbc4000415986f2 0x37e06f800082b7 0x20aec24f0001 0xbbc000416185e6) (w 0x59e1b4800082c7 0x20b4c39d0001 0xdb4000416b8736 0x5be478800082db)) (q (w 0x20b8c8f50001 0x2cc400041798802 0x5fe479800082f7 0x20c1c95d0001) (w 0x282c000414f829e 0x6461a880008317 0x20c9cbc70001 0x5c5ed4195969e))) (q (q (w 0x66e1ad80008333 0xb8a0cec3890001 0x1cd400041a1802e 0x38607080008347) (w 0x20d2c9750001 0x323400041bb8616 0x72e64e8000837b 0x20e8c3a50001)) (q (w 0xfd400041d59796 0x76e659800083b3 0x20f0c3fd0001 0x108400041ef882e) (w 0x7ee504800083e7 0x20fec47b0001 0x23640004203896a 0x8466718000841f))))) (q (q (q (q (w 0x2109c4bb0001 0x132c00042159ab2 0x8ae2788000844b 0x2119cded0001) (w 0x29f40004237934a 0x8fe53f80008477 0x2120c52b0001 0xc140004243960a)) (q (w 0x9364a18000848b 0x2127c4a30001 0x220c00042519caa 0x956650800084a7) (w 0x212bc9d50001 0x22fc000425d9b7e 0x98e297800084c3 0x2132c5330001))) (q (q (w 0x151400042678a7a 0x41e083800084db 0x2137c5470001 0x3ad40004271971a) (w 0x9f6546800084e7 0x2144c6070001 0x2c54000428b91ee 0xa3e7598000851b)) (q (w 0x214dc5670001 0x15c400042a18ada 0xad654780008563 0x215bc5050001) (w 0x272400042b99746 0xb1632480008577 0x2163caff0001 0x5cc00042d38aea)))) (q (q (q (w 0xb66787800082e7 0x216dcf0d0001 0x17a400042dd8b9e 0xb8e2f5800085bf) (w 0x2172cd830001 0x83400042e98be6 0xbae58b8000841b 0x2021c0430001)) (q (w 0x25cc00042ed9b42 0xbc64c8800085df 0x2179c5f90001 0x79400042f58bfa) (w 0xbf626e800083cb 0x2180c6050001 0xa6400043038a2a 0xae01580008533))) (q (q (w 0x2182cba10001 0x387c000430789a2 0xc2e21c80008613 0x2116c22d0001) (w 0x5c173415382a6 0x51e0a3800085cf 0x70a189cc2b0001 0x231400041c3802e)) (q (w 0x12e00b804a8003 0x20217fc01705fd 0x2d143d74017802e 0x24bc32140819036) (w 0x2fe07a80bf0182 0x3064328c9b0fd5 0xbd407884a10589 0x218c2f0887081eb))))))))) (q (q (q (q (q (q (q (q (w 0xc5e379876f062b 0x207440380ff0255 0x1602095c8390a16 0x121c09543238582) (w 0x3fc503404f809e 0x4ae40383cf1362 0x292027cdc7009d 0xca6042800502ba)) (q (w 0x201a198c637067d 0xcc419dc0e71cee 0xca409a813702da 0xcf6042820701be) (w 0xca408d80550181 0x16c41188869067a 0x156027801910a2 0x6a45cd842718f5))) (q (q (w 0x3a2436980710126 0x81c05281351cda 0x21440428003000a 0x6402780550b62) (w 0x33f442d40199b8e 0x13e41c881d100e 0x106c1618a190a45 0x3a4057855503d6)) (q (w 0x1de41e2405582ba 0xb0c13685d10dde 0x26c424a80d903d6 0x55402a815d01d2) (w 0x103c2e940a583ca 0xea2060c0e906f6 0x15405280c103ce 0x11fc7338741009e)))) (q (q (q (w 0x640f281551362 0x2d2052c0e902ba 0x1c403d87c10e8a 0x201c29b81a9054a) (w 0x1f0205ace890da6 0x274429f81cf1372 0x29145f882690fe2 0xc7431e812f125e)) (q (w 0x1a4413d847f0cb2 0x358463584e5003e 0x1d4438883a71236 0xf8475287830d5e) (w 0xf0433d80b507b2 0x7942aa806f13d6 0x43c00480e902da 0x6409a811b02ba))) (q (q (w 0xdc2808f1a816b 0x5741528967199e 0x1ffc5b78800806f 0x1a4423f81a90cb2) (w 0x2d463584e500e2 0xf6401b83a71236 0x1e0c74486d313d6 0x57408780091d4a)) (q (w 0x19ec074813502da 0x2dcc40040378032 0x17c403881a90ffe 0xdc0f588e30aae) (w 0x1b4c118801903ca 0x57408780091d12 0xde074813502da 0xf8c03881a9100d))))) (q (q (q (q (w 0x2d674486d30586 0x19c4038ac50351 0xdc05a85d30183 0x3a24369801903ca) (w 0x4d40ae810f0012 0xde052885101d2 0x29623f8e9d009d 0x16a401b8487058a)) (q (w 0x1a1c39f40b581d2 0x17ec0f582c31826 0x19c19185d2825f 0x11fc732812f0ade) (w 0x5b42438839009e 0x1d0435787510236 0x2d408780091cce 0x7942d4803702ba))) (q (q (w 0x1ff2027c0e90032 0x1b4c02788150e32 0x20e405a81351d12 0xafa01bc037090e) (w 0x26c423f8ea50f06 0x4dc168815d01d2 0x121c052404f806e 0xdc09b804f1362)) (q (w 0xa8201bc0e902ba 0x5340ac837b081e 0x2960c783a8809f 0x2943a2855305c5) (w 0x7ac0c1829d0442 0xbac50780d70afa 0x2960a98241056a 0x2d635787510635)))) (q (q (q (w 0x1b4c3fe8a1d0f6d 0x7cc0338e89016a 0x13c05281350236 0x640f285ab04ce) (w 0x1c5c54b412f806e 0x60c3ab812c8307 0xb0c14784871072 0x46c15082a500ce)) (q (w 0x4b60a6815906f6 0x377c0e5864f0465 0xa741b2820105ba 0x2ac0b0857d03d6) (w 0x640f2812f025a 0x7040f9412d806e 0x399c35d80c0825f 0x6403e813503e6))) (q (q (w 0x62a060c12d006e 0x80400480590ca6 0x15f40f5829d145a 0x30402780ab02c2) (w 0xde00c81e5006e 0x24c12280a505b9 0x46c0ec84930746 0x3a476f8b4d115a)) (q (w 0x4aa027c01903ca 0x22b40c4811b0926 0x20740278edf169a 0xde00c80370c52) (w 0x8dc15885ab060d 0xcfa027c0e9048a 0x6ec00482e9040e 0x6f40a6828f0752)))))) (q (q (q (q (q (w 0x40408781f301ba 0x3a42358255009e 0x106c0ea84b8809f 0x2962aa815d00aa) (w 0x19e405282730539 0xcfa060c04f06b2 0x4ae2e985c103fe 0x19e425c816304a2)) (q (w 0x30402780df02ba 0x87c0aa404f841a 0xa9406e82c3037a 0x371c027c5b1009e) (w 0x3582060c0370032 0xbd4103812d8086 0xdc060810f06ca 0xd0419d833e82c3))) (q (q (w 0x2d3409a82951d7e 0x6f415280c10236 0x640b082c301ba 0xb0c06e8313006e) (w 0xde00c803702c2 0x3763fe8ebb0fcd 0x3720c1c37b0299 0x19c01b8871016a)) (q (w 0x46c5a68161054a 0x23a200cc0190182 0x4e419240378146 0xdec0ab87f10a62) (w 0x278427d8e76816b 0x35d4423804d00e6 0x1ccc4348807103a 0x399c43186d30ea2)))) (q (q (q (w 0x3a400c8e890d5e 0x221c1f6812480e7 0x1cc31480b10312 0x83442880e90032) (w 0xc540b2886280e7 0x8c40748a948183 0x121c38c883881bb 0x205a092c8031036)) (q (w 0x2ca442141399d42 0x25140ce416190ae 0x13405f81c282cb 0x8244238e7701f6) (w 0x218c4348807103a 0x1ccc74486d3026a 0x1e0c379876f1cce 0x1cc2d581651d4a))) (q (q (w 0x51c49c418b8032 0x3a243698807103a 0x13427d418f8316 0x35d44238e7713c2) (w 0x1ccc0928807103a 0x399c43186d30ea2 0x63c0c58e890d5e 0x371c00c8073026a)) (q (w 0x3fc040407390a2 0x6440ce40818cfe 0xba4107412582ca 0x276c0e1418b9902) (w 0x4962d58124831f 0x121c41c8e71028d 0x64403881d024a 0x24c10782dc828f))))) (q (q (q (q (w 0x2d3445680510746 0x640748125028e 0x293c431405180e6 0x8240c741478be2) (w 0x218c20488a3027e 0x1bcc3b78e890da6 0x55c0cd418f908e 0x4e46e682310fbe)) (q (w 0x1d24423818f1032 0x64379876f1cce 0x1ec2ae413980a2 0x4e403388470f82) (w 0x6474486d300e6 0x2d40aa4139900e 0x1c64123813505a2 0x2d674486d301fe))) (q (q (w 0x2b7405a80671589 0x3a243698847103a 0x4e440384871072 0x357a039c0730032) (w 0x12cc39084a908ae 0x1a7c09f88a314c6 0x21c44fb88630e3e 0x1d4474486d3108e)) (q (w 0x207473387490d5e 0x14400c8073100e 0x1614428407390a2 0x1d6440383cf0d9a) (w 0x20740588189110e 0x6402880730c52 0x5944a4815280a3 0x16c400c85ab033a)))) (q (q (q (w 0x81c107407380a2 0x8c43f88e6d041a 0x211c4318b291b9a 0x1d24403804310b6) (w 0x64379876f1cce 0x16c4428807300a2 0x5a40f0401980a2 0xa6433d405183d6)) (q (w 0x31d40a940738032 0xe32058c60b05ba 0x47405881b51802 0x1a5205ac0730032) (w 0x7ac30484f70862 0xa3c0a680ab0c96 0x1d8c2dc885a8273 0x1c7c4dd86f3099e))) (q (q (w 0x1df4428884710e2 0x68c08381ed0272 0x5942ce800918ea 0x4d40a2814906ca) (w 0x20e4074860b0162 0x2d403980190532 0xb4435f81548163 0x15cc0dc8d770afe)) (q (w 0xb0c318410798ea 0x265422e85f110d2 0x18bc4318847089e 0xbd417981db00a2) (w 0x2d4039810701e2 0x57411880190162 0x1fc2028c81d041a 0x51442388630c5a))))))) (q (q (q (q (q (q (w 0x399c3a48051026a 0x214400c80b1016a 0x6e408182f480a3 0xdec021820d117a) (w 0x1c4403981070602 0x39e2039c0190d5e 0x15bc3be8c59187e 0x2074039814502e2)) (q (w 0x14435787511072 0x214400c8299016a 0xd4c178819880a3 0xbb403b87c5036a) (w 0x64050805080e7 0xa42e481d28143 0x1df414c817106a6 0x75c04a81b7028a))) (q (q (w 0x2840a281310292 0x640288073016a 0x13c07c402990a2 0xa400c829b023a) (w 0x45c63a81b8809f 0x1f8a039c09d00a3 0x25641a88310c5a 0x4c40a480cd0011)) (q (w 0x64027885100e6 0x16c3e2404f8052 0x6dc57e811300b7 0x64014804f00ee) (w 0x1f3c62c87b48033 0x2f9c17a402988be 0xb045ee404f81d2 0x26c01e854916da)))) (q (q (q (w 0x93c24f828b03d6 0xbac0a98b9104ca 0x644027807d056a 0x13e2d580190cf6) (w 0x1ce2a68bdf0a45 0x26c400c849500d6 0x64415a80e90972 0xb203bc04f000a)) (q (w 0x29bc1ff8297052a 0x30843c689c713a6 0x137c27080771336 0x125403980df09c6) (w 0x64407484b91362 0x640278005056a 0x152424c8520805b 0x72c3278490809f))) (q (q (w 0xb7c32a830280e7 0xa7413b857d05c6 0x1cb403982dd004a 0x54c122824105d6) (w 0x3d2012c01901d2 0x8740f5407382ba 0xbac0708a2d1cda 0x1f6040880680ef)) (q (w 0x16a4039865302b1 0x1da040c02d004a 0x204293809b80b2 0x16a4039814f0012) (w 0x135a040c02d004a 0x164473384e70e82 0x1534291841b085e 0x148a050c9b108fe))))) (q (q (q (q (w 0x3b543b940b19926 0x1d0426b84e7074e 0x5e420788391cce 0x153c3c6818d042a) (w 0x1d0426b84e70162 0x140aa837b1cce 0xc05089b108fe 0x642438839004a)) (q (w 0x26c4329802d0102 0xb401280810006 0xb60b388e8804b 0x4141da40818146) (w 0x5541bd80a1986a 0x20405ac6af0e22 0xf7c4ac408190d2 0xed41e084971aee))) (q (q (w 0xdec0f582c317ba 0x1abc388815503b6 0xbd4040867b0e5e 0x33600c812501be) (w 0x15f42728c3d17b9 0x28c06b8b5903d6 0x1cbc33d898d019a 0x6409282f50102)) (q (w 0x21a2040c15d01be 0x293401f40b5816a 0x10c2ab40b5816a 0x33606f81db03d6) (w 0x293454d81470d1d 0x20400280b5019a 0x8c400c8025024a 0x141c420408181be)))) (q (q (q (w 0x34b205ac83f1092 0x88c6b040cd9652 0x210a070c91f0ba6 0x3340b040b5816a) (w 0x8c405a8863149e 0x33609286f30ede 0x1ffc4008b290ff5 0x241c594884881e3)) (q (w 0x218c72587f11c0a 0x1abc3888a450a6e 0x38207ac6f30ede 0x3d415280f98086) (w 0x8c406f8081019a 0x20600c8025024a 0x28635787110141 0x832066c86906f6))) (q (q (w 0x7445ff40818102 0x336066830081eb 0x2072055c0ab03b5 0x20e4038810595ba) (w 0x399c35d848707c6 0x399c35d8104820f 0x41c06641059072 0x20405581eb0032)) (q (w 0x121c20840cd81be 0x7ac40380cd0582 0x33606f80810156 0x1ce476685110629) (w 0x17402280c50d66 0x1aec07f871915ba 0x1bcc3b78e670e82 0x4fc173404590d2)))))) (q (q (q (q (q (w 0x7b46b040c581fe 0x31656e80c500e2 0x3d640980f5103d 0x312083c081090d) (w 0x20e47448e670d76 0x204083886901ea 0x9420e80cd0462 0x265207ac15d01d2)) (q (w 0x200440487fb1406 0x4e610f8300820f 0x2a5c75f834314e1 0x4346378b0d027a) (w 0x21a407f8719008a 0x4e400584871072 0x41c07a82a5103a 0x1abc73387110d76))) (q (q (w 0x8c40408025019a 0x31440e404581d2 0x20e47338e890d76 0x7ac40382c3090e) (w 0x20402280df0156 0x1ffc61382f88157 0x20e40708071020a 0xb0c10f8212818b)) (q (w 0x121c05580c5054a 0x9407480df008a 0x24aa012c20d0102 0x367c0544045881a) (w 0x13fc36a8d151aa6 0x3cdc7078ac48103 0x6473b881d0352 0x9473386bb026a)))) (q (q (q (w 0x20456240a9900e 0x6a441c80e71e6e 0x641aa881d1cee 0x1d2435d8025026a) (w 0x201c05481251cce 0x92441c4081890e 0x204054c81d100e 0x68a012c025026a)) (q (w 0x207200fc01b003e 0x20e473386bb0e32 0x4a416085248103 0x61c0b581ef03d6) (w 0xe433d40ab81b2 0x3361e4885c818b 0x18604780610a49 0x3582070c11b0195))) (q (q (w 0xfac29240f580e2 0x57a086c30b02ae 0x18a44f68cff09ce 0x207431480ff1a56) (w 0xc8c0f5412586e2 0x201a094c0df05ea 0x9600c8025024a 0x2152092c24b0ffd)) (q (w 0x33605a8ee5019a 0x20e209cc23102a1 0xba40db415f853e 0x6d20b0c00918ea) (w 0xed20b4c16f071a 0xcb4168815506f6 0x5a46bb815f103a 0xa6474487170dfa))))) (q (q (q (q (w 0xd4c0b8415f804a 0xa945224169804a 0x3a2438b8625074e 0x52409881690012) (w 0x6d20afc02502be 0x5a40c4c0250086 0x242c3ac8e0482d3 0xa94436844f1686)) (q (w 0x5b40948ba904f2 0x120c46989a3074e 0x51400c8d77112a 0x39c05c801d18ea) (w 0x399c3a080090c4a 0x57c098814902c2 0x20e40b48189023a 0x120a00ec0250532))) (q (q (w 0x51400c801d011e 0x5a4012815f0312 0x29ac3b48e60803b 0x1f9479089c4804b) (w 0x1d24012808f9092 0x57e74487171cce 0x8dc18485ab1291 0x640198153048a)) (q (w 0x220a9c0e9003a 0xcc0b0c10f0202 0xce0a9801d0032 0xcc0b285ab0b61) (w 0x6aa019c153003a 0x19e400e40f581ea 0x1a343cc864682a7 0x153429180b114f2)))) (q (q (q (w 0x5a60ae89b10032 0x2c2091c1230da1 0x218a058c78d0a12 0x14a441c8011196a) (w 0x48c05883bf0e96 0x9740f587f105f6 0xacc19f81ed03fe 0x290c29b8341042e)) (q (w 0x1e4c43483210032 0xc2406f81530d5e 0x26c417a849b04a2 0x740fe837b02ba) (w 0x462d4807302d2 0x6400882d90195 0x12e42d840118066 0x740ae8011000a))) (q (q (w 0x12e2008c03302a6 0x5640b18b030136 0xcc0a98011046e 0xb40ad4011803a) (w 0x39c07a402d80fe 0x14dc1a082a5067e 0x1ce73386bb1486 0x26e16d8e810d11)) (q (w 0x1bcc3b780f100e6 0xdec0f581ff0b62 0xb40aa81db0002 0x44019801d0032) (w 0x1ac2016c0df0462 0x1fc40f183cd010e 0xacc0f5825d05f6 0x290c29b81ff042e)))))))) (q (q (q (q (q (w 0x37c43488a300e6 0x8c405a8e670d76 0x67c076408786f6 0x399c3a08629019a) (w 0x21e2d88231010e 0xbd4314820700e5 0xdec04380bb035a 0x1aec05a801902aa)) (q (w 0x8c473387490e82 0x2c92043c01d0b62 0x2203dc07b08c2 0x21c09240b1840e) (w 0x4401681530b62 0x1f02043c033003a 0x21c0de83090646 0x54c2d8812500f6))) (q (q (w 0xcc06f815d005a 0xb6008801d10d2 0x55c00c809b100d 0x14dc152829c810f) (w 0xdec0de81ff010e 0x640b9815102b2 0x6f204dc01d005a 0xc2205ac2c1057a)) (q (w 0x2d4169829d040e 0x4940ac807b0f82 0xb411b809b0cf2 0x7443480330022) (w 0x5cc0de81588023 0xdec0ff8072805b 0x37c0ed815503d6 0x1a44313802e80f7)))) (q (q (q (w 0x155c00d855b045e 0xccc19c8c1317ba 0x15f40b381bd0612 0x5a4078807b00fe) (w 0x1bcc3b780610e5e 0x7400c80110b62 0x57406f82310066 0x7ac0bc833e8037)) (q (w 0x58c09582950586 0x54c4d884b901a2 0x57406f801d0b62 0x7fc14a85d2805f) (w 0xdec0aa407b81be 0x15f407c409b80e6 0x3c403d809b00fe 0x8c406f801b005e))) (q (q (w 0x16c4379876f00c2 0xcc00e80190022 0x14dc15285d48037 0xb40a8802f86f6) (w 0x184019801b08d6 0x4600e80190022 0xcc00e8611190d 0x64008816d01be)) (q (w 0x32040868e768037 0x2902016c13501ce 0x237c28b89bb07c2 0x26e73387490a52) (w 0x1aec0d4800d1ced 0x83c5f4400d9cce 0x51c349809b001a 0x211c0168331040e))))) (q (q (q (q (w 0x4d4379876f01e2 0x7409b815d0462 0x440b680df0066 0x742d8801b0032) (w 0x358415283b8801b 0x39c00dc33f0682 0xb60d48e7700e2 0x16c4006803300d5)) (q (w 0x1a0c4e1400d803a 0x64087854d135e 0x1ae008816d0066 0xc7c33386871aa1) (w 0x7ac17a8c130192 0x7fc1038295066a 0x39dc03880e70036 0x1c5c3b780f10352))) (q (q (w 0x399c74486f30d76 0x4d4019872f00d6 0x5b409b80df0462 0x3433c85b100c2) (w 0x6e00e80110032 0x1c5c73386bb0059 0x4dc09a88071d12 0x6c03d801100c2)) (q (w 0x74019800d0032 0x34097814c801b 0x4ec474401b8022 0x130400c402d80fe) (w 0x2b2c63d406b8066 0x21c733874900e6 0x2bc03581eb03fe 0x4d4016814d06f6)))) (w 0x5cc019800d0022 0x742d88019003a 0x5b 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139100167577754),(6,126455314104366),(7,517972787932028935),(8,126454441656366),(9,15975096566455256473614),(11,309519466273487145732711694368),(12,15436873774),(13,8486488660091926331424),(14,15436529710),(15,129201811284014),(16,4381532852081048213366829793575056),(18,856730678145897723134166622234),(20,65892323841652011708325912),(21,8523215511754665517102),(22,1139542662556401710),(23,76171219020333935337209888),(25,15772467246),(26,824251650810216583),(27,626470204061502298493289652339),(28,1761313),(29,4132543590057722085416),(30,1139534415481421978),(31,5132043911671826842771677682745459),(32,4125806660891980966550614464600133954858975238),(33,1171502),(34,32341532920513759419711494),(35,111233499189736339107340305),(36,9335137998014946549874),(37,32040334496790677406572567),(38,100955857984391784306040843),(39,1013430326977052786),(40,824246153319079982),(41,1134993977985957921),(42,5132046383018470438425119966519342),(45,8264965591175064076321),(46,47834259308566),(48,1085491215857991713),(49,8892366527523834789912),(50,1062963870932803631),(51,132503030603822),(52,131944549711903),(54,131951999451169),(58,123705595404377),(59,93468824289326),(60,25840670990353),(62,594266230811594691050371022862),(63,12282405043),(64,963870377963151386),(65,87421241876526),(66,1080990366688133217),(68,508962839495827488),(71,792357795512762158821604253728),(73,79724190687278),(74,856725237389674878262953295898),(75,87420772114478),(76,1040393642839498784),(77,76472860120817210272989190),(78,8486484159240810315873),(79,1139534415279669281),(80,9335065911276333400096),(81,12148170899),(82,42041724006834579503318115871206826030),(83,15054128499941815091225),(84,963870386418876442),(85,31406601807865855562897331340244795425),(86,1139534415011225745),(87,16980091061),(88,824250550828744750),(91,454634856566628982002297133503377056088078),(92,12618608894186114179094),(95,916146359717950851494646571027),(96,13356577745129303842858),(98,126456051949601),(99,104576695600647841765367834),(105,120407127719969),(106,58830448975883),(108,12685058205),(109,8302021208909404045359),(110,76171182081803193366085678),(111,11611234350),(112,1013430323286073377),(113,15772000427),(114,15771984011),(116,15771983918),(118,69521536644522289744044058),(119,15032655903),(123,1013430323286065185),(126,6937141223661031260738377006440475),(128,14698111115),(130,963870377963151374),(131,76171182126839188766933022),(135,14698111123),(136,111230030891126848917733406),(138,69521278227975674916429849),(141,14698127515),(142,14698143899),(144,1085487363003785247),(146,623992510446763290639387746334),(147,10470162465),(148,810741950969946158),(150,11812519982),(152,10671579275),(153,8634085152665811779610),(156,12617728043),(158,1441214006856851488),(159,1288059732145463303),(160,10537361547),(162,10671595675),(164,10671579283),(165,10537361555),(166,12617924778),(167,93468824330354),(168,12617859226),(170,12617924762),(171,16980091037),(172,11946770586),(174,11476754478),(175,41875428490861115331068056646761840666),(176,14698111110),(177,12282388627),(178,1058470171877007406),(179,12685041835),(181,12684992669),(182,12684976283),(183,10671562899),(184,10671579270),(185,139103321907373),(186,1080949682677350433),(187,3383607),(189,10671595662),(190,856722215074679958388804870170),(191,120407194779790),(193,11946770493),(194,9298212975319790280791),(197,71032435394429564788752430),(201,103366375194771),(202,12617769114),(203,856725237611053799005921927194),(205,103365905563694),(208,168229104672791),(209,129203757498414),(210,14429708435),(211,557135886064202096774431907871),(212,1288047087694594062),(214,104584702257691367991140371),(215,716157013214765191),(216,8892366595144202723375),(227,1441182120482643985),(234,120410080772243),(237,139100369076378),(238,12987642854854053601312),(248,31131758528153741401669642),(249,986385086827159598),(253,986405975736017011),(257,828762947421626414),(260,128658296430691),(261,127004801294382),(263,10537361542),(264,12617769117),(266,1135006074090520730),(271,12683968544),(274,1053940179675463727),(275,15533140358010034118678),(277,8633769856713981050927),(278,12147990675),(284,981870490338148385),(285,846778446986428531),(287,846776797584769139),(289,129204562944139),(290,129204562903086),(291,53194765430097064021450774),(294,120960977617055),(296,128657558528147),(297,100616723710103),(299,139104060088490),(300,70730241085224981237751855),(301,1053936882281431087),(303,139104395567159),(304,139103322202271),(305,1053945678844493871),(309,648596970684858415),(311,128657558495279),(312,12617703571),(314,131957033541800),(318,8670789457197181001843),(320,307043890308155370335036063782),(321,626470506330044350028774793263),(324,129205234032779),(326,120410617757855),(330,97318256042030),(334,96768433111086),(335,100065759387671),(337,563003281882980378),(343,132506252402845),(346,819748601005752435),(347,139100167594141),(348,132506923581613),(349,120409141166239),(353,132503030800430),(355,1139510772894089331),(357,1085458772748656655),(358,131953543487535),(359,131953543487632),(363,8670956120620299018355),(365,1139514620178006049),(368,106394770366087587489914912),(370,139104395952301),(373,12148097178),(374,16979845277),(375,120408470012063),(378,94018043166766),(379,819754100241612915),(380,56630687907854),(382,8671010126431492587566),(383,4206132396423546994706),(386,10671595670),(388,100617327558790),(390,1918682085887265816582),(392,9335043393282626437235),(393,1139511322582794408),(394,13356577745122257092650),(395,1135035756541722666),(403,534854177456031129846848569479),(423,1049465718582886446),(430,765704855117422638),(434,792727003308638254),(435,716157012946329734),(440,10604478497),(473,175925887434800),(474,175925887434784),(475,25840670990362),(481,581898015048859899945064489075),(483,139103322169489),(484,4612203991214515216415),(489,981847946591658006),(491,83568722632727),(494,8892371099301103083566),(504,6288116497256650051988519800659990),(509,8043600154840147886167),(517,2535585957496460517387498265133062),(534,1080990366620311584),(537,1441214007192518703),(539,1040424983082360878),(542,26296202859673312393682958),(543,963870386419859479),(544,1053936882281472047),(548,183623811153934),(550,183623408467982),(562,111829881547431942942285874),(565,1085468126920122414),(567,391843407305375775),(576,563008783401017429),(577,85772108693537),(579,1761394),(590,120410953375858),(601,1558304301117038618),(604,70730241085215083955568755),(608,1139539363686473843),(609,93694961001327506592374815),(621,1540279456911376406),(629,138553499271261),(634,1040428280677720110),(636,871547570167695750361046581273),(641,9335110970919087186035),(646,57494912166270017776071752252234391578),(649,1558296054712647754),(653,797231153564221487),(654,87421510361134),(655,1139543212648308851),(658,86871620321313),(667,4026925088),(668,100953940049995807582715918),(688,1085494515199189038),(690,1139527816330846322),(695,106394769987741230205427744),(700,1080943079433035808),(702,132503232192558),(707,118208171581585),(708,1585320401323098144),(709,1585320401323032608),(713,123709554401361),(717,1085496718316118062),(725,15436898419),(726,15705333875),(728,1499250),(729,1080943079164600352),(755,104581381609640741120475162),(769,1139543212648317146),(774,1139543212646965297),(777,100615985537171),(778,130872344544542949781004310),(780,72544035498868365467181078),(783,1085458779393286190),(786,87421241843758),(788,704545),(790,12765628837499559452698),(791,8265123215509063073824),(793,6715330999843625779233),(800,70730646931578211273465906),(802,16443531378),(806,9335002864184515059827),(808,15235178610),(817,563012083009585200),(823,1711436585126035516),(829,126458199982195),(831,17594266599438),(832,2066251526631850164238),(837,30790016974870),(844,129207784169611),(849,62128917250080),(852,213856219643910),(855,413),(856,222652312666118),(857,224851335921670),(859,3449143),(861,3514655),(863,12684034080),(869,3383583),(874,123709487816849),(884,463901001343385614),(885,139103322177681),(886,3547439),(889,424),(894,3547447),(902,13208332681419566800943),(907,3547457),(910,4169401060405654667278),(919,1139543211977056371),(921,3514703),(925,139104395993304),(928,3514711),(932,3514715),(937,3514721),(943,3383655),(944,3449191),(945,3481959),(950,3416427),(951,3481963),(953,100065759166496),(958,1135030266030686301),(961,3449203),(966,123709890977992),(975,1139543211641512051),(980,702640715096104976),(994,123155772538913),(1006,2029358041783033077782),(1032,963870386016215063),(1051,8043483056850581782560),(1083,132506252345520),(1088,517972787932479526),(1092,1630361895557537869),(1098,981870490875019297),(1105,1288079523354763275),(1106,53332488618016),(1110,123155906691105),(1115,981871590655082529),(1120,1139543212648317130),(1127,12987070831177367224352),(1136,3481903),(1139,16926990828142991851642902),(1141,463901001410535438),(1152,25841274978329),(1155,68722698223645),(1157,1135035759427665981),(1162,1085497268004847784),(1166,131945422250016),(1169,94018915745931),(1173,1918659564040838266886),(1177,55616786497414924738887814),(1178,1892438),(1181,123155504037921),(1182,517972787999858726),(1189,1139543212648317098),(1193,1859767),(1194,116009148301459),(1206,25840670990358),(1208,1085497268072218825),(1211,1135026963334570077),(1215,68009751991583457846370444),(1216,131951059410991),(1218,131953677353057),(1227,1914056233065988110),(1230,87421510361227),(1232,15101264077),(1233,123709421101208),(1237,8486186851289478258712),(1240,1053962723422060682),(1250,1441220603993653277),(1255,123709622419609),(1270,123709554925713),(1279,86441553801710807428620317),(1280,12765664863547799822362),(1286,11437373169657520209951),(1288,1504255606821888014),(1289,30789479956497),(1290,15101239504),(1300,224858516987944),(1301,3210111812980367835146),(1310,896339319089546933522122850346),(1313,4026990624),(1316,104580717121460849665589264),(1323,118208171483271),(1333,517964540790104090),(1348,132506990739537),(1355,175925887369248),(1366,1441231049622675488),(1375,58830449360938),(1378,9663930383),(1381,856725237389422654143160631322),(1383,968361341395017863),(1385,66194370657973198062354454),(1388,9335115471219240435867),(1393,17044175241230),(1401,100615985512595),(1403,563008783400542234),(1408,9335137998014410047640),(1409,8080637785666051260531),(1412,14020966716625668972576),(1414,1824007878944710662),(1436,6715263409007521685530),(1446,123155906789409),(1451,1135011021960085660),(1452,98416425255046),(1453,8892393607402762928297),(1454,1035927973074952206),(1460,43985163116575),(1465,517973337956999210),(1472,100615985488010),(1474,963870386017198219),(1476,8486511180284925698087),(1477,62126165450784),(1479,391843406298734606),(1482,32989040082969),(1485,131956428898385),(1486,12617969311018801094687),(1487,1058469622188712090),(1490,9298244509318241558704),(1498,711653962940539014),(1502,3948067150367910387726),(1508,100615985512601),(1516,4169401058204483706912),(1520,8855256894083166822423),(1524,16979820577),(1527,1837530227665338408),(1532,64684246680382504472559750),(1535,8633895941007986835498),(1537,1135030815786868892),(1543,123709286916241),(1549,9298244509318174744777),(1550,96768432128015),(1552,1085491220020134100),(1553,1139544862318485692),(1554,103916265455784),(1563,131955691233424),(1567,123159664853081),(1574,123709756252314),(1576,1288055334098952214),(1580,87421443252359),(1585,1134986279256858705),(1586,702640713217220636),(1594,87420772081710),(1610,123709756268701),(1628,69519064483545852848431127),(1629,819742003801505815),(1631,126456051392551),(1634,11437373169657520111647),(1643,1035914785915191329),(1663,123705595469969),(1688,132506252443793),(1691,8486322008206566809616),(1700,123323641973908741550309414),(1702,9298244509318174343337),(1707,856725237389530740534217719834),(1723,12215058489),(1730,9664077871),(1734,1135039057962598461),(1745,134702188298408),(1754,8855473083357954695207),(1756,86871888756769),(1763,15033679905),(1767,1013427577862815896),(1770,108203104088588605979025455),(1780,8486511163792654278743),(1781,1499222),(1792,100615985438855),(1794,1135033560404377661),(1802,132506252083345),(1804,12323460948324696907823),(1805,1558330690402746459),(1806,12323506031602050981935),(1820,1035914782559707169),(1838,1080950779504091151),(1841,981871589849776161),(1843,428),(1846,93469629595694),(1847,14315231909132372639788),(1850,1892466),(1852,53332488683552),(1856,139103321661585),(1860,432),(1863,1053969871657287846),(1864,1139534415481356442),(1870,343),(1874,420),(1884,416),(1887,3758489632),(1888,10469253151),(1903,123155906756641),(1917,103371643899063401802555474),(1918,123155772473377),(1931,347),(1932,1504261105521393678),(1937,981863889644036127),(1943,7505070978810781671668024774901776),(1944,10604445729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x4400c80e10035 0x1ae33c81248037 0xa940358c1d0351 0x60c73386bb0a6e) (w 0x6c0068011026a 0x6e00e8033005a 0x241ae80350a49 0x61c06c816b03d6)) (q (w 0x440a0814b003a 0x201c0df87f1029a 0x39b200dc00d0036 0x399c35d81a900e2) (w 0x3409a8339005b 0x7400d88070022 0x6c07080ec8037 0x4409a8019100e))) (q (q (w 0x7aa00dc01d0b62 0x5cc0a68035815e 0x534235802e80d7 0x6c030846b00d6) (w 0x6400e8033001a 0x58c2be83648033 0x3400d801900fe 0x64a006c011003a)) (q (w 0x80c24183410d7e 0x5745c082f5060a 0x74028851d1792 0x660ac8011801a) (w 0x20c04b83371cd9 0x14400880190612 0xbd2008c00d003a 0x4c40a48b810c4a)))) (q (q (q (w 0x6600e800d0022 0x640b88c751cd9 0x4409881490162 0x211a006c00d003a) (w 0x1fc4403881d13fe 0x201c562807c8023 0x2b1200cc1db0252 0x4408280d90252)) (q (w 0x1aec1188019020e 0x57425c88391cce 0x9140aa837b0cea 0x4a46dc4019801a) (w 0x1eea00dc1db0002 0x4a479187c30792 0x6fc0e487f101b2 0x12e400c801b020e))) (q (q (w 0x3433a883902aa 0x66122815d0462 0xacc026813f1255 0x214443482170686) (w 0x201c40e8a430a6e 0x399c39986bb06f6 0x6e0aa80190176 0xacc18a813f0089)) (q (w 0x290c29b88630686 0x201c050881d027a 0x399c35d823106f6 0x1bcc3b78e890e2e) (w 0x6c43480bb048a 0x2fa200cc1550032 0x3dc06040018002 0x914379876f0462))))) (q (q (q (q (w 0x646e388690002 0x60ac800d1cea 0x7544348403062d 0x6e3c685208033) (w 0x3a40b380df007d 0x3a40b380df006e 0xb8400c84b8803b 0x399c3a9867510a2)) (q (w 0x35dc67f82ce8033 0x207407f8a0d048e 0x20e425c81070022 0x399c35d82f70cea) (w 0x7400c8e890dfa 0x8c4074815d02ce 0x46006800105a2 0x35c43489b10181))) (q (q (w 0x1dbc00e80110033 0x40ae82310de6 0x74000401181d2 0x12e4060806c803b) (w 0x1dbc01c815d0462 0x1dbc00c80e90de6 0x8c4008801d0de6 0x6000815d01d2)) (q (w 0x60008e750019 0x7aa008c5bf0539 0x1da00cc2c705d6 0x6000801d8086) (w 0xbe5d285bd0259 0x12e2019c2c31a99 0x3a40ae800d0cea 0x2e7430a8742806f)))) (q (q (q (w 0x19c4998d77187e 0x207407f802f052a 0x7ac18c8c25100e 0x20e406f80e90066) (w 0x207474e8b9c805f 0x306c3c68c2109ce 0x126c24f8839005e 0x11fc01b800504a2)) (q (w 0x400689b100aa 0x3a4403815d01be 0x19d41ee81ea805f 0x211a01fc0df03b6) (w 0x20e443888630792 0x554403802f0cea 0x407485ad007e 0x2ffc409402f801a))) (q (q (w 0x201c1658b8e807f 0xbd42f8820b007e 0x7ac6d180a30d1e 0x19d441c83dd014a) (w 0x37c1188001001a 0xbc0b380e90b5a 0x19d40c28838807f 0xcc0f580a3006e)) (q (w 0x4006802f007e 0x7aa017c0e901be 0x13d41ee82f5045a 0x1845a688ad00ce) (w 0x37c2d6802f0072 0xbe000800d01d2 0x1584175859b03d5 0xce017800d0002)))))) (q (q (q (q (q (w 0xbac2be834f1749 0xbc2b0801902a2 0x39d40008033001a 0x19d40544001801a) (w 0x660008135001a 0xbe08d84c11699 0x89c273809f032d 0xbc56580ff039a)) (q (w 0x34a017c629026a 0x292473140338236 0x1fc42ca89ed0a52 0x7240df84e701ba) (w 0x2b2c07f8227039a 0x3a943a4802f0066 0x64314881d1cce 0x660748001026a))) (q (q (w 0xce41c8b39100d 0xbd410586750c3e 0x409a800d021e 0x4d404040378032) (w 0xfe000800d0cea 0x20e401f8f171595 0x409a800d0cea 0xbd201bc03701d2)) (q (w 0x22b40a5806709ea 0x6401b8061169a 0x3473a8001001a 0xde0b080008033) (w 0xfe10580431cd9 0xde01b800d0032 0xb2021c5bf0345 0x59409a88070b7e)))) (q (q (q (w 0x340008019006e 0x2040888e8e805b 0x19d473680270126 0x1abc3bd80090416) (w 0x43c08081f3054a 0x640008135001a 0x14340064045805a 0x1aec0228001026a)) (q (w 0x1360168e670e92 0x1d240268acb1269 0x3401680451cce 0x373a016c001026a) (w 0x95c0f540459806 0xfc004404d8c02 0xdc008816480a3 0x4600680010032))) (q (q (w 0x156423877d1401 0x440338bb50085 0x34000803702ca 0x3400c803f005a) (w 0xd601a819a8023 0xd403386750065 0x15840008135058e 0xb60068019005a)) (q (w 0x218c4238af70fe1 0x504028403390e2 0xdc01680330296 0x409a800d0022) (w 0x2ac11f40118032 0xbf40c5801f059e 0x52c0a0820f06ca 0x41b8800d0236))))) (q (q (q (q (w 0x22da00fc0110032 0x1fc402980c702c2 0xbc3148135041e 0xb67528e670e92) (w 0x3a3c456822904e9 0xd9473680270126 0x7c01680050416 0x207400c8001001a)) (q (w 0x184456401f8022 0x19c0a58364804f 0x7c0308027169a 0x39d400c80010022) (w 0x60068677001a 0x37c008c02b1ce9 0x6600e8001001a 0x3406f84370011))) (q (q (w 0x4400081490262 0x19dc000800d0032 0x32e43454001801a 0x3675286b70656) (w 0x6a2008c42d0001 0x214200cc67f0096 0x22c475401d813e 0x201c40e885b055a)) (q (w 0xcaa00fc00110d2 0x39ba013c2d50686 0x2afc0fc84250d52 0x1bcc470829316e6) (w 0x404580188057 0x6673386bb0bae 0x216a016c08b0001 0x6640e88070032)))) (q (q (q (w 0x86411e86b31a91 0x23ac37480bf01f6 0x16d475287830cfe 0x22c379876303ee) (w 0x430b820910c6 0x6440e880710b6 0x8d401d4019803e 0x7e47586e90432)) (q (w 0xf9c10c86b317dd 0x220449e8291002a 0x6fc0e28062802b 0x31400c402f9c72) (w 0xce4cb86f28033 0x2b6201ac6b70985 0x252c30088c102da 0x220201bc5ab0c06))) (q (q (w 0x86c020403b8502 0x1e0c00782871d7e 0x8d475287611baa 0x1bf40fb80270076) (w 0xab400f400f9d12 0x1bb4013800f0522 0x37541f38e890dfa 0x7dc4408ea50ec2)) (q (w 0x19fc07f8934801f 0x20744038019005a 0x1a0430683b4803f 0xb64b68000804f) (w 0x201dc677003d 0x5201fc80700d2 0x167c06a802b050a 0xae74486ed017a))))))) (q (q (q (q (q (q (w 0xaa427c8a290769 0x1d44020c0a7054e 0x100c17c40438e22 0x21c442d88c11bd6) (w 0x7c000808b0b56 0xaa025c03b007e 0x218c42d8013054e 0x3a2404583b712da)) (q (w 0xfc02580010c2e 0xf3c05b402b8076 0x175c2858deb017a 0xc32025c0010116) (w 0x13ac04e8b090016 0x228c70a867d10a2 0x1f04152804b108e 0x1ccc35d80790026))) (q (q (w 0x1abc3c987171cce 0xedc42d80bd026a 0x4744808b12da 0x18fc0d08a428097) (w 0x1ac432e838f0dea 0xa9c00a81f903e2 0x216c104801301aa 0x22c752878310c6)) (q (w 0xedc05e8e890dda 0xec015804b12da 0xfc30b801f0002 0x233c4384013900e) (w 0x3ba00ac851108e 0x6fc3f8811b189a 0x73400e401f8026 0x144c2c98448803b)))) (q (q (q (w 0x1741f283d10816 0x22c4238489035a 0x1d243a087330d76 0x89c27380011cce) (w 0x371c31480ff1d4a 0x89c273801d10e2 0x207407f801f1d4a 0x642d780130c52)) (q (w 0x3b0400940198cee 0x1b467f8e18803b 0x399c399801d1e62 0x6400086291b8e) (w 0x69c6e3401d8026 0x7c0908b69089e 0x6400e802f079e 0x4e00986290002))) (q (q (w 0x18d200cc1570505 0x4c403401d8592 0x6cc011826a8027 0x7a412d401f836a) (w 0xae11282b505ee 0xad2017c0910369 0xee15680330462 0x3bf43e28c5902e1)) (q (w 0x224428403f828a 0x4434842d0b5e 0x1464c2884e8097 0x442880990109) (w 0x14602580510096 0x15e4019837b0271 0x6e40d7898100e2 0x4c0008051022e))))) (q (q (q (q (w 0x2e6c31740518096 0x21443518c3f18b2 0x4c40a480090cf2 0x14408e81450096) (w 0x2142025c8690026 0x93420185290e3a 0x5bc0688c3f051a 0x1c401c81fb0012)) (q (w 0xfc0d981b50046 0xea028c0130096 0x3a941138c3f0206 0xe4314800100a2) (w 0x6d403881b301ce 0x21a40258013007e 0x2bcc5e4805a8077 0x12c009803f0076))) (q (q (w 0x12e1c98c648077 0x241c33785f100c9 0x22942278c650726 0x14635787930efa) (w 0x14e009827d0011 0x161c43889c50fe1 0x399c3a98d7703ba 0x2202dce890e2e)) (q (w 0x17600982b51246 0x9341bd80d70575 0x39e438b8529076a 0x69461f8d771d12) (w 0xfec009805d02de 0x5bc0d28c3f1072 0x93202ec01300ba 0x1862948efb08fe)))) (q (q (q (w 0x34da02ec05d10a1 0xa4c33a80638556 0x1c474480330dda 0x408c8acf0372) (w 0x4c00282b50462 0x39c61f8ad280cb 0x7c41c81af18b2 0x4c00080650006)) (q (w 0x18c149406580ba 0x6e403886750066 0xad41188119159e 0x18e74486ed000a) (w 0x642dd8a890c5d 0xec00086030c02 0x20e461f83fa8033 0x19c62c801e80cf))) (q (q (w 0x403280630006 0x176428805d0026 0x2bcc00440638cf2 0x1ecc17c87b880cb) (w 0x399c39986771422 0x2c0c0dc840300e2 0x1940028117035e 0x174009806305ae)) (q (w 0x17433b809c80c7 0x254c301406980c6 0x399c3a981dd00d7 0x18c0348117035e) (w 0x18e02e803b0026 0x4c032867905ad 0x18e031885080d3 0x30fc4288ad31071)))))) (q (q (q (q (q (w 0x7ec0dc80e70216 0x413786790972 0x1b6031805d0026 0x1ce33b809d10a1) (w 0x1ee43da84650f65 0x3a943c1886308be 0x399c399853910a2 0x6e416880710cf2)) (q (w 0xc08b81af044a 0x4c000867700e6 0x1de6c2853680e7 0x174031806d00e5) (w 0x9c46bb86be80bb 0xaac79740638206 0x1dc0258c6280db 0x21442c5805b18b2))) (q (q (w 0x1d4c33a80370efa 0x4740a280011cce 0x4c01d805d02e2 0x47400c88508097) (w 0x211a00cc01300ba 0x6402a407394d6 0x399c3a48145026a 0x17408e804b1072)) (q (w 0xa8c3f240198026 0x29ac41e884900ab 0x20e400c80370efa 0x51409a803b0096) (w 0x66009805d023a 0x3a9461f83d7044d 0x14a403940379072 0x2ab41bd82630622)))) (q (q (q (w 0x1c5c12f803718b2 0x1d2441c8d571d12 0x31642b740379cce 0x355c01b815f10a2) (w 0x1d243a986751072 0x51409a80011cce 0x1740b8811d0292 0x12e00c80130076)) (q (w 0x2062007c59f001d 0x20543ef88130c5a 0xb4465f832a80e7 0x35dc521837b04c6) (w 0x8203bce890dfa 0x8ec32681e7061e 0xdec2738263047e 0x1dc62c8aad106e))) (q (q (w 0x4747448717028a 0x86098825b0232 0x84426800f1095 0x1cc0b8867d04be) (w 0x4740a28e670e92 0x316402d400f826a 0x1df42f3813300a2 0x399c3a48171001e)) (q (w 0x3e09a811d028a 0x1df42f3802500a9 0x3c41c8197006e 0x640258e670e92) (w 0x4d401d800102e2 0x17408e8149028a 0x3164028400f8026 0x39e433c8c3f10e2))))) (q (q (q (q (w 0x1ac3be800910a2 0x514098803b0002 0x4c02e811d0292 0x19e40074019801e) (w 0xde09880088043 0x25453584ef0051 0x1d24099858b0b12 0x2ca014ce670ea6)) (q (w 0x20dc04880310592 0xc6317844f0b06 0x12e426817d1065 0xc4c3cf806f0061) (w 0x12c4bb82e504b6 0x1d240b880290a52 0x3c00c80211cce 0x4c409a803b0002))) (q (q (w 0x4c02e811d028a 0x173400e81ea801f 0x17941e1822d08ee 0xbbc3e2828d01c6) (w 0x7c5ac816f01a2 0x403482d700a6 0x6d401180390076 0x66009800f0366)) (q (w 0xe4029816f00cd 0x3c0d981b50046 0x24ea00cc0190026 0x19dc00c401d811a) (w 0x179423b8b5a8033 0x86164828d0786 0x8408a86e91bd1 0x1f143ec822d03d6)))) (q (q (q (w 0x2440e816f01a2 0x2d640ac82311702 0x16ac15c8699003e 0xe401d80010032) (w 0x6d401180710c52 0x66009800f0366 0x8613781fb0971 0x24014c0570569)) (q (w 0x6cc01180670206 0xe40da80190042 0x660008013001e 0x2bcc5e4801d0011) (w 0x6cc0da80230032 0x4c01f8013001e 0x694009400f801e 0xa4015401980a6))) (q (q (w 0x6633c8018803b 0x79c4b882cd12fd 0x179403780298cf6 0x2d640ac821501c6) (w 0xf45cf8c0f0366 0x2554146801b0782 0x3c00c82d700a6 0x400f80130002)) (q (w 0x194009801905ae 0x66009801905ae 0xae37584e707a5 0x3c0d980e71072) (w 0x18c0d940318026 0x19201dc01300a6 0xa2201fc013133a 0x1ac4c08009043e)))))))) (q (q (q (q (q (q (q (w 0x6e2025c0130002 0x17b402c805184a6 0x90c1448b5704fe 0x4c025800901ca) (w 0x9ac0dc404b807e 0xfc02580070226 0x4c00080190076 0xc1403180528033)) (q (w 0x94a01dc0190026 0x184c004804b81ca 0x4c00c83050076 0x71c69b832e8033) (w 0x1bf43b68675147a 0x35dc7448eb90e2e 0x8c402f80e71d22 0xf1c00e82b50372))) (q (q (w 0x400c80130012 0x4a01dc00f0fb2 0x1ea43e1405586ce 0x35dc02dca131486) (w 0xee01d800100aa 0x284c5c586d50f79 0xec40e82af068e 0xee000800f0fb2)) (q (w 0xec08f801d0371 0xee00080190026 0x1c0d980cf0449 0x6401d80010026) (w 0x8412c80508077 0x1b429b402182e6 0x5440ac837b05a2 0x2e407381b900ae)))) (q (q (q (w 0x1e0c33b80211072 0x47338ea50e82 0x86009800f133a 0x21c43f88d85120d) (w 0x14202ac0db00a3 0x15405c80e7060a 0x399c3a088390cee 0x19e4004899d0042)) (q (w 0x4c00780190076 0x4c01d8af30002 0xc00f80008013 0xe0098009005e) (w 0x6cc08480530039 0x4c5e481b502de 0xe00180098002 0xc200cc04710d1))) (q (q (w 0xc007803904c2 0x11d4014401f8026 0x6c03783a90bca 0x45cf8c950a4e) (w 0x56407181950072 0x344007899d16b2 0x6d4011803f0c66 0x2400980030366)) (q (w 0xab4019401b803e 0x8b4022402190d2 0x11e443b82c903d6 0x38c00f801b0042) (w 0xfc0ac86330462 0x2403880390002 0x8c007899d16b2 0x4c00181b3036a))))) (q (q (q (q (w 0x44ce8b59044a 0x4c0d981b50046 0x9ac025827c8013 0x6cc0da80230002) (w 0x2e1200dc0130012 0x9ac02b803904a6 0x6d400481b30046 0xe00180010026)) (q (w 0x1c0018bc90039 0x6d4011800104d6 0x6c00480130366 0x1e00981710007) (w 0x20e4001811d0055 0x2440db80e714ae 0x2472004c013001e 0x28542b5401b9b1a))) (q (q (w 0x7669884791346 0x35dc0048b8b0036 0x40038e0114ae 0x3c001811d028a) (w 0x6041d9401b8026 0x3a2453582ad0e2e 0x7431481750fe2 0x38040048d77112a)) (q (w 0x400d803902e2 0x4740a28135001e 0x16ca004c0130006 0x120c00780010a3e) (w 0x240098003028a 0x120c2d9401b9aee 0x20e200fcd77028a 0x399c39986791c3a)))) (q (q (q (w 0x400d867700d6 0x240098003023a 0x4004848300a2 0x6e0098003028a) (w 0x97c13185290621 0x1ed43d7837b0966 0x7c5098a430f76 0x4d46bb8e670e92)) (q (w 0x400d811d0292 0xc0a280090906 0x26c423401f8026 0xb4432086590d22) (w 0x2a5c1a0837b067e 0x20e43e082ab1426 0x19dc74487170cf2 0x2c08b8313040a))) (q (q (w 0x7c0b9825b000e 0x4740988135001e 0x2424180010036 0x2e0098003028a) (w 0x2c0a2848300a1 0x4c00180010012 0x30dc193847c8013 0x1cec4d08599000e)) (q (w 0x5240a28e810a06 0x3c00980090006 0x316409380508017 0x514000800b000e) (w 0x1e00980090006 0x1ccc43180190f81 0x1dec74486ed1cce 0x1cbc4e7400b8d5e)))))) (q (q (q (q (q (w 0x2a00cc00f0e76 0x3c7408001000e 0x8e2007c0090032 0x31640288629004a) (w 0x4d4733874902e2 0x1c007811d028a 0x4c00180010012 0x121a003c5b10007)) (q (w 0xc73a40098006 0x206c6da843c801f 0x21445ec88031cba 0x30fc73a8edf1aee) (w 0xc00080091072 0x1b2c38880268027 0x10fc4038c510116 0x476f80130012))) (q (q (w 0x22c34040139aee 0x201c4348019855a 0x1594056401b9aee 0xc1b8852505b6) (w 0x6c580873a803f 0x4c004843f003e 0x4e00185b10002 0x6e3e383470fe9)) (q (w 0x7dc3e9804110b9 0x22c34088e71712 0x314436587510e22 0x1f24020881e8043) (w 0x1c443a88021102a 0x22c3408c510d96 0xcbc0bb80428043 0x8400040238fba)))) (q (q (q (w 0x20240fb80228043 0x1f1c3fe87f50ffe 0x6a010c0010042 0x2421f8021005a) (w 0x8600780131dbe 0x239c6da81f70361 0x22c00c8681103a 0x6424388108033)) (q (w 0x3c01080030002 0x3afc15380168033 0x1fd43ff880903ee 0x400980030032) (w 0x32ec0164013801e 0x4c00d80198006 0x1d0403a84da8027 0x7dc1e7832f0df6))) (q (q (w 0x149421f8d7719ae 0xe43148371103a 0x400780210026 0x62009c0030b62) (w 0x222200dc8071dbe 0x11343ad8a2b0b46 0x10245868f190286 0x33143e781f50902)) (q (w 0x1bf43b680c301fa 0x2b8c34587330e82 0x399c7448eb9177a 0x7c0e287db0faa) (w 0x149421f808b1aee 0xe43148371103a 0x400980030032 0x3ac19740138036))))) (q (q (q (q (w 0x1ffc00681f705fe 0x2e5437e82a7001e 0xc74489011d7e 0x1fd43e383470002) (w 0xc2d880131e62 0x18cc002822a801b 0x1f1449d8145133a 0xf2002c0030002)) (q (w 0x1f62009c11d093a 0x2144008801983be 0x5a008c0031cea 0x5e3e9839103ee) (w 0x1c443af870d10b5 0x308c3e2837b076a 0x16743288645056e 0x3400180010c06))) (q (q (w 0x6403085888037 0x1d4461f883910a2 0x3c73387410d5e 0x5200cc00d0012) (w 0xfc200ac6af0ea2 0x543ec83d703be 0x30fc41c8d770036 0x240078e890dfa)) (q (w 0x207400c80010022 0xb4414f868a8037 0x97c521837b04c6 0x6440e80150002) (w 0x20e461f801b000a 0x340088d770012 0x2e2c5f08618800b 0x560178bf88023)))) (q (q (q (w 0x146a008c0110001 0x97c02689150dd6 0x430080491602 0x7dc70240198006) (w 0x1bf41bd832f0422 0x40798e891486 0x1f6c00b87728037 0x20e400880190036)) (q (w 0xc0008e750012 0x5e0068d77000a 0x3a2437e8cbf065d 0x1f64000862901e6) (w 0xc00b8e751aee 0x540054017903a 0x3400b826f023a 0x2e00184870002))) (q (q (w 0x106c5c2805902fd 0x3a446108509077e 0x47402780130a9a 0x5402d40138006) (w 0x2c64a8013090e 0x47413786331aee 0x5c002800d0006 0x386c0ca400b8002)) (q (w 0x42009c37b1216 0x2441c80031cea 0xbb45f440119aee 0x660088015801a) (w 0x60422786630fe5 0x300c48580131b9e 0x10cc1bd8211112a 0x1abc3888039055a))))))) (q (q (q (q (w 0x21a40008e670e92 0x1400680110032 0x466bb800b002e 0x1a2c19580f31355) (w 0x412f826305a2 0xdec40e8e890dfa 0x5c00488391486 0x440018e751aee)) (q (w 0x34c429480128033 0x2074108808f00b6 0x290c388874906f6 0x5c00c86af1cce) (w 0x446bb800b0002 0x54009c00d000a 0xe400e8482802b 0x18cc220814e8033))) (q (q (w 0x5140bd821102d6 0x4400980150032 0x400280170016 0x16003800d0006) (w 0x4004846f1071 0x260038807103a 0x2e0018e7510b5 0x22c752803511d5)) (q (w 0x400581f70c52 0x201c0048007103a 0x31640b88366800f 0xda004c00502de) (w 0x5bc0db81b50212 0xaac5ae4005800a 0x2400280710f82 0x16c40038001001e)))) (w 0x6 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h31 h32 h39 h55 h59 h60 h61 h80 h95 h96 h97 h123 h124 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3976,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z949,Z1850,Z2781⟩,⟨(R u39 Z315 39),(R u82 Z1121 82),Z2065,(R Z3199 u61 61)⟩,⟨Z532,(R u18 Z1297 18),Z2258,Z3587⟩,⟨Z687,(R u32 Z1503 32),Z2435,Z3835⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4054,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z999 82),(R u34 Z1906 34),(R Z2881 u55 55)⟩,⟨Z361,(R (R Z1180 u95 95) u119 119),Z2109,(R u63 (R u32 Z3268 32) 63)⟩,⟨Z564,Z1341,(R (R Z2325 u111 111) u125 125),Z3639⟩,⟨Z726,Z1545,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3884⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4128,(R Z193 u66 66),(R Z193 u66 66)⟩,(R Z1044 u17 17),(R u39 Z1962 39),(R (R Z2935 u59 59) u61 61)⟩,⟨(R u1 Z421 1),Z1214,(R u98 Z2157 98),Z3349⟩,⟨Z632,Z1394,Z2343,Z3722⟩,⟨Z781,(R u98 Z1736 98),(R Z2643 u119 119),(R (R Z3916 u60 60) u124 124)⟩⟩,⟨⟨⟨Z244,Z4159,Z244,Z244⟩,(R u18 Z1077 18),(R u39 Z2021 39),(R (R Z2991 u50 50) u60 60)⟩,⟨Z498,Z1254,(R u123 Z2210 123),Z3498⟩,⟨Z654,(R (R Z1469 u31 31) u61 61),Z2370,Z3787⟩,⟨(R u32 Z797 32),Z1799,(R (R Z2724 u55 55) u61 61),Z3945⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3980,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z961,(R u39 Z1866 39),Z2788⟩,⟨(R u39 Z319 39),Z1135,Z2076,Z3222⟩,⟨Z543,(R u18 Z1306 18),(R Z2273 u124 124),Z3595⟩,⟨Z704,Z1509,Z2458,Z3849⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4060,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1009 82),(R u34 Z1917 34),Z2901⟩,⟨Z383,(R u32 Z1187 32),(R u34 Z2119 34),Z3317⟩,⟨(R Z612 u80 80),Z1355,Z2329,Z3665⟩,⟨(R Z748 u31 31),(R Z1552 u96 96),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3896⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4132,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1053,(R (R u39 Z1982 39) u55 55),(R u123 Z2942 123)⟩,⟨(R u65 Z437 65),Z1227,(R u98 Z2163 98),Z3456⟩,⟨Z638,(R u32 Z1406 32),Z2356,Z3739⟩,⟨(R u32 Z785 32),(R u39 Z1751 39),(R (R Z2671 u50 50) u60 60),Z3923⟩⟩,⟨⟨⟨Z287,(R (R Z4163 u60 60) u124 124),Z287,Z287⟩,(R u18 Z1087 18),Z2031,(R (R Z3013 u114 114) u124 124)⟩,⟨Z513,Z1262,Z2224,Z3540⟩,⟨Z659,Z1478,Z2377,Z3799⟩,⟨(R u82 Z910 82),(R u34 Z1810 34),(R (R Z2747 u119 119) u125 125),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4039,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z971 18),(R Z1877 u33 33),(R Z2802 u114 114)⟩,⟨Z331,(R (R Z1154 u31 31) u55 55),(R Z2086 u33 33),(R (R Z3226 u125 125) u128 128)⟩,⟨Z547,(R u82 Z1323 82),Z2294,Z3614⟩,⟨(R Z718 u80 80),(R u32 Z1515 32),(R (R Z2482 u111 111) u128 128),Z3868⟩⟩,⟨⟨⟨Z173,Z4114,Z173,Z173⟩,Z1023,(R u98 Z1936 98),(R (R Z2909 u119 119) u128 128)⟩,⟨(R Z401 u80 80),(R u32 Z1196 32),(R u34 Z2131 34),Z3325⟩,⟨(R Z616 u80 80),(R (R Z1367 u31 31) u59 59),Z2333,Z3684⟩,⟨(R (R Z772 u80 80) u111 111),(R u32 Z1623 32),Z2610,Z3902⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4139 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1064,(R u39 Z2013 39),(R u123 Z2953 123)⟩,⟨(R u65 Z447 65),Z1235,Z2174,Z3465⟩,⟨Z645,Z1428,Z2361,Z3758⟩,⟨(R u32 Z789 32),(R u39 Z1764 39),Z2692,Z3931⟩⟩,⟨⟨⟨Z300,(R (R Z4167 u60 60) u124 124),Z300,Z300⟩,(R u82 Z1103 82),Z2053,(R u127 (R u123 Z3056 123) 127)⟩,⟨Z519,Z1274,Z2232,Z3553⟩,⟨Z665,(R Z1494 u95 95),(R u63 (R u39 Z2390 39) 63),Z3810⟩,⟨Z924,(R u98 Z1827 98),Z2753,(R (R Z3959 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨Z113,Z4045,Z113,Z113⟩,(R u18 Z983 18),(R (R Z1900 u97 97) u103 103),Z2872⟩,⟨Z343,Z1167,Z2096,(R u63 Z3235 63)⟩,⟨Z556,(R u82 Z1331 82),(R Z2302 u61 61),Z3620⟩,⟨Z722,Z1533,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3880⟩⟩,⟨⟨⟨Z184,(R (R Z4122 u60 60) u124 124),Z184,Z184⟩,Z1037,(R u98 Z1943 98),Z2921⟩,⟨(R Z405 u80 80),(R u32 Z1202 32),(R u98 Z2148 98),Z3335⟩,⟨Z622,(R u123 Z1382 123),Z2338,Z3706⟩,⟨(R (R Z776 u95 95) u111 111),(R u32 (R Z1631 u31 31) 32),(R (R Z2620 u55 55) u59 59),Z3912⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4155,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1071 u81 81),(R u39 Z2017 39),Z2965⟩,⟨Z455,Z1245,(R Z2193 u59 59),Z3491⟩,⟨Z650,Z1452,Z2365,Z3765⟩,⟨(R u32 Z793 32),Z1781,Z2710,(R (R Z3938 u60 60) u124 124)⟩⟩,⟨⟨Z308,(R u82 Z1114 82),Z2057,(R u127 (R u123 Z3063 123) 127)⟩,⟨Z528,(R Z1286 u81 81),Z2250,Z3575⟩,⟨Z669,(R (R Z1499 u95 95) u125 125),(R u63 Z2398 63),Z3823⟩,⟨Z936,(R u98 Z1838 98),Z2762,Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3977,(R u65 Z24 65),(R u65 Z24 65)⟩,Z950,Z1852,Z2782⟩,⟨(R u39 Z316 39),Z1129,Z2067,(R Z3200 u61 61)⟩,⟨Z539,(R u18 Z1299 18),Z2262,Z3589⟩,⟨Z694,(R u32 Z1504 32),Z2446,Z3837⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4055,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1000 82),(R u34 Z1910 34),(R Z2883 u55 55)⟩,⟨Z372,(R (R Z1181 u95 95) u119 119),(R Z2112 u97 97),(R u63 Z3272 63)⟩,⟨Z565,Z1343,(R (R Z2326 u111 111) u125 125),Z3641⟩,⟨Z729,Z1546,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3885⟩⟩,⟨⟨⟨Z194,Z4129,Z194,Z194⟩,(R Z1046 u17 17),(R u39 Z1965 39),(R (R Z2938 u59 59) u61 61)⟩,⟨(R u1 Z423 1),Z1215,(R u98 Z2158 98),Z3372⟩,⟨Z633,(R u32 Z1395 32),Z2344,Z3724⟩,⟨Z782,(R u98 Z1739 98),Z2647,Z3917⟩⟩,⟨⟨⟨(R Z272 u2 2),(R (R Z4160 u60 60) u124 124),(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1081 18),Z2025,Z2997⟩,⟨(R Z509 u66 66),(R Z1256 u17 17),(R u123 Z2212 123),Z3517⟩,⟨Z656,(R (R Z1470 u31 31) u61 61),Z2371,Z3789⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1800 34),(R (R Z2726 u55 55) u61 61),Z3950⟩⟩⟩,⟨⟨⟨⟨Z88,Z4030,Z88,Z88⟩,Z962,(R u39 Z1867 39),Z2793⟩,⟨(R u39 Z320 39),Z1141,Z2077,Z3223⟩,⟨Z544,(R u82 Z1316 82),Z2276,Z3596⟩,⟨Z715,Z1510,Z2459,Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4061,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1010 82),(R u34 Z1918 34),Z2904⟩,⟨Z386,(R u32 Z1190 32),(R u34 Z2122 34),Z3318⟩,⟨(R Z613 u80 80),(R (R Z1363 u31 31) u59 59),Z2330,Z3670⟩,⟨(R Z749 u31 31),(R u32 Z1617 32),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3897⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4135,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1057,(R (R u39 Z1983 39) u55 55),Z2947⟩,⟨(R u65 Z441 65),(R Z1229 u96 96),Z2166,Z3460⟩,⟨Z639,(R u32 Z1411 32),Z2357,Z3745⟩,⟨Z786,(R u39 Z1752 39),(R (R Z2673 u50 50) u60 60),Z3924⟩⟩,⟨⟨⟨Z288,Z4164,Z288,Z288⟩,(R u18 Z1088 18),Z2037,(R (R Z3015 u114 114) u124 124)⟩,⟨Z515,Z1267,Z2227,Z3542⟩,⟨Z660,Z1479,Z2380,Z3800⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1811 34),(R (R Z2748 u119 119) u125 125),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4040,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z972 18),Z1886,(R Z2804 u114 114)⟩,⟨Z332,(R (R Z1155 u31 31) u55 55),(R Z2089 u33 33),(R (R Z3227 u125 125) u128 128)⟩,⟨Z550,(R u82 Z1325 82),(R Z2297 u61 61),Z3617⟩,⟨(R Z719 u80 80),(R u32 Z1516 32),(R (R Z2483 u80 80) u111 111),Z3873⟩⟩,⟨⟨⟨Z174,Z4115,Z174,Z174⟩,Z1025,(R u98 Z1937 98),(R (R Z2910 u119 119) u128 128)⟩,⟨Z402,(R u32 Z1197 32),(R u34 Z2132 34),Z3327⟩,⟨(R Z617 u80 80),(R u123 Z1371 123),Z2335,Z3686⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u32 (R Z1628 u31 31) 32),(R (R Z2615 u55 55) u59 59),Z3907⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4140,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1065,(R u39 Z2014 39),(R u123 Z2954 123)⟩,⟨(R u65 Z449 65),Z1236,Z2179,Z3467⟩,⟨Z646,(R (R Z1442 u96 96) u124 124),Z2362,Z3762⟩,⟨Z790,(R u39 Z1765 39),(R (R Z2697 u114 114) u124 124),Z3934⟩⟩,⟨⟨Z302,(R u82 Z1107 82),Z2054,(R u127 (R u123 Z3057 123) 127)⟩,⟨Z522,Z1280,Z2236,Z3559⟩,⟨Z666,(R (R Z1495 u95 95) u125 125),(R u63 Z2392 63),Z3813⟩,⟨Z926,(R u98 Z1829 98),Z2755,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4046,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z985 18),(R (R Z1901 u97 97) u103 103),Z2875⟩,⟨(R Z348 u103 103),(R Z1176 u95 95),Z2097,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z557,(R u82 Z1332 82),Z2309,Z3632⟩,⟨(R Z723 u80 80),Z1534,(R (R Z2487 u80 80) u128 128),Z3881⟩⟩,⟨⟨⟨Z185,Z4123,Z185,Z185⟩,Z1038,(R u98 Z1944 98),Z2922⟩,⟨Z406,Z1205,(R u98 Z2151 98),Z3337⟩,⟨Z628,(R u123 Z1383 123),Z2339,Z3718⟩,⟨Z778,(R u34 Z1719 34),(R u123 Z2622 123),Z3913⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4156 u60 60) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1072 u81 81),(R u39 Z2018 39),Z2971⟩,⟨Z486,Z1247,(R Z2195 u59 59),Z3493⟩,⟨Z651,Z1453,Z2367,Z3773⟩,⟨(R u32 Z794 32),(R (R Z1793 u97 97) u103 103),Z2719,Z3939⟩⟩,⟨⟨(R u39 Z309 39),(R u82 Z1115 82),(R Z2059 u103 103),(R (R u123 Z3068 123) u124 124)⟩,⟨Z529,Z1288,Z2253,Z3578⟩,⟨Z670,Z1500,(R u63 (R u39 Z2399 39) 63),Z3826⟩,⟨Z937,(R u98 Z1839 98),(R Z2776 u50 50),Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3978,(R u65 Z25 65),(R u65 Z25 65)⟩,Z951,(R u39 Z1854 39),Z2783⟩,⟨Z317,Z1130,Z2070,(R Z3201 u61 61)⟩,⟨Z541,(R u18 Z1302 18),Z2267,Z3591⟩,⟨Z695,Z1506,Z2453,Z3847⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4056,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1007 82),(R u34 Z1911 34),(R Z2884 u55 55)⟩,⟨Z377,Z1182,(R Z2114 u97 97),(R u63 (R u32 Z3273 32) 63)⟩,⟨Z572,Z1344,(R Z2327 u125 125),Z3651⟩,⟨Z735,(R Z1547 u96 96),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3886⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4130,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1048 u17 17),(R u39 Z1971 39),(R u123 Z2940 123)⟩,⟨(R u1 Z424 1),Z1218,(R u98 Z2160 98),Z3395⟩,⟨Z634,(R u32 Z1399 32),Z2345,Z3726⟩,⟨(R u32 Z783 32),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2653,Z3918⟩⟩,⟨⟨⟨Z275,Z4161,Z275,Z275⟩,(R u18 Z1082 18),Z2028,Z2998⟩,⟨(R Z510 u66 66),(R Z1259 u17 17),(R Z2218 u111 111),Z3521⟩,⟨Z657,(R (R Z1471 u31 31) u61 61),Z2374,Z3793⟩,⟨(R u82 Z906 82),(R u34 Z1801 34),Z2736,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z4032 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z967 u81 81),(R u39 Z1868 39),Z2794⟩,⟨Z328,(R (R Z1151 u31 31) u55 55),Z2080,(R (R Z3224 u125 125) u128 128)⟩,⟨Z545,(R u82 Z1319 82),Z2281,Z3602⟩,⟨Z716,(R u32 Z1512 32),Z2460,Z3861⟩⟩,⟨⟨⟨Z139,(R (R Z4063 u60 60) u124 124),Z139,Z139⟩,(R u82 Z1011 82),(R u34 Z1922 34),(R (R Z2906 u119 119) u128 128)⟩,⟨Z392,(R u32 Z1191 32),(R u34 Z2125 34),Z3321⟩,⟨(R Z614 u80 80),(R (R Z1364 u31 31) u59 59),Z2331,Z3680⟩,⟨(R Z750 u31 31),(R u32 Z1618 32),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3900⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4136,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1058,(R (R u39 Z1984 39) u55 55),Z2948⟩,⟨(R u65 Z443 65),(R Z1230 u96 96),Z2170,Z3462⟩,⟨Z640,(R Z1418 u60 60),Z2358,Z3749⟩,⟨(R u32 Z787 32),Z1754,Z2679,Z3929⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z4165 u60 60) u124 124),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1089 18),Z2051,(R (R Z3017 u114 114) u124 124)⟩,⟨Z517,Z1268,Z2228,Z3543⟩,⟨Z663,Z1481,(R u63 Z2385 63),Z3803⟩,⟨Z917,(R u34 Z1813 34),(R (R Z2750 u119 119) u125 125),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4041,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z974 18),Z1887,(R Z2805 u114 114)⟩,⟨Z334,Z1156,Z2091,(R Z3228 u125 125)⟩,⟨Z551,(R u82 Z1328 82),(R Z2299 u61 61),Z3618⟩,⟨(R Z720 u80 80),Z1525,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3874⟩⟩,⟨⟨⟨Z175,Z4119,Z175,Z175⟩,Z1027,(R u98 Z1938 98),(R Z2911 u128 128)⟩,⟨(R Z403 u80 80),(R u32 Z1199 32),(R u34 Z2134 34),Z3328⟩,⟨Z618,(R u123 Z1376 123),Z2336,Z3688⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u32 (R Z1629 u31 31) 32),(R (R Z2616 u55 55) u59 59),Z3908⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4153,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1069,(R u39 Z2015 39),Z2958⟩,⟨(R u65 Z450 65),Z1239,Z2185,Z3488⟩,⟨Z647,(R (R Z1446 u96 96) u124 124),Z2363,Z3763⟩,⟨(R u32 Z791 32),Z1766,(R (R Z2699 u114 114) u124 124),Z3935⟩⟩,⟨⟨Z305,(R u82 Z1109 82),Z2055,(R u127 (R u123 Z3061 123) 127)⟩,⟨Z524,(R Z1282 u81 81),Z2241,Z3560⟩,⟨Z667,(R (R Z1496 u95 95) u125 125),(R u63 Z2394 63),Z3816⟩,⟨Z934,(R u98 Z1836 98),Z2756,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z4048 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z997 82),(R (R Z1904 u97 97) u103 103),Z2878⟩,⟨(R Z349 u103 103),(R (R Z1177 u95 95) u119 119),Z2102,(R u63 Z3266 63)⟩,⟨Z558,(R u82 Z1334 82),Z2311,Z3633⟩,⟨Z724,Z1535,Z2488,Z3882⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4124,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1039,(R u98 Z1948 98),(R (R Z2933 u59 59) u61 61)⟩,⟨(R u1 Z417 1),Z1211,(R u98 Z2152 98),Z3339⟩,⟨Z630,(R u123 Z1387 123),Z2341,Z3719⟩,⟨Z779,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u123 Z2629 123),Z3914⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4157,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1074 u81 81),(R u39 Z2019 39),Z2972⟩,⟨Z488,Z1248,(R Z2196 u59 59),Z3495⟩,⟨Z652,Z1455,Z2368,Z3774⟩,⟨Z795,(R (R Z1794 u97 97) u103 103),(R (R Z2721 u55 55) u61 61),Z3940⟩⟩,⟨⟨(R u39 Z310 39),(R u82 Z1119 82),(R Z2060 u103 103),Z3177⟩,⟨Z530,(R u18 Z1290 18),Z2254,Z3579⟩,⟨Z671,(R u32 Z1501 32),(R u63 Z2401 63),Z3829⟩,⟨(R Z940 u17 17),(R u98 Z1840 98),(R Z2778 u50 50),Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3979 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,Z960,(R u39 Z1855 39),Z2787⟩,⟨(R u39 Z318 39),Z1132,Z2074,Z3220⟩,⟨Z542,(R u18 Z1303 18),(R Z2270 u124 124),Z3593⟩,⟨Z703,Z1507,Z2456,Z3848⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4059,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1008 82),(R u34 Z1916 34),Z2897⟩,⟨Z380,(R u32 Z1184 32),(R Z2115 u97 97),(R u63 (R u32 Z3274 32) 63)⟩,⟨Z584,Z1349,(R (R Z2328 u111 111) u125 125),Z3661⟩,⟨(R Z747 u31 31),(R Z1548 u96 96),Z2525,Z3895⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4131 u60 60) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1051,(R (R u39 Z1979 39) u55 55),(R u123 Z2941 123)⟩,⟨(R u65 Z434 65),Z1224,(R u98 Z2161 98),Z3445⟩,⟨Z637,(R u32 Z1400 32),Z2354,Z3735⟩,⟨Z784,Z1746,Z2654,Z3919⟩⟩,⟨⟨⟨Z277,Z4162,Z277,Z277⟩,(R u18 Z1083 18),Z2029,Z3010⟩,⟨Z512,(R Z1260 u17 17),Z2223,Z3524⟩,⟨Z658,(R (R Z1473 u31 31) u61 61),Z2375,Z3794⟩,⟨(R u82 Z907 82),(R u34 Z1802 34),Z2745,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4034,(R u1 Z100 1),(R u1 Z100 1)⟩,Z970,Z1872,Z2799⟩,⟨Z329,(R (R Z1153 u31 31) u55 55),Z2083,(R (R Z3225 u125 125) u128 128)⟩,⟨Z546,(R u82 Z1322 82),Z2285,Z3613⟩,⟨Z717,(R u32 Z1513 32),Z2472,Z3866⟩⟩,⟨⟨⟨Z172,Z4064,Z172,Z172⟩,Z1021,(R u98 Z1932 98),(R (R Z2907 u119 119) u128 128)⟩,⟨(R Z400 u80 80),Z1192,(R u34 Z2128 34),Z3324⟩,⟨Z615,(R (R Z1366 u31 31) u59 59),Z2332,Z3683⟩,⟨(R (R Z771 u80 80) u95 95),(R u32 Z1620 32),Z2594,Z3901⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4137,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1063,Z2011,(R u123 Z2952 123)⟩,⟨(R u65 Z446 65),(R Z1234 u96 96),Z2172,Z3463⟩,⟨Z643,Z1423,Z2359,Z3756⟩,⟨Z788,(R u39 Z1763 39),Z2680,Z3930⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4166,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1094 18),Z2052,(R u127 (R u123 Z3055 123) 127)⟩,⟨Z518,Z1273,Z2230,Z3546⟩,⟨Z664,Z1490,(R u63 Z2388 63),Z3806⟩,⟨Z922,(R u98 Z1826 98),(R (R Z2752 u119 119) u125 125),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4044,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z981 18),Z1898,Z2859⟩,⟨Z340,Z1158,Z2094,(R Z3229 u128 128)⟩,⟨Z555,(R u82 Z1329 82),(R Z2300 u61 61),Z3619⟩,⟨(R Z721 u80 80),Z1532,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3875⟩⟩,⟨⟨⟨Z176,Z4120,Z176,Z176⟩,Z1032,(R u98 Z1942 98),Z2912⟩,⟨(R Z404 u80 80),(R u32 Z1200 32),(R u98 Z2145 98),Z3333⟩,⟨Z621,Z1381,Z2337,Z3691⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u32 (R Z1630 u31 31) 32),(R (R Z2619 u55 55) u59 59),Z3909⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4154,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1070 u81 81),(R u39 Z2016 39),(R Z2963 u125 125)⟩,⟨(R u65 Z452 65),Z1242,(R Z2191 u59 59),Z3489⟩,⟨Z648,Z1447,Z2364,Z3764⟩,⟨Z792,(R Z1770 u33 33),Z2700,Z3936⟩⟩,⟨⟨(R u39 Z307 39),(R u82 Z1113 82),Z2056,(R u127 (R u123 Z3062 123) 127)⟩,⟨Z525,(R Z1285 u81 81),(R Z2247 u60 60),Z3572⟩,⟨Z668,(R (R Z1497 u95 95) u125 125),(R u63 (R u39 Z2396 39) 63),Z3817⟩,⟨Z935,(R u98 Z1837 98),Z2757,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4049,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z998 82),Z1905,(R Z2880 u55 55)⟩,⟨Z353,(R (R Z1179 u95 95) u119 119),Z2103,(R u63 Z3267 63)⟩,⟨Z562,Z1337,(R (R Z2323 u111 111) u125 125),Z3635⟩,⟨Z725,Z1536,Z2499,Z3883⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4127,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1043,(R u98 Z1950 98),(R (R Z2934 u59 59) u61 61)⟩,⟨(R u1 Z420 1),Z1212,(R u98 Z2154 98),Z3341⟩,⟨Z631,(R Z1388 u95 95),Z2342,Z3721⟩,⟨(R u32 Z780 32),(R u98 Z1735 98),(R u123 Z2635 123),Z3915⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4158,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1076,(R u39 Z2020 39),(R (R Z2989 u50 50) u60 60)⟩,⟨Z497,Z1251,(R u123 Z2199 123),Z3496⟩,⟨Z653,Z1464,Z2369,Z3784⟩,⟨(R u32 Z796 32),(R (R Z1795 u97 97) u103 103),(R (R Z2722 u55 55) u61 61),Z3944⟩⟩,⟨⟨Z314,(R u82 Z1120 82),Z2064,Z3194⟩,⟨Z531,(R u18 Z1293 18),Z2256,Z3582⟩,⟨Z675,(R u32 Z1502 32),(R u63 (R u39 Z2402 39) 63),Z3830⟩,⟨Z948,(R u98 Z1841 98),(R Z2779 u50 50),Z3975⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
