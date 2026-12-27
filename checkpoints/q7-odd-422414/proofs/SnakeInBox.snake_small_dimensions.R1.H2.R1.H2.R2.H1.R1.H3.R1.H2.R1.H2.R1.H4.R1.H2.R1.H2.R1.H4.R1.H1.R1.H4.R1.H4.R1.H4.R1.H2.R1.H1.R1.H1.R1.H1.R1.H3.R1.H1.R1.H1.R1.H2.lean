import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2526919 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 132503030849681) (lf 123709622509781) (lf 3547567)) (node (lf 1140973581) (lf 11511308765289616048152) (lf 6510338127) (lf 3408225)) (node (lf 50031738707979) (lf 127008023044231) (lf 130307900334251) (lf 123154966773776)) (node (lf 7046832169) (lf 7584096329) (lf 1135041812513849524) (lf 2031736))) (node (node (lf 13356032135) (lf 102816619602099) (lf 8265118743802991411352) (lf 3408175)) (node (lf 10403094675) (lf 11584834534455804051482) (lf 63229100089443) (lf 3359083)) (node (lf 51131384569883) (lf 1663051) (lf 139104396091627) (lf 128653061865496)) (node (lf 58827831894059) (lf 133605092909203) (lf 136905573990584) (lf 126458467762266))) (node (node (lf 13624369291) (lf 12685058227) (lf 14698569883) (lf 3391803)) (node (lf 47832447000599) (lf 68723570810909) (lf 127558852821190) (lf 3424627)) (node (lf 53328528777241) (lf 1053955576194228362) (lf 132506990739632) (lf 1425454)) (node (lf 7315365933) (lf 16443482325) (lf 68727329366077) (lf 131957099724906))) (node (node (lf 9731956875) (lf 101717107957927) (lf 139103322218715) (lf 3457359)) (node (lf 118209782145159) (lf 1745101) (lf 132506789404841) (lf 3391869)) (node (lf 56628540137479) (lf 113813078204559) (lf 68727597867123) (lf 119859250413626)) (node (lf 97318524477583) (lf 118761685926086) (lf 210015311609918) (lf 97318524477583)))) (node (node (node (lf 9799024774) (lf 1080961228892078224) (lf 136904298930391) (lf 3178785)) (node (lf 3288604689) (lf 136901614297257) (lf 1843297) (lf 3162467)) (node (lf 12550643867) (lf 1646665) (lf 15772246187) (lf 133050571571216)) (node (lf 15637749927) (lf 63227757764691) (lf 66528306077753) (lf 123159127523406))) (node (node (lf 900812294652502150) (lf 102816619585683) (lf 51133398278171) (lf 3211569)) (node (lf 12013723795) (lf 103916399583387) (lf 15705358563) (lf 3506539)) (node (lf 846763051944411276) (lf 50033081278475) (lf 139104396091565) (lf 138548666662936)) (node (lf 96218878664843) (lf 1089990970819895442) (lf 2072819) (lf 138553095848026))) (node (node (lf 112709673787531) (lf 16443187381) (lf 53332555817045) (lf 3309885)) (node (lf 100615582834835) (lf 103916399599773) (lf 1908841) (lf 3228021)) (node (lf 368681) (lf 630859) (lf 1990771) (lf 117659958689846)) (node (lf 15906218155) (lf 1761367) (lf 14020102025498824769596) (lf 136355548954736))) (node (node (lf 11745239183) (lf 828762948696850582) (lf 123709890928797) (lf 3408215)) (node (lf 48932092911641) (lf 56630687899719) (lf 136905372803241) (lf 3408255)) (node (lf 127005875314855) (lf 13893157006) (lf 68727597867093) (lf 131953878499386)) (node (lf 96768768655502) (lf 118211594469526) (lf 8658034801) (lf 96768768655502)))) (node (node (node (lf 4765048839) (lf 63225878454323) (lf 136903762043033) (lf 3178789)) (node (lf 792713258540826760) (lf 833265998702641304) (lf 6510321697) (lf 3359079)) (node (lf 14698111123) (lf 860233) (lf 62129722712141) (lf 100065759117336)) (node (lf 12416524425) (lf 50033618214931) (lf 13872528070710125068344) (lf 133054732320846))) (node (node (lf 2885902347) (lf 1089973376486105234) (lf 12765570287955625000986) (lf 3408183)) (node (lf 14161436819) (lf 12550758555) (lf 56631493189671) (lf 3309933)) (node (lf 990895282651824268) (lf 129206509478091) (lf 1135039063399170220) (lf 119857237147676)) (node (lf 129205167055019) (lf 7852433491) (lf 1990891) (lf 133055940280416))) (node (node (lf 1171471) (lf 1499191) (lf 68725718605853) (lf 3227973)) (node (lf 14429659287) (lf 4228341815) (lf 66527500754985) (lf 3252619)) (node (lf 1482925) (lf 14832738507) (lf 1666395641519816786) (lf 128655075131446)) (node (lf 15906349229) (lf 12617996333166656897094) (lf 16980484317) (lf 138555109113976))) (node (node (lf 13892706443) (lf 100617260679318) (lf 139103053717661) (lf 3359067)) (node (lf 972878684850667668) (lf 12027736546106405347334) (lf 1925227) (lf 3539327)) (node (lf 127005875298439) (lf 6510207049) (lf 13724936103172250435636) (lf 1687630)) (node (lf 62125695688749) (lf 66526963769431) (lf 3187075) (lf 62125695688749)))) (node (node (node (lf 11208351879) (lf 63225610002451) (lf 136904298930377) (lf 3309861)) (node (lf 1204243) (lf 1116994424494424216) (lf 1843420) (lf 3506535)) (node (lf 8043618171440365453450) (lf 13490512009) (lf 68727060930637) (lf 117657945423896)) (node (lf 32438747504683) (lf 120410953392339) (lf 136905641107641) (lf 131955757547606))) (node (node (lf 10403045515) (lf 4094107701) (lf 14832853203) (lf 3522871)) (node (lf 954862087519248530) (lf 68723570860085) (lf 1612345298024710182) (lf 3457393)) (node (lf 1261710) (lf 129207314800843) (lf 7584161841) (lf 131951865233436)) (node (lf 1053944578930204810) (lf 14832804051) (lf 1925307) (lf 131956831289446))) (node (node (lf 43431850270727) (lf 11437260579666835947558) (lf 68725718556701) (lf 3162439)) (node (lf 118209782145171) (lf 696393) (lf 13282196222757367775272) (lf 3506553)) (node (lf 56628540153895) (lf 15906480269) (lf 16443662547) (lf 138550679928886)) (node (lf 11142112670088899641358) (lf 119311441748167) (lf 1139544861982818492) (lf 11142112670088899641358))) (node (node (lf 113811198697607) (lf 31339772715033) (lf 9298167940976811278492) (lf 3490139)) (node (lf 32437539397651) (lf 118210990497927) (lf 1630362445917470762) (lf 102264245534736)) (node (lf 1035927981531652230) (lf 7583948817) (lf 139104933028021) (lf 1884262)) (node (lf 97318524526737) (lf 53332287332377) (lf 3416479) (lf 97318524526737))))) (node (node (node (node (lf 1138823) (lf 132503030833297) (lf 136903762043093) (lf 3383707)) (node (lf 26940249612303) (lf 101717107974297) (lf 6376087639) (lf 3440993)) (node (lf 10404368996933625331722) (lf 963883583378350214) (lf 15906726059) (lf 126453501706256)) (node (lf 7046897705) (lf 7584096273) (lf 1135043461982617780) (lf 2064508))) (node (node (lf 22541666230281) (lf 100617462112403) (lf 9150562459341049888920) (lf 3440943)) (node (lf 12013707411) (lf 11584834534455803985946) (lf 194620672491619) (lf 3391851)) (node (lf 51131384602653) (lf 50033081294923) (lf 132507057873101) (lf 131951596797976)) (node (lf 58827026554891) (lf 1089990970954121427) (lf 1121530463204868280) (lf 128657491050586))) (node (node (lf 13624500363) (lf 16443154611) (lf 14698504347) (lf 3473723)) (node (lf 47832446984211) (lf 68723570745373) (lf 127558852821158) (lf 3473779)) (node (lf 53328528777233) (lf 1053962173263995018) (lf 132506990739632) (lf 102266795671606)) (node (lf 90673421238059478307651596) (lf 14832803989) (lf 68727329235005) (lf 136355146301546))) (node (node (lf 96216999387275) (lf 101717107957911) (lf 123709890977949) (lf 3490127)) (node (lf 7896026202252887867526) (lf 14228750536) (lf 136904835915977) (lf 3416479)) (node (lf 100617059377319) (lf 13893189830) (lf 66528306159701) (lf 123157785346106)) (node (lf 96218744414351) (lf 972895731106496662) (lf 8658067577) (lf 96218744414351)))) (node (node (node (lf 4764852231) (lf 1466419) (lf 123709622509721) (lf 3211553)) (node (lf 82208726765350394861289480) (lf 136901614297241) (lf 6510321753) (lf 3260771)) (node (lf 14698127515) (lf 598087) (lf 1062978719843958954) (lf 136349106503696)) (node (lf 12416589993) (lf 63228026200147) (lf 66528305946681) (lf 126457662455886))) (node (node (lf 1138699) (lf 133603213631667) (lf 51133398212635) (lf 3162419)) (node (lf 14161207443) (lf 12685107371) (lf 16242262243) (lf 3539307)) (node (lf 990878240020267148) (lf 58829174300683) (lf 132507057627309) (lf 102265050841116)) (node (lf 129204361732267) (lf 1089990970954113170) (lf 2072811) (lf 126458870415456))) (node (node (lf 95118293049483) (lf 12685058197) (lf 53332555817037) (lf 3350935)) (node (lf 118207768879251) (lf 139100906021021) (lf 66528037642343) (lf 3277173)) (node (lf 160532187676712) (lf 7315497035) (lf 64329148555315) (lf 119858981978166)) (node (lf 12685025453) (lf 52232775721043) (lf 14020102025498287898684) (lf 138554572243056))) (node (node (lf 13892722831) (lf 101167352135846) (lf 139103322218701) (lf 3424599)) (node (lf 119309428007049) (lf 56630687948871) (lf 1080992019110232232) (lf 3441023)) (node (lf 100617059360903) (lf 113813011087502) (lf 68727597867061) (lf 133053390143546)) (node (lf 96218677297294) (lf 1777753) (lf 8658034785) (lf 96218677297294)))) (node (node (node (lf 9597689991) (lf 63225475784723) (lf 136904298930389) (lf 3195173)) (node (lf 96766755192972) (lf 1116994424628740264) (lf 106390194929471084095537184) (lf 3408231)) (node (lf 12550627467) (lf 7047159881) (lf 62129722712109) (lf 102264782405656)) (node (lf 15637881001) (lf 63227757748243) (lf 13872528070709319761976) (lf 136353267253326))) (node (node (lf 5033385995) (lf 1482805) (lf 12765570287955624935450) (lf 3424567)) (node (lf 7748434236364146507923) (lf 846779546229620890) (lf 1612345848116297798) (lf 3342701)) (node (lf 10335993998) (lf 113813212455051) (lf 1974385) (lf 123155772080156)) (node (lf 129204361715851) (lf 7852466261) (lf 1990875) (lf 136354475212896))) (node (node (lf 25839664226315) (lf 34638441930803) (lf 68725987057749) (lf 3260741)) (node (lf 118209782161559) (lf 4228341807) (lf 66528037642313) (lf 3375481)) (node (lf 12081004712) (lf 15906480331) (lf 1666395641519816754) (lf 131953610063926)) (node (lf 1433647) (lf 12617996333166656897046) (lf 16980484285) (lf 1433647))) (node (node (lf 113811198697611) (lf 1515577) (lf 139103053652125) (lf 3391835)) (node (lf 972878684850667656) (lf 118211393167559) (lf 59930565173323) (lf 83572547584016)) (node (lf 819750800968704134) (lf 5302198289) (lf 139104933028083) (lf 1753174)) (node (lf 62125695688745) (lf 53332287348761) (lf 3293443) (lf 62125695688745)))) (node (node (node (lf 13355835527) (lf 63225878437907) (lf 123709622395033) (lf 3326245)) (node (lf 5570224147) (lf 1531963) (lf 1843416) (lf 3211625)) (node (lf 1286173) (lf 15638143177) (lf 68727060930605) (lf 119856968712216)) (node (lf 58827026571307) (lf 118211795902611) (lf 136904835801273) (lf 136353804124246))) (node (node (lf 11476787339) (lf 7852204085) (lf 121510733439131) (lf 3211577)) (node (lf 954862087519273109) (lf 33539064438813) (lf 128108608643271) (lf 3482023)) (node (lf 1228942) (lf 120410416439435) (lf 13577380161132188991536) (lf 136349911810076)) (node (lf 1417261) (lf 16443416787) (lf 1794235) (lf 133056342933606))) (node (node (lf 43433863553039) (lf 11437260579666835947542) (lf 105181121517887267174711324) (lf 3162443)) (node (lf 12282159239) (lf 178126521466952) (lf 13282196226605859799080) (lf 3187075)) (node (lf 30239724199943) (lf 1062970472097464460) (lf 16309182643) (lf 1523770)) (node (lf 11142112669538808283150) (lf 119311441748119) (lf 1056863) (lf 11142112669538808283150))) (node (node (lf 13892968591) (lf 66524279136297) (lf 9298154428528259072156) (lf 3244381)) (node (lf 32437539397643) (lf 127008023109831) (lf 1630362445917274154) (lf 1179664)) (node (lf 3825541159) (lf 7584096333) (lf 136905641074869) (lf 1917034)) (node (lf 132503030849709) (lf 66526963769417) (lf 3449251) (lf 132503030849709))))) (node (node (node (node (lf 1204359) (lf 132503030800529) (lf 119311441764505) (lf 3375377)) (node (lf 2214731791) (lf 136901614297269) (lf 6376087631) (lf 3490145)) (node (lf 10537361555) (lf 1035941177416278150) (lf 130307900137643) (lf 128652524994576)) (node (lf 11879653543) (lf 1728595) (lf 2039929) (lf 117661569302606))) (node (node (lf 84122371432583) (lf 133602945179827) (lf 9150593986187708924056) (lf 3457327)) (node (lf 14161191059) (lf 11584834533905444192282) (lf 194621209362531) (lf 3441003)) (node (lf 51131384569869) (lf 58829979623499) (lf 132507057873069) (lf 133051108442136)) (node (lf 58827831861259) (lf 981902380739747986) (lf 136904768684216) (lf 131956025983066))) (node (node (lf 7453250302387237781643) (lf 12685090997) (lf 990912328639266970) (lf 3506491)) (node (lf 47832446984199) (lf 11658900734476825231388) (lf 127558852591782) (lf 3506547)) (node (lf 53328528744465) (lf 1053962173398212746) (lf 16175169712) (lf 1490998)) (node (lf 11879686315) (lf 16443416725) (lf 14020102025498824900700) (lf 138554169589866))) (node (node (lf 113809185431691) (lf 101717107859607) (lf 139103053766813) (lf 3162451)) (node (lf 1253401) (lf 1630279) (lf 136904835915945) (lf 3359103)) (node (lf 127005338443943) (lf 113813011087502) (lf 66528306159669) (lf 126456320278586)) (node (lf 96768768688294) (lf 118761685926038) (lf 8658067569) (lf 96768768688294)))) (node (node (node (lf 2617434119) (lf 32439284441139) (lf 136903762043081) (lf 3244321)) (node (lf 97316511015053) (lf 136901614280857) (lf 53332555800609) (lf 3309923)) (node (lf 102814874558603) (lf 7047028807) (lf 1941613) (lf 138548129792016)) (node (lf 11879653513) (lf 63227623530515) (lf 13872528070710125199448) (lf 128656685744206))) (node (node (lf 1812062219) (lf 133602945163411) (lf 50033349713947) (lf 3326259)) (node (lf 12013756563) (lf 12685107355) (lf 1892455) (lf 3178861)) (node (lf 990895282651873420) (lf 12175328513094859710474) (lf 1135039063399415980) (lf 1277980)) (node (lf 102815948431499) (lf 1744981) (lf 2072795) (lf 128657893703776))) (node (node (lf 112710479093899) (lf 16443220149) (lf 68725987057755) (lf 3547567)) (node (lf 10268893319) (lf 139100905971869) (lf 62129454243881) (lf 3309941)) (node (lf 1417385) (lf 761933) (lf 64329148424243) (lf 123157516910646)) (node (lf 11879686285) (lf 52232775720983) (lf 16980549869) (lf 136355683172466))) (node (node (lf 113811198713999) (lf 101167352135830) (lf 123709890863261) (lf 3473751)) (node (lf 828746454143238280) (lf 56630151012359) (lf 1117020816129196200) (lf 3473791)) (node (lf 127005875364007) (lf 6510207053) (lf 13724918087124272185396) (lf 136351925076026)) (node (lf 1450033) (lf 53332287348821) (lf 8657969249) (lf 1450033)))) (node (node (node (lf 13355786375) (lf 32439284424723) (lf 123709622493337) (lf 3227941)) (node (lf 96766755192968) (lf 1116994424628740248) (lf 15101296856) (lf 3424615)) (node (lf 14698111115) (lf 14564270279) (lf 68726792478797) (lf 1245208)) (node (lf 15637749897) (lf 63228026183699) (lf 136905641238745) (lf 138552290541646))) (node (node (lf 10403029131) (lf 4094074931) (lf 12765570287405265141786) (lf 3473719)) (node (lf 99516339658901) (lf 1548349) (lf 1612345848116297766) (lf 3285391)) (node (lf 10335993998) (lf 129207314784459) (lf 7584194665) (lf 126454307012636)) (node (lf 1053944579064430763) (lf 7852499029) (lf 1990843) (lf 138553498501216))) (node (node (lf 43431850270731) (lf 31339772796951) (lf 68725987057741) (lf 3293509)) (node (lf 12282159251) (lf 4228309039) (lf 66528037642281) (lf 3424633)) (node (lf 1368103) (lf 13758980237) (lf 1666395641519685682) (lf 133053121708086)) (node (lf 11142112670088899674150) (lf 12617996333166656798742) (lf 139104664527069) (lf 11142112670088899674150))) (node (node (lf 11745222791) (lf 31339772813337) (lf 9298167940976811344076) (lf 3440987)) (node (lf 972878684850651272) (lf 127007486189767) (lf 59930564976683) (lf 85771570872336)) (node (lf 1035923583082487942) (lf 7584096335) (lf 136905641320629) (lf 1785946)) (node (lf 62125695688721) (lf 66526426882073) (lf 3326211) (lf 62125695688721)))) (node (node (node (lf 11208417415) (lf 11289668611578937106450) (lf 136904298930329) (lf 3457325)) (node (lf 5570256915) (lf 32439015923739) (lf 15101296856) (lf 3309929)) (node (lf 33537319477275) (lf 14564270217) (lf 13429734148749316948012) (lf 123155503644696)) (node (lf 58827831877675) (lf 133605361377491) (lf 136905574121688) (lf 138552827412566))) (node (node (lf 13624270987) (lf 7852236853) (lf 14832853195) (lf 3277113)) (node (lf 1237015) (lf 68723570860077) (lf 128108608413863) (lf 3359091)) (node (lf 10335993998) (lf 129206509461643) (lf 132507057856689) (lf 138548935098396)) (node (lf 4094042157) (lf 14832836821) (lf 1135040162709586106) (lf 136354877866086))) (node (node (lf 43433863536651) (lf 11437260579666835849238) (lf 123709890978005) (lf 3408207)) (node (lf 14429642887) (lf 1679561) (lf 136905372803303) (lf 3219847)) (node (lf 56628540203047) (lf 1695823) (lf 1099011914909499570) (lf 113262180548666)) (node (lf 97318524510375) (lf 119311441649815) (lf 1056831) (lf 97318524510375))) (node (node (lf 7600842263877932630150) (lf 66524279136281) (lf 6510338139) (lf 3318163)) (node (lf 50031738724379) (lf 118211393151111) (lf 1630361895557480490) (lf 113259361976336)) (node (lf 7046766631) (lf 6510190609) (lf 1135043461982863572) (lf 1966192)) (node (lf 97318524493969) (lf 53332287234073) (lf 3482023) (lf 97318524493969))))) (node (node (node (node (lf 1204363) (lf 797232803100295312) (lf 123709622509769) (lf 3162395)) (node (lf 3288473615) (lf 101717107875993) (lf 6376054863) (lf 3514795)) (node (lf 10537361547) (lf 1035945575462789254) (lf 15772442795) (lf 131951059927056)) (node (lf 12416524455) (lf 50033618231379) (lf 66528306077785) (lf 119860592590926))) (node (node (lf 900812294115631238) (lf 102816485367955) (lf 1794139) (lf 3522863)) (node (lf 10403111059) (lf 12685107379) (lf 133606435250403) (lf 3457387)) (node (lf 121506572230805) (lf 58829979639883) (lf 139104396091597) (lf 136349643374616)) (node (lf 102816082665643) (lf 1089988771796639890) (lf 1121530463204868280) (lf 136354072559706))) (node (node (lf 95117487743115) (lf 12416622741) (lf 1810525) (lf 3522875)) (node (lf 10268893331) (lf 103916399665309) (lf 127008761233574) (lf 3178869)) (node (lf 1297054836503805968) (lf 1679437) (lf 16175136944) (lf 113261912113206)) (node (lf 12684992683) (lf 9003002018649834406036) (lf 14020102025498824900668) (lf 133057014022256))) (node (node (lf 9731956871) (lf 100617327796375) (lf 139103322218709) (lf 3359063)) (node (lf 48932092846103) (lf 56630151028807) (lf 136905372803273) (lf 3383707)) (node (lf 100616656707719) (lf 13893189774) (lf 68727329415221) (lf 128655343566906)) (node (lf 96768768688270) (lf 118761685827734) (lf 8658067553) (lf 96768768688270)))) (node (node (node (lf 4764917767) (lf 63225610018867) (lf 119311441666201) (lf 3293473)) (node (lf 79724123619464) (lf 136901614182553) (lf 8657838173) (lf 3342691)) (node (lf 12550627475) (lf 729161) (lf 68727060930667) (lf 85772107743256)) (node (lf 15637815465) (lf 63228026216531) (lf 13872528070710125199416) (lf 131955220676686))) (node (node (lf 5033287691) (lf 1089971177462849682) (lf 12765570287955625001034) (lf 3359031)) (node (lf 14161240211) (lf 12550824107) (lf 57731273482279) (lf 3244397)) (node (lf 8117414155484147122316) (lf 120410416455883) (lf 1135037413930401964) (lf 113260167282716)) (node (lf 102816082649227) (lf 6241820755) (lf 2072763) (lf 131956428636256))) (node (node (lf 112711552868493) (lf 9002857885867424759956) (lf 53332555816989) (lf 3178821)) (node (lf 12282175639) (lf 139100905906333) (lf 66527500755017) (lf 3342709)) (node (lf 1482921) (lf 893005) (lf 63228563054643) (lf 126456051843126)) (node (lf 15906250925) (lf 52232641470487) (lf 16980549853) (lf 138554706460786))) (node (node (lf 11745222795) (lf 101167352037526) (lf 139103322218653) (lf 3490135)) (node (lf 972861642219094152) (lf 56630687883271) (lf 1117024664621220008) (lf 3506559)) (node (lf 127005338427527) (lf 5302231057) (lf 13724936101522781667380) (lf 138550948364346)) (node (lf 26941189365777) (lf 53332287348809) (lf 3162371) (lf 26941189365777)))) (node (node (node (lf 10134610055) (lf 63225878470707) (lf 136903762026649) (lf 3260709)) (node (lf 96766755176584) (lf 1116994424628641944) (lf 15101296856) (lf 3457383)) (node (lf 14698373275) (lf 15638012103) (lf 68726792478765) (lf 113259898847256)) (node (lf 1400875) (lf 12470512451469814947858) (lf 136905641238713) (lf 123159664394326))) (node (node (lf 11476770955) (lf 7852171315) (lf 121510733439179) (lf 3506487)) (node (lf 954862087250813074) (lf 33539064504349) (lf 1612345848116068390) (lf 3375473)) (node (lf 1261718) (lf 120410282221707) (lf 62129722695729) (lf 128653330300956)) (node (lf 1053937981860438154) (lf 14564368595) (lf 1925339) (lf 128658296356966))) (node (node (lf 25839664226311) (lf 30239992635415) (lf 68725987057693) (lf 3342661)) (node (lf 14429642899) (lf 630857) (lf 13282160193960348811304) (lf 3449251)) (node (lf 30239724216359) (lf 15906611405) (lf 1666395090623021106) (lf 136351656640566)) (node (lf 11142112670088899674126) (lf 12617996332616565440534) (lf 139104664395965) (lf 11142112670088899674126))) (node (node (lf 13892706439) (lf 66524279136309) (lf 9298167940976811344028) (lf 3473755)) (node (lf 1269787) (lf 127008023060679) (lf 1630362445917470794) (lf 100065222246416)) (node (lf 1035927981128999046) (lf 6510206993) (lf 139104933028053) (lf 1835104)) (node (lf 11216124826914795126824) (lf 66526963769429) (lf 3350935) (lf 11216124826914795126824)))) (node (node (node (lf 13355901063) (lf 11289920813158069854226) (lf 136903761928345) (lf 3359023)) (node (lf 10134659219) (lf 11584834534455804051498) (lf 1859683) (lf 3342697)) (node (lf 51129505521691) (lf 15638012041) (lf 13429788193594314162220) (lf 126454038577176)) (node (lf 32438747488267) (lf 120410953375891) (lf 136905574121656) (lf 123159932829786))) (node (node (lf 11476885643) (lf 12416622771) (lf 120410684874907) (lf 3359035)) (node (lf 30238247673875) (lf 68723570860061) (lf 127008828350631) (lf 3391859)) (node (lf 18143888220177) (lf 981897982156300426) (lf 16175169768) (lf 100067235512366)) (node (lf 7315267629) (lf 16443449557) (lf 2072701) (lf 138553901154406))) (node (node (lf 43433863536647) (lf 11437260579116744491030) (lf 123709890977997) (lf 3440975)) (node (lf 14429905047) (lf 1745097) (lf 132506789404873) (lf 3375485)) (node (lf 56628003266567) (lf 12322848423038629232654) (lf 2007157) (lf 117660227125306)) (node (lf 97318524510351) (lf 118211661586583) (lf 778303) (lf 97318524510351))) (node (node (lf 1187857) (lf 11511025036863824265240) (lf 6510338135) (lf 3375457)) (node (lf 50031738707987) (lf 127007486173319) (lf 15906726115) (lf 119856431841296)) (node (lf 3825606697) (lf 7583932433) (lf 1117027414004367540) (lf 1982578)) (node (lf 132503030849705) (lf 66526963769369) (lf 3514795) (lf 132503030849705))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f4e37d81f50e81 0x1a423eac2e507c1 0x1b5c31147d78dce 0x1f6601d83668c47) (w 0x1c8a3edc3ff0e3d 0x1f763e487af07fe 0x1f6e3de87db0f55 0xda236ac6d70da9)) (q (w 0x103c17147df802e 0x1f8e373861e8fc3 0x16323f2c6d70d05 0x1b942f047e78996) (w 0x1b9c36947e98c06 0x1b9637386e48fd7 0x1b4a3f6c5e10cfe 0x1b9c31f47ef8fae))) (q (q (w 0x1ee41c187028fe3 0x195433e86188fe7 0x1a5a3fac2db0296 0x1fe625c87f78bfa) (w 0x1b4a3fdc18704d9 0x1ff62f086e58dca 0x1fac31747ff8fce 0x1fae139826c8c5f)) (q (w 0x13ba400c2fb06c5 0x17fc36c48038312 0x201601c83668db3 0x7520d8c1b103d5) (w 0x113c39c480782ba 0x1bbc2f048098f4a 0x14417283689017 0x203e066813a901b)))) (q (q (q (w 0x1d02408c3830df5 0x6840eb481385a6 0x18ae36d862a83af 0x13b240ac0df0279) (w 0x160a40bc317097a 0xae42e345838492 0x14ea40cc5e30ad6 0x1e0a40dc1f309aa)) (q (w 0x20763ba877708c2 0x126240fc5210a7d 0x5b4261482188c2 0x1e0c165875a9047) (w 0x209620e849a8597 0x4da413c0d10275 0x1ec09c482981a2 0x1cfc03d87469057))) (q (q (w 0x20be0378008905b 0x1a1c34248318e7e 0x198635d86608d0b 0x18ca331c6870cc5) (w 0x1b9c33845fb8bf6 0x1912419c67f0ce3 0x1b8c32048358bfe 0x20d641a86788c83)) (q (w 0x22338c6710dbd 0x20e60828837820e 0x1262375c6eb0bc1 0x1054171883b88d6) (w 0xb8a41ec49b0836 0x1dc2233c46b08ce 0x10143f0483f8676 0x1f862fe8624880b))))) (q (q (q (q (w 0x1dca420c0710011 0x22421c77708fe 0x211e0888845822a 0x18da36cc6d90b21) (w 0x1b5c33545ff8bfe 0x1b4c37386668c6f 0x189435d86ec8ccf 0x21260ec86258bc2)) (q (w 0x19ba313c6010c4d 0x5b413846d98db2 0x213637186e09097 0x10c400481150ee9) (w 0x184a427c385015e 0x18ee0a5863b0dba 0xb8a428c07b0279 0x1c409c485388ba))) (q (q (w 0xb6a42bc11310ab 0x17dc30d48598c9e 0x1bc09c45f78296 0x44c42dc7410c37) (w 0x1d6c3a2800905aa 0x217e063813690bb 0x1d6c42e8861821e 0x218e2b985a090bb)) (q (w 0x21963ad88610011 0xf92433c1af0011 0x43c0044869873e 0x4f2436c11310d7) (w 0x21043b8486f80de 0x21c616a87409083 0x21ce3b8874500f6 0x97c15086410c61)))) (q (q (q (w 0x21de088813690eb 0x19a4339c6e30ce5 0x1e0243dc43110f3 0x119c24a487d8bc6) (w 0x22062d284e710ff 0x1672441c2fb06d1 0x17a43c045738ae6 0x221e2338498910b)) (q (w 0x22262f385e30f65 0x222e3bb85eb0f01 0xf5425b87f70cd9 0x188e3118632911b) (w 0xb8a319c3510931 0x223e24c836306a2 0x7aa448c16d0989 0xe3c3d0489382da))) (q (q (w 0x6bc0f548958f76 0x1dd41c7877e912f 0x226e2dd85b51133 0x22762db85b11131) (w 0x2e244fc4cb096d 0x49e05083c3024e 0x1bba450c39b07c9 0x8a413646ef8d0e)) (q (w 0x229618d85469147 0x1e7a35cc5fd0d71 0x1cce39987b508a2 0xda2350c6e70d41) (w 0x68415148a785fe 0x53c14a48a9857e 0x1b5c3604295852e 0x1b9e37386bc852f)))))) (q (q (q (q (q (w 0x81a455c2fd06d1 0x1dc00448ad8316 0x1afc3718630915f 0x22ce08281369163) (w 0x2245ac6d30b25 0xda245bc0dd01ae 0x188c12c48b9803e 0x177c10b81a103b6)) (q (w 0x22f636d85ee9177 0x22fe0a580010c22 0x1afa0d1c19b0346 0xf3412d48c18dc6) (w 0x17e436986310b22 0x176c35e86bf0c06 0x18bc2c843cd8bbe 0x15541e783cb04b6))) (q (q (w 0xf2e2ef85db079a 0x12e21e6c1a103b5 0x1b8c34943cf82aa 0xc7401345f98d7e) (w 0x1afe10582688d7b 0x17be2f885ef0001 0x36c2f8c0d50011 0x231608581389187)) (q (w 0xf2a463c02106d1 0x15521e5c56104fa 0x44400448c98ac2 0x23360e281b89197) (w 0x233e2ef82170549 0x1722300c6010c8d 0x1dc45546478ac2 0x234e05e813c91a3)))) (q (q (q (w 0x12e246ac07706cd 0x1fc436f48d782ba 0x236e03b813a91b3 0xd9a46ec5fd0c69) (w 0xe0c3c748df8672 0x22d626588b48f1f 0x4e2470c4cb0b25 0x4da471c03f0076)) (q (w 0xbcc1b148e58156 0x15fe1df857e91cf 0x190c474c6bb0d4d 0x79a467c8cf09fa) (w 0x79a0e3c1c70396 0x23b60bb88eb830a 0x13ea34bc8dd0d2d 0x1b8c35148dd8342))) (q (q (w 0x1a92477c6310d47 0x13dc360c6c10dae 0x1b0427e48f18aa2 0x23d6300829e91e7) (w 0x22ba47bc4df0a7d 0x1b6c33248f980e2 0x132425946658c9e 0x196e36d865a91f7)) (q (w 0x1d0247ec077101d 0x176c47048ff80f6 0x240628785ca91c3 0x120c481c5b70ee9) (w 0xd8c3b849058ee6 0x1252483c773090e 0x211c2228843076e 0x120c3ba89070042))))) (q (q (q (q (w 0x14fc3be49098ee6 0x242447283a69217 0x241c0108847088a 0x1dcc24187750b66) (w 0x242618a849a91cb 0x239422e845f05c6 0x1dcc24187751086 0x9f43c048e5920e)) (q (w 0x243e00e813a921b 0x104c38a83cb0f01 0xbd424a82e3082a 0x1dc42418775065e) (w 0x7409e43cb890e 0x624260491180ee 0x210c0bc81730796 0x1e0c48284ab087a))) (q (q (w 0x239422189110b5a 0x1d1410b84870ee2 0x16ec3ad85b30efe 0x20ac3b984830eea) (w 0x239424187750886 0xf2e3b984870ee2 0xf2c482c0d5026d 0xcec22189110012)) (q (w 0x120c3b8877511ca 0x6da1e5c773090e 0x9142de82b303c6 0xa6405783a102a2) (w 0xfa41978331030e 0x101c06c82e304da 0x2420584090802 0x23961b0803d092a)))) (q (q (q (w 0xf94179840105c5 0x21b42de491387d2 0x110c19884a90aba 0x1024200858305c6) (w 0xfa41f282fb05e6 0x4f40208009015e 0xf2c06f88e504da 0x245618a830491cb)) (q (w 0x211c09b491787ca 0x12143ba80df1233 0x24761e587711237 0x4f448fc36107d1) (w 0x4f2490c0ad0162 0x248400488410082 0x24741ae80df11ca 0xe7c48f48e58796))) (q (q (w 0x37c4238009027a 0x12043ba87710676 0x2bc004491f88fa 0xf9a492c0411247) (w 0x1252493c40705e6 0x244c17183b70772 0x9242ec4929924e 0x9b40c38299048a)) (q (w 0x2420584091242 0xd4c199849511ca 0x247406f892906a2 0x23961e5891f0eee) (w 0x101c48ec63305c5 0x841f383e9076e 0x247e472801d0796 0x1dd4490c43f0279))))))) (q (q (q (q (q (q (w 0x10fc488492b890a 0x247c3bb847d0eea 0x841f4892b0ee2 0xf2c4728019003a) (w 0x247e1bc877c91cb 0xf2a495c019121d 0x1a5248dc92b1236 0x37c09b46958dae)) (q (w 0x5d2496c3cb0daf 0x1ec05687fb8ff6 0x4ec06f87711082 0x24ac1f482fb125a) (w 0xf2c06f891b0ee2 0x2bc420813a925b 0x37c48d892b125a 0xbec1b5492f8796))) (q (q (w 0x61c40081749263 0x210403d80b104da 0x37c496892f027a 0x1dc449588e50796) (w 0xf6424a48e59236 0x246e22f82e287b3 0x1cb2495c45d0929 0x841f4492d857e)) (q (w 0xef4171492f803a 0x24d603d83669267 0xf2c40088e502f2 0x640108364926f) (w 0x12843fc4937926e 0x97c3bc86351273 0xf8405e82e505ee 0x5542ef840707ca)))) (q (q (q (w 0x214c47287450796 0x117c3bd875b042e 0x11143bf85b70b76 0x1dd449788470b66) (w 0x1dc424084850eee 0x23943a283cb126e 0x24de037874090a7 0x6413e80091176)) (q (w 0x4f438a878100a2 0x5541ed840b0812 0x125447287450796 0x1dec21c8441073e) (w 0x1dfc2dd875b0b6e 0x10e61e58853073a 0x200449a807702f1 0x1dd4242877106ce))) (q (q (w 0x10e647283cb0872 0x21063b880771081 0x22ee00e802107cd 0xe7c49dc84106cd) (w 0x11f424087750ee2 0xf2c42984390eee 0x11f448987768873 0x4440dc87750662)) (q (w 0x22dc09e892510da 0xf2c0f380430012 0x5dc0a681850872 0x23941e582fb02f2) (w 0x211c09e48538042 0x23b40bc49258042 0xbdc49582e291db 0xf74021833711da))))) (q (q (q (q (w 0x1ddc3ba8925116e 0x214c3b88481090a 0x8421c88e50796 0x23b61bc86fa90a7) (w 0x241cf8361122d 0x1df2492c021007a 0x100448e492b91da 0xe7c49282f707ca)) (q (w 0x12143bb8775116e 0xf43b880090902 0xf2c010885306c2 0x35c1f448538872) (w 0x214c1e5891d873e 0xcc425584c0924b 0x6241d0839b05c6 0x1ec45b817307d2))) (q (q (w 0x24943ba84850ee2 0xf4004885311ca 0x249a49ec3cb0872 0x11f419f8777116e) (w 0xb7421c83cb084e 0x24fc48e8774927f 0x2442983cb127a 0x1dd248ec439007a)) (q (w 0x1ec3b88485124a 0xf4004891d02f2 0x4f2472c43911ca 0xda43b8491d8222) (w 0x24743ba8485124b 0x239442983cb116e 0x10dc24a491d8012 0x1ddc203885307c2)))) (q (q (q (w 0x12143ba83cb0902 0x239442989250872 0x120441f8774924b 0x214c1b4483f88fa) (w 0xf82472c8e5127b 0xcdc17183990802 0x214c1e584850eea 0x247441f8777124a)) (q (w 0x23943b843998872 0x6449e43998732 0x248449748538732 0x7400c84390796) (w 0x1dc424287750732 0x1324485439990a6 0x1d021e5c59311c2 0x63c276443983d6))) (q (q (w 0x1df4429c53f0a8a 0x1a9c27d850d0a1e 0xafc15186430bfa 0x110c1a145fd8bbe) (w 0x2bc1f487728c87 0x23863ba81190906 0x190a472c0410886 0x1284467490b8082)) (q (w 0x9c42d487450efe 0x2b43b982fb0ef2 0xcbc3ba81190906 0x10407b83210732) (w 0x110c1a248cf8eb6 0x1dec472890b119e 0x12143ba43458082 0xcd619883350ee2)))))) (q (q (q (q (q (w 0x110e200840705c5 0x10fc3bb877307ca 0x1dc419f8481090e 0x24a43bb443f8082) (w 0x1dd4241847d0ee6 0xcd619a843f0672 0xce60cb81a10871 0xcd43bd8399068a)) (q (w 0x9bc3a243458eb6 0x1dda21fc27304fa 0x1dc424088cf8932 0xce42fe48e586a2) (w 0x1ddc1f282fb0812 0x120c23e80af0ee6 0xcbc3ba811911c2 0xc841cc82dd11ca))) (q (q (w 0xcd43bd804101ee 0xd143c1872d0eb6 0xce619a80410c86 0x233a1a2c2fd07d1) (w 0x1dd41a1847d06a2 0xcd4020810b0bfb 0xce408b85fc8c87 0x4f402083350c86)) (q (w 0xce620c82e2866b 0xd8416e82e1111d 0x120c3b98929066a 0x17f624c843d0eea) (w 0x11f43ba839f1081 0x17f4421877707d2 0x17f619a835d06c2 0x1262321c14d0531)))) (q (q (q (w 0x12043bb83e9086e 0x121c3b984850eea 0x1d1221bc5fd0ee2 0x2386105821704e2) (w 0xe7c1f286330885 0xf421b801b0012 0x1dd42408777066a 0x1dc42438773090a)) (q (w 0x110c24a43358bfa 0x17f60d0875a886f 0x1114423807706d5 0x1dc442083648c67) (w 0x1ddc1f48481073e 0x239619a84991086 0xd8a485c44307cd 0x121448ec771066a))) (q (q (w 0xb8a472c8e50eea 0x117c48549218772 0x120424287770eea 0xcd448388e5123a) (w 0x1694124858091cb 0x6c42349078b3a 0x1dd4472833506ce 0x18fc47082a09217)) (q (w 0xafc2c886d30c06 0x10fc3bf87830ac2 0x16cc2d687150f02 0xf941f5840b0812) (w 0xf641cc85df0bb6 0x1cb408b875b01ee 0x1dcc47287750216 0xf664858771090e))))) (q (q (q (q (w 0xf6431fc45d1235 0x121c3b9884705f2 0x1dd4472890b0ee2 0x176c1e542f9826e) (w 0x127c285877a8797 0x76c25c81970342 0x1b4c301861f0d22 0x1e043ad843f0796)) (q (w 0x102443683570e2a 0x4dc1f584430816 0xb941cc85df0936 0x1de449a874105fa) (w 0x1dc402883351002 0x1dcc24c848511ca 0x4da1e5c2f90906 0x10fe13883d9815a))) (q (q (w 0x21041e5815d0e8a 0x1de449a87410732 0x1dcc24287711002 0x4ec19a82f90906) (w 0x15841fa859085f3 0x1dd417e8918866b 0x1ddc240877108fa 0xbe617c884311ca)) (q (w 0x22dc038883f06cd 0xbe43bb84810ee2 0x1de4250877a8733 0x1206221849a8797) (w 0xbe22edc39908be 0xcdc21b4603916e 0x180c2ed8399088a 0xe6221bc603022a)))) (q (q (q (w 0xbe41ed85db092a 0x157c2ce4399886e 0x176e24d8776886f 0x180e1cc877508fa) (w 0xf74221833306c9 0x11f43bb87710c06 0x35c2428841116e 0xe6617c83990eea)) (q (w 0x16742d0819309d5 0x187e0d981ea8c07 0x1262348c8e909f5 0x120c3ba8843087a) (w 0x24ea21ec3990ee6 0x121c3b882f90156 0x20fe1cc8773087a 0x1114319801f108d))) (q (q (w 0xb8c48483628c67 0x20fc319845d08be 0x120c3b88775087a 0xe643b98843090e) (w 0x1ec1b542f985f2 0x10f60c381748733 0x2b422ec7fb04e1 0x20fe06a81370c67)) (q (w 0x193a421c4090935 0x193e16d8001117a 0x22f61068215117d 0x9c2470c0610271) (w 0x29c09d48e58456 0x242e20c849a9213 0x126a48cc63f0931 0x179c3c1491d8636)))))))) (q (q (q (q (q (q (q (w 0x24a618a8302924b 0x11de23b82e108f1 0x11e601c80190011 0x24ee2ce81930b41) (w 0x164249ec22304d9 0x1584372c5e10dca 0x25063f68492927f 0x10bc4a1c6730dd1)) (q (w 0x179c22689458bc2 0xca4327494788fa 0x10241f243238646 0x25261ab852e8653) (w 0x252e1ef83dd078d 0xc6600a83190051 0x13742a341918322 0xe441c3864e929b))) (q (q (w 0x106c20a82e2870f 0xce620983388723 0x151c29f81cf1291 0x1a9c35d8676882b) (w 0x106e19384fd085e 0x10ca353c2fb07d1 0x23ac0f5494f889a 0x2016020880491d7)) (q (w 0x20ce21888330925 0x19e42a886870d89 0x254e030813292a3 0x124a2ffc5ff0cdd) (w 0x130a335c66b0fca 0xb6a3f2c16909c2 0x5d24aac65706e2 0x1bbc3374957830a)))) (q (q (q (w 0x1ba42f046ef8bc2 0x256622b89408dd3 0x1b8637086e30dd1 0x11344a046e38b8a) (w 0x195e32b82da92b7 0x19ba4aec0710279 0x1804378495f8d0e 0x258e2f082a512c3)) (q (w 0x1bc431cc64d0c71 0x9f4326c5e104b6 0x7c1f249658182 0xa2c2d0496787c2) (w 0x25ae15f82a092d3 0xf824b6c3eb0929 0xc1a4b3c967060a 0x12524b7c36311aa))) (q (q (w 0x740ba49718812 0x15ba4b9c26b04da 0xd5c24a456f8476 0x25de033886c92eb) (w 0x9ba4bcc4cb0965 0x2ac136497b8316 0x130c0c385a492fb 0x5a4261497f89ca)) (q (w 0x194632882da9303 0xc0a4c1c06b06cd 0x261626084c30042 0x200e2608803098d) (w 0x25ba4c3c4dd0b39 0x262e17189898662 0x12624c6c3eb0935 0x25dc09d498f888e))))) (q (q (q (q (w 0x6242754977826e 0x195632a82da9323 0x264e182801b0275 0xb6a376c6ed0bc1) (w 0x1a1c33c46658cca 0x25864b085e08cf3 0x1a1c29f869911f5 0x2584150466f8cde)) (q (w 0x17844a184308d0f 0x12641de849a9287 0x265617d83e092c3 0x4da4cbc4dd0a7d) (w 0xe409d499981ee 0x10ba4cec1371337 0x17a43f3499f8ce6 0x187e037861e8fcf))) (q (q (w 0x206a4a7c47d129d 0xb4443a481b8bd2 0x256e23e895a90eb 0x213a419c47d1065) (w 0x17cc000484f85f2 0x62fa80008be7 0x52a2fac6110295 0x18540a546118c26)) (q (w 0x185630b814a8c27 0x70a0a5c6190295 0x194c16d41c38c3a 0x178637885e085b7) (w 0x1a220e1c6bb0385 0x1b6c32c46178db6 0x181e36d86068c33 0x1b22308c6dd0c21)))) (q (q (q (w 0x1b44309461d8da2 0x194636886508c27 0x1852329c6b50d15 0x1ad416d46158d6a) (w 0x183e33e860e85b7 0x19522f9c67d0be5 0x192c31646558cfa 0x632580008c5b)) (q (w 0x22a2325c189102d 0x179c4ad465985a6 0x1a2607b884e8cfb 0x151a345c6730cb9) (w 0x14bc0e7814d09da 0x25aa35dc8530d6b 0x6413846c981fa 0x1b6e23684988da3))) (q (q (w 0x251236ec6730dd1 0xc3c3fa46f1864e 0x133c26887f4861f 0x9ac06d8956899f) (w 0x2ac22e481784da 0x199c1e9484f800a 0x149c42946678b22 0xd8c01e83429153)) (q (w 0x73c297494586d2 0x10ca4adc53f0a8e 0x114407e85cb0ce2 0x2ac1d2496b857e) (w 0x27c12580b6874b 0x4ae09b812b025a 0x10d24d0c03b036d 0x55426249a38d16)))))) (q (q (q (q (q (w 0x269e0028118934b 0x9b24d4c6dd0865 0x10524d5c22d01aa 0x82c3f549ad89ba) (w 0x26c635184f6935f 0x17224d9c30107d1 0x1a2c21749b5909a 0x19c633884308d17)) (q (w 0x1a62333c0c10ccd 0xbac259842f0cf2 0x19c42e449b7864e 0x1ba2338c2bf01fa) (w 0x13cc2e249b5936a 0x13ce426842f0aa2 0xc4dcc30706d1 0x26f61a189bb807a))) (q (q (w 0x153421849bf92de 0x15124e0c5c90d92 0x3041e949c38a4a 0x199e13e8666938b) (w 0x135a4e3c6550d39 0x19b24e4c6110d36 0x12841e884f711d2 0x272e1c7832705d6)) (q (w 0x273600180711371 0x4ea4e7c03d0011 0x29c00449d180ce 0x275606d813a93a7) (w 0x19c24ebc8b90275 0x2f409d467188a2 0x146c28c87f493b3 0x146e05e81368a33)))) (q (q (q (w 0x27024edc38507c9 0x213a4e0c45101fa 0x27761d4884f8162 0x10ba4efc2970ce9) (w 0x6c1f4495192a2 0xe5e332839693c3 0xf9226bc18309ad 0x11cc171466581a2)) (q (w 0x264c1f3447188e2 0x1ace2fb86b29327 0xea24f1c50f0b89 0x27961f383e10156) (w 0x70428e49e785ee 0x130228ec5c50b92 0xc5c29f49e985ee 0x16342b7859293d7))) (q (q (w 0xd061a983408adf 0x135e2c684d70b21 0x116a4f6c0ab0011 0x128a22dc6510cf6) (w 0x3844d9467b8d1a 0x27be2fb869e9367 0x147632a86b10a39 0x130a358c56113c5)) (q (w 0xf9a4f1c4c7062e 0xc6c40f43018602 0x27ce056826c93e3 0x279a4fac2eb07a1) (w 0x137c4ad49e785be 0x27c05c44df85ba 0xc0205cc0f301ea 0x14844cb40f581ba))))) (q (q (q (q (w 0x27de02881388603 0x130c260802102e5 0x9bc11f823093f3 0x36c0b889fb84e2) (w 0x27fe1f585a093fb 0x148c29f4a0184e6 0x281627382e29407 0x100e206840305c5)) (q (w 0x27a2503c4e30981 0xc544c249e989c6 0x105c1714a098982 0xf044834417883e) (w 0x241a20fc4dd130e 0x1afa505c2df09ce 0xa142cf46bf84e6 0xa5c2a84a0d8af2))) (q (q (w 0x28462508a0f8dd6 0x9c2509c18b0a8d 0xa142d04a158452 0x28661268580942f) (w 0x169250dc2890b49 0x287627485410316 0x81a50fc57902a5 0x53c2c04a21838a)) (q (w 0x119c4b844eb89d6 0x27d61c789f49447 0x15d450b46ef8dde 0x270615f89c0942f) (w 0x1302512c06b0271 0xc544b74a2785f6 0x12842594a2986c6 0x35c4594a2b85ca)))) (q (q (q (w 0x28b62bd85a09167 0x1f7e17e87df07cd 0xcb2517c3bb05c5 0xcb61a488590cb6) (w 0x196e27484dd02e9 0x15442ab82370ae1 0x27161f989c49463 0x20043ef89cf06d1)) (q (w 0x157c2d349cf85f6 0x159c10785528b4f 0xf4400782f09467 0x2ac1f3400f87a6) (w 0xbc64ca82fb139e 0x14762e2834f0a39 0x273e16f82f313c9 0x28d626881590969))) (q (q (w 0x28de29a82e50965 0x28e632a86cd0ad9 0x1312499c3511265 0xcf41b344c58992) (w 0x28f606c83e49477 0xd4c29f4a3f8742 0x290e26e88011483 0x2622522c3a107c9)) (q (w 0x10409c498985ba 0x1ad2524c36b148f 0x201409c46b586a6 0x2906520895a9497) (w 0x256a35ac6b510a5 0x16cc2d88945062e 0xd444904a4d85ba 0x293e17283d49243))))))) (q (q (q (q (q (q (w 0x1b323fec7fd0b25 0x69427e4a518caa 0x2956035836894a7 0x265252bc3b70751) (w 0x2ae17d83e70156 0x296605780a70d4d 0x296e260831b1005 0x2952362c95f0d89)) (q (w 0xa3c2d24a5d85ca 0xbd4503428f89ca 0x297e0c28172940f 0x4d2530c38f07a5) (w 0xe3c1e84a63820a 0xbcc1d083e094cb 0x15841c7866694cf 0x22d63f488b48ccf))) (q (q (w 0x29a6217887907ad 0x4ea535c8350545 0x106444348f991f2 0xc544f8894494db) (w 0x18b432b49f185ba 0x17542ce4a6f843a 0x29c62bc85a08bab 0x126a539c3c105c5)) (q (w 0x18041514a6d94da 0xb8c1ab853e94eb 0x1a5e34b84b294ef 0x167a53cc3bf0b01) (w 0x3541184a7b849a 0x4ea53ec26b04de 0x94c10e4a7f819e 0x128c2a88553071a)))) (q (q (q (w 0x17dc2fa868f0c56 0x15a428c421d8a32 0x134c10e42538ad6 0xb0c16082bf09aa) (w 0x17142c8858d0fce 0x17742b085c90d62 0x1a04426867f0dce 0x10c210ec6830daa)) (q (w 0x744f642c181fa 0x134e08280088587 0x1d3226ac3790ded 0xddc37b451986ee) (w 0x18ae01f80088b23 0xd9a341c2bf0b95 0x11a41714a8180e6 0x2a0e24a846988da))) (q (q (w 0xc640c881950b49 0x640f08a5e8323 0xc662278832832b 0x4f2419c1fb03cd) (w 0xdaa52fc111018e 0x5dc0f5436b80e6 0xe3c43d48eb91d6 0xef448d487b94ca)) (q (w 0x7a446681ea9237 0x2a165018338919b 0x1512543c1650985 0x1ec1b44a898a06) (w 0x146628c86f69517 0xf421d2c3b70749 0x15ba43cc43510f2 0x1fbc25b456f94a2))))) (q (q (q (q (w 0x28409847ef8b26 0x6240bb4a51825a 0x4ec00d83e6951b 0x2a460b281e4951f) (w 0x108a549c0fd0cb1 0x2a561de84df135a 0x2a5403484d50ea5 0xbac3a7849b0932)) (q (w 0x35c063835f0e92 0x20b44188327090a 0x1d4439f8051002e 0x1cfe17a82e289ab) (w 0x180a3a9c15503d5 0x1542275c90709d6 0x9722fcc4b90bf2 0x157c13985511162))) (q (q (w 0x1512301c59d0b4a 0x35c43b482d83f6 0x21de06b81369063 0xd14458ca5707cd) (w 0x2a400442fd85fa 0x5dc0a681b8868b 0x23ac01f88cd11d6 0x7ac01f88cc920f)) (q (w 0x2a5e0218934952b 0x145c2e34a9983d6 0xe6417d88ea9537 0x2a7609c8041007e) (w 0xe7c48bc91707d1 0x2a861bc8700953f 0x22aa551c16d04dd 0x1c452448ab80f6)))) (q (q (q (w 0x131c0c481729493 0x37409d4aa58982 0x2aa603b89d4954f 0x131a555c49f09f9) (w 0xb9425c4aad85f6 0x2ac608a8138955f 0x9b2559c2fb1549 0x5d40a781870462)) (q (w 0x7d437c4ab593f6 0x2ae610b8554956f 0x155255dc32106c9 0x189c0ea4abd9182) (w 0x2b0610b8258957f 0x24522ebc5d71431 0x2b0e1f483e50036 0x2b1655a801913f5))) (q (q (w 0x2b1e00c801b098d 0x4f2564c5610b1d 0x36c1a24acb9186 0x1eaa566c26f04d6) (w 0xc5c1b44acf82ba 0x1374261495b92b6 0x83415c829e95a3 0x334004420d85a2)) (q (w 0x1dc4534ad3818e 0x3541ec826c914f 0x68425084f887b3 0x2b5e17a846695ab) (w 0xc1a56cc3510685 0xc541834adb862e 0x2b7e083813895bb 0x1dc2570c4e70a7d)))))) (q (q (q (q (q (w 0x2b963bb8ae386ea 0x1d12312c62503b5 0x574424487190e2 0x2b9e33e87749093) (w 0x1d1a567cacf0e99 0x2b943be45198a32 0x2bae084813695d3 0x4ea47ac8f50bc1)) (q (w 0x2bbe0668aed80ea 0x792578c11110bd 0x1be223cc1e708f2 0x8ba579c75d06ee) (w 0xea2117c2b30b6a 0x54a21dc43b0772 0xde43b84af5834e 0xe0c3bb4af78df6))) (q (q (w 0x2bee0fd847895f3 0x1dda57ec0750011 0x43c09e4aff86ee 0xc9c3ba4b01818e) (w 0x6bc40780089607 0x1d14168875b03d6 0x1bc57e480f90e2 0x2184438880f160b)) (q (w 0x203e3a282d10eb6 0x7ec0f281c90a89 0x1b4c2c784cb0efa 0x158425085530dce) (w 0x1774105822d0efe 0xa0c0a9877904e6 0x203c1458781050e 0x1d6c169874104e2)))) (q (q (q (w 0x1b9e40780cf142a 0x1dfc1c785610ce1 0x2c260678270960f 0x7940f481a915f9) (w 0x2c1409e4afd83f6 0x2c361bb87709617 0x33c09b4b0f8eee 0x2c4e582813a9623)) (q (w 0x11442a989df0865 0x1cb42b084a1064e 0x45c084877f0eea 0x1d04169875b11ca) (w 0x3dc2ef8841160a 0x2c241058b110276 0xa2c06787810dce 0x2c12373c779101e))) (q (q (w 0x203e09b813b015e 0x16d43ad82d30e82 0x157c06782610aba 0x1d6a584c5610efe) (w 0x2c243a282d10b6a 0x13c425485610efe 0x2bbc0bb4b098dce 0x1b9c0c38b1590e2)) (q (w 0xbac1c785f8962f 0x111c22688ce8bf3 0x1992467c5df12a2 0xfa44978915922a) (w 0x17e43b988cf070a 0xd740aa87790942 0x24541f445f9864e 0xefc01380ee919f))))) (q (q (q (q (w 0x1574050858305be 0x4ec4078b0500d2 0xb4c3a0816b026e 0x17e43bf85b50eb6) (w 0x9840678585030e 0x12a458486e7162e 0x5d22fcc5bf09e2 0x4ec46d891580f6)) (q (w 0x245600c891492a3 0x33c2fc89510ee1 0x17e63738b17030e 0xb4c4a8c16b0e81) (w 0x45c08a875b0012 0x297e0678a5f027a 0x640ba8af11609 0x2c5c2fc877514be))) (q (q (w 0x2c522fcc6e7030e 0x61c2fc87810516 0xddc37d45f98dce 0x5bc168885c8dcf) (w 0x1d6a42ec8710e8a 0x5c43a0886d05a6 0x21b43ad4a5f82da 0x21c43a2816f05a2)) (q (w 0xddc4394a5f94be 0x2c4442e85f895e3 0x1d6a42ec5f914be 0x278c1814b099026) (w 0x2c5e4368136962b 0x239425584c70036 0x17e62fc885d09e2 0x2c6643888611609)))) (q (q (q (w 0x24122fcc75b0bf2 0x10fc5824b1b815a 0xb4416987450e82 0x21c22fcc85d0bf2) (w 0x17e406780c7160a 0xb440d7875a8bf3 0x21c43a2800903d6 0x4ec06780cd018e)) (q (w 0x1bea2fcc85d0bf2 0x16e43bd485d95f2 0x1d04169875b0bf2 0x1de4175877295f3) (w 0x2c7e3738770963b 0x2c1a590c3830ef9 0x12b456187730b62 0x1de2583c5df0bba))) (q (q (w 0x1e041388b0714be 0x1dd416887450516 0x2bc08888650e5a 0x1bc58280ad020a) (w 0x4dc09d807b00ea 0x21962fc877b15f2 0x1d1416885b90eb5 0x17e43bd8865019e)) (q (w 0x62c0c381e48bf3 0x2be62d5878290cb 0x2a545854b078bf2 0x1a457b4b0b960a) (w 0x3dc4d14b2380f6 0xc9c1c7890506be 0x1fe433b49a38bbe 0x1dcc17589a2964b))))))))) (q (q (q (q (q (q (q (q (w 0x2c143b8880f119e 0x1de409d805100f6 0x2c1c3bd816d02d6 0x233e1698741019e) (w 0x1d04467843f1615 0x1d6c3bf877505a6 0x33c2d785a90b5a 0x233e58385f90f06)) (q (w 0x197632e838f133d 0xb444cfc5af0eb5 0x17e43c188cf0e8a 0x233e03488ec8bf3) (w 0x268e4388b050271 0x2c1e0f581ab1199 0x4f2416c5291059 0xddc3c74b0b80ea))) (q (q (w 0x1134227873c8f1f 0x1be41c187628e7b 0x44c5794b278ed2 0x240878af29653) (w 0x21b43b14b299652 0x2cb61c186f89657 0x4624d9c9b31585 0x37c09d4b2f873a)) (q (w 0x245635389149663 0x2cc448a8a5f1585 0x2b40578271030e 0x25aa0c3c0df0012) (w 0x177418c4915864e 0x25ae14281528633 0x2cce3c383750f49 0x2cd63d383ff0e35)))) (q (q (q (w 0x61e06f899b030d 0x6e24cdc54509dd 0x64c54884c30a0e 0x8fc14c814d0316) (w 0x4da59bc16d04e2 0x9c20c3c0df030e 0x2c2414c816b047e 0x2bb45844b398bf2)) (q (w 0x1d120c3c0df030e 0x2cee3ad82d185a2 0x2cf63b1844f0e55 0x2cfe2fb868f0949) (w 0x2d0624d8407110d 0x2cea5a1c6db0901 0x43c43b4187830e 0x24bc01088b090ef))) (q (q (w 0x2d1e571877c968b 0x2c2a5a4c3750e0d 0x5ac1384b4b81ba 0x4e406e886c969b) (w 0x2d3e43b8b050276 0x166c5134b51830e 0xe6c17140ab8156 0xab6156813696a7)) (q (w 0xacc0898b450011 0x98406f8877055a 0x16d42dd8b5110e2 0x19c00442ad830e) (w 0xddc4204b4580c2 0x6c45889b296ab 0x44c08b800900ee 0xab450a88e5026e))))) (q (q (q (q (w 0x61c5a8887101be 0x2d4443880df0276 0x2d4436b8870855b 0x61e0c382ad0562) (w 0xab606e801b0279 0x1a2e2ef868b06bd 0x1bfa4d9c3770e09 0x1ea25a8c78706ee)) (q (w 0x1cc639e873108ae 0x1c2239ec3770f0d 0x199a384c70d0ac2 0x199e1fa85df0bba) (w 0x2d5e15980a9045d 0x1d3a335c66b14c1 0xac40f54b598942 0x21c4577871496b7))) (q (q (w 0x2d7e436813896bb 0x245b0c1130271 0x2d7438a8b191602 0x2d7608781389633) (w 0x4da590cb210df5 0x745ad40e381c6 0x2d8e438886d0276 0x2d961f9898d0eed)) (q (w 0x268c4388b0516c5 0x1e2455087ae9347 0x1e3c5a486fc9543 0x268a3c7caa10dfb) (w 0x197426a4aa196ba 0x1d243a58755064e 0x138c1f58a8289ab 0x1de431b84c114c2)))) (q (q (q (w 0x1e0417282eb0cea 0xc9c3338a69085e 0x1dcc3ba877f1136 0x177c578877709aa) (w 0x21cc43b8b1903a6 0x21c455080690df6 0x12ac3bd85bb0b7e 0x4dc05e85b90b6a)) (q (w 0x2bfa271c9a3021e 0x21cc27184470932 0x21c455080690df6 0x138c2d7878289c7) (w 0xb7416f847a89c7 0x130426e891e88f7 0x1e0417282eb0ef2 0x1dfc44d866714d2))) (q (q (w 0xddc3bb84d50ee6 0x12ac05e832708a2 0x16d409b877b0eea 0x16bc3c185b90b76) (w 0x74c2ef84e30e5a 0x268c43b810f1632 0x2a8403486fb10e6 0x1cc439944d590e2)) (q (w 0x197623d849889c7 0x199e563816f03d1 0x16d433ac4ab0985 0x740f447338b72) (w 0xc6c4c84873802e 0xc3a4c8c59f0b42 0x6f40bf8239069a 0x179429d85c70b8a)))))) (q (q (q (q (q (w 0x7a401d81b88473 0x1716265853a861f 0x151a2a0c4dd0a81 0x7fc2a349a389d2) (w 0x1764122859e94d3 0xc9c2194a838af2 0x279400283049543 0x68427c4af18752)) (q (w 0x2d2627284c29633 0x25bc18383511289 0x1ed42f587d096bb 0x24943bb48899112) (w 0x11c416785d896c7 0x12843fc86ec859f 0xb4c07e89a88ff3 0x26a62fc80f085a7))) (q (q (w 0x2d9e3ab83f50e21 0x2da61f883f50e39 0x2da439383f30f65 0x1e5c1ff871896d3) (w 0x1dcc1f985da8e33 0x2dae06a843e8bb7 0x176c06f880f07c9 0x176e16883eb0e2a)) (q (w 0x1e6a1ccc3990ee1 0x9aa38ccb690e32 0xcdc22242438486 0xc5c4b3433788be) (w 0xfcc390431787c2 0xfcc3d847218f5a 0xec0f2479b8e4a 0xa6c2ed8b08901f)))) (q (q (q (w 0x4ec051882e8bb7 0x9bc136816b1352 0x17e41f58b3b019e 0x176e2ed829b1612) (w 0x7a2417c0731539 0xe4424d480f901e 0x298436285568723 0x6240f446c5871e)) (q (w 0x21b440a49a9831e 0x2da656d8368953b 0xd9a4adc2dd12b5 0x228a5b6c2dd0686) (w 0x2c9421a48a381aa 0x2c962ef83270942 0x246a5b7c4630931 0xb84210491b880e))) (q (q (w 0xf6c1d24b7185ba 0xf6e1e085d6874b 0x191a21dc0af0875 0x179448045d78bc6) (w 0x24062418a608c8f 0x2d32530c0cd13a1 0x12144fa4b4d81c2 0x27f600289fc93eb)) (q (w 0x20ba377c4850ddd 0x17a43ff482f8006 0x24fe2f1893e8fff 0x21e220dc4850835) (w 0x121c4db48798906 0x271623f89c4936f 0x273a532c48314c9 0x17a43584b73881a))))) (q (q (q (q (w 0x1bc624286f08d63 0x272a43dc48310f5 0x5c4f049cb890e 0x2dd60b589fa93c3) (w 0x1b6653285610db1 0x12d218cc38f0631 0xc4d34b778942 0x2a325bcc13d134f)) (q (w 0x1c3225ec021097a 0x1cba5bdc79506ee 0x6e25bec6f506ee 0x14140218b7f8392) (w 0x2e0603d893503ce 0x2dfe0f2880f16fd 0x2e0e24d88a509d9 0x58c0b6854714da))) (q (q (w 0x2c24168854516fe 0xdc0494b858536 0x1a40f380378372 0x2e143bb83770df6) (w 0x15145c085290ee2 0xda5c2c29b1612 0xde03481e70392 0x1bc0f3803f0271)) (q (w 0x13b4142826c970f 0x14bc0a982dd0446 0x2e2e19c849a9713 0x2c240b1816d09da) (w 0x14ac48e82d10536 0x2e1c00480d51712 0xdc37d83770eee 0x1dc40b6816302d6)))) (q (q (q (w 0x151c2a28b8116fe 0x2e1414d8b0905a2 0x13b418f8094806f 0x1dc41bb86fb00d2) (w 0x5b40b1864b1516 0x1ec0348b1e863f 0x79218fc31f03d2 0xdc14d8b091512)) (q (w 0x247617584b689db 0x13b40b681631705 0x2c24168831f0eee 0x35449e431f8536) (w 0x5ac0d9800889db 0x2e0658281e903ce 0x2b340b189c302a5 0x25aa4e1c00709da))) (q (q (w 0x13a42a289c30a4a 0xdc5c08547063e 0xde168829b1612 0x245a18fc0af0279) (w 0x61c13680090162 0x8c400281748a4b 0x270e120826c92d7 0x9ba5c1c30507cd)) (q (w 0x4144824b85802e 0x26460b68990970f 0x242ba81a902a5 0x79c0b1816b1322) (w 0x26464d58b0503d2 0x2c244c882650275 0x2c8c16880370536 0xdc14d8b090efa))))))) (q (q (q (q (q (q (w 0x35411682709323 0x7a45c6cb051713 0xb4414d8b091322 0xdc591877c9323) (w 0x54a591c29b1612 0x1dec1428b8f8356 0x2b41c78b2504da 0xfc42380090eea)) (q (w 0x58c0aa813d01ee 0x5b43bc82eb02d6 0x2c9614d8b0905a2 0x2e0433689390ef5) (w 0x2c9405e80d507aa 0x1dfc2ed85df05d6 0x1de40aa81e71322 0xb4459181e902da))) (q (q (w 0x149249cc29b1612 0x1dcc06f8815007e 0x5b40f3835d1272 0xb4459181e902d6) (w 0xc1a49cc29b1612 0x2c96545899196da 0x245c0c04306cd 0x24e43b8813b01aa)) (q (w 0x2c8c0f4816b03ce 0x24e614d8b0905a2 0x5ac23cc62b08f1 0x61c136826f015a) (w 0x79c0b5862a9647 0x2e460568b0503d2 0xb941758a8b0ee1 0x164c36987d7096e)))) (q (q (q (w 0x297c13987790996 0x1774138826d02aa 0x1dcc5c887810bb6 0x24e401b877d1646) (w 0x297e168829b1612 0x11e2591c1410e59 0xb4452f80db01aa 0x223223cc29b1612)) (q (w 0xbac1cc488d8bbe 0x1de4265888d05ca 0x79c0aa816d0086 0x1dcc582800903d2) (w 0x2f406d80df01aa 0xa6c58482d10bb6 0x24e401b877d0f02 0x233c23c813d0733))) (q (q (w 0x11e41cc88510ee2 0xdc3be829b1612 0xe6628384aa806f 0x11e626189e309dd) (w 0x13be26482e51121 0x1f42283c3770f25 0x4ea446c7bf0996 0x17743f748cf80d2)) (q (w 0xea442388148fdf 0xf9c29283b700de 0x5b40b580df122e 0x278e26e859e9273) (w 0xbbc174c2e9070d 0x2e4606d800894bf 0x2e4e09c813b0082 0x2e56566816b0011))))) (q (q (q (q (w 0x1a416884ed1725 0x204c0fe81f902a6 0x9940f544ed806e 0x24d4402804310a2) (w 0xa6c06d8b389727 0x132c3f74b3985a2 0x9c459b81550ef2 0xa6c59c800901aa)) (q (w 0x9cc40982d10bb6 0x8fc5c987810bf2 0x54c03482d1050a 0xb9401b81fd03f2) (w 0x24d427688131516 0x13b640986fb0ee2 0x13b23f7c8c30275 0x2daa276c38306ea))) (q (q (w 0xb443f78b0503c2 0x126a3f7c813006e 0x23c014831d863a 0x1dc41bc86fb03fa) (w 0x10401a80cf126a 0x1bc00181390276 0x13b401b82d10eee 0x21e201ac7ef1026)) (q (w 0x1e445c44ed871e 0x1fbe15f85d680f3 0x1f363dd84cb0f99 0x27ca58acb15098d) (w 0x2e54461885101aa 0x2cde06a813c93e7 0x2e4e3cf89010f2d 0xc9c21a4b978f62)))) (q (q (q (w 0x2e6e49a8b149733 0xa141388b390be1 0x54c1688acd047e 0xd43be81ff03f6) (w 0x2a6259cc0371026 0xb440b68b3900de 0x143447b4a999026 0xf5433688e909f2)) (q (w 0x176c2ef82e50606 0x20543b980350efa 0xc9c27e430385a2 0x1b4c3ba86a111ef) (w 0x224426485930b66 0x1dec2ed85dd0606 0x2e6c24f81970c3e 0xa143c082730086))) (q (q (w 0x9c454c8771017a 0x7fc0fd8153047e 0x1bc0f5803f102a 0x1df40b68b390006) (w 0xb4401b8813006a 0x2e6c255822504d6 0x7ac021803f102a 0x2ce4001806f0c3e)) (q (w 0x1df40fd81ff02a6 0x204c01b82d102da 0xb8435d4303806a 0x2a2c40946a185be) (w 0x2e6e0c3826c9533 0x1dcc592889d10f1 0x88c08887751736 0x24d400488c30642)))))) (q (q (q (q (q (w 0x1dc454c82e5100a 0x54c18182d10bb6 0xd43be81ff03f6 0x4e407b80371026) (w 0x16c4254855c9533 0x2e7611189ab0492 0x11445cfcaf90ef5 0x176c276887b064e)) (q (w 0x1dfc0578b9c89db 0x1dd439682eb09da 0x149408881050ee6 0xc0c3bc82d10012) (w 0x1df40ff81fb02a6 0x3dc01b8813006a 0x149654c835d0272 0xc9c2ae838510f1))) (q (q (w 0xbac2d8877b0952 0x9b45cd82490ee6 0x1de416885db044a 0x7fc0fd81530606) (w 0xdc40980350efa 0x24e416f830490f7 0x204c16883ab0752 0x24e617584ec8757)) (q (w 0xeac49c89170ee5 0x1dd4396887b0efe 0xfc08a810703d6 0x1de44098525000e) (w 0xd7409c80f70606 0x157c2ae43ab9532 0xafc22885c90d12 0x12e424f85a90f06)))) (q (q (q (w 0x1dfc3fb8673109a 0x19b4334815504ce 0x7ac3ba872d09da 0x45408382eb07aa) (w 0x37c4618773007e 0x3dc54c83ab017a 0x176c2ef85dd0272 0x204c181877905a2)) (q (w 0x35411182708607 0xb441818b0503c2 0x1df40ff81fb02a6 0xd601b8813006a) (w 0x2ce201bc44d0f05 0xb4401a800302d6 0x14a42a240359026 0xc0e069826c85a3))) (q (q (w 0x54a1d5c46d0885 0xeec2c044ed8442 0x1f2c2b087c68777 0x1cec22887a68a4b) (w 0x17762b087568bb7 0x79a2efcb670e91 0x88415946898402 0x8742494749858e)) (q (w 0x1d5e00f826e843b 0x740b384ed04d9 0x204e1fa890089db 0x160243dc0191709) (w 0x1d222c0c22b0442 0x7742a34749821a 0x2a6606c826c9273 0x2c5259cc16d04d5))))) (q (q (q (q (w 0x1b842eb4b6782d2 0x13842a346e18bc6 0x167c53c85a4970b 0x96e10b825a8b3f) (w 0x154a5cec22304d5 0x85c2508b190d82 0x2e8625087a08d83 0x2e8e01a82d50e85)) (q (w 0x57458c88ef04b1 0x23be10b82d50942 0x136c1a583b1138d 0x155c2a9830d0302) (w 0x75425a84b909fa 0x1f8425081a111de 0x230431a88e90fee 0x57410b82590c62))) (q (q (w 0x13744fc463185aa 0x23be05e83e48c6b 0x271e0a181410de5 0x188c560c0351581) (w 0x1eac0d0815d03aa 0x1ec43a687630f5a 0xc8427d41d59746 0x2afe55f85e08c47)) (q (w 0x2e8e01a85e50dd9 0x7aa343c0350d0d 0xefc2c14ba580ea 0x2ea600b8136974f) (w 0x222a5d5c21504bd 0x2ae25d6cb630af2 0x18b43674ab9871e 0x87e11b821f0ada)))) (q (q (q (w 0x1df211bc55f13fd 0x5743db462d8fa6 0x1ede0ec81d70ea2 0x1a224ffc50f1631) (w 0x5443214baf80d2 0x29ae53584328c87 0x195a5d8c4530ca9 0x2ec2229c45508a6)) (q (w 0x152453e445588aa 0x9ec13b85f69763 0x2ed60848a249767 0x4e242fc10510bd) (w 0x23a427c4bb780d2 0x2eee5638b149773 0xb0a5dec10711c1 0xd43f4433b8676))) (q (q (w 0x2d260b28b48977f 0x2f062878bb91745 0x54a53aca750bc1 0x2f160ff8bc383f6) (w 0xe425e3c50d132d 0x3dc42846db8db6 0x23ac0108a8a9793 0x13d42194bcb83d6)) (q (w 0x11bc24c44338b96 0x2f3622782c089eb 0x1a1a5e7c3b10ae1 0xaec2fa4bd1842e) (w 0x12e418684da97a7 0xd5c17144b9896a 0x962452c545114a 0x23d25eac27b02ae)))))))) (q (q (q (q (q (q (q (w 0x2e2a47ac0350342 0x2f6624c8bd788be 0x2f6e24c846d1715 0xb8a5eec5210a89) (w 0x2f3c2ab4bdf8a4e 0xc4426c4bcf8aa6 0x7060de81c10a76 0x281226cc3bd1149)) (q (w 0x14ae2a285470a56 0xd12452c1a1053d 0x2a8c135880f10e6 0x12842ab4a0582da) (w 0x111c15a85d897c3 0x2f960c9898097c7 0x13f2359c6b30a3d 0x2f9e25086e90d46))) (q (q (w 0x29f246ec32711b9 0x2b9c3c14be982c6 0x141e1f8850697d7 0x2fb63e8844d0f4d) (w 0x124a5f7c3830f95 0x293c1b245078a0e 0x81610289a2949f 0x141c24983f10e15)) (q (w 0x2df422b8b7a8a0f 0x1602283c50717e3 0xf6c2d043c18782 0x124c226873c87b7) (w 0x26d622689b48e7b 0x2fce0d381f903cd 0x7a2486c90d0e29 0x1fe25fac1fd02c6)))) (q (q (q (w 0xd025fbc15d05d6 0x1bea1a0c0430a0a 0x1bfa282c77100b6 0x1ab25fcc70d089a) (w 0x5a453e4bfb8bde 0x122e245843097fb 0x25a5ffc4dd0b49 0x2d4076409783da)) (q (w 0xa0c11283029803 0x114e1b884529807 0x4ca48ec15d1239 0x23ec2d2413380ce) (w 0xb1e163815291f7 0x155a602c10712a5 0x1e8a603c217071e 0xb423d1c7c5089a))) (q (q (w 0x15d44f14c098396 0x303608085f29817 0x3032607c527132d 0x18ec1404c0d81fe) (w 0xe261c4864e8503 0xba61e982e907a9 0x54a31dc44f0e59 0x5745bb4c11838a)) (q (w 0x30560aa8ac09827 0x1b924d9c9b30f19 0x25645be4c1787e2 0x6843e04c1996f6) (w 0x2adc3b44c1b8ed2 0x1c5c1ff8792956f 0x1c2c1ff86f2983b 0x30762498c1d06ee))))) (q (q (q (q (w 0x1bd2538c28514e1 0x271e4e3870f028a 0x307e39483ff0fa1 0x308624484e31281) (w 0x2dee249844d16f5 0x2dec60e844d183d 0x1c5c0a0872e9847 0x1c8c0a087388e5f)) (q (w 0x2da397c72f06ea 0x2de094812d0786 0x1632094c57b0841 0x1bac36a86e30a6a) (w 0x1b541da856e8787 0x132c3ff8381069a 0x2229ac9410dd6 0x2cd439e456f900a))) (q (q (w 0x30746118bf90f52 0x11e02380908e73 0x1f1a048ca5b07cd 0x24239ec7cb127e) (w 0xcec400409185f6 0x296c401899513ce 0x2ad219dc47905f6 0xf9c42789fb0042)) (q (w 0x53c5fe480387ca 0x1cf639e87c8932b 0x1fcc38387090fcd 0x2cf43b047078e16) (w 0x15141a989448e13 0x24a23f9c2fb1002 0xf0a494c01f07ba 0x1c9438d8561089a)))) (q (q (q (w 0xf0e39487270e46 0xf92391c0c91279 0x24f606983030ab6 0x9fc31e838105b5) (w 0x1f9c3fe85690ad6 0x1fa4265837b0da6 0x25cc4b58a7c84ff 0x18f628786e285b7)) (q (w 0x2152371cbef0e19 0xfcc3af47e7820e 0x21ec004496b8e26 0x4dc09d810710f7) (w 0x2cd603886fc93cf 0x2e444f34b3d8272 0x18455849e79356 0x240b88acc9723))) (q (q (w 0x2fe606d89d097df 0x1ffa397c72f1281 0x2d1459847ff8ac2 0x2ff60388882968b) (w 0xe403e8a590011 0x3076088890494b3 0x4da611c0350cf9 0x296409d4c25820e)) (q (w 0x293252cc0df026e 0x37c5cd4a4d8b52 0x18b60e9862c9737 0xa8a150c0350541) (w 0xd415242a3806a 0xa7e01a829e854b 0x75a364c0350d91 0x11f45e641d7806a)))))) (q (q (q (q (q (w 0x17162f485c4979b 0x29aa4e1c2451385 0xb544244a6b806a 0x258e01a89629093) (w 0x7023dbc0350f6d 0x179c4da41498292 0x26d601a8a748383 0x2fda335c47d0cd5)) (q (w 0xd44e04487890e 0x29d601a8b289383 0xba223fc47f0a0d 0xd412d42e98906) (w 0x141e16a8bd484b7 0x2292242c4851541 0x178c36c48a5806a 0x120e24186c48db3))) (q (q (w 0x121a0e0c47d0381 0xe0c383447d85aa 0x278400d88b0890f 0x1bfc22786f48d8b) (w 0x1bd64a088090706 0x75a37fc1c902a5 0x1c1e31380f713ee 0x245a404c1c5036d)) (q (w 0x21ea458cac316f2 0x4dc09d803907b2 0x2304279487b81be 0x7d438244f38ce6) (w 0x2fba382c1a11836 0x2ef40044aa187b2 0x126c4b084229653 0x1ae635c85c48847)))) (q (q (q (w 0x2de63b084510e55 0x22363fe893f1119 0x1ec43da84e30dc1 0x117c1c847b18f66) (w 0xbac3d043918932 0x2cfa22fc3d51202 0x143c4ff881b1032 0x206601a8b268f43)) (q (w 0x1b4c22684870f49 0x121e3f489410dc6 0x1b8e3af83f10ec5 0x1d7e3fe888d0f99) (w 0x28ea11cc2390b1d 0x1d7c39e47a580e6 0x1ed41f8879c8e7b 0x1ed629a87be8ebf))) (q (q (w 0x2e540b5806f1539 0x2e6c0c3822904de 0x8945cd416b81be 0x206e0a78be88f9b) (w 0x2ab404881890675 0x2cbc4f04091944e 0x15720c4c039000a 0x8b41f484bf174e)) (q (w 0x241d08b6b147e 0x4dc09d80390312 0x276a0c4c87b01be 0x11443f7433b87d6) (w 0x1fbe0d08962897f 0x1eba187c30f03c9 0x1e663e4879907e2 0x227a371c6e30ed9))))) (q (q (q (q (w 0x2dda3d7c2e502aa 0x16c0eb488d82aa 0x289e1148a9880b7 0x21ea10ec4570439) (w 0x2c1456f4187830e 0x2c9e4238138953b 0x2a62597c163101d 0x132c5644b3f845a)) (q (w 0x307c3ee86d30e4a 0x1cf43f483ff0fb6 0x1cf606c88688e4b 0x1cb23edc0610011) (w 0x1df43c1877f043a 0x1bea10ecb21177a 0x5143eec13900c2 0x2438a8113043a))) (q (q (w 0x1c642dd8486843b 0x16ec39844878912 0x1dfa434cbbd1282 0x223ffc7830ffe) (w 0x1c6410e848710d2 0x51437d44878912 0x2d7c1e187db028b 0x1c6410e84870b76)) (q (w 0x121e45183c38912 0x1df2434c10f1209 0x2c243ffc7790ffe 0x87406a8a149593) (w 0x121c1398725087a 0x87624487191592 0x2d8221ec2c90565 0x1a437e448780de)))) (q (q (q (w 0x354087813d10a2 0x21a45828b5e8dfb 0x87437e83c28e4b 0xf0e01a875a843b) (w 0x122438c87ff043a 0x8ac3fd88e4843b 0x21a62da821c8dfb 0x1df42d98ae70f69)) (q (w 0x87443483c30a92 0x223dac4890e32 0x18459a4869920a 0x2f4527872e95cf) (w 0x4e409d87310082 0x202c4af8ae715be 0x2cf2397c4890e32 0x1dcc39781151722))) (q (q (w 0x293c41f8008949f 0x8742da875b006a 0x1bc558872e949f 0x4ec03489c68e5f) (w 0x1cbc00480d5170e 0x1dcc3ad8035149e 0x87610e87b50b6a 0x1cbe11480d908b9)) (q (w 0x37c3dac99d0011 0x2b0a4cec21d107e 0x4dc03d8b05015e 0x8744ce80df0276) (w 0x26764a98b20843b 0x228c0044a4f8226 0x87406785f9149e 0x8e2527c7ff1147))))))) (q (q (q (q (q (q (w 0x1dec26585610a1e 0x16e43bc87830efe 0x1b7c36986b707ee 0xe1450842398fd2) (w 0x16e406983e50f82 0x1ee429287c70f32 0x228c52783eb0472 0x8e62da821d0912)) (q (w 0x55435f45259592 0x227c2b085550b1e 0x1de43c1877f0996 0x1dcc06988028d7f) (w 0x87429283eb07e2 0x233c59645258472 0x1e6601a8769019e 0x87411c85250ffe))) (q (q (w 0x9c405889fa8f73 0x230434a86be8f83 0x1fa437486eb0da6 0xf941f382e5070a) (w 0xfc43b980d307d6 0x8e43dc821d0f32 0x2062292c77d0a4a 0x122458480cf119e)) (q (w 0x1e660328a3a8d7f 0x2e8c287817f0d71 0x1d6c3bd827f116a 0x9442d887790f06) (w 0x8e429286bf01ca 0x24f20bfc77d043a 0x3fc2f7427f8bf2 0x227c218885902be)))) (q (q (q (w 0x202c3fb867906f6 0x1dd45d1802b089a 0x1de43c1875b0012 0x28fc1fd83f70e82) (w 0xe741f382e5070a 0x1dcc13f80d307ca 0x14940bf83eb07e2 0x1dc211cc21d0472)) (q (w 0x251c37883211502 0x1e0c3ba877b089a 0x28fc11c85b10012 0x34c1f2839d070a) (w 0xfac1f8877304fe 0x1df410e852502fe 0x19ac5de863a82ff 0x37c06a87730012))) (q (q (w 0x1fec50a421d817a 0x16bc0bf42398452 0x1496227866a84ff 0xc0a35cc10f026d) (w 0xffc3b987150bf2 0x9fc3ad430387e2 0x21b44a946bf806a 0x1f1e035813c8f73)) (q (w 0xe0c37d821d0a69 0x16b43ba421d8ef2 0x1c642df821d0ff7 0x1afc0bf848901be) (w 0x1f7210ec99d019e 0x51438a47dd8706 0x200e58888e10fff 0x2b8c40cc06b1021))))) (q (q (q (q (w 0x1f7400480d5027a 0xd94515877a8fbb 0x14d41ba87710f32 0x14d637586950996) (w 0x122c3ba839d1569 0x1c5406983e5070a 0xfac1f883ff0ee6 0x19e41c186fb0a6a)) (q (w 0x1c3bc85bf1016 0xe7607b80410072 0x1fec22781050e59 0xf943b9448b9282) (w 0x122c3ccc3eb07e2 0xe7400480a7015e 0x33c0a08714873b 0xe4083813b0e5a))) (q (q (w 0x2f321cec39d0283 0x1cb43bf8773071e 0x1d6c08289ab10f6 0x1ff433c82730eea) (w 0x2bc3cc81111016 0x132c1ce8009014e 0x1afc13f87dd0ef2 0x1bd213fc77d02fe)) (q (w 0x1dca1cec7790a6a 0x4541ce83f11662 0x16fc01c8041020e 0x87610e86bf02fe) (w 0x5545838b9d02a5 0x2fd41b482e5113e 0x9cc3b886fb00da 0x1a5445a83750706)))) (q (q (q (w 0x1ebc3e0439d8dd6 0x36451f879907ce 0xe741f583f10ee6 0x1de437586950012) (w 0x9fc35f817f0b5e 0x18ec3ba417f843a 0x221cec941043b 0x122e13f89050c36)) (q (w 0x1dec3ba8b990ee1 0x3c435e80ec8a6b 0x4ec0b18069138e 0x29c0508b8704d2) (w 0x22d41398009015a 0x5fc245814107e2 0x22c2050c6bf04fe 0x4ec0578b8700f6))) (q (q (w 0x1dcc46180091196 0x9a4050877884d3 0x5fc24581410e4a 0x2052050c77d04fe) (w 0x354428417f80de 0x250419d843084ff 0x23ba19dc80b0cf2 0x16a45d3448b87d6)) (q (w 0x2843c0463b8aba 0x4f45aa86fa8143 0x1c29280bd0f72 0xaca292c7750efe) (w 0x19ac105844d0596 0x4f402180bd0906 0x2c3414d807106ce 0x1bec3b987790942)))))) (q (q (q (q (q (w 0x1cb42dc877b177a 0x1dd43b983f10a4a 0xf1409742cb8efe 0xb2e2da82ca825f) (w 0xea416f83b71705 0x1c437e8ac30753 0x1c40a817f01be 0x10c3ec42cb8596)) (q (w 0x120e0318688878b 0x158424984f30d01 0x1dec3c18303071e 0x8e2181c77f0ee6) (w 0x29ba279c00901aa 0x283c2ab830b0aca 0x12841c783d10132 0x1e743e787bf0012))) (q (q (w 0x19f4224844b0f46 0xa5c405895f1282 0xe3c5f045258dd6 0x13ce16584f28d03) (w 0x1e0c114844d0605 0x5ac16585af0012 0xfc43b9416b89e6 0x16e40b585af0a4a)) (q (w 0xc0e128829b0596 0x13ce3bf893f0f05 0x1de43bf87f90ef5 0xfac1f382e50a4b) (w 0x36450a815509e6 0x242d78a2704e6 0xb2c2dc816b0606 0x1e0a0b5c7750b6a)))) (q (q (q (w 0x37c55a42cb8cfa 0x297c1e94303800e 0x1c55a44f387aa 0x240427987ba8d13) (w 0x13cc05e868889e7 0x202c4a0895f0896 0x1a263b983f10056 0x1a221d4c3a9122d)) (q (w 0x1a260b583c30606 0x112c27980bd10dd 0xac405894112be 0xf0c0bf877307e2) (w 0x2dea279c68902d6 0x16a43c146898fda 0xfc435ecb090cfa 0x5ac35e46bf8ee6))) (q (q (w 0x1e642ad845c8d7b 0x5ac27986bf01be 0xb8a35ec4f30d7a 0x308c3c146bf9152) (w 0x5fc3b946f587e2 0x1af42d4875b0dea 0x2cba0b5c4f302d6 0x5ac43444f383fe)) (q (w 0x213c31d8a3e82d7 0x1af60048b3f045a 0x1dd2165c3f10595 0x16ac3bd416b82d6) (w 0x1fdc1e7826e8deb 0x154450786c30bf2 0xf3e3bc877b0942 0x11122fcc5bb02d5))))) (q (q (q (q (w 0x16341c284c91482 0x12843698447141e 0x16dc3bd87e91282 0x15843ad80350ef2) (w 0x16dc1e746c38f06 0x1e641f3838505ca 0xffc3b9871501a6 0x158436183eb07e2)) (q (w 0x25f2069c77f0f06 0x17e406943cf8162 0x2ad2069c0a102d6 0x16b40b545f9909e) (w 0x2c743b840d381a6 0x5ac2d980d28d87 0x34c089886b01a7 0xea237ec5bd02d7))) (q (q (w 0x414610472581be 0x1cb23cec0090786 0x30623d7c78308ae 0x211c37e47b9900a) (w 0x1eee2dc86fd81a6 0xf0c3b982cb0ee9 0x1eec18142cb8f76 0x1e9439243038596)) (q (w 0x1bf400382cb0606 0x34c3dd879d0597 0x274c49187988607 0x16dc06982cb0606) (w 0x1f5c55742cb8dfa 0x29d40aa867f06d6 0x120c0f584a10926 0x1d943b587670e12)))) (q (q (q (w 0x10424480351612 0xea2020c03f0072 0x1041ce4303900a 0x5ac05080d30232) (w 0x22020c0d3106e 0xfc43b980df0606 0x1caa020c0d30082 0xd43b587610632)) (q (w 0x1172181c773073a 0x2b400383c904d2 0x3dc0828303014e 0x10405380af0f32) (w 0xb2c2d5816b01a6 0x10442280d28083 0x10602080d30222 0x1de43ad8ad50efd))) (q (q (w 0x41c39841118ef6 0x1fbc39b42698012 0xb2e10581070e12 0x2c244a085a904d1) (w 0x305a134c77307e2 0x2bc2ae855f0fd6 0x2c2413480ad014e 0x29d2134c7730952)) (q (w 0x2401f8483100a 0x120c40286888607 0xc0e1818009007e 0x157413686a10b05) (w 0xc0c05680a7015e 0x1dcc1f882690b52 0x10406980a10eea 0x1172134c16b0952)))))))))) (q (q (q (q (w 0x3dc06f86bd0596 0xcec22787410952 0x9a406980f701be 0x1043ba8b090912) (w 0x1f340a9416b82d6 0xc0e08387b88597 0xc660a98c03183d 0x37c3ba844d0675)) (q (w 0x2bec16583030632 0x2401f84f30906 0x16a413480d301ee 0x286050804102d6) (w 0x28fc0b5c63b1531 0x9a405080ad015e 0x16cc254804101a6 0x10602085b10082))) (q (q (w 0x10448288030011 0x230c31980088143 0x34e05080410282 0x9a63b884a111ed) (w 0xb2e39681430df5 0x29c082813b00d2 0x10405081410012 0x2863c0804181a6)) (q (w 0xf92053c3930711 0xcbc19c40d387d6 0xbf600282fc8283 0x2152181c0050d89) (w 0x201440a4319822a 0x244a19dc00900e2 0x273a1b5c92716a6 0x30740044389880e)))) (q (q (q (w 0xcf619e8008873b 0x2a7a023c203008d 0x1c451d43c381b2 0x13ce5f289948907) (w 0x110a2c1cb4514b1 0x148c22146338662 0x101c319880110a6 0x18bc12d463b892a)) (q (w 0x1a2606e89d08c5f 0x2912350c0d1119d 0xc1a146bd81ae 0x1bf626e8a088d8b) (w 0x130c384c1851345 0x23aa31ac63509ba 0x3745474725835e 0x1cc617c87e88e57))) (q (w 0x12123b5c90d0e89 0x1e0c2f180fd0dba 0x1dd4396877b0ee2 0xbe459d87810eb6) (w 0xf33 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(7,6937391252185562137352696987500616),(26,516155),(27,138544975421531),(32,614087779472288341232139903070),(35,8892109845987662585992),(45,91277847339953085911261201),(60,113811198763143),(72,74962330121229603585056975),(75,79723989368881),(80,74961887142613322904117342),(83,34759827421229969580310534),(85,75264155684704447117074579),(91,56826155056903920744022156),(92,65289816507438526236926088),(105,118211594076249),(113,7896026203352466604166),(122,127008090284167),(136,109416715953224384858914863),(147,121508115734677),(148,616568194535689516738900566168),(149,8117522241875204046988),(151,74054823978158554413744268),(153,84672462856327),(160,9187491979034602627275),(162,79171347030041),(164,911232676960712175905661231149),(165,222104838832168),(181,5030639288877022623496438497558675),(191,968374536943911051),(195,14429904959),(196,623996742166805835104738795676),(200,1121515067826962569),(202,100067437764751),(209,32340684347767820887670790),(216,1058448728514674830),(224,4612208489316584243260),(225,128452353101016640017219596),(227,103915594293390),(234,40213893525861084426401216250113294383),(235,11142315338119512449038),(258,136905372278929),(262,11585118260682304167978),(270,119857237205085),(271,36272091640008663909163026),(279,56826413423925238221193362),(283,136901546647641),(284,69520134534379144305860742),(289,1103483076057931942),(297,37783396502006285545832488),(301,11437499272096421175318),(308,109415387251655096578826282),(319,932345739924947091),(320,4427475311459307946008),(327,1121523315305160857),(330,136351858475160),(331,3449203),(335,1414163272303001642),(336,1414163272303001626),(337,1414163272302936090),(338,1414162721943142426),(342,118210855911559),(352,104575551798932480008347677),(353,116009685147786),(355,851283145454321821),(357,85771571437601),(359,9335151509361906786461),(360,139104395591853),(361,316941063208429071974319644701),(365,599232499111769452597506064552),(372,6936839127603273488371326264623110),(376,127008090284239),(380,95),(382,8929206034605582499975),(384,1139547611097555175),(385,8929206034601757237383),(391,8633913992795529773222),(395,8597218685024632193230),(396,14698537099),(398,15101141129),(399,116008544264334),(401,27506161805062804009533446),(404,1121520016703504534),(406,3911088088881111302154),(410,930969599781064652067789275161),(411,8302021236950171861131),(412,136904298930380),(413,968387731620249734),(414,1058459725509836934),(416,130305953980587),(418,98416425255046),(437,8302003220902327795859),(451,27506272503542194532073478),(452,8929237561452778873033),(456,15101288601),(459,34457559077345613054541842),(460,16242204843),(462,120408805294214),(466,119861331779735),(468,599232500292500697545736077446),(469,1013431426757615773),(477,1135041812513841332),(480,9298262516566905512115),(481,69521315270132644193656966),(482,13892935819),(485,128658296430691),(486,91277847263391892178780174),(487,116010826260627),(492,12349530259),(493,9187568541327712297144),(513,136903762043084),(514,119311441690777),(522,1135039612953886941),(523,136903761952921),(525,32342381650910976496230442),(527,76171514204273961841959128),(529,1117016417008943256),(537,517286689427102108695301729244003095109658),(539,136904768684149),(540,93469629595694),(541,133055739748507),(542,6899884019420209848474),(543,100616455241875),(545,123709622509772),(553,1837537373954220111),(554,1824026575072108616),(557,37480131907821365445066780),(558,8486326530506415587462),(559,6937153602757642903437406078885910),(563,139103322218696),(564,123709890822301),(568,139103053611165),(571,1135030266232520860),(572,9150666051479267508390),(573,1135028616763613340),(574,316947410622438421332469669935),(575,58491143595836943550005854831098126368),(576,15101255884),(577,15772278923),(578,12765628834750780792858),(579,12550791307),(581,118211593576471),(604,891425031574052344718489354278),(606,128106460790951),(607,114852565094406981922807837),(610,127006881923177),(615,36573880323514957748928556),(617,86322065784966),(618,12550848575),(619,7627077366491404415415201427030088),(620,132505983983792),(623,1135039612953878729),(625,1135030266030686301),(629,623997044361407791259610415304),(630,6899911046515666509959),(631,1040432130981437511),(633,8929264587446643253417),(634,16980385949),(642,113259361722383),(643,11437526291494759424041),(652,1008919578443644982),(653,1261591),(654,7707632599820903830494030546501704),(658,599233709660650295198338236454),(661,1121528812594921645),(666,104580717454789894455574554),(672,1121528814205984944),(695,113809856544902),(697,1139547611231748312),(703,1117027414004408500),(704,9298262511619103187123),(705,8523364136590689583238),(712,819734303528837174),(719,9298280542513306992820),(723,1121523865061097589),(738,13577348635934797389872),(746,9335174027911947329752),(747,14020088512500852293692),(749,9150566931049000927325),(750,9150404784419448447030),(751,9150548930945954291766),(752,237503102304318),(759,213856219643910),(760,100615448510598),(761,222652312666118),(762,213308745809960),(763,224853617901608),(764,599232500034115663481835536518),(765,3449143),(766,102261762416683),(767,2810167),(768,3547451),(769,41376927422658410936198717563786805270),(771,3186971),(775,3318049),(776,216057524879400),(777,218256548134952),(778,220455571390504),(779,3187043),(780,3187015),(781,11745312907),(782,3252597),(783,129204361674891),(785,1630414672786972714),(786,38689094494803009225408526),(787,3547439),(789,94018647244934),(790,131951059410991),(791,13909362977973501091862),(792,2434173912501107104681488659439663),(793,8670983143871089336523),(794,9187564043226314096814),(795,3449175),(796,3547447),(797,74962293205220159091564751),(798,316950433269073898224575283262),(799,123709890977992),(800,3416379),(801,136351858401432),(803,14020088508102268911676),(805,136355079839911),(806,38689094494807957900247062),(807,3099395317538511470598),(808,218258695880776),(809,3285347),(810,222656742391880),(811,224306009833544),(812,94905289007684416478355482),(813,9187564044322335940742),(814,1135030815786868892),(816,3481935),(817,3514703),(818,118761685926041),(819,1040455770549117063),(821,2596433184796295188168745448374294),(823,12655551931824233791558),(824,316950433268988321034756644893),(825,3416411),(826,1089999768255258790),(828,3514715),(829,222108463186019),(830,4612122917624927993888),(832,111829881547431942942285874),(833,114852675792881974466011165),(834,3514721),(835,4722789854223926706202),(836,14429593735),(837,227808473316528056540720521230),(840,1914089222441615402),(842,3449191),(843,1400676665629884486),(848,118209245290641),(849,3416427),(851,1040449725517127830),(856,114852565094406983399596124),(857,37480832969660159670714408),(858,76171477306278366437531848),(860,12550586515),(861,76171477306278366437540040),(862,133605160050835),(863,9335169526511208923336),(864,287236849716500806075570118703),(865,126458200178759),(866,1053962173263995015),(868,11585118278274758623261),(872,824256598411174023),(874,3449209),(875,14429905050),(876,309521584070549424160954171448),(877,15100780697),(878,190773858123838),(880,37783396492988639789695036),(881,9150593984536695742522),(882,38690090862203211029659704),(883,9664471119),(884,228707009282110),(885,230906032537662),(886,233105055793214),(887,316947410474810426097557692478),(888,38689574245281106435366974),(890,2072682),(894,75264524642109967430238414),(895,130304208887976),(898,594281947880267333963476230187),(899,15975362285431414972443),(900,136905372278951),(908,1117015867252736089),(912,8634085116382599127127),(913,828762948898070675),(914,69520134529876093897367686),(917,14497276039),(919,69521167570066619963170950),(920,27717009470),(921,127558852501670),(924,479159448337125967234458777065634606596128),(926,986407080079843475),(927,1040448076048335047),(932,6899906541816393212043),(937,96218677100583),(939,896317493198766215),(943,9298167937122211668057),(949,136351656902713),(967,131956429406352),(972,5111781309109910651166791409303644),(973,8929233021562488823895),(976,4237642543515028428393852329292736487647207468),(977,9298212975316300472413),(978,129206509232267),(983,138548934877277),(984,41875712504037242514240564064210632764),(986,10067525766),(987,747786514375139103323181146126),(995,113809789468817),(1001,95667176218673),(1002,118761685925959),(1005,80274080784518),(1007,118761685901447),(1008,3481903),(1009,3383599),(1010,1085494518957400233),(1011,13892821131),(1016,3383611),(1017,72846414748459278966317232),(1018,3099395317540793450536),(1019,3481959),(1020,316947410622438425180156444710),(1021,2072666),(1022,38690090808160015501213752),(1023,83572548182049),(1024,127008023109834),(1026,13892804747),(1027,91277699689437103546294314),(1028,1053939631262097546),(1029,235304079048766),(1030,13892116495),(1031,96768768655499),(1032,9664602209),(1033,103367622207080622914215958),(1034,118209782169742),(1035,8486331036855090684078),(1036,113809050968161),(1037,8929061902373466005673),(1038,121504357154906),(1039,139104396075240),(1040,16980386011),(1041,1044962122311065775),(1042,16711950489),(1043,14429659278),(1044,14429667481),(1045,13892968602),(1046,139104395583661),(1047,968387731553378443),(1048,14698602643),(1049,1085463729074946190),(1050,2842939),(1051,86322065850502),(1052,10537361542),(1053,16980385997),(1054,16980385945),(1055,1035928531287302278),(1056,9799065678),(1057,16711950551),(1058,120406926311558),(1059,14698111110),(1060,38689426680315922522431502),(1061,1040432131183337622),(1062,3416445),(1063,1035943925054292115),(1064,113811198787734),(1065,1117025214578606280),(1067,13893066891),(1068,213310893555784),(1069,10335903790),(1070,15033565297),(1071,10537345171),(1072,12550611091),(1073,1139547611231617208),(1074,101716571013289),(1075,842269349062525062),(1076,100615649837190),(1078,12550627462),(1079,96217603424395),(1080,12215238719),(1081,96768768532615),(1082,18136064257745605194104854),(1083,14429937811),(1084,27506309415048039130251290),(1085,14429913271),(1086,16644055165),(1087,139103322177736),(1088,9335174030110500782264),(1089,127008023109774),(1090,16644055153),(1091,16980385992),(1092,138555109933185),(1093,16644833409),(1094,13208620921142909927527),(1095,1013426478284079302),(1096,1044962120432017583),(1097,1040432130981970062),(1098,8929260079443331440723),(1099,842269348726947979),(1100,133055537406035),(1101,12550070355),(1102,15771295827),(1104,972895731307430035),(1106,11585037196439035723823),(1107,15503843463),(1108,9335169526511208865992),(1109,118211392954503),(1110,833263249520951440),(1111,113809252540554),(1113,14429692051),(1114,316949224232528776009641082936),(1115,14429642890),(1116,113809588076679),(1117,118761685573767),(1118,17833685210871661313736710),(1119,1918659564040838266886),(1120,3416435),(1121,12282159242),(1122,14698127502),(1123,113810661818503),(1124,13651153631026661179442),(1126,8633913992245169733770),(1127,11745280145),(1128,14430101639),(1129,10335928343),(1130,13893189767),(1131,13208332681418425950255),(1132,3121467),(1133,13892763783),(1134,109411771653779054783848495),(1135,129207314800782),(1136,10335953035),(1137,1400971),(1138,1094477526070509718),(1139,118211393175753),(1140,3481963),(1141,8486322025257252274310),(1142,9664602191),(1143,118761685925911),(1144,35063092006408789468790858),(1145,1670894292203814954),(1146,38689574254271261716135983),(1147,13355924648408021327914),(1148,13892763794),(1149,108208048306936699987705926),(1150,13892788359),(1151,13892706350),(1152,12618090910408166268950),(1153,1925210),(1154,12282183827),(1155,579425458483194356600140841094),(1156,10403078286),(1157,16711950537),(1159,11208343687),(1160,113810661916807),(1162,2596457946922180315549132560752669),(1163,8486470663288824971398),(1164,15101288648),(1165,1013431426891849943),(1166,108202698242195238399959087),(1167,16106774545),(1168,121510196502728),(1170,16912490593),(1172,119310837670039),(1173,16107307087),(1174,85770296074299),(1175,118211594215559),(1176,1040449725315760270),(1177,121510599155912),(1178,13893189807),(1179,9597706286),(1180,1085495065290563751),(1181,136905573990569),(1183,37783396492988639521259576),(1184,38689205319407381657403424),(1185,38689094629935189986885658),(1186,1053962173465329862),(1187,4612122917624525439038),(1188,1135037413930541228),(1189,73752592532275843088703636),(1190,136905372786864),(1191,12765709902292852490266),(1192,100616522227758),(1193,84672462856331),(1194,1837521979918901324),(1195,1035925232752582790),(1196,316950432568012044583183843357),(1197,9298244509316563935374),(1198,113809789468811),(1199,3514711),(1200,1843413),(1201,4722789853673566847002),(1202,316949223531480426020239458329),(1203,8486475169637500305608),(1204,1121530462130856089),(1205,7896044216647773003834),(1206,15101296729),(1207,1035945575932575944),(1208,136904298954967),(1209,8486331036855090659496),(1210,130307229155533),(1211,12550586513),(1212,13208413754460270772294),(1213,824256049930616982),(1215,1121523315976634537),(1216,1044962122311065769),(1217,13893189777),(1218,8560329705974331457736),(1219,1121530463808970968),(1220,1058472370632253645),(1221,8671005660219757420744),(1222,1843289),(1223,1843293),(1224,4746653365566915461945481910894726),(1225,8486475169637231820950),(1227,136905372827879),(1228,1228827),(1229,9150648038178524889256),(1231,2072634),(1232,1053937981860438159),(1234,127558852591655),(1235,981886983818403975),(1236,128104850071694),(1237,133603012305043),(1238,9298280541963685781725),(1239,100615380738099),(1240,1878060425422848074),(1241,1053955572166901857),(1242,4722789854223926640666),(1243,2170475350252355925755882562535503),(1244,8486466158039527440518),(1245,8486466158039729242251),(1246,579425459663930110101102878920),(1247,70730646931632093518201032),(1248,63145348290971402350547985950191345693),(1249,103916131229846),(1250,12618009843415447429145),(1251,702645114417979425),(1252,33853797224871843798024232),(1253,284758853980834210783664201807),(1254,1035945575932559499),(1258,12282085511),(1259,13892698247),(1260,1163287),(1261,118761685434451),(1262,73148498570860252624249006),(1263,3039579),(1264,118211594018951),(1265,1121530463808970936),(1266,8929206035155875692742),(1267,1094475876802994314),(1268,1121523315976626377),(1269,132506990485703),(1270,116008611299462),(1271,198465338834984),(1272,9335137988668561154249),(1273,932346290217803914),(1274,103367400792108542938767439),(1275,1261583),(1276,8560329705972183711912),(1277,8929061901822569136274),(1278,1089998115900416135),(1279,109412398870107956040917039),(1280,136905572950073),(1281,132506923630797),(1282,1040432681274704047),(1283,1121523315976560841),(1284,8560329705974532849870),(1285,9298280542513911234761),(1286,1139547610493149365),(1287,38689906390261073732845630),(1289,132506721919145),(1291,1121529912375042229),(1292,1135041812513849533),(1293,1121523865061089449),(1294,1121528814205862057),(1295,1139547611365474472),(1296,797232803033186448),(1297,1139547610023649480),(1298,13892796561),(1299,968376736571383955),(1300,1035947225669820618),(1302,1121515068766748853),(1303,134704336044232),(1304,921139219441970303187357958226),(1305,13651153627726985224245),(1306,13208413748962376736809),(1307,13208765035231608365154),(1308,36272091640008665385730100),(1310,972895731106373779),(1311,1094493471136735379),(1312,1135039612953886923),(1313,9187564043225576104141),(1315,13624262795),(1316,13893157003),(1317,13892698251),(1318,133606837706953),(1320,990895282651816076),(1321,13355924648406880313355),(1322,13893157009),(1323,1089990971155439762),(1325,9150666051479267909830),(1326,13892722759),(1328,10268844167),(1329,86321730314382),(1330,12618090910408166268998),(1331,8966090515553747280019),(1332,132506721837225),(1333,232760536037143348928926007322),(1334,16980582625),(1336,1139547609419407541),(1337,134705007132872),(1339,1085495068377907400),(1340,1135041812513890484),(1341,1121523863249158325),(1342,8929061902373466046630),(1343,12282175630),(1345,9335174027362191507637),(1346,9187564045425740357849),(1347,1044962122311000233),(1348,132506923172011),(1349,13893157039),(1350,1049465169229701254),(1352,1040428282691272873),(1353,94905289007702009469853725),(1354,8633913992245169840270),(1355,113811198926987),(1356,968375087236792467),(1357,114852675792886373519163437),(1358,96217804718219),(1360,127005942538378),(1361,1040432681274695830),(1362,8523413684433464967302),(1363,14429569159),(1364,13893034119),(1365,1630427866859126826),(1366,1040455773166624934),(1369,69823804979453883109982342),(1370,599232499111764944048062873734),(1371,8855274904080005603375),(1372,111829918476942290041921591),(1373,113812742193227),(1374,1878064824006098994),(1375,38689094494803559316799526),(1376,11437499272096421175334),(1377,8486470663288824971407),(1378,599232499111764944048062873743),(1379,127008760782983),(1381,100615649869962),(1382,101167352037514),(1383,8486511180284925698087),(1384,1121528813870399654),(1385,10268893322),(1387,9335092956520846581959),(1388,1053963823470960778),(1389,1049465171377447046),(1390,1035947225669755014),(1391,10537255051),(1392,136905372827849),(1393,13825351777),(1394,15034073201),(1396,16107962574),(1397,12550643862),(1398,11745280135),(1399,11745304711),(1400,4908912642396202648349303235002568),(1401,927843787484176442),(1402,842272098110234792),(1403,13825605745),(1404,1925244),(1406,1085463729074913426),(1407,15033032721),(1408,102814606057614),(1409,119853948723275),(1410,11745247375),(1411,6862977020473640075402),(1413,96217603424391),(1414,13825220625),(1415,15034073105),(1416,12282183833),(1417,11745280146),(1418,8523413693231168536710),(1419,12550586502),(1420,13355929156955920621615),(1421,12282388627),(1422,126458199138375),(1423,13825605729),(1424,16107307105),(1425,85768416796697),(1426,4746653365566915461932287771361414),(1427,14698004614),(1428,86321461862534),(1429,1008891537675518010),(1433,1080983771161567322),(1435,100615649910926),(1436,1040432681274720431),(1437,12483739711),(1439,1094492919300546707),(1440,16980386007),(1441,15101255837),(1442,118209782104209),(1443,16107815009),(1444,1121523315976298665),(1445,118209245298823),(1446,968374537145409671),(1447,14429937839),(1448,981897978128900186),(1451,56826413423925238221193367),(1452,8486321992267675230262),(1453,842269348727054478),(1454,579425459774628592790361669766),(1455,12550520966),(1457,16913268865),(1458,5973401625),(1459,69823804974949733793865862),(1460,8597218683924583137414),(1461,12282282131),(1462,8634058125027780444298),(1463,15101288605),(1464,1008925627905581208),(1465,9187568539678377894089),(1466,73146875099735434166681735),(1467,13208386729564038815782),(1468,8043618171438351753274),(1470,927827294809759772),(1471,8744810635517526139046),(1472,113810930253963),(1474,132506654736553),(1475,12282208403),(1476,133602945056915),(1477,16711950540),(1478,1094475326510383247),(1479,1058444880224018600),(1480,14698029195),(1481,846818694760842776950768074774),(1482,828762948495360138),(1483,846824135148410040490903928854),(1486,828762948898177171),(1487,1015914),(1488,8486484121854260568154),(1489,1909594969065898043),(1490,96218677297287),(1492,10335936647),(1493,93694038682141518159069203),(1494,134705208270977),(1495,132502896590993),(1496,6863017558368784269427),(1497,1842038771873669164),(1498,113812004118673),(1499,11745312913),(1500,1914089222441812010),(1501,8523413693231168536719),(1502,10537279627),(1503,227057741840443),(1504,37783101309056862575353898),(1505,1085466478122492072),(1506,132503232192687),(1507,136905372786797),(1508,113811198754843),(1509,8486434619096563007630),(1510,12765583798204147130397),(1511,921139219441970303187357696050),(1512,38689869402176441069002778),(1513,14314948153214964662301),(1515,136904298963163),(1516,16711950555),(1517,16711950493),(1518,139104396075184),(1519,1139543212782420168),(1521,1139544861981777981),(1522,1040455771153162409),(1523,316947410622438425180424880170),(1525,9298140851200600817696),(1526,9298276025712023183453),(1528,9298086840444423774301),(1529,842269349196734606),(1532,12282110087),(1533,200662080110598),(1534,127008023109771),(1535,1121528813870317752),(1536,6789217056979600720008),(1538,86321730297995),(1539,111829881506892948957519927),(1540,139104395698349),(1541,9187573055923462537397),(1542,1824007880823758854),(1543,1139547611097522381),(1544,98967926169768),(1545,108203104088588605979025455),(1546,11437733490063571353655),(1550,14698340499),(1554,10537320587)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526919,get4 s2526919 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526919 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e7600d801707cd 0x1e0c28785e51229 0x1cb43ba877b0ee2 0x9c23dcc2f90efa) (w 0xf941f3855b0c96 0x1e7418247bb81be 0xc1606f881507ce 0x4dc1d0879d106d)) (q (w 0x1e7606886650276 0x1c543bb83ff0ff9 0x1e7417c876b0f02 0xd423b87bb0f3b) (w 0x2d8c2d884150992 0x23323e0c49b0b52 0x2c1454e813b0586 0x22161c151040e))) (q (q (w 0xc1413881071176 0x3444c9430581be 0x151416183050522 0x156423a85a106ae) (w 0xc5c1d083b90ab6 0x1f044d684e909ce 0x105424d84770b6a 0x1e72161c5b10b52)) (q (w 0x1eec2d48889006a 0xe8400443058992 0x2ef418289ad062e 0x11dc2d884150586) (w 0xb0e39585a90936 0x2ef439586bd0011 0x1cac594878e860b 0x16a416184770d7a)))) (q (q (q (w 0xdd43e542c38936 0xddc18286f88ab3 0x126c3b1875d08ee 0xb0e2da85a90586) (w 0x14f442981890f31 0x101c20a84d908d2 0x16c42d484470812 0x6263bb82c30b6a)) (q (w 0x16a420384690f71 0x6243bb85b10586 0xc1617c86dc8313 0xbe407e82bf14d5) (w 0x1dd236ec3270ab7 0x75c3108673090a 0x41458287410ef6 0x4ec09b805101ee))) (q (q (w 0x1edc3a0472b81a2 0x4e406b8051160a 0x12143bd4799826e 0x189c3cc80f70eea) (w 0x21ec40585e10cf2 0x1cac21289ad0b36 0xb7423b8035088e 0x122423a8415124a)) (q (w 0x7b43b882f9077a 0x62416185b109b2 0x1d6c0c48b470b52 0xdd43b141898b6a) (w 0xbe40ae86248587 0x11d62748a1a884b 0x1df226ccbdb0e59 0x17943be462590ba))))) (q (q (q (q (w 0x1e6617c8bbe8e57 0x1df23cec50f11b9 0x19343a247bb910a 0x1df23e0c2f90ed6) (w 0x1ffc3bb45ed8bda 0x1f3643e87828f97 0x126a3e7c92b0ee1 0x57437b47d78816)) (q (w 0x42441446f78e06 0x1d7416187688e07 0x1cae39587828587 0x1f661dc83bd12cd) (w 0x250a375c2f90dd5 0xe9413647dd85f2 0x259c3ec8af0874b 0x236436447d98312))) (q (q (w 0x36400447e9897e 0xf423f5c271169a 0xbe424943d185f2 0x10c617c84308927) (w 0xf52217c2f9085d 0xbe41eb43d585f2 0xf4e17c83d287af 0xd7a21ac2f90869)) (q (w 0xbe44a0435f85f2 0x1fbe17c893e8fdb 0x2592326c2f90c99 0xbe433847ff85f2) (w 0x1b9617c86e48ce3 0x1ba22f0c2f90bc1 0xbe440546e985f2 0x1bb617c86ec9007)))) (q (q (q (w 0x2702405c2f912c5 0xbe4007483785f2 0xb4e17c82d2801f 0x1fe2160c2f90581) (w 0xbe450747f985f2 0x1b8617c86e090ab 0x2e8a343c2f90d0d 0xbe45e0485d85f2)) (q (w 0x10ce17c843290d7 0x2f9a43ec2f911e9 0xbe455f488585f2 0x212617c88489113) (w 0x2f4244fc2f91369 0xbe445a48a385f2 0x18f617c863c9163 0x117a3d8c2f90f61))) (q (q (w 0xbe439c445f85f2 0x1ff617c87fc8e73 0x10245ac2f912b1 0xbe4292404185f2) (w 0x14d617c85348a4b 0x10d2050c2f90141 0x1641c342f981ee 0xc9c1af836f00aa)) (q (w 0x139c2ea405585d6 0x25bc1a989bc80b3 0x18fc3ec436f8a8a 0x17564af83d4870f) (w 0x50620481411451 0x21d21d2c3a50ab9 0x11442ad47d9857e 0x1d5e01087568ab7)))))) (q (q (q (q (q (w 0x1cb43ad82bf1149 0x1dc243ac7830ef6 0x156c36e832112de 0x25bc0018ad88ab7) (w 0x1443a948a596ba 0x19843fb835f096e 0x1b0c19384850cee 0x156c0cb81a10e82)) (q (w 0x1dec396875b01fa 0x16d43b887790f06 0x14fc26487750b62 0x1dfc22384691452) (w 0xd5c4cb84191266 0x210c24d84990672 0x12521abc49917ae 0x640bb455b8c7e))) (q (q (w 0x156e0a0855a8cef 0x12523a9c8350581 0x5c18143db87b6 0x2ffc12483ba8607) (w 0xff432b4835930e 0x92414843f987f2 0x1374384873287fb 0xee449a89dc8e13)) (q (w 0x1cce06f83e51242 0x2a62421c4ab098d 0x36445048bb8446 0x16842738a2e9143) (w 0x62c40d48cb8b4a 0xa1412189e291b3 0xe7e1cf86a68487 0x253246ec577130d)))) (q (q (q (w 0x245a0e7c997039e 0xf5247ac005109e 0x1bc419490d85ca 0x125c09380ee9067) (w 0x244e39886de824f 0x209a48ac1a11015 0x27dc1af482780d6 0x3dc193866d0cc2)) (q (w 0xf5c33486730a6a 0x13c41ae842705d6 0x18dc4b683d09243 0x2764028835f0cbe) (w 0xbac1938aff088e 0x25dc37d465f9242 0x2f401a875b0cbe 0x2764490465f9242))) (q (q (w 0xc9c32f868b00a2 0x1b4422e465f85d6 0x1b4648087748d17 0x1d24086843d02a5) (w 0x10d2086c0350eb6 0x1dea21ec55713be 0x16e444d87750cbe 0x197e01a875b0b76)) (q (w 0x13523a4c5610f05 0x248601a875b01aa 0x248e01a84d50eb5 0x43421784510e59) (w 0x2c5433482670ce6 0x2404193878316ce 0x1dd42d7889b0ef2 0xec3bf84ab0cbe))))) (q (q (q (q (w 0x16d42dd80711082 0x21b405e83c90272 0x1dec49080db0012 0xd43ad89230b72) (w 0x248c067871516ca 0x99e0f18b14821b 0x4ea1e4c16d098d 0x2d6c09e489b821a)) (q (w 0x4ec35c8b049243 0x1ae608680350eb6 0x2102491c06711d9 0x226c34582290cbe) (w 0x43401a875b0ef2 0x2ca32fc6b910e2 0x2c5a05dc3a30176 0x16e4255810d158e))) (q (q (w 0x152401a875b0cbe 0x21b232fc10d0276 0x4ec09b88e50032 0x43401a875b09aa) (w 0x1352086c65f0efe 0xc9c3bd4187830e 0x4340c387728cbf 0x1f72086c0350eb6)) (q (w 0x9e43594187871e 0x284c2d246b984ea 0x23961c784349137 0x249626e8a85130d) (w 0x1362493cbfb0a3d 0x16e43ad898f0582 0x1dc44fa86690ce6 0x13741c787791316)))) (q (q (q (w 0xd5c2db8a850eea 0x1dcc209841907d6 0x2d8c39587cd0812 0x166c32d8acc8583) (w 0xda4520833300ee 0x1b0a495ca8b06c6 0x3043a2892b0dfa 0xfac1e8890105ca)) (q (w 0x12ac20e87150672 0x1dcc1c785490582 0x1f3439583570812 0x26b44b743d196c6) (w 0xc8419387710932 0xf443348673085e 0xb043bd8419131e 0xd5c2048773071e))) (q (q (w 0xb065b187cd0e56 0x106416089190ee9 0x2d8a160cb630f9a 0x1d02160c2c10936) (w 0x29442b7435783b2 0x112096c473025a 0x2442088050666 0x1ae436043d186ba)) (q (w 0x21dc3a2875b0c62 0x1dfc38a83d107b2 0x14cc2df87790ef6 0xb042d581bb068e) (w 0x73409680b90377 0x7ec0e287411812 0x1f7c171802702a6 0x139c274855f175a))))))) (q (q (q (q (q (q (w 0x218c2d28bff0b42 0x2e616085851102 0x239c179833d1289 0x11ac233838914ce) (w 0x4b624a87df08c2 0x54a19ec2c11116 0xe26294859d175a 0xf461608ae109ce)) (q (w 0x11ce417807b1199 0x16bc14285ab02ee 0x290c3ef88ad02a6 0x4b40c583d105c6) (w 0x15be19e80b90582 0xe1439686731799 0x7543db86650c42 0xd9c02887330522))) (q (q (w 0x16b41a8875b0eea 0x17642d787410b56 0x5441678c0903f6 0x290c13981ed0ade) (w 0xb8c293853f0b2e 0xb04096818b07a2 0xb042d4833d0172 0x15142738bde8173)) (q (w 0xb0419e80b90a8e 0x4b62f687768173 0x4b40eaca6d0f75 0x2e42b7c2c1059f) (w 0x17b624d812c8173 0xb02334cc0902a5 0x18c43a246b98b56 0x18c63bc877b0efe)))) (q (q (q (w 0x24ec334c2450cd1 0x17b419e85770b42 0x1d02360c2c10172 0x240bb880f0c62) (w 0x54c3ef875b050a 0x1764294853d0b5e 0x1614299839b0772 0x1684139893b0b3a)) (q (w 0x237435c85a90aee 0x1cae16085ed067a 0x1d14250869704b5 0x267c3bc877b0efe) (w 0x9cc2ce84c90582 0xb9406f80bd0b42 0x1b0439583e507c2 0x15dc46e86b90b52))) (q (q (w 0xb0405c85ed067a 0xcf660482068173 0x4b429f859b10f5 0xf7409e46978812) (w 0x22ac545807b120e 0x6ec2a6877e8d83 0x15140e681a1054a 0x2e7c160812d0a4e)) (q (w 0x3dc32086730862 0xf743db81370c42 0xd9c46a836300a2 0x16b422383510eea) (w 0x81c60485a90bb2 0x1a5c36087411442 0x7b42ca859b09d2 0x149c52185450a7e))))) (q (q (q (q (w 0x161416085bf0806 0x2e4204812d0822 0x16bc16041bb8536 0x1d6c2d581ba86a3) (w 0x210a0ddc2c106a2 0x17621a8c1e10b52 0x16a40a88c090afe 0x14fc2708351040e)) (q (w 0x220c31d85270a8a 0x1afc23382e305f6 0x222c3dd8401080e 0x2e616080b90376) (w 0x6e20ddc49b1115 0x2e021a8c3c50b5e 0xd8e49a81b71342 0x54a208cad71289))) (q (q (w 0x265c4c4457f851a 0x284a310cae105c6 0x139c4df463b89d2 0x15144a685470a4e) (w 0x19a4160469797ba 0x17642d588a48cd3 0x139c26e853d0b2e 0xe2429f45978d2e)) (q (w 0xb0405c86690b2e 0x2b821c4c1bb0c76 0xe2424a846700b2 0x169202cc2c10376) (w 0x23cc60343898a7a 0x6843bf87450942 0x54c0fd874105b6 0x16bc2d0875b0af2)))) (q (q (q (w 0x1dcc3ba877b0ef2 0x25bc27483210b56 0xe2457089970a7e 0xb0434b805910c6) (w 0x1662f681bb0172 0xb0216dc32111c9 0x16602c83898b5a 0x17b63dd84190259)) (q (w 0x1b06445863b0cd1 0xb042f6838913e1 0x222c44385ed80b2 0x78433a47338582) (w 0xefc4f188ad0b52 0x265c0e7852705c6 0xd9c34b84dd0602 0x17b4399838912de))) (q (q (w 0xb3c16080b900b2 0x126409641e18582 0x17b402c81e11266 0x13a419e85d8859f) (w 0x149c34b853f0b2a 0xe2402c80b90582 0xe2405c82cf137a 0x17b402c81e11266)) (q (w 0x26f2167c4f103a6 0x13c416787bb1152 0xe242f680b90582 0x7c5e442cf83c2) (w 0x2a2c1728add10f2 0x16a43bf838f07d6 0x2e43b983210582 0x1640f083890eea)))))) (q (q (q (q (q (w 0x1ae43bd82cf0e82 0xf601e8a468173 0xc044cb85270686 0xe24160888b025a) (w 0x24cc24c80b903c2 0x16602c85ed03c2 0x18c205cca6d0581 0x265c2d0828504e6)) (q (w 0x222c3ad81530b0a 0x80c10087410936 0x173c2a2853f031e 0x16ac2d780590ba2) (w 0x15bc29982c10b52 0x168436085d883c3 0x15141018153175a 0x125444582050582))) (q (q (w 0xb3e2b7805903c2 0x165c123872b078d 0x54c171859d0b42 0x14a429385d30b9a) (w 0x222c10283d1059e 0x16b402c81e1092a 0x4420f0c56f0582 0x1d0450689f911d2)) (q (w 0x2994100853d0cda 0x100c17287730d2e 0x14a42938153128a 0x16ac25585af0a1a) (w 0x16b43ba81e107d6 0x81416085a90efe 0x4462b780591116 0x100c56e86c51451)))) (q (q (q (w 0x203425942cf928a 0x1a9431386950f6e 0x2341b343018d56 0xc0427e832106b6) (w 0x6841208973059e 0x54c3a085d90942 0x13242ca859b0ef2 0x265c0f682030402)) (q (w 0x81408885450a7e 0x222c3ad877b0efe 0x16b42d585af00b2 0x7842b782c10b52) (w 0x24cc4c1408d8932 0x15bc0f089f1011a 0x16616080590b5a 0x1434337408d8ee2))) (q (q (w 0x128417589cb13ea 0x19441b987008223 0x121421a83af091e 0x54c1198bcf053a) (w 0x1abc10081fb0c3a 0x6740d0851f0e82 0x19e435188c111ee 0x16fc25986990d26)) (q (w 0x14cc44585850582 0x12840468327025a 0xe5410d843c83c3 0x6940ce89268437) (w 0xa8c5f184848603 0x1aa43008679067b 0x86c18088f70d56 0x15421a1c3270b7e))))) (q (q (q (q (w 0x1a9420d8297076a 0xc0442c88f70716 0xd0c08080ff0bde 0x16fc0f082e705da) (w 0x23409685330582 0xed447843018942 0x1a9414b84291462 0x69419e434389ee)) (q (w 0x3fc10d433d8202 0x10d41a1842e8437 0x436786570716 0x44173833d0436) (w 0x1a5433c84b50966 0x1aac35286a90c02 0x1654274830109ee 0x149c2a2853f0992))) (q (q (w 0x4443b98403068e 0xfac16085bf0942 0xc9c4458585025a 0x16a43bf4011811a) (w 0xb043ba80110437 0xb043bc877b0b5a 0xb044cf82c10b56 0xc062d484aa8023)) (q (w 0x207c29384031412 0xb0400884dd132e 0x46096888b00b2 0x2f0a19ec5a90581) (w 0x13742a08b491506 0x4b6096888b0582 0xd0e38a80c10e89 0x28221a3c9610021)))) (q (q (q (w 0x20ec17184430636 0xb041a3801100b2 0x1de408887728637 0x1dd418d86bf080e) (w 0x16ac2d6877b0956 0x1dfc1a383eb0582 0x2e402c87710022 0x75416085a90022)) (q (w 0x1672008c2c10022 0x4464c380b9862e 0x1374096897f13f1 0x173c4f5849512ce) (w 0x16416081110b9a 0x6ea096c01107c2 0x12ac09641bb8022 0xf9406f82c10b56))) (q (q (w 0x15241c781bb0ee6 0x4b61c2856f0022 0x4b40ddc21b0581 0x4b41c48774825b) (w 0x75629f856e825b 0x176218dcaf10745 0xb842bb88cb0cd2 0xe2400880590636)) (q (w 0x75426e84e909ce 0xb0444585a90ade 0xee42d4831a868f 0x75427384dd068e) (w 0x15bc00880590582 0x30320eac3891116 0x1b34259843505da 0x1aa42b886950cf2)))))))) (q (q (q (q (q (q (q (w 0x128427b88f10d4a 0x16bc3ad833d0efe 0x54c3bc83ad0466 0x139c27484dd05c6) (w 0x15bc16085bf0992 0x1dec193888b0b0a 0x128421b88f08637 0x442b9877f064e)) (q (w 0xe8a19ec2c11116 0x237426082e305ee 0x15cc255833d0ef2 0x149c290877b0636) (w 0xb040ea850d0a52 0x222c096856f0022 0x261a0eac3890eea 0xb0417bc9970b9a))) (q (q (w 0xc6e2b7888b0022 0x12cc0f089b10d25 0x1dcc17589b7069a 0x15143ad84c9062e) (w 0x16416085af0a7e 0x1dd4193812d0022 0x1de435c877b0942 0xe240ea81bb0636)) (q (w 0x222c0088a1d0ade 0x4443b941e18ade 0x1a9434a84b305d6 0x23c427b84c90abe) (w 0x1dec19384a1067a 0x1de40f0850d0a42 0x1dd40ea81bb0636 0x164160888b0712)))) (q (q (q (w 0x126c096856f0022 0x13744c240118022 0x46008808c80b3 0x287a046c1cf02a5) (w 0x16942ce85290c76 0x14a40a941118a7e 0x6ee08884e9025b 0x75608884e902a5)) (q (w 0x176414883b90cc9 0x205417185770b42 0x20141b389bb0666 0x13a4273800900e2) (w 0x6ec0ea8c090222 0x213c51e859683c3 0x16a42d785ad14fa 0x3ba160c54512ae))) (q (q (w 0x165c06583e5014a 0x32e2d684e90522 0x27941f28361063d 0x1d944248742862f) (w 0x35c18b431b8f6e 0xb8c1ad836915b6 0x32c2d085770b9e 0x13a401381cd0b5a)) (q (w 0x1f8418d805109ce 0xb0443887410dda 0x44410181fb03c2 0x75460485a90b56) (w 0x440dd854503da 0x12843aa40278b5e 0x1d4425b84b302ba 0x275a065c4b702ba))))) (q (q (q (q (w 0x1bb43f0831b00a2 0x4443887410b5e 0x15142d581fb03da 0x7360dd81d5004e) (w 0x30242d68597102d 0x7862a287df03f6 0x7340f085af0461 0x7542d48027000a)) (q (w 0x10c2013c1110376 0x20144ae41bb871e 0x252c1cd8009039b 0x174434b8945078e) (w 0xb8c29e82470b5a 0x168429084e70a4e 0x75608880270af2 0x1de417286950195))) (q (q (w 0x1d0403583690dd6 0x15142d58473040e 0x165c3ef817703aa 0x54427484c90022) (w 0x9142d682851676 0x44401385790b42 0xf5a013c5a90b5e 0xbdc01340cb871e)) (q (w 0x1406d89fa804f 0x9e01387708223 0x7562a982970dd5 0x171a0f0c95f07ad) (w 0x2af437442039226 0xbde34886ec8583 0xa4a18bc44d0925 0xb1a149c5990492)))) (q (q (q (w 0x91453d42c78592 0x16741fe85a48637 0xcf647486ec863f 0x80e28785e50405) (w 0xd1e0f3867703c9 0x1cfa1adc0111091 0xcbe1b38369065e 0x10d21b0c0110e61)) (q (w 0xdce19388f70a9e 0x1b921c4c1811391 0x29e45ff43af84fa 0xc9c17b43b993c6) (w 0xefe00885e085ef 0x2ada1e8c8990a69 0xff60ec81db0e0a 0x106e1f683ef0cad))) (q (q (w 0x19c221ac07910a1 0x175440144378ac2 0x20e409b443d85d6 0x123e03a8aa688e7) (w 0xd9c1b483151265 0x25c420483868a43 0x10c64ed8430870f 0x822293cac71125)) (q (w 0x18e40781eb00c6 0x10f434a83eb11f5 0x14a617584a10dd6 0x13f2290c5210935) (w 0x85c405433d867a 0x201440a8b6889fb 0x1ec14289f30006 0x6e406b89208a9f)))))) (q (q (q (q (q (w 0xd9c545850915b6 0xf1403d8a8d0012 0x12f449081b88adf 0xd9c54580790a12) (w 0x1e61e2856f00f6 0x1e40f584bd1515 0x54403d84dd0a9e 0x7ae291862080f3)) (q (w 0x1e120eac4a103a9 0x1e443c6878b0d02 0xedc2d044bd8f0e 0x1bca1ddc3bb074e) (w 0xbac065450987e6 0x148e36887728197 0x4be1e0812f0b01 0x8a4164804b016d))) (q (q (w 0x54c4618113019e 0x98c115859f09d2 0x271c3f640b78442 0x4343758637172e) (w 0x2f42dd84e311c2 0x4406f8113019e 0x230c209854f8456 0xf4a05bc0b707d6)) (q (w 0x12f43b9843d112a 0x4343758637052e 0xb8c21083371256 0x82c05b83eb0022) (w 0xeec08980cf017a 0xc56d84e70452 0x167c46185b901be 0x8ac13182210772)))) (q (q (q (w 0x14a444a8554816f 0x12f43b987210f36 0x43400886eb052e 0x33c05e820b0a9e) (w 0x2dc2d085bb0abe 0xee456d8a490b72 0x98c115859f0006 0x8a646180df0442)) (q (w 0x12e164804b025d 0xf0402584950451 0x13a40a980b70b42 0x98c110822b0b3e) (w 0x12e2d788c30226 0x200a05bc071112d 0x1754097c011021a 0x8a642b88c28443))) (q (q (w 0x1f3a115c45f0f0d 0x8a4089826391c2 0x302a025c8c30096 0xe9450b4229850a) (w 0xcde14282250aea 0x7de308862903ed 0xfcc1d2c0c107a9 0x1ec484882a8773)) (q (w 0xf0646188f88777 0x2b72210c7a51185 0x27c423343dd87ba 0x117e24d88210932) (w 0xfa225ec04b04dd 0x139e17d83a101b2 0x1dcc3bf86810ee9 0x1dfa294c77b0ef2))))) (q (q (q (q (w 0x443bd877903aa 0x153e2748a6883ab 0x9aa2aac3f10925 0x1dc09e426b897a) (w 0x59c144826a897b 0x15be141872282cf 0xf0a2b8c0050e5d 0x6a441943c3800a)) (q (w 0x15ce16a88068353 0x10218bc5e7062d 0x1411c40418bd6 0x15de22886dc8473) (w 0x10da19ac5e30669 0x43429244378bc6 0x1606002883e8a4b 0x2c92050c0110141))) (q (q (w 0x179431e459580f6 0x16762f388b48b2f 0x1f020eac10d03a9 0x13944c045c78022) (w 0xf7600f83dc89cb 0x22c2020c5850081 0x4429245cd8bd2 0xb5616a84248a4b)) (q (w 0x171a06cc0d911e9 0x3345854425821a 0x173e08581368b8f 0x1fb22e9c2bd1535) (w 0x6145c245d597e2 0x63c548417382e6 0x6144bd45e3950e 0x17962268794830b)))) (q (q (q (w 0x1e1a2f3c16f1199 0xdc3ba45e58bca 0x210456f8008806f 0x12da2f4c35d170e) (w 0x14429c836505ca 0x14e616a857302ba 0x45c03d88c71199 0x10d603d88df086a)) (q (w 0xc6421a88471055 0x85c3ec8782886b 0x1cb40aa877f0b56 0x41c30f875b0b62) (w 0x2a2c00f800910da 0x3dc1dd84210e8a 0x1ec09d80bd0272 0x242c53984948bd7))) (q (q (w 0x13745018925150a 0x187655485e88bdb 0x1ddc37d81430e5a 0xef61de8a768287) (w 0x18a165c2cb0eed 0x114c24940638366 0x14fc2e8841488a7 0x2cfc2cc855c882b)) (q (w 0x12a40b58a3f045a 0x28fc11683a109ce 0xe8610b87e882d7 0x124e376866106bd) (w 0x3be079824701dd 0xf42273c41d17fd 0x227a182c011060a 0x23a427b43d18342))))))) (q (q (q (q (q (q (w 0x1dd43bd83270dda 0xe64263455d8022 0x2df42278b508b33 0x152450545d18fda) (w 0x67c02e82d48c43 0x30e0618baa8c53 0xd261a4834f09ed 0x5ee0c1817b0969)) (q (w 0x1dda0f5c2e103d5 0x1d921a7c7151646 0x1d4225ac7670942 0x1ec5e5463196b2) (w 0x15ce0d085728c77 0x18aa234c4690931 0x2edc5d78aef018e 0x2c74249462b919e))) (q (q (w 0x54a249c10d0022 0xc9c249463d8506 0x193a249c7750ef6 0xe2c47b803105da) (w 0xd7c1a4830b072a 0xc9c37884a1090a 0x19e437688e90cc2 0x134c09b438b9006)) (q (w 0x134e2658c12872b 0x16a62d985a9006d 0x19a60858ba91189 0x22e2336c6b506cd) (w 0x257c1e9466f802e 0x19c60028b7487a7 0x19d6008810d0bc1 0x1c9233bc2831801)))) (q (q (q (w 0x112039c00300e6 0x20141998049078a 0x64c23c404580ca 0x13a444d40498986) (w 0x27ec157827080cb 0x166458a8005003e 0x24844fe42718732 0xf2458a801b003e)) (q (w 0x24a418f433382da 0x5bc5d243998982 0x166608588288983 0xfe43f6844912a9) (w 0x1bc56f469186da 0x137449c8ad08d27 0x1a9613e825c8d33 0x9b21d2c3f50749))) (q (q (w 0x15ec1e346a98516 0x15ee0678aa2878f 0xc1c1b3804316d9 0x1ad643686d68d57) (w 0x212c06a8b051125 0x1ae40d988c28d73 0x150c48f41b39096 0x14040f480690df6)) (q (w 0x6140c988650ee2 0x2b414c885117ca 0xd145668009047e 0x5b42c289fd0c3e) (w 0x64e07285b90366 0x1bec1bc807b0ee1 0x2f140fc877d0a03 0x6ac58381e50a87))))) (q (q (q (q (w 0x88c53e828902a6 0x16e40d9816d000e 0x2e520d5c1930f02 0x544142824300c6) (w 0x1e040d58231029e 0x16e40d9816d0326 0x224c0fc850080c7 0x2f1460881530efa)) (q (w 0x16e446c81b30446 0x33c4fd41938e82 0x18c38a816d0326 0x2e3a0c9c7410b72) (w 0x28140f2823f050e 0x5b403187150326 0x18e2d887410366 0x1220c9c6d90ee9))) (q (q (w 0x18c255816d0a8a 0x2c0a024c741140a 0x1dc458a835f0e7a 0xb94031877b02da) (w 0x198403d87410792 0x44024859b0dda 0x2b1c0288823021a 0x1d0450280630956)) (q (w 0xec5638b7f0012 0x18c255816d03be 0x205458a40498e82 0xfc02181ab926a) (w 0x5b402488cd0006 0xabc3a080630956 0xfd40c987828093 0x1e0438a85af0b76)))) (q (q (q (w 0x1fac14282830ee6 0x64e13981af15ea 0x6e400480c90c85 0x10c01d81aa8193) (w 0x7c5f281930192 0xb94024884b1672 0x1dfc03184ab0792 0x230a01dc74102da)) (q (w 0x5b41428c11101e 0x12459c8be51096 0x6ae3a080630956 0x6ac064803f0075) (w 0x2ce400f8be50326 0x1dfc0b680491096 0x18c25583c905ca 0x1bc449403b8e82))) (q (q (w 0x149c2f887410076 0x1d0401d80630956 0x8fc2a181528093 0x178c0248aa31096) (w 0x12ac01d889303ca 0xee031874102da 0xea024c4ef07a9 0x1d040b680c9971a)) (q (w 0xde41e287708327 0x224459c8757068a 0x8240c2818f0316 0x224c0e286fb0efa) (w 0x1d040b6819303d2 0x16cc581833c830b 0x1dc440a8b15093e 0x44001803f152e)))))) (q (q (q (q (q (w 0x18c0cb877b021a 0xec0b681931126 0x89442588c30e82 0x7140c281ff02a6) (w 0x5b40c9889303d2 0x18f2031c03b0e82 0x37c42541858316 0x7f40a9803b044a)) (q (w 0x62e031874103f2 0x200c3fe895f0091 0x1e040c5877307ea 0x9cc0c282850e2a) (w 0x8944258b39017a 0x440fc81fd02a6 0x18c01d8741021a 0x5b406481e88077))) (q (q (w 0x88201dc7410076 0x3f4396404987ea 0x32631681d680c7 0x1944109838d0aad) (w 0x1acc35686af0bde 0x6fc0c085370a3e 0x2224186802f0016 0x17843138b7703b6)) (q (w 0x1ba446086ed0fee 0x2e250833d0696 0x1b820c2c5b30efd 0x1584101418b857e) (w 0x64e0f68546831f 0x19cc0d5c0110dd1 0x10a416041b3890a 0x158410b86e11146)))) (q (q (q (w 0x11242258858838b 0x77e2d8877e83b7 0x1e9a109c4610821 0xf5c1c7871b07ea) (w 0x16d43bf422187aa 0x8961728aba8447 0xa7a11fc2e5098d 0x24043b94243917a)) (q (w 0x1df2141c3eb0812 0x63e3c1877b031e 0x2532109c46b0425 0x1ee43ad42878402) (w 0x8c62a48230861b 0x1dfa1a2c5750efd 0x15242be438d894e 0xf262a484aa878b))) (q (q (w 0x1632208c0110b25 0x442c744498022 0xe8e2a483a28897 0x172a1d3c549074d) (w 0x4429d44a78022 0x13be00885c88957 0x1dfa280c5490b79 0x443f6422d845a)) (q (w 0x149e008864c8a3f 0x1b9229dc0110ffd 0x4426b45438022 0x15d600886ea89af) (w 0x1bb22bec0111005 0x44378458d8022 0x164e4d5877e8b1f 0x107a2d8c011106d))))) (q (q (q (q (w 0x15244fe441f8a92 0x16d651f877e8b67 0x1e622dec0110ddd 0x15245b945c98022) (w 0x1786526877e8b97 0x27ea2f1c5491569 0x152427545f18a92 0x18f62a48a1889d7)) (q (w 0x10ea326c5491589 0x44169443b8a92 0x194600887f885a7 0x1a1a339c01110a9) (w 0x4421946878022 0x1ab6008887c8867 0x22120a4c0110291 0x4444446af8022))) (q (q (w 0x1476008851c8d67 0x19aa35cc011113d 0x4423f466b8022 0x11f6008847c88ff) (w 0x24235fc0111145 0x15243d840918a92 0x1b164f3877e8d83 0x1ff2366c0110e71)) (q (w 0x4434146cf8022 0x1b462a4881a8d07 0x17e2292c5490a49 0x152418145f98a92) (w 0xbf62a482fc8607 0x13ca1d4c5490751 0x6243bf44f38a92 0xb5600882d48313)))) (q (q (q (w 0x1dfa36cc0110fb9 0x152441a46bd8d7a 0x4462a481108dbb 0xf6a0c3c011030d) (w 0x152405d43db8a92 0x13f600884fc8177 0xcf221ec0110879 0x4417b433d8022)) (q (w 0x1556008855485ef 0x14a2114c2290efd 0x15242cf45298a92 0x7562a481d48b3f) (w 0x1752372c54914ad 0x4416045d58022 0x174e00885d28583 0x174219bc3370efd))) (q (q (w 0x152418245d18022 0x14e60088538860b 0xeba374c0111229 0x4422943af8022) (w 0x5ae0b5877e88a7 0xf42314c0110c51 0x441c543d18022 0x16a62d4877e8717)) (q (w 0x19c2348c0110d21 0x152419946718a92 0x9c62a482708667 0x2a2a4cb890efd) (w 0x440e2400b8022 0x7163e983568023 0x98405480a301e1 0xb2a051ca710462))))))))) (q (q (q (q (q (q (q (q (w 0x4ec09b806b020a 0x9862fd857481e3 0x9a63bc82690ee9 0x1b021abc21d0909) (w 0x11440d946c1821a 0x158422541b3821a 0xafc21982a28dd7 0x1cb2219c0fd08a2)) (q (w 0x19e432084330d26 0xd842be81ab0dbe 0x1dd45a7875b1676 0x1bbe3bd87830ddb) (w 0xf2421284dd0731 0x1d6c0c280bd042e 0xe665a7843501a2 0x211c1cc8bb70411))) (q (q (w 0xc0a781510dde 0x7f40fc81528ddf 0x1df40ff839883f3 0x1bb421a877106f2) (w 0x1e0c37781f90df6 0x143c17b41f98ef6 0x6144a687750efa 0x97c12e82170ed6)) (q (w 0x24c43b885750bf6 0x7a40cb804302aa 0x2f406881f903ce 0x2d3c3ad87831676) (w 0x1cb2021c06f0ef6 0x41c3b887750366 0x21bc5fe80f7022a 0x10e3bd87830086)))) (q (q (q (w 0x79e0048b050bcd 0x1b7c21988b30e59 0x19042be867906c2 0x7e65a7875b0356) (w 0x79c0fc88310ee9 0x1e0c59d877b0086 0x1d4c3644043969e 0xca418b877683cf)) (q (w 0xfac32287810d0a 0x85c1f286c90742 0x4140ef80af0e5a 0x1e0c2db8775026e) (w 0x2c4c45b8b4f0eb6 0xafc35f41f9916e 0x21bc07b81070e5a 0x1cb20fecb4f0eb6))) (q (q (w 0x186c34980f70fb2 0x1e0c10b81fd017a 0x187c0aa8b4f0eb6 0x10e02181df03f2) (w 0x220fcc10710dd 0x9c20fecb4b10de 0x12845dc427182da 0x1e2c3c683798b1a)) (q (w 0x2e8427c4399821a 0x179e2c688e905ee 0x1e9a30dc8e30371 0x179a30fc79f07e2) (w 0x179e0cb850d021a 0x1de20bfc17f1675 0x163447484f90942 0x111417083a702fe))))) (q (q (q (q (w 0x25242978007007e 0x16ec2d681b9036a 0x140c0cb850d0bce 0x140c1cc83410392) (w 0x140c3bd850d032e 0x5b43f5827082ff 0x9c649c84c2836b 0x1e0458a80d30821)) (q (w 0x29404f813d03c6 0xabc14a876b049e 0x29615882ab0cce 0x2945a782671601) (w 0xb841e285750daa 0x132415781b50d32 0x1bfc29e86670012 0xf240db827109c2))) (q (q (w 0x16bc297852d02fe 0x72428188e30372 0x6dc15781b509aa 0x140c0bf88e30372) (w 0x15dc39640a58392 0x186a069c77b0ee2 0x140c05282230392 0x8a42548336814b)) (q (w 0x14bc1a9836282ff 0xd4405281c90a06 0x6d605281c90a06 0x7263d98bcd0e75) (w 0x752114c0cf0d51 0x2ca2133c745042e 0x304c3a242718d12 0x1ba2155c7790ef6)))) (q (q (q (w 0x2b4c23942af842e 0xb8607e81868563 0x2219bc4570315 0x18dc2ba43419722) (w 0x1d021b1c90106a3 0xe3c160439995de 0x7260e487a6874f 0x1d041578707077d)) (q (w 0xb4408681ed03f6 0x16ac3bd821b133e 0x18e031877485a3 0x3f639d80fd0f4d) (w 0x124a208c5ad00c5 0x75a239c7710a0a 0x3a41b144a9810a 0x98401a825b0eea))) (q (q (w 0xd43b982510686 0x1c541f9877681d3 0x148a130c46f0ee6 0x119401a826106a2) (w 0xd462c786f484c3 0x2226ac7750ee2 0x135455480f1180a 0x1ddc0a28775071e)) (q (w 0x3a43a28261017a 0x1dcc38a875b006a 0x16bc237844708ca 0x3a64598270806b) (w 0x3c638a8777028a 0xd4201ac03508de 0x1dc20a2c38f021a 0x1dcc223814514aa)))))) (q (q (q (q (q (w 0x1bec24d83150886 0x1c54233881d027e 0x11ac24485bf0e5a 0x210201ac035069e) (w 0x18447641459246 0x51642081450012 0x76c30c838f001d 0x76e4598008801f)) (q (w 0x98656988390279 0x1fba138c3b70745 0xd8c3d487a704fa 0x95416043158182) (w 0xe3c1b185610fde 0x1c4438d87290e4e 0x1c4c22782e086a3 0xe8e387871d0e36))) (q (q (w 0x140a9816f15f9 0x6c60d883c8876f 0x54a227c5090e01 0x7ec5ff89870492) (w 0xe3c4e2424983fe 0x119e5f687b288cb 0x15f2235c4c10011 0xeec00441e183c2)) (q (w 0x135624388a708df 0x2c54270c5b90791 0x2c12281c07509aa 0x1d443682b3044e) (w 0xd8c3ba450983c6 0x9c400480b3017a 0x1dcc43685a107d6 0x9042dd810d0496)))) (q (q (q (w 0x1b82059c245049a 0x1e0c3ba872d08a2 0x43405987810483 0x142415a82c70b76) (w 0x1bc281816502a6 0x11aa037c5af00ea 0x4e408781130552 0x5960c787808167)) (q (w 0x63e26b83110891 0xf1416f899b1309 0xacc12781dd036a 0x2c04113809f052a) (w 0xf2409d886d0012 0x121c0b7814f0b72 0x16ec11f8220813f 0x7763b985750c6e))) (q (q (w 0x4340ee80cd16bd 0x4ec05e85b90792 0x26a4543409f813e 0x16e41e4809f02a6) (w 0x16bc03784d50166 0x82400f88ce813f 0x7a45688b15098e 0x2ce1e48b4909aa)) (q (w 0x16602c86fd0c41 0x16e4059816f16bd 0xcca059c06f013e 0x1bc059816d0362) (w 0x1e0a037c74109aa 0x11440dd40b3925a 0x61c2e182c082df 0x6c610b838f0d7e))))) (q (q (q (q (w 0x6ee323884d0355 0xde20eec3610cfd 0x38433841e98a1e 0x78608681e081c3) (w 0x1d6a110c75f0fa1 0xe0c56740b38166 0x1c540248780844f 0x8fe0388a4a8093)) (q (w 0x27b20e4c1c90ed9 0x1bda122c23f0cde 0xc543a24227844e 0x2f4a125c10d06a2) (w 0x3e435685ef056e 0x56c157821701f6 0x304352424d82ae 0xa14276826a849f))) (q (q (w 0x100c178427182a2 0x214a154ca43052b 0x102417842df93d6 0xd4610984948667) (w 0x54a1e2c6331001 0x28020b3c27102ce 0xb0429383630abe 0x11ae270822284e3)) (q (w 0x13c408683cb0679 0x13565fc8b28890f 0x14141af84b10799 0x684243821a8963) (w 0x2e1c26a44d7864e 0x198c31384b109ab 0x34c09783bf067a 0xd7408684d70f06)))) (q (q (q (w 0xc9c0d0877909e2 0x30c0c088be8963 0x8340748773123a 0x141431484f101a6) (w 0x18e416a805f06ba 0x15d434a83bf0c02 0x57435982f7037e 0x1de425887450342)) (q (w 0x86c3c141bf821a 0xc9c24381bf05ef 0x34c17b41bf8342 0x34e1ae84f10342) (w 0x147a182c3050ee5 0x1742f743bf87fe 0x8f41d3405d80be 0x4340ee405f846a))) (q (q (w 0x17541bb844e83bb 0x2e745d84235821a 0x113e0868946847b 0x1172258c2fb14b5) (w 0x4341b0445d83a6 0x7760ee855486c3 0xf5a26bc10d0a4d 0x95e086865104ae)) (q (w 0x147a0d5c10d0355 0x4340c343d7821a 0x13860ef816a830f 0x13b6086815d049d) (w 0x762281c5210931 0x43412e41d9821a 0x966086825884bb 0x1fba12fc10d04bd))))))) (q (q (q (q (q (q (w 0x43433e4509821a 0x1486086853a8a3f 0x15d2293c10d0a85 0x4342c6452d821a) (w 0x14ee086858e8a5f 0x180a29ec10d0b79 0x4343284543821a 0x15de08686728aeb)) (q (w 0x1aba2bec10d0dc1 0x434359458d821a 0x70608681c08b1f 0x165a2dec10d0b99) (w 0x4343674597821a 0x1676086859c8b9b 0x1b622f3c10d17d5 0x4341fe4603821a))) (q (q (w 0x10f6086843c87fb 0xcf2101c10d0405 0x4342ea433d821a 0xb0608682c08bab) (w 0x15722e8c10d0ba1 0x4341d7455d821a 0x30e08680c2875f 0x1a421c5c10d0715)) (q (w 0x4340084619821a 0x2e086800a8023 0x9020e2c10d0389 0x43419b4241821a) (w 0x7a608681e8866f 0xd8a0c5c10d0315 0x4341704363821a 0x6ee08681ba85c3)))) (q (q (q (w 0xde21d1c10d0745 0x4341e64379821a 0x5960868164879b 0x6c218ac10d0629) (w 0x43412741b1821a 0x9c60868270849f 0xefa182c10d0609 0x4341d343bf821a)) (q (w 0x17e086805e874f 0x10a086c17302f1 0x2d3c04f404384a2 0x5c60b885f0813f) (w 0x1d120b9c14d02ed 0x19d20bbc75b0d7e 0x132444641798c4e 0x1d0211ec5a5047a))) (q (q (w 0x15341e945a5919a 0x3041d784d7025e 0x12bc25543af84fa 0xf4e1b0858f0d6e) (w 0x76226bc2491299 0xcac529454d83da 0xa7c01882a08657 0x17f62fe877a8c37)) (q (w 0x11ba319c90f0011 0xe52237c7e711fa 0x234c12f439595de 0x1946226866a8c8b) (w 0x2332191c3ed0645 0xde20b9c1b902e6 0x12bc2a9466f8a1a 0x19c61f583d6895f))))) (q (q (q (q (w 0x22152c3730549 0x62424c437391c2 0x10041d5812a8313 0x6640cf88bc8257) (w 0x19d430082a10d72 0xa861d0872c833f 0x1006284848b04b5 0x49a245c15504bd)) (q (w 0xdc30141278816 0x27843bb83850eea 0x3742e7813701ee 0x14d201bc0670596) (w 0xc0c4f0838503be 0xb2c2e7812f0cf2 0x1dc0098067024e 0x49e06e813701ee))) (q (q (w 0xa4c09883590bb1 0x19dc166847101da 0x102c1658037016a 0x53c077840f080a) (w 0x4c03380dd024e 0xf9c37283e88027 0x374009813a806f 0x2d648d84988027)) (q (w 0x1a2446d81890f95 0x4da076c01301ba 0x3741f184970876 0x19c3e5801b016a) (w 0x1cb2009c3030026 0x4ea077c6fb027e 0x3b4009c0dd0026 0x126a009c013030a)))) (q (q (q (w 0x4c00440b5816a 0x1f2a093c83101db 0x2d409385991722 0x3443ed8134824f) (w 0x4c093834f0596 0x4c42380b51062 0x1afc37a80b2816b 0x49e3a080f7055e)) (q (w 0x19d4313809703b1 0x5a40758153009e 0x2dac1ec858102aa 0x1d6c09387450ade) (w 0x14406888cf0e82 0x4640578665080a 0x13e1a782cb016a 0x4bc331865f06bd))) (q (q (w 0x13c0ef83e905ca 0xb2c028806b0ee2 0x464057834f01a2 0x1dea027c0b50eea) (w 0x2cc35f409781a6 0x344027813a81d7 0xd3c0688137069e 0x13c030813a809f)) (q (w 0x13e1a782cb01a2 0x13a08cc3eb05e1 0x634014412781d2 0x76a014c08f0126) (w 0x1f2c0688c250026 0x18b2027c04f024e 0x1c52047c1ed0a8a 0x134095409381de)))))) (q (q (q (q (q (w 0x1274004840b020e 0x136009846d1166 0x3be24d840b0125 0x13c077804d0901) (w 0x3be5d78740809b 0x1cb43c0818b0f05 0x111c1d581278eb6 0x6242048b410932)) (q (w 0xd54014412b8936 0x126c00984070886 0x1f5c095806b1306 0xa6026804f016a) (w 0x1122026c06d0e81 0x8043a0404f8ac2 0x2d60a2877c80db 0x3b6014887701d9))) (q (q (w 0x4dc0688b430125 0xa4076811311c2 0xd3c0688b1681db 0x4e07680290026) (w 0x3b4009870301e1 0x1742fa40138052 0x12440de84a68053 0x94c32a84ab0296)) (q (w 0x11241c0856906f6 0x1adc369827b04ee 0x6ac1b085cd109a 0x6d42a2405d87e2) (w 0x3c618583d481db 0xc601880330679 0x1d02019c4df1309 0x69c3a0412b83f6)))) (q (q (q (w 0x1d2c29e874e8263 0x19443b7413f8e8e 0x55412e418b8ec2 0x278c0948bfe831b) (w 0x2994185800e8253 0x3e09783d712be 0x18dc0d3c3630455 0x6d609f852d0182)) (q (w 0x1d020c5c18b0ec5 0x18dc29141bd8a9e 0x7ee28f876e83b7 0x1e4a02ec4cb00b9) (w 0xa2c2bd42018a76 0xdd42aa87928457 0x46608c877284a7 0xda40aa80510799))) (q (q (w 0xbc43714293898e 0xbc43b942cd87d6 0xcf61f583f10607 0xbc21aac3c505e1) (w 0x2cc2eb43598962 0x111c2318461103a 0x1f221afc489084e 0x114a129c55504a6)) (q (w 0xfdc22943ab8836 0xf161b683710cae 0x14721f1c0e10081 0x113428f83f707f6) (w 0x13e21f4c3610dbe 0x99a1fdc19d0a2e 0x15542c5877307c6 0xd8433f875b07ae))))) (q (q (q (q (w 0x10161f5851e87c7 0x282203c95b0cd9 0x22b45ff440b9552 0x73c37e894d09ae) (w 0x106e14288ba881f 0x1b42206c40d0c41 0xc5c59944278512 0x55426285cc8877)) (q (w 0xc641cf80088887 0x114e0eb877a873f 0x1dca0f3c45103cd 0x1ab202ec01300ba) (w 0xfea108c2110572 0x83c0d142b9894a 0xb340fd41a38432 0xb520fdc7630ec2))) (q (q (w 0x462043c573010e 0x4bc34283d70aaa 0xeec3198a948233 0x176203dc82b00f6) (w 0x2c46b420f8a1a 0x13ec2af820e8017 0x111c214842b0582 0x21a107c1ab0d46)) (q (w 0x15841f440878342 0xeee27f8996859b 0x6c46038c0d0cf5 0x20ac402807a87d3) (w 0x18ec01f807a8853 0x2040e1403f9056 0x2063d081d7057a 0x2be09b80af122d)))) (q (q (q (w 0x119c1f8843b0ab1 0x10020e1c2530bca 0x1dcc251868f1766 0xe9c2a982bd070a) (w 0x12b42b080111192 0xa5c33a8639042e 0x2c58c40118a5a 0x3e401483cc8017)) (q (w 0xabc12682b70576 0x19d431382170d5a 0x1e4c2f285548053 0xade22b868284a7) (w 0xada200c9350e81 0x8dc277443b8a1e 0x1b7c22b82bf0b3a 0x11943d4423786c2))) (q (q (w 0x12bc22544618e52 0x112e10b85611582 0x1c2a231c3f5075d 0x7ac5c5405580aa) (w 0x58e0b1874088cb 0x1f203ac0750e81 0x7fc3a0407d83a6 0x6de0e981b683ff)) (q (w 0x1d02103c1d3040d 0x5b43a041af835e 0x1a6034874082db 0x5d20f1c1e30e81) (w 0x74c456417583a6 0x71e0e3874088cf 0x1d02236c1d30bc5 0x2a2c3a04471905e)))))))) (q (q (q (q (q (q (q (w 0x12460e98aa48903 0x2aca24bc1d30c99 0x20b43a0449d83a6 0x12be5ad87408947) (w 0x1d020f2c1e50e81 0x21443a044b1960a 0x135e5ca8740898b 0x1d0228ec1d30cb5)) (q (w 0x224c3a0454f90e6 0x15be46787408ab3 0x1d022bdc5950e81 0x74c2b8458b97e6) (w 0x16560e985f88ae3 0x8e22c0c1d30b01 0x74c2c1423983a6 0x9fe13f87408b07))) (q (q (w 0x255a2ccc86f0e81 0x74c31a459d83a6 0x17665a487408baf 0x1a2a2f1cbb70e81) (w 0x74c06c45e583a6 0x6a60d4874081b3 0x1d021a3c3470e81 0x74c40445f98d42)) (q (w 0x1e603c87408c07 0x1d0205bc0b70e81 0x10843a045c78b8e 0x10d621a87408843) (w 0x1d02086c1d30219 0x199c3a045eb8bd6 0x18d631d87408c67 0x1d02315c62b0e81)))) (q (q (q (w 0x1cc3a0463b91d6 0x1936349874080e7 0x1d020e2c1d30389 0x7f43a041d390ce) (w 0x926124874083fb 0x1d02143c2870e81 0xedc3a040438086 0x13062608740876f)) (q (w 0x1d02328cb4f0e81 0x7e43a0409f813e 0x196e54a874083f3 0x1d02187c30f0e81) (w 0xe543a0422b8456 0x5ce0b98740872b 0x1d02331caed0e81 0x123c3a0446f88de))) (q (q (w 0x109e2138740891f 0x1d021f1c3e30e81 0x1ec3a044298852 0xfe01f874080f7) (w 0x1dca070c0e10e81 0x2140ec46658026 0x7660a380858112 0x5604a801515b5)) (q (w 0x1a1a138c38f04e1 0x1ab2091c123023e 0x191a08ec6e9023a 0x12a2323c7a1057a) (w 0xfcc18a44a98112 0x127c603838c862b 0xfac1f98302871b 0x110e17284428607))))) (q (q (q (q (w 0x1bec3b985f90e29 0x179c1c183f107fe 0x297437d45f9886a 0x5741c18667896e) (w 0x217426587f70bf2 0x1de43bb877d0f06 0x132e57485ab0eb6 0x1ddc3be805d0f05)) (q (w 0x132c2d5805d8ef2 0x6142f344cb8f02 0x1b4c22581de8cdb 0xa5c33a863906c2) (w 0xb34481444b8a5a 0x16dc2f3467389e2 0x14cc33981de8cef 0x16ac3c187770996))) (q (q (w 0xddc2b786fa8997 0x17ac3b8843d017a 0xb52339c7790cca 0x3dc14e813500a2) (w 0x182c1be8146826b 0xaf415f84cf0c22 0x2f40628135033e 0x96426885690ad6)) (q (w 0xfc42e6852704ba 0x19d431c84ed02ba 0x162433341358cca 0x16dc3ba81c1010a) (w 0x1a5433a862702ba 0x762042c7790a5a 0xaf415f86110c16 0xa7a0cfc6750c4e)))) (q (q (q (w 0x31412a88bf0332 0x2143b8843d0c52 0x4d413d8277033e 0x18e430084ed0186) (w 0x1e0c339815d0cea 0xfc42d5875b0ef2 0xb2a042c4cb0cca 0x2143bb413590be)) (q (w 0x31c00440858f02 0x220ccc399072a 0xfd43b9848f0d7a 0x67e1f581990e2a) (w 0x77a0e0c44b0eb5 0x1dca0ecc7750542 0x9565a186db0686 0x7063c181c10ef1))) (q (q (w 0x1dac36d839103b1 0x9443ad87830382 0x2163c085ab010a 0x12dc16084c90b4d) (w 0xf9c1f282e5070a 0x19d431c825f017a 0x2ba20e0c52d0d2a 0x9400441d98bd6)) (q (w 0x3014531871501e6 0x9cc05e80e700d6 0x2b0412f872d0df6 0x5742d883eb0706) (w 0x1df43c185e70eea 0x1f1a012c2170ef2 0x16dc01240e781ee 0xd8436f875b0b56)))))) (q (q (q (q (q (w 0x19e433a86010c72 0x7643bb8b47025e 0x1dd44cc81b0804b 0x57412f80bd0b6e) (w 0x18e43ad82170ef2 0x16ac3c180f38cea 0x764012829d8cca 0x1dd436484d8804b)) (q (w 0x1d6c10b85b70f06 0x19d430080250b56 0x14e2012c1df010a 0x3cc3b941d98642) (w 0x2b041f582730382 0x16dc0ae87830bce 0x1ddc10b85eb0b56 0x19d431c875b0ef2))) (q (q (w 0x62a079c1df010a 0x1dcc389896b0182 0xfcc33540c18ec6 0x1cb423787150686) (w 0x3cc14e85ea8317 0x4c23240f383be 0x1d6c03186be853b 0x16ac2db8bdb0166)) (q (w 0x77c04280f30543 0xaf62b78af281e7 0x1be40368a8901dd 0x943b1875d06ee) (w 0x153c41c42c181e6 0x178c03680690276 0x16c4586872d0df6 0x1b7c3bb87750f06)))) (q (q (q (w 0x19e433a860106c2 0x16dc2d582c1025e 0xb060ef802501e6 0x30c06280010755) (w 0xfac33b437d86da 0x9cc1be87730382 0x574314825f1582 0x1ddc3b88783042e)) (q (w 0xd8433f875b0ef2 0x21407986750c72 0x25520e0c2c10b56 0x1a7c26d82d705b2) (w 0x30c0c180c50002 0x18a448e8ac104be 0x1ddc3b8821702ba 0x19d431c875b0ef2))) (q (q (w 0x704332852d0d2a 0xb0401285330b0a 0x60e0ef808501e6 0x942d5840d070d) (w 0x9604280f30306 0x16c406582550e59 0x16ac3c185b70eea 0x257c33c80250ee6)) (q (w 0x19d409786df0c02 0x1d6c3bc877106c2 0x77c0c180f304a2 0x1dd41f8800e804b) (w 0x662042c7810eee 0x60e38a80f38c9a 0xe6441c41998e5a 0xb061a184248383))))) (q (q (q (q (w 0x1c541a1862f0669 0x1dcc3ba83910ed6 0x1cb43c180430742 0x4448142d784a2) (w 0x9427885ab0f06 0x97a008c7810eb6 0x77a0adc0c502b6 0xe343ba40118022)) (q (w 0xcd6012875b05b3 0xe142d184bb07c1 0x154c2ab82730abe 0x18e424f821704b6) (w 0x23bc29682970cea 0x127c2ab83850806 0xdf62968297042e 0x941be83350ee5))) (q (q (w 0xcd6008852d052e 0x191201ec03d067d 0x18cc58a815503c6 0x13f407b85e30412) (w 0x10c01e850b032e 0x19d431c83350bb2 0x16ac29880250022 0x17ac2db82c3042e)) (q (w 0x4e40f18bba8413 0x142c0cb84fd01ee 0x14b414b82d9007a 0x16ac29885b7004a) (w 0x8243ad86650026 0x2004012403d8bd6 0xf419884008413 0x1f2c23782ca807b)))) (q (q (q (w 0x18c4e2818285b3 0x1e0c3ba81b1071e 0x4bc4af81838eee 0xf601e8ae88363) (w 0x120c453806b04c1 0xc0c39686fb0e2a 0x1dd42f386c90706 0x19d430087830efa)) (q (w 0x943bb875b042e 0xfa43ba42618b56 0x18e414b815b0f06 0x85c33286750a5a) (w 0x13c4130875b066b 0x9862d58025095a 0xcd4161433f95d2 0x16dc19f803c86fb))) (q (q (w 0x2ffc147857e807b 0x16dc2d580c1082e 0x4401e82a903d6 0x16ac0d840c1804a) (w 0xaa43b985b70182 0xb64012803d0022 0x4401e8025050e 0xfac12485408183)) (q (w 0x1dd402c851f09fe 0x943bb87830086 0x4401e85b70b56 0xeec02c41eb8182) (w 0x16ac06081eb0026 0x3060088025007a 0x2ffc0a9828d063d 0x1dd428f83eb00ca))))))) (q (q (q (q (q (w 0x94457c84dd0eee 0xf42db8011004a 0x12b42788334807b 0x16dc060803d0eb6) (w 0x82201ec5ab004a 0x4401282950662 0xe3c0f3818a8183 0x85c22680c10ee6)) (q (w 0x1d6c3bb87830eea 0x3062db85ab04a2 0x73c06085b704c1 0x2ba401e80250022) (w 0xf40128011039e 0x17ac0e782608183 0x16dc01e80250022 0x16ac0d8875a8317))) (q (q (w 0xdf42db80c10cca 0x16ac01284ad09e2 0x73c0c585b70182 0xa840128011007a) (w 0x10243b940118022 0x4600881de804b 0x65c1b48a3706f1 0x94416188ff0c6a)) (q (w 0x12d43b2852d0d2a 0xf600887690ece 0x7c355847102e5 0xda427e80f7098a) (w 0x23fc21a8635032e 0xf4574801104a2 0x3dc08580ea807b 0x169405e848a8183)))) (q (q (q (w 0x4447f8319098a 0x5ce410803c81d7 0x19d431c80c101d5 0x3ae0b9875b042e) (w 0x3ac06085e30f9d 0xfa075c75b02e6 0x2e20b9c01104a2 0xb9c3fa40b98812)) (q (w 0x1e044bc8a350aca 0x14441c283b10172 0x14a42ab855f0a26 0x1dec1e582670aba) (w 0x9443bc877d0ee2 0x14b414b82170d2a 0x1d6c075803d0022 0x58445f403d82e6))) (q (q (w 0x15d4259839302fa 0xfec19585570ace 0x1dec1e582670d86 0x9443bc87830ee2) (w 0x85c0d586a30d2a 0x2c62075c52d052e 0xf2c15585730a6e 0x9443bc877d0ef6)) (q (w 0x1a5433a86270eb6 0x440d586a30a5a 0x2143b9403d807a 0x12b41ae84350122) (w 0xb043b9417395d2 0xc120bec091107a 0x3cc410818b80c6 0x2d043b985210e2a))))) (q (q (q (q (w 0x9443c0817302fa 0x1d6c10b803d0792 0x13431241738022 0x3cc396404d9106) (w 0xe3c1388bcd0686 0x1343b984350eea 0x4bc33c821704a2 0x1363bb8b470eee)) (q (w 0x288a0d8c34304e1 0x6c20f3c04d13d2 0x1dcc0d8c7fb104a 0x9440b9804d03ce) (w 0x1d6c10b803d0792 0xb843fd404d8022 0x1c54079872d0246 0x1d6c10b87810a42))) (q (q (w 0x2f413841238cca 0x23fc09d87fb02e7 0x1ddc5a38665042e 0x13433281230362) (w 0x136128875b042e 0x1a425881350f95 0x10d42f18af68247 0x443be85010182)) (q (w 0x60a026c75b009a 0x1d6c09181390182 0x306097895f0cca 0x1ac22d83ad065d) (w 0x3c1a68121010a 0xcf408c87730c4a 0xe04256835d0122 0x2ba43be87770f02)))) (q (q (w 0x1ab4157803d0792 0x1d6c10b80110ef6 0x5cc3e34121809a 0xfac37d82f10ee6) (w 0x1dd410783d70706 0x3dc3bd877d0b5a 0xf43bb8121168e 0xad415781a10b7e)) (q (w 0x85c008877b0d5a 0x1cb2090c04d0eb6 0x141c3b8802909ea 0xf24128878102fa) (w 0x85c3bd86750c72 0x53 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,224851335921670),(5,4036922185888840249218562394648995687376961574),(7,284757040223115862520848039968),(8,15772106807),(9,1761313),(10,70428415458705789296976014),(18,136904298930262),(19,1139547611097399374),(20,42041865998561619635687160153834446895),(24,58830448975883),(25,623994626214584628575316132046),(26,1139532211961094177),(27,8043748798918967836787),(29,15503646766),(30,1080990366889304119),(31,8634112168222302584878),(32,1035928528602734689),(33,9298199462864727949344),(34,113813211979915),(35,8892109845987662585992),(36,1116976276310638614),(37,1121499123834839191),(38,1080966172868272174),(39,13872514559911175979096),(42,454658451195207240456963639708006004416584),(44,623997044324473768516387455091),(45,91277847339953085911261201),(46,76171182108828086309412897),(47,517963990765641781),(49,119857236893723),(50,136905372663977),(52,9731956782),(54,132503030603822),(55,8523359635189950996526),(57,8486434621845811585070),(58,9597673518),(60,9187564044324550647854),(61,1053956124741550126),(62,7600707155339020124207),(64,174853943860758061789782760731833536081971892958446160900102897681),(66,614085967374745421759193399328),(67,91277847448039477437915153),(70,1121528813870022824),(71,129752036155439),(72,74962256293718162583183475),(73,85772108693537),(75,70727916345067194701799471),(79,74961924054142260064706606),(80,1117019163707097185),(81,5132066189152294008878099034480755),(82,15906488491),(83,34759827421229969580310534),(85,75264155684704447117074579),(87,8486470661086043594886),(89,138550948626493),(90,16107323535),(91,932347938344099886),(92,75264635318070260170113230),(93,296761785104262134830914751935056557793395),(96,76170591614799416186486817),(97,11437373171306787553299),(100,91282754466637057448337422),(101,103367400792108542871592982),(105,47152313304554536801099823),(108,8486470661088258187311),(112,7932937721840172687406),(113,7896026203352466604166),(115,113809520992283),(116,14429692049),(117,5111746645579737266912836343783479),(118,16174678187),(119,132502560841774),(120,1540279456911400982),(121,10537345070),(122,127008090284167),(126,9150566931048664883227),(134,1085467576962695215),(136,837770147146031219),(140,8523328073703642333216),(142,3947868971642803986461),(144,76473413536689254715285536),(145,123154899255329),(147,9298276008122253205596),(148,5050916748231932676825507436077208),(149,132503030833198),(150,1139543212782157992),(151,428),(152,102815948431406),(153,84672462856327),(159,569518312129322200471960215606),(160,9187514500331408662735),(161,1008920128266567713),(162,9799065713),(164,111234457600773039487164461),(165,222104838832168),(173,11437373169107428827143),(177,100616656707630),(178,9298276037814301646908),(179,1121499123834781831),(181,8634044614227690414194),(182,127005875298350),(183,104576695600647841765367834),(184,69822329095781459772366963),(186,1035920284480225327),(187,837769593967050778),(188,303),(189,1612345298024603689),(191,75264524655616365983866994),(194,1794162),(195,517964540790104090),(196,1013429777355882610),(197,70730204191755524509687867),(198,1396207697464320022),(199,113652309244507547402813528),(200,1121515067826962569),(201,16175136817),(202,100067437764751),(204,3087237144),(207,5792899202421480955950),(209,284758549830683712087677796358),(211,846820508149536170096974290966),(212,132502762119214),(213,416),(215,102815813951534),(217,4612167953620597448730),(218,569518312129322200471960215577),(219,1053936882281431087),(221,563012083009683516),(222,136905372278830),(223,8485984209099603533871),(224,86322065907758),(225,58491143595847221928563082456961048608),(226,11142482000992471924750),(227,103915459821614),(228,856729468851422489244722987090),(230,13892763787),(231,136905372786861),(233,842267148361449518),(234,1053968764427460658),(235,11142315338119512449038),(236,7261850416457106974588870177710122),(237,15533140412437671641110),(238,544988887400505376),(239,1925234),(240,47834259308566),(241,94019452526638),(242,96768433111086),(244,4612203994514123972650),(251,4132304886632685076520),(252,86321730248750),(253,5111781308203437701439444711063584),(254,968358592347521070),(255,132503030800430),(256,74961001415156162498355282),(257,563013732679901244),(258,136905372278929),(259,797231703320035375),(262,11585118260682304167978),(263,5131915129939209256279175743225883),(264,4612203991212367454255),(265,9335106470618532126927),(269,2072690),(270,119857237205085),(271,36272091640008663909163026),(272,9298276029016866521177),(273,1532018),(274,113808983547975),(275,69521499588920504027045927),(276,136901480038553),(277,1121523313090437166),(278,100617327632498),(279,56826413423925238221193362),(280,837768498751094899),(282,41875225637054517871645300465569751072),(283,75262421235833074935398429),(284,8486344547652093501487),(286,59488003666212613389503346504907972711),(287,1695883),(288,9298140883638408863804),(289,6368825186185023938097789209231366),(290,14161666199),(292,9187564043225642967086),(293,623996741244247920398138277975),(294,34760565182894980355907613),(295,11437526309087280939033),(297,7140032177226632345205983198953504),(298,123707273224215),(299,6936868843000473018281953585455155),(300,1396146674501828646),(301,11437499272096421175318),(302,1396146674501730326),(303,1396146124410372118),(305,131955221020811),(307,8634112154473709068347),(308,109416273159295822887477290),(309,1121499123901980838),(319,932345738515603502),(320,4427475311459307946008),(321,103372345069028722682322966),(323,1121528813869735982),(329,747785607533313106172325617711),(331,3449203),(334,9187564045425270448161),(335,1414163272303001642),(337,1414163272302936090),(338,60154585300451411963409791226657194010),(340,1121528813870309583),(341,108207494967663784778072111),(342,118210855911559),(343,4243233054552609906714),(344,86321931567238),(347,14020088505352818483229),(348,896375582989850701324553248813),(350,7600896310368908296238),(355,103916399558813),(357,123155772473377),(358,309521584070644009649404862496),(359,75264266383184937822576844),(360,139104395567159),(361,3394610777814538248221),(362,463901001343385614),(363,343045836609969042176927506348382657822752),(365,12766061192959392145434),(367,1117025214578606279),(372,6936839127603273488371326264623110),(376,127008090284239),(379,1015922),(380,1558330689328922698),(382,8043748803866770071667),(384,16980459747),(385,1040445319886348313),(386,8634058128876406464538),(390,76171182126839191989338268),(391,8633913992795328397358),(394,623996741243946148984655372313),(395,12987070831177367224352),(396,14698537099),(397,136904768463029),(398,15101141129),(399,9187523502580377649304),(401,1967619063543171546052846694842374),(404,1121520016703504534),(405,13355924648407215857675),(406,3911088088881111302154),(409,1121523315909517519),(411,4612231017210728374301),(412,136904298930380),(413,968387731620249734),(414,1040445321497026649),(416,120406322323590),(417,100065759387671),(418,136905640812658),(419,8486322025807008301102),(420,199018786078797),(423,123155772538913),(424,9335106470618532085967),(426,1058472921126330575),(427,856720399398518237010145697818),(428,9150666051479267893455),(429,463901001410535438),(431,114856254893638867550675059),(432,413),(433,517963990832963606),(437,8302003220902327795859),(439,596757829582484924594896044208),(441,84672194420870),(444,517973337956999210),(451,9187514500331140137160),(452,33853797224871843798065196),(453,34760565381073707878440974),(456,15101288601),(459,34457559077345613054541842),(460,10268762158),(462,120408805294214),(463,8523382168583599734918),(465,554663030919910800977254080536),(466,12618117929805699014681),(467,522480784801194034),(468,569518312461471699435135221875),(471,4464630028179209642009),(475,8892371074009248358446),(476,12618009843414642122777),(478,1085495068377948360),(479,544988887400054809),(480,113811735593098),(481,8486488680436113793171),(482,123323420671536547729367072),(483,75263749811297729922900116),(484,15705333875),(485,128658296430691),(486,11142315338119445266446),(487,116010826260627),(488,481918149437284378),(489,34156139364758386114945066),(490,1540279456911376406),(491,53332488683552),(492,12349530259),(493,9187491977383455948915),(494,126458401448087),(497,38884584291467898030026705874417205280),(508,1837521980254421017),(509,13356005718149585920045),(510,747788327911460538984306098190),(513,136903762043084),(514,977349845126438944),(515,76171477306278366437564558),(517,1117019165318111329),(518,9298280541962410467443),(519,75264524642109967228846224),(520,139098690379803),(522,132506856521949),(525,1121514516997644435),(527,76171514199764863985320051),(528,1058459724167700526),(529,1117016417008943256),(530,1116992773346967574),(531,9187316318854703898670),(532,128656753508398),(535,1558296054712647754),(536,104580053358461655569883162),(537,940939013525403961419945697309),(538,14698537006),(539,37783396492986989851140125),(540,93469629595694),(541,114852565058373787259985949),(542,463919145969901590),(543,100616455241875),(545,8522940745992001486887),(548,1693419988130267224),(551,563003285842837578),(553,11142887295272188502030),(554,1824026575072108616),(558,8486326530504804843567),(559,139104395993295),(560,6937208072120736654353789046415415),(561,544998782669348889),(563,833263249386504239),(564,15101132957),(565,1859771),(566,569508639874070957905364803631),(569,70730646931632093450600495),(570,1121528812863414441),(571,1135030266232520860),(572,9150666051479267508390),(573,1135028616763613340),(574,34760565381070958293868591),(575,7140032177226189398194071995605024),(576,13893156910),(577,15772278923),(578,12765628834750780792858),(579,1035891143395065898),(583,14429511726),(584,8523413684433464639535),(585,8634112174271494742030),(587,569508639874070957905968783407),(590,69823804979453883109654575),(593,139104395567150),(595,1711436585126035516),(596,11142315338119445225489),(597,1657386792527921200),(599,842264400186425390),(600,9799065646),(604,891425031574052344718489354278),(606,113809789468807),(607,114852565094406981922807837),(608,127005002620974),(610,113809789468718),(615,36573880323514957748928556),(617,886401642377635721902182293551),(618,12282208401),(619,828762946549137454),(623,1135039612953878729),(624,968387731620257906),(625,1135030266030686301),(626,1121523315976364201),(627,9187564043226247004313),(629,623997044287575771271648575603),(631,1711436585662906428),(633,8523413677836462268531),(634,16980385949),(638,517946396431958042),(640,1135035763589070963),(641,15101190286),(642,113259361722383),(643,11437526291494759424041),(644,563016481593032760),(652,1008919578443644982),(653,1261591),(654,9187564044321865908271),(655,563003285842886688),(656,544983387359035417),(657,12618554848791562485782),(658,1053968764359983142),(660,111834272426527470155358258),(661,1121528812594921645),(662,420),(663,424),(666,12766200861180406939674),(669,481935743771099215),(670,4243215057748501389391),(673,5050894460773731803735194545209366),(676,100616455217266),(678,1360184397399375886),(682,12987052816778924843040),(684,1040432130646196270),(685,9187514500331408580808),(695,10067517486),(696,8486470650642897723439),(697,91277847448039477437923375),(698,517972787932479526),(699,63779392733266),(701,579425459663930110096673128494),(702,563016481593065532),(704,126456119320623),(705,8523364136588810436655),(709,842268247806033966),(710,517972787932512298),(711,26391433527334),(712,819734303528837174),(713,101167351881842),(714,569516195771272634766690508847),(715,563013732679901276),(716,84672462807086),(718,1035925232282550319),(719,9298280537012527595635),(722,8633913987295756763182),(724,7651205213),(728,940939013525403965817992208413),(729,1040433780785995891),(730,972895729294139506),(734,544997684231733304),(738,13577348635934797389872),(739,84672664100910),(740,3383355),(741,9187460451637516640371),(742,66527433523256),(743,14698127510),(744,65894057930196371574030368),(745,14020088509751536082989),(746,76169927396920719559032864),(747,9187564043226314096687),(748,1121523315976249390),(749,9150566931049000927325),(750,9150404784419448447030),(751,9150548930945954291766),(752,132505044328562),(753,10335952942),(754,8486326530504804917295),(755,1135026959375073312),(756,113811735683206),(758,1121528814138876129),(759,213856219643910),(760,6863013045421294633075),(761,222652312666118),(762,213308745809960),(763,224853617901608),(764,76169964132765837589594144),(765,3449143),(766,128655343083563),(767,2810167),(768,3547451),(769,1053939631060500527),(771,3186971),(775,3318049),(776,216057524879400),(777,218256548134952),(778,220455571390504),(779,3187043),(780,15052980063343929983001),(781,1414163272303001611),(782,13893034141),(783,9150593986729276547159),(784,9298280541962477576307),(785,1630414672786972714),(786,16107962512),(787,3547439),(789,132501419991086),(790,131951059410991),(792,8634112154473641828406),(795,3449175),(796,3547447),(797,8486322022506594091054),(798,1135041810500395123),(799,123709890977992),(800,3416379),(801,136351858401432),(803,4237642543515028428393852329292736489861898287),(805,136355079839911),(806,10537230382),(807,3099395317538511470598),(808,14429937710),(809,3285347),(810,222656742391880),(811,224306009833544),(812,94905289007684416478355482),(813,8633913987296629211182),(814,1135030815786868892),(815,128648968003659),(816,3481935),(817,10067435566),(818,704545),(820,14698127495),(822,1134969784770428960),(823,1067416340786896938),(824,119303521927200),(826,432),(827,1135036305223909408),(828,3514715),(832,111829881547431942942285874),(834,3514721),(842,3449191),(843,76473745654661373983580336),(849,3416427),(851,1040449725517127830),(852,1121496924475826326),(854,481918149437308975),(856,114852565094406983399596124),(858,118210050842758),(861,76171477306278366437540040),(863,517946946456313882),(864,623996741465770981068261556284),(865,126458200178759),(866,828762947287335026),(870,7140032177226632345236223594078240),(875,14429905050),(877,15100780697),(878,76171514199764863649734771),(883,9664471119),(884,481917599077490714),(885,13872514559911175979064),(900,1121528813870080169),(908,1117015867252736089),(932,138546586230899),(949,136351656902713),(967,131956429406352),(974,896306371543924372040243961903),(977,9298212975316300472413),(983,138548934877277),(986,10067525766),(988,76171182126839191989092411),(997,123155504037921),(999,16107815056),(1002,118761685925959),(1008,3481903),(1009,3383599),(1010,1085494518957400233),(1016,3383611),(1017,72846414748459278966317232),(1019,3481959),(1021,2072666),(1024,127008023109834),(1032,9664602209),(1033,103367622207080622914215958),(1034,118209782169742),(1036,113809050968161),(1042,16711950489),(1043,118211392774289),(1044,14429667481),(1052,10537361542),(1054,16980385945),(1056,9799065678),(1058,120406926311558),(1059,14698111110),(1062,3416445),(1068,213310893555784),(1069,10335903790),(1072,12550611091),(1076,100615649837190),(1077,4612194984015730008106),(1078,12550627462),(1082,94909975052706117683920943),(1083,14429937811),(1087,139103322177736),(1089,127008023109774),(1095,1013426478284079302),(1102,15771295827),(1104,972895731307700371),(1107,15503843463),(1111,113809252540554),(1119,1918659564040838266886),(1121,12282159242),(1124,13651153631026661179442),(1128,14430101639),(1131,13208332681418425950255),(1136,10335953035),(1140,3481963),(1142,9664602191),(1150,13892788359),(1151,13892706350),(1152,12618090910408166268950),(1154,12282183827),(1158,1540340479873966102),(1160,113810661916807),(1163,8486470663288824971398),(1175,118211594215559),(1179,9597706286),(1186,1053962173465329862),(1190,136905372786864),(1191,12765709902292852490266),(1192,100616522227758),(1193,84672462856331),(1197,9298244509316563935374),(1198,113809789468811),(1199,3514711),(1200,1843413),(1204,1121530462130856089),(1207,1035945575932575944),(1208,136904298954967),(1210,130307229155533),(1217,13893189777),(1218,8560329705974331457736),(1222,1843289),(1223,1843293),(1224,4746653365566915461945481910894726),(1227,136905372827879),(1234,127558852591655),(1235,981886983818403975),(1238,9298280541963685781725),(1239,100615380738099),(1241,1053955572166901857),(1244,8486466158039527440518),(1249,103916131229846),(1250,12618009843415447429145),(1254,1035945575932559499),(1258,12282085511),(1265,1121530463808970936),(1271,198465338834984),(1272,9335137988668561154249),(1279,109412398870107956040917039),(1283,1121523315976560841),(1286,1139547610493149365),(1298,13892796561),(1299,968376736571383955),(1302,1121515068766748853),(1305,13651153627726985224245),(1308,36272091640008665385730100),(1312,1135039612953886923),(1322,13893157009),(1328,10268844167),(1330,12618090910408166268998),(1334,16980582625),(1336,1139547609419407541),(1343,12282175630),(1353,94905289007702009469853725),(1360,127005942538378),(1364,13893034119),(1365,1630427866859126826),(1366,1040455773166624934),(1372,111829918476942290041921591),(1376,11437499272096421175334),(1377,8486470663288824971407),(1379,127008760782983),(1381,100615649869962),(1382,101167352037514),(1384,1121528813870399654),(1392,136905372827849),(1393,13825351777),(1394,15034073201),(1396,16107962574),(1397,12550643862),(1401,927843787484176442),(1403,13825605745),(1404,1925244),(1414,13825220625),(1415,15034073105),(1416,12282183833),(1418,8523413693231168536710),(1420,13355929156955920621615),(1421,12282388627),(1423,13825605729),(1424,16107307105),(1427,14698004614),(1428,86321461862534),(1429,1008891537675518010),(1435,100615649910926),(1440,16980386007),(1441,15101255837),(1442,118209782104209),(1443,16107815009),(1451,56826413423925238221193367),(1454,579425459774628592790361669766),(1460,8597218683924583137414),(1461,12282282131),(1463,15101288605),(1464,1008925627905581208),(1468,8043618171438351753274),(1475,12282208403),(1480,14698029195),(1481,846818694760842776950768074774),(1498,113812004118673),(1501,8523413693231168536719),(1502,10537279627),(1507,136905372786797),(1511,921139219441970303187357696050),(1516,16711950555),(1517,16711950493),(1532,12282110087),(1534,127008023109771),(1535,1121528813870317752),(1542,1824007880823758854),(1543,1139547611097522381),(1546,11437733490063571353655),(1550,14698340499)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526919 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18a09acbdb0821 0xabc09085ad09ea 0x1d6c008804d0ef6 0x2c844c18ae28243) (w 0x143c27d83210eee 0x6843be81210f06 0x1d6c3bd81ab0d46 0x1dd20b9c04d0022)) (q (w 0x111c2158385088a 0xc8407b86b11192 0x5f45ed878082fb 0xabc28784fb02e6) (w 0x1dec3c188750342 0x18041b086df0efa 0x1a8c29682970cea 0x85c008804d0356))) (q (q (w 0x2162090c1210eb6 0xdec2f785630616 0x40407f8ab914ca 0x257c1f885ad0eea) (w 0x5ce2968297025e 0x192434e81490589 0x16fc3fd8c0d00be 0x5cc014877680bf)) (q (w 0x4740ad805f0b0a 0x1dec10b82af0d5a 0xf4256875b0efa 0x19d431c83610d6e) (w 0x4843328011009a 0xee430781468053 0x2c845128b46807b 0x17c5ed877680bf)))) (q (q (q (w 0x3dc27d817d0f02 0x684157850f10ea 0x1df43bd8783042e 0x18041b086df0eb6) (w 0x1a8c29682970cea 0xa4008804d0356 0x15b2026c21b0053 0x17e2cb83d70766)) (q (w 0x47605e818d0cb5 0x1e0202dc1f500b5 0x1ddc57187770bf2 0x13ea090c04d0efa) (w 0x1e0c2878ae503b2 0x1a5433a86270ef2 0x1df40d586a30a5a 0x44026877b0342))) (q (q (w 0x191a0a4c1210eb6 0x5ce3c187810b52 0x1df43bd8149095a 0x6ac35b86df0d46) (w 0xa4090877706c2 0x486008804d0eb6 0x1cb4326807b168d 0x1df43c187770876)) (q (w 0x5261b086df0ef6 0x48c09d811d0271 0x5243ad411d8022 0x1e020a4c011009a) (w 0x176090804d00ba 0x12b43be81730eed 0x1adc36f86a300ba 0x1dec0a483610356))))) (q (q (q (q (w 0x44026875b0052 0x1154365805e80bb 0x7cc0f8814b0c2a 0x18041e98381041a) (w 0xa43bc867510d6 0x143c3bb805d0b0a 0x6843be804d0f06 0x443bd875b0292)) (q (w 0x1b2c2d4805e8243 0x1804252820d0ca6 0x12b40d0867510d6 0x16143ad80290242) (w 0x443bd877d00ba 0x5243bb804d0f06 0x52c177803c80bf 0xbc0f981f1117e))) (q (q (w 0x57416a83d30186 0x257c33a86390cca 0xec451c402f825e 0xc2c22a859706f6) (w 0x183c0a389c50772 0x1fc01784a50d1a 0x2c8421d820d09f6 0x1b7c300895f0d46)) (q (w 0x19d409781ab10d6 0x68402f866506c2 0x1e0c3bb850f0292 0x1d6c014877d0ef6) (w 0x1742c28011009a 0xfc0c287b8805f 0xa4008825101e6 0x19340cf403d8eb6)))) (q (q (q (w 0x6143ba84330e5a 0x1de401e876b0b7a 0x1dec3be875b0052 0xd8436f87810f06) (w 0x4bc33c86750c02 0x1dd201ec01104a2 0x1cb4219805d830a 0x1fe3bd80f300bf)) (q (w 0xfd4061c4430749 0x1fc38a876b049e 0xf4021877300ff 0x18e4300895f0cf2) (w 0xd8433a812f0dbe 0x1d6c01482510f02 0x48602687830022 0x2f6c3ba84330e59))) (q (q (w 0x2f6c3dc4149886a 0x1d6c0a4818502e7 0xa402687830ef6 0xd8436f802f0242) (w 0x4bc33c86750c02 0x193403d41218022 0x1bec2e2808080f7 0x20628781a10c5a)) (q (w 0x5f63b8879d00b9 0xc840c1c0811306 0x1e043c1850f09f6 0x1b7c35b852f0052) (w 0x6ac35186750c4e 0xd843bd81a10efa 0x4843ad8011009a 0x15c07d864e831b)))))) (q (q (q (q (q (w 0x75c255831106fe 0xf44253821508b2 0x21d4396862d0df6 0xbc5ed89830166) (w 0x189c1b086df0d6e 0x13ec19086750c02 0x1e0c287875b0342 0x1a8c3be877b009a)) (q (w 0x44090818d0356 0x1df43bd878302fa 0x6ac35180290eb6 0x15e02680110242) (w 0x1b7c31c860100fd 0xd8433a895f0cf2 0x1e0c01e8781025e 0x19943ad802904a2))) (q (q (w 0xf6008804d00ae 0x5240b980290309 0x4bc36f86010cf2 0x1dec3c183610cea) (w 0x44026802f0eb6 0x60c3c0403d807a 0xd8436f86b70a5e 0x13ec19086750c4e)) (q (w 0x1a8c0d0877d0a1e 0x47c0dd41218356 0x1e0c059872d07a2 0x1e0c0908bdb023f) (w 0xa43be877b009a 0xf402b802f0eb6 0x1dac60a40298022 0x944036862b061e)))) (q (q (q (w 0xbe014875b0022 0xf60ce82bb053d 0x9dc07981f70e5a 0x554560876b04f6) (w 0x14cc12881ed061e 0xa43c080110ef6 0x180431c875b042e 0x23fc32d84c4809b)) (q (w 0x55405e8b0d00af 0x1d6c560825b0243 0x5ce00886750c72 0x10d410e811907c5) (w 0x1bec3c08173161a 0x4433a8639005e 0x2b020b9c02905a2 0x3cc3b584250242))) (q (q (w 0x18e401786fb02e6 0x4416882510cea 0x4863ad82170052 0x2c9c12f85ff0a45) (w 0x2f432d8155003a 0x48c09d813907e2 0x85c09080130cca 0x1ddc3c0875b0022)) (q (w 0x8c045401d8436 0x10e42f780510bea 0xaec0928197034a 0x18c35f84fd090a) (w 0x54c11985ad0eea 0xc3c02b81ff0ee2 0x2fc0aa86650e5a 0x148405e8255001a))))) (q (q (q (q (w 0xbc37d84251582 0x181431c804d0cf2 0xb442e48675025e 0x1dac10b87810ef6) (w 0x7441e871504a2 0x86c00880290eb6 0x15541078774801b 0x68441487730b5a)) (q (w 0x3dc3c0812f0d0a 0x85c35682b5055e 0x443bd800d0eb6 0xc2c1928656803b) (w 0x299421785630002 0x2ae410780ff0202 0x56c2d68775071e 0x1e0400e866507e2))) (q (q (w 0x4bc33c895f0342 0x14b414b86750c72 0x85c35682b5055e 0x443bd800d0eb6) (w 0x1de426484c2803b 0xffc0aa815d0b9a 0x743b587151582 0x1e043ad82510792)) (q (w 0x4400686750c72 0x151c00a8a54803b 0x1ddc00e821a802b 0x954126872c803b) (w 0x18e4128825b1582 0x1dac10d80238cea 0x1dec006801d107a 0x3600882510eb6)))) (q (q (q (w 0x5200ec62b0595 0xbe074801580d6 0x1692026c9ef09b5 0x15c0fc87731586) (w 0x96c0aa80bd0686 0x3cc00882511582 0xc404e81028117 0x67424384fd085a)) (q (w 0x1b1c36586070c2a 0x22c13a8279179e 0x16fc08d80f30e2a 0x1dec33a86390b0a) (w 0x441e58557070a 0x342968297042e 0x17bc3638bce8063 0x1dc40a9832b0466))) (q (q (w 0x26c187805703fe 0x96c0aa8161017a 0x161416885bf1582 0x6ac35186750c72) (w 0x85c2ab80110ef6 0x34014852d052e 0x1b2c01e86148117 0x22c11d817b179e)) (q (w 0x1de41e580310e5a 0x16fc008877b03aa 0x1a5433a86010b0a 0x342968297042e) (w 0x278a018c21b0eb6 0x5542bc8ac104e6 0xf242ec84c302a6 0xc410d84dd05a2))))))) (q (q (q (q (q (q (w 0x1d6c33a86390022 0x2a018c00d0052 0x1de41e581a102ba 0x6ac35186950ef6) (w 0x16fc008800b8a5a 0xf610d80310eb6 0xc401e83010bad 0x34014801104a2)) (q (w 0x55405e8056801b 0xc60088ac104b6 0xf63c0874903a9 0x44006875b042e) (w 0x26c19588be80af 0x96c3b8816102b2 0x1e0c1fd80311582 0xc6008800d0ef6))) (q (q (w 0x5dc30d809d0be5 0xfe2045c21704a2 0x22c2e183d70692 0x17dc34d84b902c2) (w 0x5ec140814b0c22 0x159c1fd85570062 0x7543bc83cb0f06 0x18e4299877b0eee)) (q (w 0x1a8c34a86750c02 0xa5c10b85850356 0x3402b875b0a5a 0x2c62018c0110052) (w 0xf2c00586ad0b82 0x6ac351877b03aa 0x15e3ad800b842e 0x3406080110062)))) (q (q (q (w 0x2e008875b0016 0x157c05c80eb0ee5 0xe140a4825104ce 0x1e0c10b8557007a) (w 0x2c3ad877b0796 0x19d430083610dbe 0x14b414b812f0cf2 0x15a005c011001a)) (q (w 0x14aa005c00b0022 0x3b41a340318256 0x10cc0cc403d837a 0x1e0c2f3877507fe) (w 0x1b7c005818500af 0x19e433a860106c2 0x443bd875b025e 0x1e4586408b801a))) (q (q (w 0x1b418f81530df6 0x6f401e80f30256 0x1dd41f584330e5a 0x22c3c081850bce) (w 0x9443bd87770f06 0x18041b086df0016 0x3409786790cea 0xf6014875b0022)) (q (w 0x10f203cc00b0309 0x19343b88773033e 0x1cb412a807b1686 0x94403c87750866) (w 0x19d430087790ef6 0x19e43c183610dbe 0x44005800d025e 0x1e045ed805e80f7))))) (q (q (q (q (w 0x2c3bd878300f6 0x19d430083610dbe 0x44006812f0cf2 0xf63ad803d00bf) (w 0x1dc4396802f0df5 0x1dd40df8a93010e 0x1e0c300802900f2 0x1dec3bc857303da)) (q (w 0x19d4313803d0eb6 0x252017c011001a 0x12643ba863f063a 0x1443b88505037e) (w 0x1e603183d0807b 0x12143b8407b8166 0xfc2d4877501ee 0x94409181850272))) (q (q (w 0x443bd812f0cf2 0xfe0058777005e 0x543b881bf00b9 0xb540f680830df6) (w 0x1de401f81a10ae6 0x189c00580290eb6 0x443bd80130cea 0x17c3ad400b805e)) (q (w 0x101c01e40158016 0x15cc16a81ed00a2 0x1d6c3bd87790342 0x3433a86270052) (w 0xbe00a800b0022 0x1dec5ed8bd900f5 0xbc008800d0eb6 0x1bea005c00b002a)))) (q (q (q (w 0x1dc408583770bc6 0x15c2aa84350f5e 0xd8436f867f0eee 0x4bc33c86750c02) (w 0x3cc21240158f02 0x94416b821704aa 0x1dcc00a807f0f02 0x1d6c3c187810086)) (q (w 0x180431c86df0016 0x4bc33c895f0cea 0x4400683610ef6 0xcf40c7402f84a2) (w 0x17dc34f83c50ee2 0x85c2b085070ba6 0x2c25680290a66 0xd8436f86d30cfe))) (q (q (w 0x18040d0820d0c72 0x343c1875b0cea 0x2c2d48118807b 0xe5c04e8484807f) (w 0x11341fb83f10a76 0xdc40c287750bce 0xf401f877106da 0x343c1812f0cf2)) (q (w 0x1dac36d8874807b 0x341288023042e 0x18a011c75b0022 0x11a405983d1030a) (w 0x3400584df0eb6 0x34a01fc0290022 0x8c01f404388d2 0x1e0401e87770047)))))) (q (q (q (q (q (w 0x443bd86750c02 0x3cc00e402f805e 0xa4128811d0ed6 0x1c541c88774803b) (w 0x85c2b08521074e 0x1e0c3c0801d00fe 0x1b7c00582510eb6 0x19d4300863906c2)) (q (w 0x34097867912be 0x7601786650022 0x183c2298089028d 0x174c45f814b005a) (w 0xebc04e850702b6 0x85c2b088c9066e 0x189c1b086df055e 0x83429682970c72))) (q (q (w 0x180400e877b0342 0x1e0c3ad80110cea 0x1e043bb83f1001a 0x163a016c02f0cca) (w 0x9ec0ab85cd0302 0x185c15c8612807b 0x3c201fc6090c1a 0x15a40a58655018a)) (q (w 0x13bc28b85150486 0x115c32c82b701f6 0x257c1b086df057e 0x19d4300820d025e) (w 0x15e0d083f1007a 0x18e413e80c3049d 0x176097895f0cea 0x15c02e84a9028d)))) (q (q (q (w 0xfc4016803d007e 0x189c00584ad0eee 0xbc33281ab0d46 0x1dec0d0820d0f02) (w 0x4433a8601003a 0x8c00687830eb6 0x4433a86010ef6 0x2de42be401d803a)) (q (w 0x29041b387708047 0x1b40ca86fb06ee 0x9441e48ad1129a 0xfac336402d89ba) (w 0xbe3bb894d0492 0xf638a83f30bcd 0x2c00e802d005d 0x1ddc008800d0052))) (q (q (w 0xb2c07987ca805b 0x2c014802d050e 0xd0c012402d803a 0x97c13984e717fe) (w 0x85c56881551582 0x972012c2510792 0xf5413982e5134a 0x1dcc1a2834313c6)) (q (w 0x25c40a983eb083a 0x151c0ff8249135a 0x9440168025039e 0x18e4005801d09ba) (w 0x1d6c097895f0cea 0x36008800d0052 0x175c24f8bc71631 0x1dec0d586a3001a))))) (q (q (q (q (w 0x4401482510eb6 0x1d14005c01d0016 0x108447f813a801b 0xb6c1b34011801a) (w 0x10242e5887e803b 0xa64c88368804b 0xb8a008c0110851 0xb62068403145a)) (q (w 0xc8427b850d05bd 0x11b2017c36706d2 0x37c40a845d015a 0xc8417c8b36807f) (w 0x120c1b3838f0012 0x16dc3ba803f0ee6 0x8b422e40578022 0x16041e0405d81aa))) (q (q (w 0x17e008800d0906 0x1ba203dc1550221 0x1fe22e80f70416 0x4f2041c0df102a) (w 0xc9427d407f80fe 0xfd43ba82e90a22 0x1c54177802b0632 0x35406780490012)) (q (w 0x20c3b9807f017a 0x1de43bd877d0eb6 0x257c02f85fd0f02 0x440d586a3025e) (w 0x1ac0644049801a 0x2aa4024408780a2 0x1dec33a8627010e 0x3402f80110eb6)))) (q (q (q (w 0x16c45c3872c8093 0x21043c185b70eea 0xd740ef805708be 0x2843bb80490eb6) (w 0xd8436f812f0cf2 0x17e00686750c02 0x101c01783cb0435 0xbe3bd81ab0d46)) (q (w 0x554047866f0a91 0x1ac42083cd03ae 0x1dec2fe802f00a2 0x1de433a862700be) (w 0x124008835d0eb6 0x138419d402f801a 0x34554802e8093 0xa4c1908aaa805f))) (q (q (w 0x17e0d082fb1002 0xf2453282e50525 0xcf42d586768113 0x2e1c004408b805e) (w 0x1e040458776811f 0x14403583fc8117 0x5544238b370c4e 0x4423c80090cea)) (q (w 0xbc1e484f30b66 0xe240eb40958632 0x112402886270622 0x19d436986df0ba6) (w 0xd842b08211166e 0x1dec3c188470012 0x16cc25680110eb6 0x16b4299833d0632)))))))) (q (q (q (q (q (q (q (w 0xbc006808b012a 0x1a8c02f409b8f02 0x19d40d587730c4e 0x1d6c3bd8775001e) (w 0xcf4256801106ba 0x1e0404d808b005e 0x2760c2809b8eee 0x2432056c7a30231)) (q (w 0x1c40e68369017a 0x229c02f8773011e 0x257c31386a309c6 0x19d40d581fb0232) (w 0xcf410d80ad025e 0x34017808b0022 0x1ddc3c0809d0136 0x2ff445788828117))) (q (q (w 0x17a4396408f82d6 0x1dd43c1838f086e 0x1d6c04dc02f0b66 0x16ac1aa85b70ee6) (w 0x276006802f0116 0x77a056c9af0a11 0x84c24c409d813a 0xd643b980950136)) (q (w 0x2563ad802f0792 0x21d406a83f50159 0x16b400487150f06 0xbc2d983190722) (w 0xfac04440ad8022 0x2b4280877506a2 0x17c17a877308d2 0x189c30086a30526)))) (q (q (q (w 0x4bc33a81ab12be 0xbc1e480110ef6 0x274006808b0eb6 0x143c311898280bf) (w 0x1dec2fe87830102 0x2063ad80110efa 0x1adc36f86270d46 0xd8433a81ab0a5e)) (q (w 0x22602f821b013a 0x2cc3ad80790ef5 0x2240c284df08d2 0x4404e805f0436) (w 0x17e3c0808b005e 0x1ac26a8a7f069d 0xc641ce40798286 0x2c3a280899552))) (q (q (w 0x2cc011876e8117 0x22c0ef86650136 0x17c3a285ab0c3a 0x176c0c340238016) (w 0x1db43d387d101fa 0x16ac332861d0046 0x2c3a2808b03be 0x25403c402380be)) (q (w 0x2c02f87450046 0x22c10d80808117 0x1adc36f86270d46 0xd8433a81ab0a5e) (w 0x1522040c7810046 0x18fc004864b0a02 0x2584038888f077a 0x117c28184df0932))))) (q (q (q (q (w 0x1e401180810936 0xbc02f87451552 0x29041b340238016 0x156c0138620805f) (w 0x25ba02fc35d0282 0x1634286832115c2 0x206402b408186f2 0x1ddc33c8aa90efa)) (q (w 0x148a02bc00d025e 0x1c5418c808b87e6 0x2f406a80cf0012 0x21c041807f0ee6) (w 0x257c554877b0eee 0x4433a8627025e 0x15e3ad8057001a 0x77a041c4d50e59))) (q (q (w 0x120c004409580ae 0x10ec0418b208137 0x1d6c3be877b0f06 0xd843bb80838dbe) (w 0x254006821b013b 0x2aa404d405780ae 0xfac2f34095801a 0x1bea04dc2f1073e)) (q (w 0x11341c1818701ce 0x26c3b985b70eea 0x1df42d58aa90f06 0x343bb809501aa) (w 0x8a204ac1df00ae 0xfcc53887150462 0x220c3b9800f07d6 0x12b41ae87771082)))) (q (q (q (w 0x15c00687fb0436 0x37c353400f8046 0x34007809c8137 0x8740c3400f812a) (w 0x3dc0828773013b 0x1df440c8b371106 0x1ddc3fd85ad0436 0x15e007800d00ae)) (q (w 0x3dc08280b30545 0x1f8c3f88087166e 0x1d6c3bd85fd0106 0x2ac1e740838022) (w 0x23e047809b0792 0x3400780570105 0xf92007c777012a 0xaa406f8595080a))) (q (q (w 0x34554800f0022 0xfb419640578046 0x147c227810107de 0x1dcc44e844d030e) (w 0x1d6c3c1877500ae 0x16ac2db84f106ba 0x11b202bc77703be 0x2aa400880df0b02)) (q (w 0xa2c56640838436 0xb3c4e6859d16e2 0x2aa400880830d2e 0xd7401389f100ae) (w 0x3c011800d0b5a 0x1394506808c804f 0x86c1e4802709ba 0x15c011800d001e)))))) (q (q (q (q (q (w 0x15c0448500804f 0x122041c00d004e 0x273400440499552 0x2aa404185e10092) (w 0x4402e800f001a 0x176041800d1552 0x2aa40048071005d 0x1374006802700ae)) (q (w 0x9e011800f00ba 0x9c2c982890119 0x20c0c2817f00ba 0x15c011800d001e) (w 0x1e0c33c85b0801f 0x16ac36f812f0c02 0x2f6c2e486750e5a 0x16dc011875b0eea))) (q (q (w 0x29a02bc00f004f 0x57c02981e10612 0xb941838773017a 0xfc03f858f03ae) (w 0x21c31686fb06ca 0xc841a586271306 0x2aa424383790cea 0x1d143bd85fd0ef2)) (q (w 0x15c008800b0eb6 0x87a029c1df007f 0xf4435683b501f2 0x1cb405982030376) (w 0x1df43bd878317b6 0x1614008800b0eb6 0x15e007821b0046 0x20201fc03f00a6)))) (q (q (q (w 0x14043bd85fd004a 0x8c0088779004e 0x3c01f802300be 0x16742cd8acc804b) (w 0x2d741b78a41092a 0x1784024896f139a 0x2aa410d81df030a 0x4401f8025001a)) (q (w 0x1dd2012c023001e 0x16ac2db87830b62 0x4d400e87fa804f 0x1804013877b010e) (w 0xd8436f812f0cf2 0x19d43138bdb0e5a 0x3c01283330ee6 0x76008875b0046))) (q (q (w 0x21d4101854b13fd 0x1dec00e80b30f06 0x19e430086a3004e 0x19d40d5872d0dbe) (w 0x1df45ed8361025e 0x8c00780110eb6 0x740ef8056803b 0x137420a8498803b)) (q (w 0x8c012800f0bda 0x18042d8400f803a 0x19d439686df0cf2 0x1dd45ed8361025e) (w 0x77c2d585b70f06 0x29b408f401d80f2 0x743be877b17b6 0x2c3a280790eb6))))) (q (q (q (q (w 0x460088023001e 0x126420c89ad16b9 0xa7422f8bd90936 0x1d1455480790022) (w 0x2c011800f0026 0x17c2008cae9001f 0x76002895101b6 0xddc067856f0e19)) (q (w 0x211c0fe40238e52 0x5b41d480df0786 0x3c07080df0be2 0x9e24b813a804b) (w 0x160a01fc9370011 0x1261f585b501ea 0x92029c11512a5 0x2bda02bc00f0786))) (q (q (w 0x354422405d801e 0x1742b785e301b6 0x24dc09d405f801a 0x15c3a240798012) (w 0x178c476407f8016 0x14940aa8111108e 0x16dc00787710d86 0x1dd203fc07f001a)) (q (w 0x1dcc00787710196 0x257c2b780bd01be 0x1fc006805d025e 0x1df202ec77d0ef2) (w 0x2754004405f80be 0x2e1c326807f8962 0x20410d830c8103 0x36c3314083801e)))) (q (q (q (w 0x340ef8082810f 0x2202ec05d00be 0x17e60e8b9117f2 0xdc1d480210be1) (w 0x20e00780df01b2 0x4ec05e898d0879 0x1dc43bc800900c2 0x2d143b98bf9001e)) (q (w 0x3402e80110b02 0x17400787ce80bb 0x3202ec00d0076 0x2d0418240898076) (w 0x26e3c180958b56 0x1cb40318775097e 0x1d6c00784d500be 0x3400888ed0f02))) (q (q (w 0x3c0d5884d0ee2 0x1dd40ef8096814f 0x29c47684d500be 0x1dc43ad805d001a) (w 0x26a053c77d001e 0x1cb403187750b62 0x1d6c0078bdb00be 0x19e4006801111da)) (q (w 0x6ac4268641025e 0x26e0078771014e 0x2f6c02f80d30ee9 0x77c3bd805b0df6) (w 0x443ad87710136 0x174053852f0fc2 0x463be800d001e 0x16e3bb809d0ee9))))))) (q (q (q (q (q (q (w 0x2202ecb871651 0x2c4453f83d90072 0x13541a7409b8516 0x125a04ecbf90136) (w 0x29fc26b86c51542 0x2c44083828b019e 0x27416587cb170e 0xe1a053c00b0e8a)) (q (w 0x2942a240ab8c42 0x4b44cb40a580da 0x2834607833908ea 0x3b400840ad89ba) (w 0x1b600880ef00da 0x2e6007800b0a31 0xd8433f847f0eed 0x173c3b980bf801e))) (q (q (w 0x30605c80cf00ae 0x282061c1c11621 0x1b043b980c981c2 0x30406180b3017e) (w 0x1b343bb40bf8172 0xd84060c00f0cfe 0x1b42d580bf0b6e 0x1ef402a81c8817f)) (q (w 0xfc41f7861f0f26 0x174406487731366 0x4bc33c852f0cc2 0x6e421c4055801e) (w 0x326001895100ea 0x324069c0a10eed 0x1b405c80110946 0x5457940e1817e)))) (q (q (q (w 0x15c3b9800f1366 0x1b0200ac7770172 0x30406180b300aa 0x2fc1b080e1002a) (w 0x10200ac06d0172 0xf3202ac78117f2 0x1d6c282877b00f6 0x19d43138041001e)) (q (w 0x1e04006877700aa 0x3202bc0150b6e 0x125c53f405580aa 0x30423f80cf170e) (w 0x3404187730b56 0x3c097868506c2 0x11ca036c77700aa 0x154036807b801e))) (q (q (w 0x3402b80830eee 0x1560448015802a 0x15e3bb87af024d 0x14e06780530739) (w 0x16cc2d6805d00ad 0x2c7a036c015001a 0x1ddc03680b9801e 0xb4c2d5865e80db)) (q (w 0x8743ba80570e5a 0x174007875b0ee2 0x154036800d0b66 0x1ddc05c8777002a) (w 0x49c0318094802b 0x111c007875b09aa 0x17c00587450932 0x15600a800b0e8a))))) (q (q (q (q (w 0x172436f835f0931 0x24ba02bc7810eb6 0x125c2f888150882 0x5202ec0df08da) (w 0x1934004405f80ae 0x37c1c2891680db 0x16ac06483050a6a 0x18c25f87830946)) (q (w 0x3c3ad87750e5a 0x19e404080958022 0x341b086df025e 0xfd429e40b980be) (w 0x3401d80b8817f 0x2fc38a40b98f02 0x3c3b887750ef2 0x20c3b986db017f))) (q (q (w 0x17c05c8015001a 0x1ec25f8af88183 0x3043ad87750e5a 0x3405c80550106) (w 0x15602f83610dbe 0x3063ba88130e29 0x240838137017a 0x1b6c5a18b870ee6)) (q (w 0x1542d9812f12be 0x5600a805f001a 0x16ac2fe82a50ef5 0x1cb403184bf0f06) (w 0x3c3ad87710eea 0x18044748679002a 0x19d4297812f0dbe 0x1e0402f80b906c2)))) (q (q (q (w 0x1565c3806c802b 0x17e00580810e89 0x1b7c33c80570129 0x1041b0812f0eee) (w 0x1d1404387810112 0x1f2a02bc05f0016 0x19a44238b6f1622 0x17e005874509aa)) (q (w 0x1b637d800f161d 0x256005874509aa 0x2fc05e85b30f69 0x17c04a86db0182) (w 0x19943c0812f12be 0x2c00a8745170e 0x1d140b8800880bf 0x160400440b98016))) (q (q (w 0x29fc01c82cb17f2 0x2c3a2834f1622 0x138c0c38774817f 0x5541e6877b0b56) (w 0x199405c805316d6 0x3dc06782cb17f2 0x2c4453f803900a2 0x189c0058745069e)) (q (w 0x543ad80570cea 0x15c00a80bf00be 0x15f43d4403980be 0x20f422380b3030e) (w 0xe4458880f70932 0x2c00a87450cca 0xd02029c03900be 0xd4211865d183a)))))) (q (q (q (q (q (w 0x2c3a280130932 0x17c00a80530126 0xe4404940358072 0x36c5fc8137134e) (w 0x1e02029c00b0e8a 0x17c01c8053006a 0x178c2c84015802a 0x2c00787471072)) (q (w 0x1dcc1f9813e806b 0x1c44007848f0cd2 0x1d3401a800b0732 0x15201ac0890016) (w 0x545ed8035003a 0xc60188152806b 0x1c5c38d80cb0e3d 0x4bc4af81a68073))) (q (q (w 0x245de806c80a7 0x3400a8bdb170e 0x16cc06d802680ab 0xd40068b8700aa) (w 0xd60078770804f 0x2439a823d0e6d 0x17542cc823707d6 0x16dc42382bd0046)) (q (w 0x39400e800f0b5a 0x29c06780350c56 0x14bc3fb828b104a 0x9c006822b0022) (w 0x13bc0114055802a 0x28c2af84e30166 0x1542e883eb12d2 0x39400783610dbe)))) (q (q (q (w 0x1aa401a826f0c56 0x4441280a7019e 0x54013800d0516 0x8e00a88250eee) (w 0x3c06f80af0049 0x294077401d803a 0xe8c1f985d100ab 0x15e2448011001e)) (q (w 0x15c2d680550469 0x1dcc2448011001e 0x1224053801d006a 0x8c00a8027001a) (w 0x2284018401d8eee 0x4401284090836 0x8e00a800d084e 0x9600e8bd90029))) (q (q (w 0x1dd4031816f0f05 0x9c018c75b0e5a 0x8c09786790ee6 0x1d6a01ac025003a) (w 0x1562d5800f0316 0x8c0128027006a 0x1dca00ec089003a 0x16ac2db80830062)) (q (w 0x172011c12f0cf2 0x14fa012c00f01b2 0x9436184b30992 0x1dec27c82690a1a) (w 0x443bc85fd0796 0x3c29788e90fee 0x3400e80270046 0x2534028854c8047))))) (q (q (q (q (w 0x5544238627102a 0xf2456880590cea 0x7400785b70b5a 0x4401180150b66) (w 0x8743388430803b 0x1d6c3bb877500c6 0x7406f812f0cf2 0xc2012c027001a)) (q (w 0x4bc33c877300aa 0xca420486dc8063 0xc406f8025015a 0x8c006801d0022) (w 0xef200ec015004e 0x2b45ec841f08f6 0x743a280a70932 0x54013802309ba))) (q (q (w 0x1b9a00ac0110016 0x1e043bb804117f2 0x76007800d0ee2 0x1ea011c0150309) (w 0x77c04084d50312 0x54011800f003a 0x6cc17b401d801a 0x1dd439680630ef6)) (q (w 0x77c007875b0ee2 0x54011801d004b 0x1ddc3d781dc803b 0xec00e40278f02) (w 0x1243b94031801a 0x86c3bb85e7004e 0x8c006801d002a 0x1dea013c031012a)))) (q (q (q (w 0x1dc404487750086 0x137c0c2800f0eb6 0x4401381df0436 0x12a2008c015003a) (w 0x1dec37d86750c4e 0x77c04084d50eb6 0x5400580110e8a 0x1dc404b87748017)) (q (w 0x2c018800f0eb6 0x2e00a802303be 0x1bec4a784d500c5 0x1d6c0978b0d0cf2) (w 0x1dd4193821b0f06 0x340ef877b030a 0x1ddc0078771002a 0x2f6c00a8024801b))) (q (q (w 0x540c2800b001a 0x2a006c29b0017 0x16ec005400f8b5e 0x562dc800a8023) (w 0x2a00ec1170015 0x42400540238226 0x9e087800a804b 0x2a018c2b30015)) (q (w 0x4c400540358446 0x1060d7800a8077 0x2a021c2a70015 0xb240054049835a) (w 0x15e430800a80ab 0x2caa02ec86d0015 0x12bc005400d801a 0x18e5ab800a80bf))))))))) (q (q (q (q (q (q (q (w 0x2a036c22f0015 0x162c005407b90ee 0x20e2b8800a8103 0x2a044ca270015) (w 0x2bac00540938472 0x25e384800a812b 0x2a051c2c70015 0x9ac00540a5816e)) (q (w 0x12e025800a814f 0x2a039c0730015 0x74c00540ad8d6a 0x2ce5da800a815f) (w 0x2a05bc6510015 0x1bc005409f813e 0x2e60b3800a80df 0x29a005c46b0015))) (q (q (w 0x154205fc28902c6 0x30631887590bba 0x2732000c2190001 0xa1405340c392b6) (w 0x2fc01d81e302a6 0xec05c80ae817f 0x7c02f84c48173 0x1cc24080290042)) (q (w 0x4400a80c991fe 0xb343e240cb816e 0x3cc23040d98f86 0xc9c29d844f09c6) (w 0x1dd41c780c101b2 0x3c12981c30a66 0xd8433f86370ee6 0x2dc00a852d052e)))) (q (q (q (w 0x1a041c7825681c3 0x1eb4072c78905d6 0x3843a687ab0f3e 0x32c2968637052e) (w 0x2dc00880150ee6 0x32605b80c88197 0x2f41cc805700f1 0x1d1418a80530e2a)) (q (w 0x2dc00a80c90ee6 0x12341c7820080f3 0x3c03c861f07e2 0x32c064877b0ee6) (w 0x1e600880b7002a 0x1e43d580e50f3d 0x3242968637052e 0x4400a877b0e8a))) (q (q (w 0x1e601a80b70ee6 0x2f4067871906c5 0x1e7c3cb800d098a 0x2dc55480350816) (w 0x36c03a813c801b 0x1fa050c0a10197 0x1fe0508023004e 0x14f425985870aed)) (q (w 0xd425087f7071e 0xbac3cf87ad0a5e 0x54050c7970f56 0x3403f87b30f12) (w 0x3603c80b70022 0x54240801f0051 0x2dc47f8073098a 0xa61f981b4803f))))) (q (q (q (q (w 0x18ea039c4930ee1 0xe406380af007e 0x1dcc0148137017a 0x7c05b812f12be) (w 0xe201fc0350022 0x2f401a80398052 0x257c03a85c7027a 0x1dcc00f812f007e)) (q (w 0x17a00fc011016e 0x24240802111fe 0x8600f8023004e 0xfe05e80cd0071) (w 0x4bc02e895f0cc6 0x1dcc008801f0042 0x7e3bb8035016e 0xc4132831b0b3d))) (q (q (w 0x2e402580a516d2 0x9fc262800f1186 0x3401a88ff1552 0x2b2a010c0b7003e) (w 0x135a020c041017e 0xf43b9405f87b2 0x4405b805f0516 0x5543618524807b)) (q (w 0x17e05b89370872 0x10402f803d0eed 0x5401a8021001e 0x15ea010c00d003e) (w 0xc1401ec0b71552 0x8c07b80b7002a 0x7c0088021006a 0x21c04d87ca8043)))) (q (q (q (w 0x3400f8021013a 0x32407b8304801b 0x14a00fc0b7002a 0x7c24d83eb0a36) (w 0x543b9800d0192 0x3601a80b70022 0x1dd439681b30f05 0xf200fc77b0ee2)) (q (w 0x21a2010c023003a 0xf642d800d0196 0xf407b80210609 0x2dc0088015006a) (w 0xfac3ea400d801a 0x1e0c0b787748043 0x3404b808c807b 0x14e04f80348083))) (q (q (w 0x25202fc00d0076 0x18a03ac0a300c6 0x18e47f84c5038e 0x15c3b582590e89) (w 0xad4018806d0416 0x17ec23c815502ca 0x53400a83c90a5a 0x17c05b806f001e)) (q (w 0x14a02fc035001a 0x17e006805f02a2 0x3401d84c10011 0x14c03cc0270046) (w 0x202029c00d00be 0x104c1ed405f80d2 0x2f4141877480d3 0x1a431e80bb0b42)))))) (q (q (q (q (q (w 0x24dc00480570522 0x257c0088043038e 0x18c3c78075025e 0x17c029800f0982) (w 0x5440a6803b00f2 0x10e00680b700de 0x15c3a2834304bd 0x10c018806d0416)) (q (w 0x2c5429681550bf6 0x13043b980150792 0x54401d807900c6 0xd400680b700de) (w 0xad402a82408087 0x13242ef85cc80a7 0xc4105898504b2 0x137c02b876b00a6))) (q (q (w 0xf2400786750c72 0x54403180150022 0x4ac0f281550f02 0x2405b806f0076) (w 0x6a403c8041076e 0x340378151029a 0x10601a8043016e 0x5447f83c91775)) (q (w 0x2dc037803b0ab2 0xd4006804102da 0x1d14269877a801b 0x68a01dc7790f02) (w 0x15d4266825f05de 0x1dec155815d03d2 0x132020c7790f06 0xd6c16a81810336)))) (q (q (q (w 0x2ab400c849c8087 0x88448040199106 0x53c2cf404d8f52 0x14e053851d02ea) (w 0x1ecc3d383170fa1 0x1e04027878280ab 0x17e4c681da809f 0x4e409b801700f9)) (q (w 0x4e2034c00d00c7 0x11f43d6406780ce 0x1be099878e80db 0x2ba403ac23f0011) (w 0x1c5418183d680f3 0x204405980570f5e 0x3c03c877d0eee 0x2c263407995d2))) (q (q (w 0x2ba403c82ff1222 0x1e61b986248017 0x149412280210bcd 0x5744ae80150632) (w 0x1ddc3bc87450012 0x189c11381c48043 0x4f4028806b0cea 0x10203ec77d01ae)) (q (w 0x1d1402b80150686 0x1a5433a86390efa 0x1f43b9800f0a5a 0x1e40058ae9001a) (w 0x10603b81388017 0xbf2005cae90016 0x3dc02d407781ba 0x1dc02dc773004a))))) (q (q (q (q (w 0x2ba4005801d00ba 0x20c00a808e8017 0x3406f895d0012 0x2c4438a40799552) (w 0x1dcc3bb85e707e6 0x2ba4007801100f2 0x2c554805d0016 0x51409c407d95d2)) (q (w 0x22c3bb407f8efa 0x15c38a86650026 0x2f4097895f00fe 0x1f403fc011026e) (w 0xd3c530805c8103 0x204041c0250596 0x127401d407d80fa 0x44042403b8792))) (q (q (w 0x1ddc3b984ad06ea 0x1f4056877d01a6 0x12f4037407d8016 0x1be005807d01b6) (w 0x9c0048aa915d1 0x2e005806f0046 0x2e005808300fd 0xaac0ae84c90a85)) (q (w 0x8e3a287790796 0x1862013c5d70019 0x1c5412f82ed0002 0x1de41e5815d11ae) (w 0x19d429686390d2a 0x1ddc3a287710eea 0x9c1d480bd01a2 0x2401580150792)))) (q (q (q (w 0x6008800b001a 0x23841e4840f08e5 0x440008009002a 0x10ba000c00b001a) (w 0x14f41c7844d0646 0x1c6c39480c506e2 0xe438887170e3e 0x4bc33c895f0052)) (q (w 0x1d3403687aa8053 0x9c00780290f12 0x1dcc00880150792 0x404c805700f6) (w 0x1c52000c00b001a 0x3a42718781077e 0x20a409786850d9a 0x1ddc0008011001e))) (q (q (w 0xae0868b148053 0x304227847d0f7d 0x94c1c780d9064e 0xa5c09786850eea) (w 0x3c01587770a5a 0x541e480290ee6 0x2c299800d0022 0xab401b40018002)) (q (w 0x92a014c00501ba 0x18a01cc7730e32 0x18e001803914c2 0x4da014c0110051) (w 0x9c097895f007e 0x1dcc00883c90016 0x18c00080150052 0x3400780110052))))))) (q (q (q (q (q (q (w 0x33409e403f8002 0x1eac02c8ac70072 0x44014877308fa 0x541e487ad001e) (w 0x401f87890e9a 0x1b32000c00b001a 0x2843d940299622 0x270c01840398f12)) (q (w 0x18e36b8000807f 0xc40e581d10a89 0x12c46181530092 0x117410585288093) (w 0xa2429682970092 0x3402c8053050a 0x54008800f0792 0x126031800b0002))) (q (q (w 0x245c988e10d99 0x2f406780d50e32 0x4dc097868512be 0x4400780630092) (w 0x16403940498002 0x1a14014404b8792 0x12c5638039025e 0x4f4028801b006e)) (q (w 0x12400280db0266 0x541e48011001e 0xf1a000c00b0002 0x11c0a9802d048e) (w 0xb8c35d82050322 0x2418c804508ee 0xbcc1ee83df01ae 0x1ac4138a55027a)))) (q (q (q (w 0x341e4849d0166 0x12740078020800b 0x35c00a800d0792 0xc4c021401b8002) (w 0xaac3c185e71466 0x1d143bc877b0796 0x14b414b86950eee 0x1441e4849d0b0a)) (q (w 0x7bc2674021827a 0xd6c519834907ee 0xaac3c185e70df6 0x1e043bc877b0796) (w 0xa5c34a87770e8a 0x840d586a30a5a 0x4400d813d00a2 0x3424e800f000a))) (q (q (w 0xf2400580010a66 0x256c4dc4005802a 0xc200dc35d1082 0x151430182070396) (w 0x29041a984e90043 0xa6183894512de 0xa416e82cf0c41 0x9c00d80070152)) (q (w 0x3c51283c9001a 0x54008800b000a 0xd7404240278002 0x1dcc0008011004e) (w 0x12b400d4029800a 0x2c002800f0052 0x15200dc001002a 0x31c38c876b0a12))))) (q (q (q (q (w 0x44013804d0036 0x4bc342895f017a 0x4dc00780050ee6 0x167a002c0010082) (w 0x281c26e82650252 0x257c291401b95a2 0x30a013c719025e 0x1c400780270036)) (q (w 0x2f406f80cf1186 0x5400883c90016 0x609b80050002 0x1dc43ba83570ef5) (w 0x5409786790eee 0x400e802501ee 0x234402e8000800b 0x7402d4005800a))) (q (q (w 0x1f2a000c0050002 0x2a002c00900c2 0xf2409b80170056 0x40098139002a) (w 0x2c44002400b801a 0x4e400b800b120a 0x440398001026e 0x4c09c8051002a)) (q (w 0x1600080830002 0x1ac16582b10f95 0x8fc09b8139002e 0x600080050106) (w 0x2002c4630f01 0x2b44055400b9682 0x420487cf021a 0xdcc00680150792)))) (q (q (q (w 0x1bac3c040138016 0x130c3bc40178f06 0x5c22884c90716 0x1e0c282877b0eea) (w 0x43400887710e5a 0x1dac1b086d30f9e 0x541e483730026 0x45a1800b001a)) (q (w 0x2f402f400b81c6 0x1ec2968011026e 0x11ca005c00b0002 0x1f3c02c80138022) (w 0x4a00dc00d0792 0xfd402784c90066 0xf2438a87730f02 0x6c13183610da6))) (q (q (w 0x2b400488e1001e 0x241400680150016 0x4e03a800b8016 0x25d427580650041) (w 0x172c1b5839b0162 0x6e00384090652 0x13243be819306b5 0x5c3a2803b0ef2)) (q (w 0x1a54007801b0ed6 0x441b0852d0da6 0x35c00c813d00a2 0x289400a83c9001a) (w 0x5e00980010016 0x78417284910045 0x443ba838f0506 0x257c1e4800d0686)))))) (q (q (q (q (w 0x1dcc2968695025e 0x6600b80150002 0x643a280050e29 0x1fca002c0170ee6) (w 0x224048864308ce 0x1e44ae80090126 0x28941e4800d01be 0x89421740098022)) (q (w 0x114405e867903c2 0x1cb44ae812f071e 0x1e0c3b980b50eea 0x13744e640178782) (w 0xf04420895b005e 0x1f94103401986ba 0x5a00dc94d039e 0x5e40e240178032))) (q (q (w 0x17940aa801b0efa 0x2cdc06a843f00a2 0x3400780171636 0x2f6c0088a250792) (w 0x6dc01f40178002 0x17940b486430532 0x2cdc06a843f04da 0x5c00980071636)) (q (w 0x5400580050012 0xc0344005801a 0x14020800500ce 0x4dc06683728007) (w 0xac239400580ae 0xf240688011016a 0x15c09b80cd002a 0x140068b110272)))) (q (q (q (w 0x4dc06680750006 0x1e9a001c00300ae 0x163a5871b08c6 0x2003c05d0005) (w 0xf4396400994da 0x7407b801e8017 0x263c0c3400d804a 0x32002c773000a)) (q (w 0x360018015001e 0x12005c00b0ee5 0xc00e80f71682 0x1a000c0090002) (w 0x600680011552 0x4bc33c80770015 0x7401280f700ba 0x6000800d0006))) (w 0x3400088fd00b9 0x350006 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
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
  intro h32 h40 h55 h59 h61 h79 h80 h95 h96 h111 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2526919 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1218,Z2250,Z3339⟩,⟨(R u40 Z357 40),(R Z1420 u32 32),(R u63 Z2390 63),Z3759⟩,⟨Z638,Z1792,Z2733,Z3909⟩,⟨(R u18 Z983 18),(R u40 Z2028 40),(R Z3016 u114 114),(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z130 65),Z1262,Z2271,Z3538⟩,⟨(R u65 Z437 65),(R Z1470 u61 61),Z2499,Z3801⟩,⟨Z681,Z1852,Z2781,Z3935⟩,⟨Z1038,Z2106,(R (R Z3120 u123 123) u128 128),Z4127⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1319 82),(R u125 Z2321 125),Z3591⟩,⟨Z522,Z1519,(R (R Z2641 u119 119) u123 123),Z3837⟩,⟨Z790,(R Z1901 u97 97),(R (R Z2907 u119 119) u128 128),(R (R Z4019 u32 32) u96 96)⟩,⟨(R u18 Z1094 18),(R u98 Z2160 98),Z3195,Z4158⟩⟩,⟨⟨(R u79 Z328 79),Z1369,Z2358,Z3684⟩,⟨Z558,(R u98 Z1739 98),Z2680,Z3874⟩,⟨Z937,Z1997,Z2966,Z4055⟩,⟨Z1161,(R (R Z2217 u111 111) u123 123),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z1161⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1234 u96 96),Z2255,Z3469⟩,⟨(R u40 Z373 40),Z1429,Z2435,Z3765⟩,⟨(R u79 Z647 79),Z1799,(R u125 Z2746 125),Z3915⟩,⟨(R u82 Z1000 82),Z2067,Z3086,Z4105⟩⟩,⟨⟨(R Z191 u66 66),Z1273,Z2283,Z3546⟩,⟨(R u65 Z446 65),Z1481,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3808⟩,⟨(R Z718 u80 80),Z1867,Z2794,Z3939⟩,⟨Z1052,(R Z2115 u97 97),(R u127 (R u125 Z3151 125) 127),Z4132⟩⟩,⟨⟨Z277,(R u82 Z1329 82),Z2330,Z3603⟩,⟨Z541,Z1534,Z2647,Z3845⟩,⟨(R u18 Z890 18),(R u40 (R u34 Z1906 34) 40),Z2912,Z4039⟩,⟨(R u82 Z1109 82),Z2170,(R Z3200 u61 61),Z4163⟩⟩,⟨⟨(R u79 Z334 79),(R Z1388 u95 95),Z2368,Z3718⟩,⟨Z584,Z1754,Z2691,Z3882⟩,⟨Z952,(R (R (R Z2009 u104 104) u111 111) u119 119),Z2977,Z4061⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),(R u63 Z3269 63),(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1242,Z2259,Z3488⟩,⟨(R Z402 u104 104),(R Z1441 u96 96),(R u40 Z2450 40),Z3784⟩,⟨(R u79 Z657 79),(R u40 (R u34 Z1811 34) 40),Z2756,Z3923⟩,⟨(R u82 Z1010 82),Z2077,(R Z3094 u59 59),Z4111⟩⟩,⟨⟨(R u1 Z211 1),(R Z1286 u81 81),(R Z2299 u61 61),Z3574⟩,⟨(R u65 Z452 65),(R u125 Z1493 125),Z2610,Z3816⟩,⟨(R Z723 u80 80),Z1881,(R Z2805 u114 114),Z3951⟩,⟨Z1064,(R u34 Z2125 34),(R u127 (R u125 Z3161 125) 127),Z4138⟩⟩,⟨⟨Z300,Z1341,Z2339,Z3635⟩,⟨(R u79 Z545 79),(R u63 Z1566 63),Z2656,Z3854⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),(R (R Z2933 u59 59) u61 61),Z4045⟩,⟨(R u82 Z1120 82),(R Z2191 u59 59),(R u125 Z3211 125),Z4167⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z1393 u95 95) u123 123),Z2374,Z3733⟩,⟨(R Z614 u80 80),(R Z1769 u33 33),Z2700,Z3886⟩,⟨Z963,(R u40 Z2016 40),(R Z2991 u50 50),(R (R Z4067 u32 32) u96 96)⟩,⟨Z1186,Z2229,Z3318,Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1251,Z2266,Z3495⟩,⟨Z406,(R Z1446 u96 96),(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z3791⟩,⟨Z669,(R u98 Z1829 98),Z2767,Z3929⟩,⟨Z1025,Z2091,Z3113,Z4120⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1299 18),(R u125 Z2308 125),Z3579⟩,⟨(R Z510 u66 66),Z1507,(R (R Z2620 u55 55) u59 59),Z3829⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1892,(R u40 Z2878 40),Z3957⟩,⟨(R Z1074 u81 81),(R u98 Z2148 98),(R u127 (R u125 Z3165 125) 127),Z4154⟩⟩,⟨⟨Z307,(R Z1363 u59 59),Z2348,Z3642⟩,⟨Z554,(R u34 Z1720 34),(R Z2671 u50 50),Z3863⟩,⟨Z926,(R u98 Z1950 98),(R u125 Z2944 125),Z4049⟩,⟨(R Z1154 u55 55),Z2198,(R Z3229 u128 128),(R Z1154 u55 55)⟩⟩,⟨⟨Z345,Z1402,Z2379,Z3739⟩,⟨Z624,Z1781,(R (R Z2722 u55 55) u61 61),Z3902⟩,⟨(R Z969 u81 81),(R u40 Z2021 40),Z3004,(R (R Z4073 u32 32) u96 96)⟩,⟨Z1211,Z2236,Z3331,Z1211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1224,Z2252,Z3341⟩,⟨Z361,Z1423,(R u63 Z2394 63),Z3760⟩,⟨(R Z640 u15 15),(R Z1794 u97 97),(R u125 Z2735 125),Z3912⟩,⟨(R u18 Z985 18),(R u40 Z2031 40),(R Z3017 u114 114),(R (R Z4078 u32 32) u96 96)⟩⟩,⟨⟨Z158,Z1264,Z2273,Z3539⟩,⟨(R u65 Z440 65),(R Z1471 u61 61),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3803⟩,⟨Z687,Z1854,Z2782,Z3936⟩,⟨Z1039,(R Z2111 u97 97),(R Z3121 u123 123),Z4128⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1323 82),(R u125 Z2322 125),Z3594⟩,⟨Z528,Z1520,(R (R Z2642 u119 119) u123 123),Z3839⟩,⟨Z792,(R Z1903 u97 97),(R (R Z2908 u104 104) u119 119),Z4034⟩,⟨Z1100,(R u98 Z2161 98),Z3196,Z4160⟩⟩,⟨⟨Z329,Z1370,Z2359,Z3686⟩,⟨Z562,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2681,Z3875⟩,⟨Z948,(R (R (R Z2005 u104 104) u111 111) u119 119),Z2968,Z4056⟩,⟨Z1167,(R Z2218 u111 111),(R u63 Z3265 63),Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1235,Z2256,Z3470⟩,⟨Z374,Z1430,(R u40 Z2446 40),Z3771⟩,⟨(R u79 Z648 79),(R u40 (R u34 Z1800 34) 40),(R Z2749 u119 119),Z3916⟩,⟨(R u82 Z1007 82),Z2070,Z3087,Z4108⟩⟩,⟨⟨Z194,Z1274,Z2285,Z3553⟩,⟨(R u65 Z447 65),(R u125 Z1482 125),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3809⟩,⟨(R Z719 u80 80),Z1868,Z2795,Z3945⟩,⟨Z1053,(R Z2116 u97 97),(R u127 (R u125 Z3152 125) 127),Z4135⟩⟩,⟨⟨Z281,(R u82 Z1331 82),Z2331,Z3613⟩,⟨Z542,Z1536,Z2652,Z3847⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1911 34),Z2921,Z4040⟩,⟨(R u82 Z1113 82),Z2171,(R Z3201 u61 61),Z4164⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1389 u95 95) u123 123),Z2369,Z3719⟩,⟨Z611,Z1763,(R Z2696 u114 114),Z3883⟩,⟨Z960,(R (R Z2010 u111 111) u119 119),Z2978,Z4062⟩,⟨(R (R Z1181 u95 95) u119 119),Z2223,(R u63 Z3270 63),(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1245,Z2261,Z3489⟩,⟨(R (R Z403 u80 80) u104 104),(R Z1442 u96 96),Z2458,Z3786⟩,⟨(R u79 Z658 79),(R u34 Z1813 34),Z2757,Z3924⟩,⟨(R u82 Z1011 82),Z2080,(R Z3096 u59 59),Z4112⟩⟩,⟨⟨(R u1 Z212 1),Z1288,(R Z2300 u61 61),Z3575⟩,⟨Z455,(R Z1494 u95 95),(R (R Z2615 u55 55) u59 59),Z3817⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1882,Z2859,Z3952⟩,⟨Z1065,(R u34 Z2131 34),(R u127 (R u125 Z3162 125) 127),Z4139⟩⟩,⟨⟨Z303,Z1342,Z2341,Z3637⟩,⟨Z548,(R u63 Z1568 63),Z2664,Z3858⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1937 98),(R (R Z2934 u59 59) u61 61),Z4046⟩,⟨Z1129,(R Z2193 u59 59),(R u125 Z3212 125),Z1129⟩⟩,⟨⟨Z342,Z1394,Z2375,Z3735⟩,⟨(R Z616 u80 80),Z1777,Z2706,Z3895⟩,⟨(R Z964 u81 81),(R u40 Z2018 40),Z2992,(R (R Z4068 u32 32) u96 96)⟩,⟨Z1189,Z2230,Z3325,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1254,Z2267,Z3496⟩,⟨(R u1 Z421 1),Z1447,(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z3794⟩,⟨Z671,(R u98 Z1839 98),Z2768,Z3930⟩,⟨Z1027,Z2094,Z3117,Z4122⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1303 18),Z2309,Z3582⟩,⟨(R Z511 u66 66),Z1508,Z2623,Z3830⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1893,(R Z2881 u55 55),Z3959⟩,⟨Z1076,(R u98 Z2151 98),(R u127 (R u125 Z3166 125) 127),Z4155⟩⟩,⟨⟨Z310,(R Z1364 u59 59),Z2354,Z3661⟩,⟨(R u79 Z555 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2673 u50 50),Z3866⟩,⟨Z934,(R Z1955 u104 104),(R u125 Z2957 125),(R (R Z4050 u32 32) u96 96)⟩,⟨(R Z1155 u55 55),Z2200,(R u63 Z3235 63),(R Z1155 u55 55)⟩⟩,⟨⟨(R u79 Z346 79),Z1403,Z2380,Z3745⟩,⟨Z626,Z1789,(R (R Z2724 u55 55) u61 61),(R (R Z3903 u32 32) u96 96)⟩,⟨(R u18 Z972 18),(R u40 Z2025 40),Z3007,(R (R Z4074 u32 32) u96 96)⟩,⟨Z1212,Z2240,Z3333,Z1212⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1227,Z2253,Z3392⟩,⟨(R u40 Z362 40),Z1424,(R u63 Z2396 63),Z3762⟩,⟨(R u79 Z645 79),(R Z1795 u97 97),Z2736,Z3913⟩,⟨(R u82 Z997 82),Z2064,Z3071,Z4103⟩⟩,⟨⟨Z172,Z1265,Z2275,Z3540⟩,⟨(R u65 Z441 65),(R Z1473 u61 61),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3805⟩,⟨Z691,Z1860,Z2783,Z3937⟩,⟨Z1043,(R Z2112 u97 97),(R (R Z3122 u123 123) u128 128),Z4129⟩⟩,⟨⟨Z244,(R u82 Z1325 82),(R Z2324 u111 111),Z3595⟩,⟨Z532,(R Z1526 u32 32),(R (R Z2645 u119 119) u123 123),Z3840⟩,⟨Z795,(R Z1904 u97 97),(R (R (R Z2909 u104 104) u119 119) u128 128),(R (R Z4035 u32 32) u96 96)⟩,⟨(R u82 Z1103 82),(R u98 Z2163 98),(R Z3198 u61 61),Z4161⟩⟩,⟨⟨Z330,Z1375,Z2365,Z3697⟩,⟨Z565,Z1746,Z2682,Z3880⟩,⟨Z950,(R (R Z2006 u104 104) u111 111),Z2969,Z4059⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),(R u63 Z3266 63),(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1236,Z2257,Z3471⟩,⟨Z382,Z1436,Z2448,Z3773⟩,⟨Z652,(R u34 Z1802 34),Z2753,Z3917⟩,⟨(R u82 Z1008 82),Z2074,(R Z3092 u59 59),Z4109⟩⟩,⟨⟨(R u1 Z205 1),Z1277,Z2294,Z3561⟩,⟨(R u65 Z449 65),(R u125 Z1483 125),Z2594,Z3810⟩,⟨(R Z721 u80 80),(R Z1875 u33 33),(R Z2801 u114 114),(R (R Z3946 u32 32) u96 96)⟩,⟨Z1057,Z2117,(R u127 (R u125 Z3153 125) 127),Z4136⟩⟩,⟨⟨Z282,(R u82 Z1332 82),Z2332,Z3620⟩,⟨(R u79 Z543 79),Z1545,Z2654,Z3848⟩,⟨(R u82 Z906 82),(R u40 (R u34 Z1916 34) 40),Z2922,Z4041⟩,⟨(R u82 Z1114 82),Z2177,(R u125 Z3208 125),Z4165⟩⟩,⟨⟨Z336,(R (R Z1390 u95 95) u123 123),Z2370,Z3721⟩,⟨(R Z612 u80 80),Z1765,(R Z2697 u114 114),Z3884⟩,⟨Z961,(R u40 Z2013 40),(R Z2989 u50 50),Z4063⟩,⟨Z1182,Z2224,(R u63 Z3272 63),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1247,Z2262,Z3491⟩,⟨(R (R Z404 u80 80) u104 104),(R Z1443 u96 96),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3787⟩,⟨(R u79 Z659 79),(R u98 Z1827 98),Z2761,(R (R Z3925 u32 32) u96 96)⟩,⟨(R u82 Z1012 82),Z2083,Z3111,Z4113⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1293 18),(R Z2302 u61 61),Z3577⟩,⟨Z497,Z1500,(R (R Z2616 u55 55) u59 59),Z3823⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1886,(R u40 Z2871 40),Z3955⟩,⟨(R Z1071 u81 81),(R u34 Z2134 34),(R u127 (R u125 Z3163 125) 127),Z4140⟩⟩,⟨⟨Z304,Z1344,Z2343,Z3639⟩,⟨(R u79 Z550 79),(R u63 Z1571 63),Z2665,Z3860⟩,⟨Z917,(R u98 Z1938 98),(R (R Z2935 u59 59) u61 61),Z4047⟩,⟨(R Z1151 u55 55),(R Z2195 u59 59),Z3220,(R Z1151 u55 55)⟩⟩,⟨⟨(R u79 Z343 79),Z1397,Z2376,Z3737⟩,⟨(R Z617 u80 80),Z1778,Z2710,Z3896⟩,⟨(R Z966 u81 81),(R u40 Z2019 40),Z2995,(R (R Z4069 u32 32) u96 96)⟩,⟨Z1192,Z2233,Z3327,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1256 u17 17),Z2268,Z3531⟩,⟨(R u1 Z424 1),Z1464,(R (R (R Z2487 u80 80) u104 104) u128 128),Z3799⟩,⟨Z674,(R u98 Z1840 98),(R Z2776 u50 50),Z3931⟩,⟨Z1032,Z2102,(R (R Z3118 u123 123) u128 128),Z4123⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1306 18),(R u125 Z2310 125),Z3585⟩,⟨Z512,Z1509,Z2630,Z3833⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1894,Z2898,Z3960⟩,⟨(R u18 Z1087 18),(R u98 Z2154 98),(R u125 Z3175 125),Z4156⟩⟩,⟨⟨Z316,(R Z1366 u59 59),Z2356,Z3682⟩,⟨(R u79 Z556 79),(R u98 Z1735 98),Z2678,Z3868⟩,⟨Z935,Z1958,(R Z2962 u123 123),Z4053⟩,⟨Z1156,Z2205,(R u63 Z3236 63),Z1156⟩⟩,⟨⟨Z349,Z1404,(R u63 Z2385 63),Z3756⟩,⟨Z628,Z1790,(R (R Z2726 u55 55) u61 61),Z3906⟩,⟨(R u18 Z974 18),(R u40 Z2026 40),(R Z3012 u114 114),(R (R Z4075 u32 32) u96 96)⟩,⟨Z1214,Z2241,Z3335,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1229 u96 96),Z2254,Z3441⟩,⟨(R u40 Z363 40),Z1428,(R u63 Z2399 63),Z3763⟩,⟨(R u79 Z646 79),(R Z1796 u97 97),(R u125 Z2744 125),Z3914⟩,⟨(R u82 Z998 82),Z2065,Z3085,Z4104⟩⟩,⟨⟨(R Z190 u66 66),Z1267,Z2276,Z3543⟩,⟨(R u65 Z443 65),(R u125 Z1480 125),Z2525,Z3806⟩,⟨Z704,Z1866,Z2793,Z3938⟩,⟨Z1051,(R Z2114 u97 97),(R Z3123 u128 128),Z4131⟩⟩,⟨⟨Z276,(R u82 Z1328 82),Z2329,Z3596⟩,⟨(R u79 Z539 79),Z1532,(R (R Z2646 u119 119) u123 123),Z3842⟩,⟨(R (R Z798 u15 15) u32 32),Z1905,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4038⟩,⟨(R u82 Z1107 82),Z2166,(R Z3199 u61 61),Z4162⟩⟩,⟨⟨(R u79 Z331 79),Z1381,Z2367,Z3716⟩,⟨Z575,Z1752,Z2690,Z3881⟩,⟨Z951,(R (R (R Z2008 u104 104) u111 111) u119 119),Z2972,Z4060⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2221 u111 111) u123 123),(R u63 Z3267 63),(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1239,Z2258,Z3473⟩,⟨(R (R Z401 u80 80) u104 104),Z1440,(R u40 Z2449 40),Z3774⟩,⟨(R u79 Z656 79),(R u40 (R u34 Z1810 34) 40),Z2755,Z3918⟩,⟨(R u82 Z1009 82),Z2076,(R Z3093 u59 59),Z4110⟩⟩,⟨⟨(R u1 Z207 1),(R Z1285 u81 81),(R Z2297 u61 61),Z3572⟩,⟨(R u65 Z450 65),(R u125 Z1491 125),Z2598,Z3813⟩,⟨Z722,Z1880,(R Z2804 u114 114),Z3949⟩,⟨Z1063,(R u34 Z2122 34),(R u127 (R u125 Z3154 125) 127),Z4137⟩⟩,⟨⟨Z289,Z1337,Z2333,Z3632⟩,⟨(R u79 Z544 79),Z1546,Z2655,Z3849⟩,⟨(R u82 Z907 82),(R u40 (R u34 Z1917 34) 40),Z2932,Z4044⟩,⟨(R u82 Z1115 82),Z2183,(R u125 Z3209 125),Z4166⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z1392 u95 95) u123 123),Z2371,Z3722⟩,⟨(R Z613 u80 80),Z1766,(R Z2699 u114 114),Z3885⟩,⟨Z962,(R u40 Z2015 40),(R Z2990 u50 50),Z4064⟩,⟨Z1185,Z2228,Z3317,Z1185⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1248,Z2265,Z3493⟩,⟨(R (R Z405 u80 80) u104 104),(R Z1445 u96 96),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3789⟩,⟨(R u79 Z660 79),(R u98 Z1828 98),Z2762,Z3928⟩,⟨Z1023,(R Z2088 u33 33),Z3112,Z4115⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1297 18),Z2307,Z3578⟩,⟨(R Z509 u66 66),Z1506,(R (R Z2619 u55 55) u59 59),Z3826⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1887,Z2872,Z3956⟩,⟨(R Z1072 u81 81),(R u98 Z2145 98),(R u127 (R u125 Z3164 125) 127),Z4153⟩⟩,⟨⟨Z306,Z1355,Z2345,Z3641⟩,⟨(R u79 Z551 79),(R u34 Z1719 34),(R Z2670 u50 50),Z3861⟩,⟨Z922,(R u98 Z1948 98),(R (R Z2938 u59 59) u61 61),Z4048⟩,⟨(R Z1153 u55 55),(R Z2196 u59 59),Z3222,(R Z1153 u55 55)⟩⟩,⟨⟨(R u79 Z344 79),Z1398,Z2378,Z3738⟩,⟨Z618,Z1780,(R (R Z2721 u55 55) u61 61),Z3901⟩,⟨(R Z967 u81 81),(R u40 Z2020 40),Z3003,(R (R Z4070 u32 32) u96 96)⟩,⟨(R Z1204 u32 32),Z2235,Z3328,(R Z1204 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1259 u17 17),Z2269,Z3536⟩,⟨(R u65 Z434 65),(R Z1469 u61 61),Z2488,Z3800⟩,⟨Z675,(R u98 Z1841 98),(R Z2779 u50 50),Z3934⟩,⟨Z1037,Z2103,(R (R Z3119 u123 123) u128 128),Z4124⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1316 82),Z2320,Z3589⟩,⟨Z515,Z1510,Z2636,Z3835⟩,⟨Z788,(R Z1900 u97 97),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4017⟩,⟨(R u18 Z1089 18),(R u98 Z2157 98),Z3177,Z4157⟩⟩,⟨⟨Z319,(R Z1367 u59 59),Z2357,Z3683⟩,⟨(R u79 Z557 79),(R u98 Z1736 98),Z2679,Z3873⟩,⟨Z936,(R Z1984 u55 55),Z2965,Z4054⟩,⟨Z1158,Z2211,(R u63 Z3246 63),Z1158⟩⟩,⟨⟨Z353,(R Z1415 u32 32),(R u63 Z2388 63),Z3758⟩,⟨Z637,Z1791,(R u125 Z2731 125),Z3908⟩,⟨(R u18 Z981 18),(R u40 Z2027 40),(R Z3015 u114 114),(R (R Z4076 u32 32) u96 96)⟩,⟨Z1215,Z2242,Z3337,Z1215⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
