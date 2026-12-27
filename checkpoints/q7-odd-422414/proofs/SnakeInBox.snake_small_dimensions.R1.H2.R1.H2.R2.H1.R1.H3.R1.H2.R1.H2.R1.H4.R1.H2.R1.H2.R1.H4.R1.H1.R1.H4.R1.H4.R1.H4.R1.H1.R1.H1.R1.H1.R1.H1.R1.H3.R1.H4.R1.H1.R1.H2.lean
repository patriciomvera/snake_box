import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2574498 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 97318524477583) (lf 139103322218653) (lf 3424633)) (node (lf 783705509597364358) (lf 16980074653) (lf 68727060930605) (lf 1966192)) (node (lf 119309428007063) (lf 15906480269) (lf 1711438235534524508) (lf 119309428007063)) (node (lf 53328528793617) (lf 188021991850006) (lf 3522875) (lf 53328528793617))) (node (node (lf 11208417415) (lf 16174686383) (lf 15101264080) (lf 3506559)) (node (lf 936845489248239752) (lf 14228750536) (lf 13577380161131920359472) (lf 128657893703776)) (node (lf 50029859659795) (lf 6510223377) (lf 3260675) (lf 50029859659795)) (node (lf 127005338427527) (lf 136904298930377) (lf 3457359) (lf 127005338427527))) (node (node (lf 2885902347) (lf 1482805) (lf 1044962122311188646) (lf 123155503644696)) (node (lf 12013756563) (lf 15638077641) (lf 16309182643) (lf 12013756563)) (node (lf 120409073868947) (lf 1080987069898653840) (lf 3375385) (lf 120409073868947)) (node (lf 1400875) (lf 120410684874907) (lf 3318163) (lf 1400875))) (node (node (lf 1171471) (lf 16711622825) (lf 1925227) (lf 1294366)) (node (lf 10256524826167014998022) (lf 128656552321162) (lf 2040051) (lf 10256524826167014998022)) (node (lf 10551681742394114621454) (lf 7852499029) (lf 3260709) (lf 10551681742394114621454)) (node (lf 3288703019) (lf 68725987057741) (lf 3391851) (lf 3288703019)))) (node (node (node (lf 9799024774) (lf 96768768655502) (lf 9298167940976811344028) (lf 3219847)) (node (lf 82209907429036952849072140) (lf 2072749) (lf 132507057873069) (lf 119859250413626)) (node (lf 972861642219094152) (lf 5033746447) (lf 16980484317) (lf 972861642219094152)) (node (lf 53328528744465) (lf 6510288969) (lf 3227973) (lf 53328528744465))) (node (node (lf 40133852274697) (lf 11879653521) (lf 194621209395299) (lf 86871082516496)) (node (lf 3422740499) (lf 6912811079) (lf 132506990543024) (lf 128658296356966)) (node (lf 50031738707979) (lf 62127843385361) (lf 3449251) (lf 50031738707979)) (node (lf 7046897705) (lf 1117015867454554312) (lf 3359063) (lf 7046897705))) (node (node (lf 10403045515) (lf 1482931) (lf 66527500755017) (lf 138548666662936)) (node (lf 15944596496403) (lf 15638012041) (lf 68727597867123) (lf 15944596496403)) (node (lf 1286173) (lf 7718215763) (lf 3375389) (lf 1286173)) (node (lf 10994520702001000833034) (lf 120960977551514) (lf 3473761) (lf 10994520702001000833034))) (node (node (lf 2080514063) (lf 1414164371814629418) (lf 1630361895557480490) (lf 126454441230366)) (node (lf 86871620378758) (lf 7315497035) (lf 2039929) (lf 86871620378758)) (node (lf 10551816850382935736334) (lf 14832836821) (lf 3359023) (lf 10551816850382935736334)) (node (lf 1417387) (lf 68725718491165) (lf 3285391) (lf 1417387)))) (node (node (node (lf 4764917767) (lf 62125695672337) (lf 1843297) (lf 3441021)) (node (lf 114908697059465) (lf 4228341791) (lf 1135037413930401964) (lf 138550948364346)) (node (lf 972878684850651272) (lf 183623408467982) (lf 8658067577) (lf 972878684850651272)) (node (lf 1482921) (lf 8120901657) (lf 3375433) (lf 1482921))) (node (node (lf 110512261243017) (lf 1466419) (lf 16242262243) (lf 128652524994576)) (node (lf 5570453523) (lf 13423403142) (lf 64329148424243) (lf 138554169589866)) (node (lf 120407194837147) (lf 132505178579089) (lf 3383707) (lf 120407194837147)) (node (lf 11342766217) (lf 1794139) (lf 3490135) (lf 11342766217))) (node (node (lf 13624369291) (lf 1515577) (lf 13282160193960348811304) (lf 119857237147676)) (node (lf 954862087250813074) (lf 7181279307) (lf 68727597867093) (lf 954862087250813074)) (node (lf 10478164982626875817996) (lf 12470512453668838203410) (lf 3440927) (lf 10478164982626875817996)) (node (lf 102816082649227) (lf 68725987057755) (lf 3162467) (lf 102816082649227))) (node (node (lf 3154370575) (lf 12550824107) (lf 129758144512202) (lf 136350046027806)) (node (lf 31338296188951) (lf 14832738507) (lf 13872528070709319761976) (lf 31338296188951)) (node (lf 10671571086) (lf 14832803989) (lf 3162419) (lf 10671571086)) (node (lf 1417357) (lf 139103322218715) (lf 3482023) (lf 1417357)))) (node (node (node (lf 11208302727) (lf 11879702697) (lf 12987084341976047943712) (lf 3383707)) (node (lf 936828446616682632) (lf 178126521466952) (lf 62129722695729) (lf 131956025983066)) (node (lf 50029725442067) (lf 6510223433) (lf 8658034785) (lf 50029725442067)) (node (lf 56628003282983) (lf 66526426767385) (lf 3375437) (lf 56628003282983))) (node (node (lf 5033271307) (lf 1378164161628233746) (lf 1612345848116068390) (lf 85772107743256)) (node (lf 14161191059) (lf 5973352521) (lf 1666395090623021106) (lf 14161191059)) (node (lf 120407194820755) (lf 132506252353681) (lf 3522833) (lf 120407194820755)) (node (lf 15637815465) (lf 1558296054712647706) (lf 3473755) (lf 15637815465))) (node (node (lf 42333143965709) (lf 1405189058262892584) (lf 136905372803241) (lf 131951865233436)) (node (lf 2080579607) (lf 12175328519691929477130) (lf 1135043461982863540) (lf 2080579607)) (node (lf 14832345229) (lf 1744981) (lf 3178785) (lf 14832345229)) (node (lf 837765199746654346) (lf 51133398229021) (lf 3424615) (lf 837765199746654346))) (node (node (lf 96217938927759) (lf 1532077) (lf 1941613) (lf 1785946)) (node (lf 84628054252200188107210760) (lf 15906513101) (lf 136905641238745) (lf 84628054252200188107210760)) (node (lf 18144022470673) (lf 5570617367) (lf 3359035) (lf 18144022470673)) (node (lf 11142112670088899674126) (lf 139103322218709) (lf 3309941) (lf 11142112670088899674126))))) (node (node (node (node (lf 1138823) (lf 792729753094504590) (lf 139103053717661) (lf 3449251)) (node (lf 783713206178758790) (lf 1482909) (lf 13429734148749316948012) (lf 1982578)) (node (lf 119309428007061) (lf 8707854109071898132620) (lf 1711438235534458972) (lf 119309428007061)) (node (lf 18143888220177) (lf 1777753) (lf 3350935) (lf 18143888220177))) (node (node (lf 1122313) (lf 132503030849681) (lf 1859683) (lf 3539327)) (node (lf 1204243) (lf 1630279) (lf 132506789224625) (lf 131956428636256)) (node (lf 32437673615371) (lf 7583965201) (lf 3293443) (lf 32437673615371)) (node (lf 126455112851590) (lf 123709622395033) (lf 3490127) (lf 126455112851590))) (node (node (lf 5033385995) (lf 7852171315) (lf 1908841) (lf 126454038577176)) (node (lf 14161240211) (lf 14027399305) (lf 133605898215603) (lf 14161240211)) (node (lf 120409073868939) (lf 1080987069898621072) (lf 3408153) (lf 120409073868939)) (node (lf 58827831877675) (lf 120960977617098) (lf 3375457) (lf 58827831877675))) (node (node (lf 1140973579) (lf 16711622809) (lf 59930564976683) (lf 102265185058846)) (node (lf 87421443301523) (lf 1679437) (lf 2040039) (lf 87421443301523)) (node (lf 10551816850933027127318) (lf 14564368595) (lf 3309861) (lf 10551816850933027127318)) (node (lf 7315234859) (lf 53332555702301) (lf 3457387) (lf 7315234859)))) (node (node (node (lf 1105927) (lf 96218677297294) (lf 9298167940976811278492) (lf 3375485)) (node (lf 82209907429036952849072136) (lf 2072733) (lf 139104127639757) (lf 126456320278586)) (node (lf 972878684850667668) (lf 183623811153990) (lf 139104597410012) (lf 972878684850667668)) (node (lf 10625756950164884619280) (lf 8120967257) (lf 3260741) (lf 10625756950164884619280))) (node (node (lf 84122371432583) (lf 16174686377) (lf 133606435250403) (lf 1179664)) (node (lf 5570224147) (lf 843847) (lf 132506722107568) (lf 136354877866086)) (node (lf 87421711769747) (lf 62128917192721) (lf 3482023) (lf 87421711769747)) (node (lf 7046766601) (lf 1117015867454554264) (lf 3408215) (lf 7046766601))) (node (node (lf 11476787339) (lf 1515701) (lf 66528037642313) (lf 86871887822876)) (node (lf 46731190542357) (lf 8560262142083443769480) (lf 66528306159701) (lf 46731190542357)) (node (lf 51129237069845) (lf 7718264915) (lf 3391773) (lf 51129237069845)) (node (lf 102816082665643) (lf 120410617757850) (lf 3490145) (lf 102816082665643))) (node (node (lf 3154255887) (lf 1414164371814629402) (lf 130307900334251) (lf 128653464518686)) (node (lf 86871553228934) (lf 6241787981) (lf 66528306077753) (lf 86871553228934)) (node (lf 87421577519247) (lf 16443449557) (lf 3457327) (lf 87421577519247)) (node (lf 15906218155) (lf 105181121517887267174711324) (lf 3375473) (lf 15906218155)))) (node (node (node (lf 4765048839) (lf 11879702701) (lf 12987084341976316444752) (lf 3473789)) (node (lf 114910844559503) (lf 4228243487) (lf 1135039063399170220) (lf 123159932829786)) (node (lf 1269787) (lf 1712209) (lf 8658067569) (lf 1269787)) (node (lf 1482925) (lf 66526963769429) (lf 3490121) (lf 1482925))) (node (node (lf 900812294115631238) (lf 63225878454323) (lf 1892455) (lf 131951059927056)) (node (lf 10134659219) (lf 1646665) (lf 1666395641519816786) (lf 136355548954736)) (node (lf 120407060603019) (lf 132506252353737) (lf 3375377) (lf 120407060603019)) (node (lf 15637749927) (lf 51133398278219) (lf 3539287) (lf 15637749927))) (node (node (lf 13624500363) (lf 66524279119897) (lf 13282196226605859799080) (lf 123155772080156)) (node (lf 954862087519248530) (lf 7181393995) (lf 68727597867061) (lf 954862087519248530)) (node (lf 10537361557) (lf 133605361361107) (lf 3473695) (lf 10537361557)) (node (lf 129205167055019) (lf 53332555816989) (lf 3309923) (lf 129205167055019))) (node (node (lf 87420906365067) (lf 12550758555) (lf 129758144512170) (lf 138549069316126)) (node (lf 31337759301641) (lf 15906480331) (lf 16712114393) (lf 31337759301641)) (node (lf 10671538318) (lf 16443416725) (lf 3277107) (lf 10671538318)) (node (lf 1941677) (lf 123709890977949) (lf 3506545) (lf 1941677)))) (node (node (node (lf 10134610055) (lf 97318524493969) (lf 123709823844560) (lf 3408255)) (node (lf 7674638247921714299016) (lf 1679561) (lf 13577380161132188991568) (lf 136354072559706)) (node (lf 32437539397643) (lf 7583965257) (lf 8657969249) (lf 32437539397643)) (node (lf 56628003266567) (lf 136904298930389) (lf 3359055) (lf 56628003266567))) (node (node (lf 1812062219) (lf 133603213598867) (lf 1612345298024710182) (lf 86871619387416)) (node (lf 10403111059) (lf 7047094345) (lf 16443662547) (lf 10403111059)) (node (lf 102815008776331) (lf 1080987069898653896) (lf 3178773) (lf 102815008776331)) (node (lf 12416524425) (lf 1558296054712582170) (lf 3490139) (lf 12416524425))) (node (node (lf 112711552868493) (lf 12416622745) (lf 132506789159081) (lf 136349911810076)) (node (lf 1677910023) (lf 129207314784459) (lf 1117027414004367540) (lf 1677910023)) (node (lf 990878240020267148) (lf 5973385299) (lf 3326241) (lf 990878240020267148)) (node (lf 1053937981860438154) (lf 68725718605853) (lf 3457383) (lf 1053937981860438154))) (node (node (lf 96217938911371) (lf 1532061) (lf 68727060930667) (lf 1835104)) (node (lf 84122774184073) (lf 14027432077) (lf 1121530463204868280) (lf 84122774184073)) (node (lf 53328528793629) (lf 188022394601542) (lf 3391803) (lf 53328528793629)) (node (lf 11142112670088899641358) (lf 123709890928797) (lf 3252619) (lf 11142112670088899641358))))) (node (node (node (node (lf 1204359) (lf 96768768688294) (lf 139103053652125) (lf 3539321)) (node (lf 1187857) (lf 2072757) (lf 139104396091627) (lf 2031736)) (node (lf 119309428007049) (lf 5436432399) (lf 16980549869) (lf 119309428007049)) (node (lf 53328528777241) (lf 6510288981) (lf 3547567) (lf 53328528777241))) (node (node (lf 13745036271623) (lf 11879686289) (lf 63229100089443) (lf 83572547584016)) (node (lf 5570207763) (lf 598087) (lf 132506990739664) (lf 136354475212896)) (node (lf 50029859659787) (lf 62128917192781) (lf 3326211) (lf 50029859659787)) (node (lf 1384489) (lf 136904298930329) (lf 3162451) (lf 1384489))) (node (node (lf 9597722763) (lf 7852204085) (lf 66528037642343) (lf 131951596797976)) (node (lf 14161436819) (lf 15638143177) (lf 1099011914909499570) (lf 14161436819)) (node (lf 8043492070650799079562) (lf 1728595) (lf 3473689) (lf 8043492070650799079562)) (node (lf 58827831894059) (lf 990912328639266970) (lf 3408225) (lf 58827831894059))) (node (node (lf 1140973575) (lf 1116994424494424216) (lf 1630362445917470762) (lf 119857371365406)) (node (lf 87421443301511) (lf 5436448843) (lf 1990887) (lf 87421443301511)) (node (lf 10551816850933027127310) (lf 14832804051) (lf 3326245) (lf 10551816850933027127310)) (node (lf 7315234829) (lf 68725987057693) (lf 3506539) (lf 7315234829)))) (node (node (node (lf 1543626759) (lf 1450033) (lf 9298154428528259072156) (lf 3391869)) (node (lf 82209907429036952849055752) (lf 1135009372759752860) (lf 139104396091597) (lf 128655343566906)) (node (lf 7969822186296669536392) (lf 183623811153934) (lf 1056831) (lf 7969822186296669536392)) (node (lf 160532187676712) (lf 6510288921) (lf 3293509) (lf 160532187676712))) (node (node (lf 92918464454791) (lf 16174686353) (lf 15705358563) (lf 119856431841296)) (node (lf 3422773267) (lf 581639) (lf 1085497268139327664) (lf 138553901154406)) (node (lf 87421711769739) (lf 132506252353741) (lf 3514795) (lf 87421711769739)) (node (lf 11879653543) (lf 1117012018828214424) (lf 3424599) (lf 11879653543))) (node (node (lf 13624270987) (lf 1482901) (lf 66528037642281) (lf 1277980)) (node (lf 10182981059645284720658) (lf 1663051) (lf 66528306159669) (lf 10182981059645284720658)) (node (lf 10477894764999764770828) (lf 6107586579) (lf 3522845) (lf 10477894764999764770828)) (node (lf 129204361732267) (lf 1810525) (lf 3514795) (lf 129204361732267))) (node (node (lf 2080497675) (lf 1414164371814563866) (lf 130307900137643) (lf 131951999451166)) (node (lf 1253401) (lf 100344827939109294114947084) (lf 13872528070710125199448) (lf 1253401)) (node (lf 87421510402190) (lf 14564368533) (lf 3506479) (lf 87421510402190)) (node (lf 1450157) (lf 123709890978005) (lf 3408241) (lf 1450157)))) (node (node (node (lf 9597689991) (lf 97318524526737) (lf 12987084341976316444704) (lf 3539325)) (node (lf 114910844559497) (lf 1515697) (lf 1974385) (lf 126458467762266)) (node (lf 32437673631771) (lf 6510223437) (lf 8658067553) (lf 32437673631771)) (node (lf 12081004712) (lf 66526963769417) (lf 3162443) (lf 12081004712))) (node (node (lf 900812294652502150) (lf 63225878437907) (lf 1612345848116297798) (lf 136349106503696)) (node (lf 10403094675) (lf 5973286983) (lf 1666395641519816754) (lf 138554572243056)) (node (lf 120409073885339) (lf 123709085524113) (lf 3457297) (lf 120409073885339)) (node (lf 12416589993) (lf 50033349713947) (lf 3359067) (lf 12416589993))) (node (node (lf 15944059559947) (lf 66524279021593) (lf 136905372803303) (lf 126454307012636)) (node (lf 1237015) (lf 6107521035) (lf 13724936101522781667380) (lf 1237015)) (node (lf 14832345243) (lf 133605361344659) (lf 3490079) (lf 14832345243)) (node (lf 129204361715851) (lf 68725718605909) (lf 3342691) (lf 129204361715851))) (node (node (lf 87420906365063) (lf 102816283967642) (lf 129758144315562) (lf 1425454)) (node (lf 84628054144109948558278664) (lf 13758980237) (lf 16712016089) (lf 84628054144109948558278664)) (node (lf 87421510402190) (lf 5973368855) (lf 3178809) (lf 87421510402190)) (node (lf 15906218125) (lf 139103053766869) (lf 3539313) (lf 15906218125)))) (node (node (node (lf 11208351879) (lf 132503030849705) (lf 15101296856) (lf 3441023)) (node (lf 936845489248256140) (lf 1745097) (lf 13577380161132188991536) (lf 138553095848026)) (node (lf 50031738724379) (lf 5436416017) (lf 3162371) (lf 50031738724379)) (node (lf 96218610196615) (lf 123709622493337) (lf 3408207) (lf 96218610196615))) (node (node (lf 2885804043) (lf 102266662445202) (lf 15638257831) (lf 1245208)) (node (lf 12013723795) (lf 99135754527527676485877768) (lf 16309313747) (lf 12013723795)) (node (lf 120407194820747) (lf 1008921229187940496) (lf 3277077) (lf 120407194820747)) (node (lf 15637881001) (lf 1558295504352788506) (lf 3539291) (lf 15637881001))) (node (node (lf 918828891648401546) (lf 16711622837) (lf 1080992019110232232) (lf 138548935098396)) (node (lf 2080563219) (lf 129207314768011) (lf 1135041812513849524) (lf 2080563219)) (node (lf 1302559) (lf 6241820755) (lf 3178789) (lf 1302559)) (node (lf 1053944578930204810) (lf 68725987057749) (lf 3506535) (lf 1053944578930204810))) (node (node (lf 96217938911367) (lf 2072763) (lf 68726792478765) (lf 1884262)) (node (lf 101715094462613) (lf 15906611405) (lf 2072701) (lf 101715094462613)) (node (lf 18144022437905) (lf 188022394601494) (lf 3473723) (lf 18144022437905)) (node (lf 11142112669538808283150) (lf 139103322218701) (lf 3375481) (lf 11142112669538808283150))))) (node (node (node (node (lf 1204363) (lf 96768768688270) (lf 9298167940976811344076) (lf 3187075)) (node (lf 9346855575561) (lf 1417373) (lf 132507057873101) (lf 2064508)) (node (lf 828746454143238280) (lf 5436399631) (lf 16980549853) (lf 828746454143238280)) (node (lf 53328528777233) (lf 5973385241) (lf 3178821) (lf 53328528777233))) (node (node (lf 22541666230281) (lf 16174686381) (lf 194620672491619) (lf 85771570872336)) (node (lf 1812127763) (lf 6912811079) (lf 132506990739632) (lf 138553498501216)) (node (lf 50031738740763) (lf 62128917192777) (lf 3350935) (lf 50031738740763)) (node (lf 7046766631) (lf 136903761928345) (lf 3342675) (lf 7046766631))) (node (node (lf 13624254603) (lf 12416622771) (lf 62129454243881) (lf 136349643374616)) (node (lf 7748434236364146507923) (lf 14564270217) (lf 2007157) (lf 7748434236364146507923)) (node (lf 8043618171440365453450) (lf 6107603027) (lf 3522841) (lf 8043618171440365453450)) (node (lf 58827831861259) (lf 120960977617050) (lf 3440993) (lf 58827831861259))) (node (node (lf 25840603766799) (lf 1531963) (lf 1630362445917274154) (lf 123155906297886)) (node (lf 83573018345606) (lf 6241755211) (lf 16644980966) (lf 83573018345606)) (node (lf 10551816850933027094542) (lf 14295916693) (lf 3309867) (lf 10551816850933027094542)) (node (lf 11879686315) (lf 68725718556701) (lf 3309933) (lf 11879686315)))) (node (node (node (lf 2617434119) (lf 62125695688721) (lf 9298167940976408625308) (lf 3416479)) (node (lf 114908697059469) (lf 4228341807) (lf 1080994218401956012) (lf 136351925076026)) (node (lf 972878684850667656) (lf 183623811121166) (lf 25636634686) (lf 972878684850667656)) (node (lf 1417385) (lf 8120901705) (lf 3342661) (lf 1417385))) (node (node (lf 110512261177481) (lf 8855234388183685070992) (lf 16242229475) (lf 123154966773776)) (node (lf 5570256915) (lf 6912794631) (lf 1990771) (lf 136355146301546)) (node (lf 102815008792731) (lf 123709085556881) (lf 3547567) (lf 102815008792731)) (node (lf 12416524455) (lf 1117015867454455960) (lf 3473751) (lf 12416524455))) (node (node (lf 11476885643) (lf 2007221) (lf 62129453998121) (lf 102265050841116)) (node (lf 10182981059645553156114) (lf 6107537483) (lf 68727329415253) (lf 10182981059645553156114)) (node (lf 10478164982626875818004) (lf 7718199315) (lf 3408159) (lf 10478164982626875818004)) (node (lf 129205167038635) (lf 53332555817037) (lf 3539297) (lf 129205167038635))) (node (node (lf 2080497671) (lf 11584834533905444192282) (lf 129207851638955) (lf 133051511095326)) (node (lf 31337759301653) (lf 14027432139) (lf 13872528070710125068344) (lf 31337759301653)) (node (lf 10671571094) (lf 16443482325) (lf 3522863) (lf 10671571094)) (node (lf 11879686285) (lf 123709890977997) (lf 3457393) (lf 11879686285)))) (node (node (node (lf 10134560903) (lf 132503030849709) (lf 12987084341976316379168) (lf 3359103)) (node (lf 792713258540826760) (lf 1507504) (lf 62129722695761) (lf 128657491050586)) (node (lf 50029859676187) (lf 7583965261) (lf 8658034801) (lf 50029859676187)) (node (lf 1368103) (lf 66526963769369) (lf 3342667) (lf 1368103))) (node (node (lf 1138699) (lf 1378133375302656018) (lf 1612345848116297766) (lf 138548129792016)) (node (lf 12013707411) (lf 7047028807) (lf 1666395641519685682) (lf 138555109113976)) (node (lf 102815008776339) (lf 132505178546321) (lf 3490065) (lf 102815008776339)) (node (lf 11879653513) (lf 1558296054712647754) (lf 3391835) (lf 11879653513))) (node (node (lf 24740957921293) (lf 1405154423310975000) (lf 132506789404841) (lf 128653330300956)) (node (lf 1677910035) (lf 7181262859) (lf 139104664576213) (lf 1677910035)) (node (lf 14832345237) (lf 133055135768722) (lf 3522847) (lf 14832345237)) (node (lf 129205167022219) (lf 51133398294557) (lf 3359079) (lf 129205167022219))) (node (node (lf 96216999387271) (lf 1532085) (lf 129207784521898) (lf 1523770)) (node (lf 84628054252200188107210772) (lf 14832771277) (lf 16711884985) (lf 84628054252200188107210772)) (node (lf 18144022470681) (lf 5973270551) (lf 3211577) (lf 18144022470681)) (node (lf 1433647) (lf 139103053766861) (lf 3424627) (lf 1433647)))) (node (node (node (lf 13355835527) (lf 11879702673) (lf 15101296848) (lf 3473791)) (node (lf 936845489248256136) (lf 1745101) (lf 13577380161132188794928) (lf 126458870415456)) (node (lf 32437673615379) (lf 7584096337) (lf 3187075) (lf 32437673615379)) (node (lf 127005338443943) (lf 136903762026649) (lf 3440975) (lf 127005338443943))) (node (node (lf 5033287691) (lf 133052988022930) (lf 15504007335) (lf 119856968712216)) (node (lf 14161207443) (lf 14564335817) (lf 16309313715) (lf 14161207443)) (node (lf 120409073901723) (lf 1080978823225868432) (lf 3277079) (lf 120409073901723)) (node (lf 15637749897) (lf 121510733373595) (lf 3244381) (lf 15637749897))) (node (node (lf 918828892453707914) (lf 12416524441) (lf 1117020816129196200) (lf 95668115193886)) (node (lf 2080563207) (lf 119860459298954) (lf 1135043461982617780) (lf 2080563207)) (node (lf 17044242358287) (lf 7852433491) (lf 3195173) (lf 17044242358287)) (node (lf 1417261) (lf 53332555767837) (lf 3309929) (lf 1417261))) (node (node (lf 711647915559436422) (lf 16980074669) (lf 68727060930637) (lf 1917034)) (node (lf 119307280507029) (lf 14832738445) (lf 1711438235534524524) (lf 119307280507029)) (node (lf 53328528793625) (lf 188022394503190) (lf 3506491) (lf 53328528793625)) (node (lf 97318524510351) (lf 123709890863261) (lf 3408249) (lf 97318524510351))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa8235cc31f0615 0x19c0fc46bb857e 0x1a8c1cb86448d7b 0x180c30046bf8d66) (w 0x15a630c85688d83 0x1b0e30086030b8d 0x1a2a362c44509d9 0x143a345c695024e)) (q (w 0x170a363c5310c2e 0x186430b46c98c32 0x143c366c5c30d97 0x15e2368c4190d9f) (w 0x14ac2ed45798c32 0x1b2e36585fc8bb7 0xbbc35d46d38a1e 0x1b5e30c85ea8dab))) (q (q (w 0x143c25086d98c2e 0x155e29785568db7 0x82a29bc5cd0a6d 0x15a42f546dd83a6) (w 0x1b7e310850e8ad3 0x198a370c5550a5a 0x106232fc65f03a6 0x592371c32b0312)) (q (w 0x8ec00446e5824e 0x15c630385708dcf 0x8f22ebc6d70bad 0x1214252423d848e) (w 0x107c1b186d4848f 0x1ba61e483c7083a 0x9ec34846eb87e2 0x1bbe12d81948ddb)))) (q (q (q (w 0x1082378c3a50221 0x88414b46f38746 0x1bb614586ec8deb 0x1bde306860f0b89) (w 0x1be633a807b0011 0x172a298c5310c15 0x17c42d046fb8b9a 0x1bfe19984208dfb)) (q (w 0x15b42d1c5cd0b45 0x16d630c85b48adb 0x14b42bf47018b86 0x1c0e307857a8aff) (w 0x15fc2dd454f8a9e 0x1c162da860a8aff 0x1c1e14b81ed0519 0x159414c85270b1d))) (q (q (w 0x187630e850e8e13 0x1c2e1fe83f90541 0x15aa377c25f0ddd 0x4f4004456b8a56) (w 0x107c36a83c28e1b 0x180c2d6470f87e2 0xdfc2a8c5510b5b 0x1c4e30c85a88e23)) (q (w 0x13bc1bf87158bfa 0x15be297856e8e2f 0xdfc38cc5ad0b3d 0xfdc150471b861e) (w 0x1c7e1c586848e3b 0x1c4c2e147218cf6 0x1c96307860c8e47 0x652296c52d0aa9))))) (q (q (q (q (w 0x19dc33a82770432 0x9e4377455583da 0x1ca610981948e4f 0xa62393c7270ced) (w 0x149c2b2472b8b0e 0x16a41bf4527831a 0x16a603d81708acb 0x4dc396c0e302dd)) (q (w 0x4ec09b80088e5f 0x1cce0e982048e63 0x1cd609d807b02e9 0x5ba298c5310b35) (w 0x18642cd47378272 0x16da39dc5c30e73 0x1cf62d585b78c1e 0x1bc239fc5110ce5))) (q (q (w 0x1bf42a946f184c6 0x14643424553861e 0x55c06947418cf6 0x59a3a1c24d06e2) (w 0x2cc3a147118e22 0x129c160845e8e8b 0x173431047478952 0x1d2637081668c43)) (q (w 0x1d2e15f82c50955 0x1a4a295c52b0bdd 0x17be32986a707b6 0x1d360f481f308e9) (w 0x9b23a7c2f90925 0x64c1324751838a 0x180c2fb4753831e 0x129c17c84908bef)))) (q (q (q (w 0x1d5e0de87558956 0xa323acc04b02e1 0x17f4278475b8496 0x140429486108ebb) (w 0x7a40ed45298c02 0x1d7e303851c8c03 0x1d860c680010aba 0x19c2265c4cb09dd)) (q (w 0x7140fe47638992 0x1d8e3b1867283fb 0x147628f851d0001 0x17b228fc13102e1) (w 0x132425b45ed8e4a 0x79e0f381dc896f 0xa323b2c20b0412 0xf1a3b3c18f0322))) (q (q (w 0x14bc2c04769827e 0x15e62bc860a8a5f 0x1606027805108ed 0x1dae025804d08ed) (w 0x11ca3b6c44509e1 0x1b5c2cd476f890a 0x1b5e0e982068b37 0x1d623b8c2c909f5)) (q (w 0x13842174773809e 0xfd438e477589c6 0x1c7605f816e87eb 0x178a3bbc141078d) (w 0x1de62be85e38be2 0x1dee0f481ed040d 0x68a3bec1ad040d 0x81c10581ad0042)))))) (q (q (q (q (q (w 0x1d94027820a8eff 0x119c3bc826c8f03 0x178630785e08ef3 0x7e2134c52f04d1) (w 0x6c422045698ad2 0x1e0e089816e8363 0x161c2d2c6070b49 0x165630385948f0b)) (q (w 0x127a3c3c47b0a05 0x180c2ec478988f6 0x180e1f782a08bb3 0x117a3c5c3690541) (w 0x1e3625284a90372 0x107a3c7c3a10541 0xfb4301479185de 0x1e4e1c884ee8c07))) (q (q (w 0x1e562bd860f0b39 0x7e23cbc5e308cd 0x1d3a2bec57d0ad6 0x92c14b479983e6) (w 0x43af85868f37 0x93c26f475f8532 0xccc150479d8a0e 0x1e8603981708f3f)) (q (w 0x1e8e21082f70839 0x1e9614d829f075a 0x1e9e0b880bb02e5 0xa5a384c7090319) (w 0xafc20e47a983da 0xdac28547ab883e 0xbe01782a08f5b 0x1026204829f0815)))) (q (q (q (w 0x17ca205c32b0831 0x19c31547af8b9a 0xbc41e347b18cea 0xcbc20f47b38796) (w 0x143c36584ee8f6b 0x10523dbc4c90d97 0x16dc30d47b98d9e 0x1ef628783b70f77)) (q (w 0x1efe16782d50ebd 0xf1c1e1805105c1 0x1f0e17e84908f83 0x4fc1e5846f04e9) (w 0x1f1e11584a68f8b 0xc343e4c73b0825 0x1c8c20c47cb863e 0xa440b147cd86fe))) (q (q (w 0xc141dd47cf824e 0xd341a3875e860b 0xe8c1ce82a08fa3 0x1e3e1cd878e8fa7) (w 0xeea3cfc32d0f3d 0x58a3eac2d3022e 0x18e23ebc291022a 0xd23ecc62502f2)) (q (w 0xd6050809d002a 0x10523bec77d0415 0x172a380c3b90e02 0xc7c20b45cb8f5e) (w 0x187e30f850e8f5f 0x58a2d0c5a10be2 0xc6420c47db8dc2 0x1f7e11482968fbb))))) (q (q (q (q (w 0xdfc28786210b61 0x1f8630d850e8c43 0x15923f1c3e50f71 0xf443dc45658c32) (w 0x1834307861a8c33 0x163e2c782988c1b 0x13fa30dc1bb052d 0x1b2420947e58c16)) (q (w 0x175c21a46178c2e 0x17342d845d78936 0x143c30685028b63 0x9bc29786228c1b) (w 0x17c04e426f8a1e 0x1b260de8296813b 0x107a3f3c22b0956 0x1b4c36247e98626))) (q (q (w 0x1b4e155837a8d8b 0x161a36cc6d90a1d 0x10a414c85d10c0e 0x1fae22284348b0f) (w 0x1f822c4c5890531 0x9b42bdc57b0c1e 0x1fbe16684748fdb 0x1fc616d83ef0785)) (q (w 0x104a3f9c1270775 0xa62391c37f0e46 0x69c229458d8b1a 0x143a0d3c4350876) (w 0x1cec20b44538c2e 0x1e1414c4617861a 0x16ee2e685ba8e77 0xb7a3c2c1430795)))) (q (q (q (w 0x1fd6239847100a6 0x142a2bdc57b04d5 0x105a26bc4d707f2 0xf44366c50f0d9a) (w 0x143c3dd83b88fef 0x107c1b484208f77 0x1fee05e816e8ff3 0x1ae23fec2ab0615)) (q (w 0x115425247ff8556 0x200e03481649003 0x154e034855302c9 0x1b8a3cec36f0f39) (w 0x146c20546e38a36 0x1f2e28d87ca8817 0x2291c5230001 0x148400045258a4a))) (q (q (w 0x14862ae818c8003 0x6322aec55f0319 0x158c0c6455f8ac2 0xa662c58298831b) (w 0xaf22b0c5930579 0x166417642bd8b22 0x143e311850e85db 0x14d22a5c60f0a95)) (q (w 0x17342b045358be2 0x14e62c285388ac3 0x15322a3c5850a8d 0x181c2e8454d8b0a) (w 0x1576304855c8ac7 0x22c2c5fb0b11 0x17a42af40018bd2 0xa662f482988abf))))))) (q (q (q (q (q (q (w 0x1632291c5c10a45 0x160c2ad45898b82 0x14962c185248ab7 0x18622c1c28f0ea1) (w 0x14543fb458b8a2a 0xe040af83108b1b 0x16dc2d686fd077a 0x57e3f0861d0c3e)) (q (w 0x16722c8c2d30ff9 0x47413545938b6e 0x166616983bc84d7 0x1ef22e0c5b70fc1) (w 0x180413a45cd85a6 0x17a600380c30ba3 0x17c6363860b0a01 0x1f922fdc6d9093d))) (q (q (w 0x12343c646018d8e 0x123e0f9848e8c0f 0x59c06f80dd0a49 0x5c4022815a8c13) (w 0x1b6424d460f825a 0x188e1ed87d48c33 0x56c059824d01a1 0xffc3da40d182de)) (q (w 0x9e402581da8ea3 0x13fa3dec17104ea 0x169a2f6c49f0bda 0xa943e847d58a4a) (w 0x1fde00281468fcb 0x18323fec06102e5 0x17041dd480588f6 0x17ee23d85fa900f)))) (q (q (q (w 0xdf2382c7050771 0x652404c3b90e7a 0x1402405c25d04c2 0xc42382c11d0e0a) (w 0x12c41dc480d8dfa 0x1402135c50104d6 0x7ac24944b18962 0x22408c477101f)) (q (w 0x14a42774813803a 0x205615287be8a53 0x16242f34817855a 0x1d40b944838906) (w 0xa5c106808a8bcf 0x200a079c25101e6 0xf6c38248198dc2 0xa9406b87be8e0b))) (q (q (w 0x120423f87089037 0xa5c10684a08e13 0x8ba40ec25109d6 0x13c240fc29703da) (w 0x13b42f585fd103a 0x11ec24d481d8bfa 0xb3408983c89043 0x20961cd841c9047)) (q (w 0x9ae1ed811d04d5 0x209e08b83db0771 0x136e285824f09b5 0x114a414c0610619) (w 0x6a4228482b863e 0x121411684a8905b 0x100c20282a0905f 0x44c030816c8807))))) (q (q (q (q (w 0x1eb61b487ac880b 0x13242f8483189b6 0x20d626485009067 0x11c241bc22d0955) (w 0x91426a48398856 0xc2a122c4ed09e2 0x149226ac2eb05ce 0xc3c185803f001a)) (q (w 0x20f614281949077 0xdec1bf80ab06a1 0xd4441d85a6907f 0x169e1bd837f0156) (w 0x13ba39dc73b107d 0x652416c4ed105a 0xa5c14288418452 0x16fc1f548438512))) (q (q (w 0xb6c23843eb8b0a 0x8b414b4585890e 0xc2c01f82d88b7f 0x1bdc20a42d9861e) (w 0xb741e448458a02 0x20e417887f4908f 0x92411f48498856 0x91a426c2751097)) (q (w 0xd5a427c2bf058a 0x1fc4428c3c90186 0xb6e14f83ef05b6 0x107a3f8c7d30839) (w 0x3142f448538f3e 0x43c3a28110818b 0x1d1642786fe8bd3 0xf2242ac48d09b5)))) (q (q (q (w 0x1c061885785c2 0x34a42cc7c106ae 0x43e08781110166 0x203a42dc31f0d99) (w 0x203e238847705fa 0xb9c16c85950e55 0x105c37b850290bb 0xaac0d346f787ca)) (q (w 0x217e155830e834f 0x21861a780dd0701 0xe7e1d3839f0541 0x1aea1d3c263052d) (w 0x129235dc36905ee 0x21441e14487890e 0x1bc292859690a3 0x218418782d900da))) (q (q (w 0x17dc25945978556 0x1b5420f48618c3a 0x93c26e486390a2 0x91e3cf824689bb) (w 0x16c4432c34b0da5 0x1e7c24348678dbe 0x208618f8820890f 0x127a0f5c1eb03b1)) (q (w 0x122c26d48698b96 0x1eb41d444db8542 0x1052435c485109e 0xa2441e46c38d86) (w 0x1e2e178878a90db 0x121442787ad0541 0xa6c14f83a8909f 0x21c622b87c690df)))))) (q (q (q (q (q (w 0x8da439c23b04e9 0x16242fc42378ae6 0x17e61c584188ae7 0x123a42ac29f10a9) (w 0x1282247c50b05f2 0xd2c1be45cb8b96 0x21de095816c90eb 0x9b243cc34b06f5)) (q (w 0xfbc428457f8afe 0x1c2c26d487b8f1e 0x107c1d0870a89b7 0x13cc285487d8842) (w 0x2206385841c90ff 0x214a2f2c5a30bc9 0x220e3c7839b07de 0x1292442c3f1083d))) (q (q (w 0x1296246850b09f2 0x9e427cc2770329 0xcac434840a910f 0x1ffe16687fe8817) (w 0x21161f281871089 0x12822f6c50d0bd9 0x13242944869863e 0x134438448898a1a)) (q (w 0x954278488b89a6 0x11c2446c50d089a 0x4741dc47ff8ffe 0x1a1c140864c911f) (w 0x22140c3d107a6 0x7dc04048918256 0x22560c3864c9127 0x11da44bc1d304e9)))) (q (q (q (w 0xb4c1dd48998856 0x227619084169137 0x227e225844d0e11 0x9d2448c12d1121) (w 0xe3431e48a183ae 0x48c29248a381c6 0x49429148a5823e 0xfec15048a78242)) (q (w 0x4fc1e548a987fe 0x22b612482749157 0x1c02457c3210c55 0x10f4102470187a6) (w 0x22c61118206887b 0x30e1e480c30785 0x1c42459c1dd0409 0x121c3c7471181b2))) (q (q (w 0x4bc0b848b58736 0x5c403c862a916f 0x10b426284e69173 0x22f625386809177) (w 0x11dc23982f305bd 0xeac14e83ae85bf 0x9162b982448757 0x8a41d7c25f052d)) (q (w 0x22fe14181948ae7 0x138c39048c1850e 0x6fc16480349187 0x6cc0d140358142) (w 0x20e42158810918b 0x67e0cf82048857 0x204633a8079115d 0x22be0ad81f100b9))))) (q (q (q (q (w 0x18aa463c4e50d05 0x592464c6810646 0x65c10548cb822e 0x233e0c3864a919b) (w 0x15e62c185790f0d 0x15a2468c56f03f1 0xf1a2b4c789038a 0x22469c2a106d2)) (q (w 0x11f427f48d5817a 0x2366108818c91af 0x234a46dc1d11099 0x7ac23848d38f66) (w 0x6643b041eb88ee 0x11e423a419b8336 0x137246fc2cd11bb 0x7cc24944dd8a0e))) (q (q (w 0x4e405f81748a0f 0xd5c1b283c882eb 0x1c07348e18f0a 0x52c3c348e38006) (w 0x15402b87608297 0x464064814e80ab 0x11cc17984768233 0x154e191855291cb)) (q (w 0x239e03580710c51 0x1982474c3230941 0x1c43a448eb8526 0x23be191862e91db) (w 0x1052478c12f02dd 0x122423948f387ca 0x23de18f830c91eb 0x141e472850708e5)))) (q (q (q (w 0x159a134c2690a1d 0x1ca20e4c1c90a46 0xa4439345678432 0x5c407286f88e53) (w 0x5ca47cc1f702de 0x23f607288fb80fa 0x1cb2386c8f90e1a 0x240638688ff8272)) (q (w 0x19d2481c7290cc2 0x1a02482c727051e 0x241e18983230952 0x164e1dd85930619) (w 0xb4c3a6c74d0cfd 0x7cc4838593059a 0x4740f4820700c2 0x1934343862b07b6))) (q (q (w 0x1e414482870e4e 0x19e448281e9040e 0x241439489030cc2 0x1ca612f825b032a) (w 0x204a481c04900fd 0x204e10382050092 0x19da482c2790329 0x23ac33a49098522)) (q (w 0x1ca614a87289217 0xc32486c9090cc1 0xc8c16987890b36 0x24461918628921f) (w 0x5ca487c50d121d 0x1f4004491381ca 0x1b0c277491580f6 0xc8416986168d87)))))))) (q (q (q (q (q (q (q (w 0x6bc10246178a1a 0x1ecc1704917836a 0xf4c32e42e18796 0x11242c3491987a2) (w 0x10e421d834b068e 0x167c2db85d90772 0x164c18782cf0b3a 0x12243a344398556)) (q (w 0x161e28687008877 0x152380c79f0955 0x185c315491b804e 0x129a30bc67f0cf6) (w 0x6bc0d1491d890a 0x81c102807d123f 0x248e12582649243 0x112c3c4858911b1))) (q (q (w 0x5c246cc50d111a 0xb4c18647818f02 0x248e0de8922924b 0x1a1c33d83e50c2d) (w 0x16e230bc64d0cf2 0xf44343480d901a 0x24a612e8194924f 0x246432883e50d39)) (q (w 0x1b0e28686c29233 0x1032495c3db1111 0x1a0a496c41d0f46 0x193434286871256) (w 0xc8c035871a9257 0xaac2b2471b8556 0xaac272867c8acb 0x24c6212867c925f)))) (q (q (q (w 0x112418787390579 0xeea18ec31d0052 0x35c404480d901a 0xb5416787bf0fa2) (w 0x184155831d101a 0x1522406c3910016 0xd3402a81510aca 0x20340b980d51012)) (q (w 0x15961c8800b0306 0x25c04f82fb00bd 0x15943158075101b 0x134c26884e50cfa) (w 0x1a141c885291256 0x202c0d281bb07b6 0x9f413c88870d0e 0x4fc3268679052a))) (q (q (w 0x44c09d8731025e 0x18f448582510a1a 0xaa444545658e52 0x1c4c392837f0a06) (w 0x111427885fd0bfe 0x11ac33e87c70d02 0x21cc3de84c509ca 0xf6c4958529098e)) (q (w 0x235406a82510a1a 0x1a1c13d864d11c6 0x221c0de81a504fa 0x5c400d80e7017e) (w 0x9e440586850722 0x1ca431e856502de 0x131434142a99216 0x1e7423788890bff))))) (q (q (q (q (w 0xf2c13a87bd079a 0xe4415486790eee 0x1a1c40580bf0d0a 0x9f413c80e711aa) (w 0x5bc0b888e30036 0x18f448582510aca 0x8a444342a98e52 0xaa414b80810acb)) (q (w 0x1f9615687e48f7b 0x1ef63de81711215 0x5c2495c16f1215 0x24ae485892b0036) (w 0xdcc20e84fb0e41 0xe0c08781110bd2 0x139433e871b01ce 0x19d43158275047e))) (q (q (w 0x6dc13d80d5000e 0x5c402586810372 0x9dc443822b0452 0x24ac3de82a9052e) (w 0x1c6e485816f1216 0x1ef616782d50fa1 0x16e429588dd093d 0x19fc28687bd0772)) (q (w 0xb3414b820d121e 0x1a0431583230b26 0x16e6485817300c2 0x167439288dd0a05) (w 0xb342dc82a5061e 0x243c191867f0b26 0x1434326862b07b6 0x1843408297041a)))) (q (q (q (w 0x12822dcc90b02e6 0x1ce42f9830f056e 0xa404585330a6e 0x19e229bc3230a1a) (w 0x16e6343800b0b72 0x1efc08c81830c55 0x20242de83870a9a 0xb5416787d10772)) (q (w 0x193431e83db0b26 0x39406a86870016 0x8ac11486790b72 0x9f41398887052e) (w 0xaa4089812f027e 0x1c6c09d81370012 0x1ac315400b9216 0x8a400586750233))) (q (q (w 0xc8c1548887052e 0x8a4315822b0d02 0x2e44382a9052e 0x193431e81830a6d) (w 0x834005867500d6 0x8ac2dc80e50d02 0x4bc09f827d04e6 0x4ec09b80090226)) (q (w 0x8a4315890b0e36 0x2e44382a9052e 0x13e2154c2730405 0xaa41c3c2190426) (w 0xa5a154c1730042 0x18f439484f98aaa 0x155600581f704ce 0xc322dcc13b02e1)))))) (q (q (q (q (q (w 0x14c619187870a62 0x5ba2dec13702e1 0x74c16f471b81ce 0x2c03e871a85bf) (w 0x20260b8855501da 0x2c004807d0551 0x139a154c8090276 0x652404c4310882)) (q (w 0x9e413b890b922e 0x16f62de82a8921f 0x142c3d684f30759 0x1c38e82e089e7) (w 0x10743d584f28e3b 0xa6c14e840c89e7 0x17be48c85ee9257 0x18bc35382d30a61))) (q (q (w 0x14c603086a10d46 0x185e20881890c2d 0x1f2c0de87550c65 0x18c41698195071a) (w 0x1eaa30bc6790c2e 0xcfc3fc46a19256 0x124425386a10542 0x1d5429847cb8f4a)) (q (w 0x6540de82610f96 0x9843e586928a63 0x185c0ca8531037a 0x1842aa80ed0a1a) (w 0x9ec13c827d00f2 0x4dc0e9871d04ee 0x16f40ff82970552 0x9843e545318016)))) (q (q (q (w 0x14c42f78195037a 0x74c0ff871d052e 0x9f403c855501da 0x9dc13d8279026e) (w 0x14c600582a90b7a 0x4dc29887fb04e9 0x209c33c42a98552 0x245a298c34506aa)) (q (w 0x139414b842d03a6 0x131c3738531098a 0x1c9441a85010d06 0x10542e185c50b6a) (w 0x14005850d072e 0x9e413b8195000e 0x1a1c1f2855502ee 0x14c613d864d04fa))) (q (q (w 0x137a2dec261052d 0x3a445d80c706e6 0x1c5a063c00509ca 0x110415180d90722) (w 0x10c434184c91176 0x3b428680c709b2 0x3da063c6850d0e 0x151c39281610296)) (q (w 0x16cc2d586810aae 0xe44248837d094e 0x31c1a287a501b2 0x19fc139827100c2) (w 0x143439989170412 0x9f434380ed0016 0x155413d864d02ee 0xa5c0de81af04a2))))) (q (q (q (q (w 0x16f434285310cf6 0xaa413c8277032a 0x172a063c2a90cc2 0x102c37184d1113e) (w 0x3a60c1832b108a 0x31e0058387018d 0x13c423c889f1179 0x171c39286c10a06)) (q (w 0x105426884d30b8a 0x14341cb83e50d86 0x8140e987548297 0x126c16888d882c3) (w 0x1ce429586c11052 0x143430586130c22 0x1dc315832308f6 0x19e2168c4d309a2))) (q (q (w 0xcae1e683db0dd2 0x14343c382d10a51 0x2433f832b0722 0x8240e981d104e6) (w 0x9440638555122e 0x16f4342827b0c9a 0x6bc0de81610d02 0x2c27e8279110e)) (q (w 0x5dc342814b0cf6 0x221c32685bd037a 0x13e42aa825104f6 0x31e00581f704ce) (w 0x159c063827d0d0d 0x1984005c00b04ee 0xcd415040c78552 0x84104414b865e)))) (q (q (q (w 0x73447a42a98036 0xb7409983c885a3 0xd0414d83428267 0x82402581dc8657) (w 0x6d40d7818f122e 0xdec38c830a836b 0xd0e18986cc8683 0x19921b9c26109f5)) (q (w 0xcdc150439785a6 0x144c23d8618866f 0xa5c22a87528923 0x474403449b894e) (w 0xe4431e44d9851e 0xefc40744df8d0a 0x8844608285028e 0x1e0410482190ace))) (q (q (w 0x238c05d80090042 0x138c217817302e2 0x16f449443bf89c2 0x131c0ff81cd09f6) (w 0x1e64160850108e6 0xb84150879f0d0e 0xd2c33c83ed07e2 0x3540b580bf0702)) (q (w 0x10741e687a30a1a 0x1674392891500f6 0x184187859f0b5a 0x5ae1898267121a) (w 0x193433c834b111d 0x5ac0b7812b0272 0xaac187859d0b6e 0xf341df8061122a))))))) (q (q (q (q (q (q (w 0x19ec210841d0626 0x18f4486838d0d06 0x138c270842f0cfa 0x99c1c1867509be) (w 0x7cc3a3416b851e 0xe2c1c88640877f 0x191c1c686a489f3 0xa7c19f44f989f2)) (q (w 0x7cc0ca4529853a 0x155602582048a63 0x44438f87710065 0x19ec0ca824d049e) (w 0x87c47e87290706 0x19d414b82190426 0x16760b58729051e 0x86410f82c30065))) (q (q (w 0x108420e82970bd2 0x19d42d5c72911fa 0x5ac14783830b3a 0x5ac148866082d7) (w 0x15562aa820882d7 0x167614d87d30dfd 0x171611582270329 0x17ba2e5c33911cd)) (q (w 0x1a02308c3cd078e 0x11c02f4613863e 0x185e0e08474808f 0x1ba230cc2251081) (w 0x52c11746c387e6 0x394004422f8f3e 0xdbc26e46e381c6 0x2e005890889bb)))) (q (q (q (w 0x20d238bc5130f11 0x144c3c347198a22 0x179e07285e68e67 0x1eba3b8c9151219) (w 0x146c41047818a36 0x15e628985788f0f 0x1c7221dc18f0875 0x145c362471d8272)) (q (w 0x1e2628887b68d8b 0x102a3d7c51b1055 0x1454422440b8a36 0xa9e153831c8f6f) (w 0x3ca18ec39b10f5 0x145c40e40f381e2 0x1b9614886e48737 0x1bda3e5c00711b5))) (q (q (w 0xe6415346f78a2a 0xe662898568854f 0xaac190806b061d 0x1a9c0bd865c8ad3) (w 0x19e41f880c2900f 0x132c26487bf0d0e 0x28c0b5850d09de 0xb3414786750ee2)) (q (w 0x19e409c83ca8187 0x24341be8875068a 0x127c46e8808903b 0xa5c10681ff0402) (w 0xe6c22180c304a2 0xab433e84e30d0a 0x5ac28682ab054a 0xb34151828f0cea))))) (q (q (q (q (w 0x80625785fd0bd6 0x19f4404c4450735 0x231c33e48218d0a 0x80615582011057) (w 0x1f4429f82a701c1 0xecc21c800f0002 0x19e416a82cf05a6 0x28c14881130272)) (q (w 0x167c2d6837b06fe 0x5bc0b582ab061e 0xdfc06a84e10d0a 0xaac187859f0b5a) (w 0x5ac34184e50cfa 0x8c3948106801f 0xa9c22482bd0c7a 0x774490402382d6))) (q (q (w 0x1a04110891d052e 0x8c1228443088a 0xf6c1ec86870512 0x193433c8593068e) (w 0x44c44880b50272 0xd041bf80d502de 0x1a142cf82ab0b5a 0x1394270830d0cfa)) (q (w 0x5ac2868683001e 0x1f43b880610bfa 0x19d403c862b00f6 0x1cda011c90d051e) (w 0x21e41bf867901aa 0x2434187859f0b5a 0x1a0412886f4816b 0xa942fe82010186)))) (q (q (q (w 0x19f42718685055a 0x1dc401180b50556 0xa3c0b580610cea 0x6d448e86868187) (w 0x92c27781950992 0x94439489230ea6 0x5ac2868221052e 0x806274828f0cea)) (q (w 0x6341e682ed0b11 0x11ac108849909e6 0x60c02a84410112 0x19340da81af033e) (w 0x14cc125828b032a 0x1a1c14a863d0886 0x13bc26584c9099a 0x143412887290ea6))) (q (q (w 0x113403c862b0146 0x17f410086810736 0x13a425784e70186 0x2d415682a50546) (w 0x18433a87710046 0x30e486828f02d6 0x1a1c38c83e70e11 0x904108c2850c9a)) (q (w 0x86424f81951182 0x30c14b820d0426 0x17ac28680b5054a 0x19d43b880610c16) (w 0x1a041cd844d051e 0x5ac2fe80230402 0x19f415580b48187 0x8c061868509c6)))))) (q (q (q (q (q (w 0x19d43b8806102d6 0xf6c38c4023851e 0x30e10c88c0816b 0x18f43268729052e) (w 0x143420c8189030e 0x19d403c862b02d6 0x806133890d051e 0x170c10080230cf5)) (q (w 0x2024340402384ce 0x2401082090442 0x19f43bf8685009e 0x19d40b584e509c2) (w 0x5cc0b880bb051e 0xa460118267121a 0x113412082830421 0xb6c3c742118896))) (q (q (w 0x79c127814709f6 0x9743bf8283009e 0x110c108868509c6 0x864250849f032a) (w 0x17ac286820d0426 0x5cc0b880bb0c16 0x8c48682910d06 0x79e133828f0cea)) (q (w 0x824394802101cd 0x79c3404211852e 0xa3c33a82110442 0x24340b981710176) (w 0x8420f3c02304ce 0x24340b981710176 0x19e414589268423 0xa460c2864d0a3e)))) (q (q (q (w 0x86431588c11129 0x18f43948297043e 0x19ec20984190522 0x14342e1802303ce) (w 0x2434147867502d6 0x113c2af402384ce 0xd7c066853d0532 0x4742c3814f014a)) (q (w 0x904110868102d6 0x61c1098219032a 0xa3c33a821f0c56 0x2944808678814b) (w 0x17242a6852b0942 0x120423f84190b9e 0x1edc0c386f707ca 0x2304142864d0d0e))) (q (q (w 0x24340b5850d01da 0x1a0410f862b041a 0x84c10c81950442 0x296133828f0cea) (w 0x138c3ba87ff0cf9 0x3a423d86850cfe 0x2304142864d0d0e 0x8640ca82410a1a)) (q (w 0x62420584790426 0x18ac0b5820d0c7a 0x19d41108681043e 0x8c39c80a5051e) (w 0x99c14786750422 0x19e416583f4819b 0x1a1c3df832b0a16 0x131c26484cb0f8e))))) (q (q (q (q (w 0x1104277800f08d6 0x67c0da86850756 0x6f413081af0376 0x28c186816b0a1a) (w 0x1ca412882a30c56 0xaac33e82ad054a 0x1ce41878267121a 0x3a614786750046)) (q (w 0x1a0437b847b0e99 0xa24326849b0d0e 0x3a40ca88c103e6 0x18f40c482ab0cfa) (w 0x1dc414b87290496 0x19d403c862b061e 0x1ce4030830d059a 0x99c486828f0046))) (q (q (w 0x33410085c70d82 0x7943b040e98cf6 0x22401281ab0072 0x128412081890116) (w 0x1a040ca863d093e 0x8841098219014a 0x14e429580e9041a 0x28c31585cf0b92)) (q (w 0x1dc403c8201061a 0x143433d80cd00c2 0xa3c33a8267121a 0x11d201cc0230e72) (w 0xb34147867503fe 0x11e40118739061a 0x5ac40e800e814b 0x1ce418682cd0e26)))) (q (q (q (w 0x99c48680d50046 0x19d410f862b001f 0x9448d40cd851e 0x17d429c808b0112) (w 0xb4c33f80a5093e 0x3340b781390cf2 0x8c39c850d061a 0x9041108681041a)) (q (w 0x19340c187a70146 0x84c10c81950506 0x99c10f862b121a 0x1e9c030828f0cea) (w 0xcfa044c267121a 0x1eac20f872b05c6 0x53401483cd0196 0x14e42a6808d02a2))) (q (q (w 0xa14343408b8306 0x17d424f8481014b 0x143429080550116 0x1a0410f862b041a) (w 0x8640ca82410442 0x1dc40b881130426 0xe414786750112 0x19f2045c267121a)) (q (w 0x3a634280cd89c6 0x1814250888d088e 0x8340b5850d0bea 0xa3c33a82210d02) (w 0x17cc152856082a3 0x6a406588e90e56 0x23407c80f500b2 0x9c0a885390a8e))))))))) (q (q (q (q (q (q (q (q (w 0x5ac286851d0116 0x3541108681041a 0x2434044877102e6 0x18ac0c1806300ca) (w 0xa3c33a8267043e 0x5442a380f480c7 0x87c315816b004e 0x532013c28f0cea)) (q (w 0x151c2a680f5010e 0x222c12c40658306 0x15741f385770a02 0xa1434384810e12) (w 0x90411086810a1a 0x19d41098219032a 0x152c0a6408b851e 0x21c04580f70a86))) (q (q (w 0x19430a81830052 0xa3c33a821f0c56 0xadc2c7402982d6 0x1c5c1ed83e705b2) (w 0x1654142814f0d0e 0x16402b85210a4e 0x150c29a854b011a 0x128401480f50a8a)) (q (w 0x9c03285f5093e 0x14340c180630192 0x834011873902d6 0x884340821f0c56) (w 0x84c10c81950482 0x5c4089817301aa 0xa3c33a80890ee2 0x19d2013c267121a)))) (q (q (q (w 0x1c22014c28f0186 0xd2444485ed04aa 0xf0c34183cd0992 0x840a387650856) (w 0x238c3d283450cfa 0x5ac1be82ab01ce 0x5cc06a81710482 0x18ac0c18537121a)) (q (w 0x884340820d043e 0xc3416682850d0e 0xa43268027061e 0x18f404487390ee2) (w 0x65401187130072 0xa3c33a82130432 0x33202bc68504ce 0x9c18780570556))) (q (q (w 0x8c39c80290c9a 0x205c1dd40278c7a 0x44c1a3834d07b6 0xdfc38688f90cf2) (w 0x1a1c06a80e306fa 0x934142864d020e 0x23f41d180330506 0x65401387290b56)) (q (w 0x5ac10f82130432 0x16d4389828f0cea 0x99c48680390046 0xa61a387be804f) (w 0x1e4315800f0ee1 0x2434013821100c2 0x3e147867504ce 0x1efc01483d7111d))))) (q (q (q (q (w 0x4ac09c864d0cf2 0xab4051800f02de 0x1dc4187830d054a 0x19d4013821100c2) (w 0x1ce4133890d051e 0x1a0a007c0230b6a 0x109421b4023925e 0xa600187f6804f)) (q (w 0xe610f82211191 0xa3c33a800f0422 0x6f4298405784ce 0xa5c3cd84a90956) (w 0xe431583230d02 0x3c189805700f2 0xa3c133890d0cea 0x15e1908636801f))) (q (q (w 0x95a02cc3210c4d 0x1fa2031c55d0aee 0x4b40b84065879a 0x762044c07b010f) (w 0x14e239847100a6 0x124a045c07902e5 0x198a046c47311ca 0x2c061c00f018e)) (q (w 0x32619487088017 0xa5a065c4c90d09 0x61c31480f58aca 0x5ae16e878482a3) (w 0x18a20d5c39110e9 0x244425041e5841e 0x806288883283cf 0x18ea108c219033d)))) (q (q (q (w 0x192c0c2815104be 0x9e413b819504f6 0x9660a0881282a3 0xd0a147c2ab0b4d) (w 0x19cc1f285150186 0x54413d864b04fa 0x11e430642918cce 0x145406182910952)) (q (w 0x192c13e867307ca 0x9dc0ca822b04f6 0x216a148c66704f2 0xf940a885150186) (w 0x192c13e86730cce 0x546148866d04f6 0xa5c20e81b70bd1 0x227c1c784ec8523))) (q (q (w 0x242a14ac5110e12 0x45432842a38496 0xaf60b286e5054f 0xb2e00781c50ef1) (w 0xa9a167c00f0ced 0x8ac2de42a7824e 0x19fa176c86d05b3 0x1b42194c677038a)) (q (w 0x774103432b8a32 0x18f20eec003003a 0x249433f434181b2 0xd7e2be826c8687) (w 0x7e60fc856d0619 0x187a1c7c0af0971 0x15ea1d5c00f0a26 0x6c0b743b3801e)))))) (q (q (q (q (q (w 0xc06180849287b3 0x24616180910065 0xc3415582d30d51 0x1e445843f5861e) (w 0x10de2bf83ba8817 0x162221cc19d0411 0xf742c7444987ba 0xb7423b444d87c2)) (q (w 0xe561ca87dc889f 0x13fa224c3e10891 0x1cb2235c49d09d6 0x1e40b8412b8256) (w 0x11de2f1846488e7 0xd54262846f0795 0x11fe091851c88df 0x1b42249c00f0d8d))) (q (q (w 0x11dc1d54499863e 0xce4254449b88f6 0x10741fd814a8997 0x1d443e984eb8842) (w 0x13ce071887689df 0x118e28184630775 0x12a2060c0c102dd 0x74462450d8f3e)) (q (w 0x14ae41288528a43 0x107420f839d0295 0x6f448e81b48a63 0xf4c3664535852e) (w 0xbf41504537801e 0x12b229cc4a90e96 0x47c23f453d806a 0x3c0e2826888ff)))) (q (q (q (w 0x150e3c7842084d3 0x107c21083ff0f1d 0x151e2b184268a8b 0x63421384cd0969) (w 0x146c434418d8ba6 0x133619c841e896b 0xcda29cc3690a71 0x109425c43318662)) (q (w 0x152e2aa88b2866f 0x11a22a6c4450db5 0x10942aac7e10bc2 0x1214245833e8abb) (w 0x158622d82a08abf 0x10722b1c3630839 0x107c19785658f1e 0xcbc19a870a865f))) (q (q (w 0x1e7c2a2456d90fa 0x7141af457787f6 0x15ee19a86f286bf 0x19e22bec13102dd) (w 0xf4434d457f8b16 0x1e0435945878d6e 0x65422c86808b27 0x10541c586348b2b)) (q (w 0x1642fc459f913a 0x15c2fc45a78cb6 0x167c2d383e50d6e 0xb2616480328b3f) (w 0x169e190831f0c65 0x17c22d5c34b104d 0x85410345b587a2 0x1c433042158396))))) (q (q (q (q (w 0x15fe2bf86868b8f 0x1f6c2dd83750771 0xdd609387b90dbe 0x232a1dcc1270fb5) (w 0xb941dd45c98a5a 0xf3c3f086cd0b6e 0xc002814485cb 0xf3e0938676828b)) (q (w 0x4222dbc89f0941 0x56a2e7c36906e2 0x7cc3aa45e38d76 0xd243af45ed894e) (w 0x5ec0c086268be3 0x7960f2866c8be7 0x18a22fac8070ce5 0xb3a2f9c5f3119e))) (q (q (w 0x1b8415e45f9818e 0x18360bc86528c0b 0x18560bf817b0c71 0x185431d81850c95) (w 0x1aa624288708c2b 0x192236dc3e50cb5 0x1b6c35b46f3871a 0x1bd611485bc8db7)) (q (w 0x105420b831f0d7d 0xd8412246bf8822 0x14e2428052848b 0x203a1b0c289085e) (w 0x130e1e483cb0986 0x1114384c6c70eb9 0x8ac22b87548e1b 0xc9c1224713831e)))) (q (q (q (w 0x1ee436285fd064a 0x91622286c70656 0xc9632781170d11 0x23a2193c5b7093d) (w 0x1e02195c20f0db2 0xf9402c45b78db6 0x1ccc34c405980ae 0x18e61c686388c9f)) (q (w 0x5c20ecc77303b1 0x1b6e0398689827a 0x24238bc0490101 0x7d41804091802a) (w 0x9b6007826c83eb 0xd7a148c25f0521 0x3c1cc4301801e 0xaf600782bc86bf))) (q (q (w 0x9ba1ccc00f086d 0x14542da426f801e 0x16d600787ec886f 0xc9a135c00f04d5) (w 0x14641ca43278a22 0x17ee28985fa872b 0x2382149c29311d9 0xa7c42b4729809a)) (q (w 0xd96170835706ca 0x134c26882550191 0x13b4278849d0942 0x95600387288193) (w 0x1276250859b10bd 0xeb2278c6fd10bd 0xcfc2cdc4210ff2 0x47432e47298f4a))))))) (q (q (q (q (q (q (w 0x1cde0be86268e5b 0x197403381791195 0x23ac33986370d3a 0x1d763ec863a8e9b) (w 0x10823b2c1770fad 0xfbc0a587718fa6 0x1cda3b9c53107da 0x214a39bc75d02ee)) (q (w 0x5ba3bcc41d073a 0x217a38bc1730e2e 0xc8c1af47858646 0x6000823686bf) (w 0x23613c81d30119 0x199a11bc5b70d65 0x16de2f9862f0c1a 0x1a9a306c3cd0e31))) (q (q (w 0x5dc32947b78716 0xd7e107835e8ca7 0x226a2a9c1150aa5 0x60c31447d18b76) (w 0x18a639b875d0c96 0x16e239bc219052d 0x75422745b980f6 0xcde1a58336889f)) (q (w 0x1dba303c6070541 0x19aa029c05303d2 0xd3c2f8475d9136 0xfc40f98830869f) (w 0xa7c17988508be3 0x1f0416e83c285e7 0xd7e035835e8edf 0xd4e14f83530f81)))) (q (q (q (w 0x211a3ecc603083d 0x7bc02f47dd827a 0x11be237887283df 0x160e33f85830ced) (w 0x1fa63d380e702e5 0x1fb614b87530eb5 0x5c23fbc1e91241 0x15e434047ff8ed6)) (q (w 0x1ad22bcc6870cfe 0x1a72403c5170a22 0x193c34b472d8e5a 0x144428986b28c9f) (w 0xb4c08e83989013 0x207637f88a88733 0x101e14d829d080d 0x209617b82fd0f19))) (q (q (w 0x1e6a253c6c9094d 0xcd42104827845a 0x20d605e823c9067 0x1ada422c1e903b1) (w 0x8642de4807900e 0x1a6618f8698908f 0x201a39bc25f0e6d 0x1b9c2e848079012)) (q (w 0x215e0e880089013 0x19aa35fc6cf0d7d 0x172436f4397872e 0x1b3e10386748b93) (w 0x65242dc06100d6 0xd0433048698ef6 0x21ee0f984a890ef 0x13ea444c4e10d05))))) (q (q (q (q (w 0x14ac21084dd0946 0x220c44484af052e 0x81c00e81a29107 0x14ac37f8602911b) (w 0x81a27bc88309ee 0x1a52290c2050a42 0x138c0d1488390be 0x22561038205003a)) (q (w 0x59a44ec06902cd 0x7140fc48b180ce 0x14e421041f985a6 0x22ce08a81648a73) (w 0x1d7a45dc31f0831 0x114a45ec35d015e 0x282229c5190716 0x28228cc1090d76))) (q (q (w 0x4ec450415982b2 0x23160e9877c9143 0x1af2137c1c504dd 0x1af60ae88eb041e) (w 0x6ac26487150f25 0x1e4e1a587ba8e2b 0xcb424384570c0d 0x91a22bc29b053e)) (q (w 0xd2c1de42478ac2 0x181e301841c890f 0x9b2446c88d0409 0x52c20f41e383c6) (w 0x232e200841c9193 0x13ea467c8331101 0x34c08448d98582 0x1bfe37f888081a7)))) (q (q (q (w 0x164442f885b0c59 0xaac21a85dd0b46 0x153c13645dd884a 0x216e1a583808a9f) (w 0x220623882ef0fe9 0x236e1c880d906f9 0xe0246ec5b10701 0xc261de81690612)) (q (w 0x74c110890f052d 0x20162898804877b 0x1332470c3af110d 0x187a29cc3390a72) (w 0x22a43bc47978f2e 0xf4420a48e58b3a 0x178e04785e291cf 0x34e14e82bf01a5))) (q (q (w 0x1802038c07102c9 0x17ea15fc47b0a26 0x15ec38545fb863e 0xf4c1dd46018a62) (w 0xd4c3d582a091d3 0xb4c3cb43538f6a 0x34e16180d28f2f 0x166239fc73f0ce1)) (q (w 0x166633c867f0696 0x1b2448e48eb8d06 0x652364c6810d0e 0xa142e28289094e) (w 0x14443408687094f 0x19d2476c6850a2e 0xb4c08e82cb0a6a 0x19fc33b828b0c9a)))))) (q (q (q (q (q (w 0x158c3cf42cb88f2 0x9f416586790f82 0x1b24476848d0a12 0xa142e28289032a) (w 0x145c28886810d0e 0xeb229ac7410d0a 0x14d420d83630e96 0x9f416586790f82)) (q (w 0xa240ca86c9075e 0x12343a082850b8a 0x23b428485170d02 0xb2e34285110d0e) (w 0x2ac1ad803f0ebd 0x16ec172888f0fe6 0x1b7c2968165001a 0x1ee415c81150fb6))) (q (q (w 0x70c3b0403f8d9a 0x594136803d001a 0x1c0c36f852d0fb6 0x163a01ec00f0fc2) (w 0x19da055c3850712 0x44c0e082730b6a 0x145c3b6867c8573 0x16842c842e58d0a)) (q (w 0xc6c18b858e891b 0xc6e2718684862f 0xb2c34082ed0d0d 0x13943bf45358a2a) (w 0x11022b1c1d10f96 0x1b32218c4e50862 0x23a2220c51507ca 0x170447546c9823a)))) (q (q (q (w 0x82c3be81a28b83 0x160416585c08347 0x1dfc21f84e509c6 0x44c09e804f0416) (w 0x19dc007817102e6 0x1cd22e0c7a70012 0x242e087310ac6 0x144c2da45638f4e)) (q (w 0x9dc33b80a50226 0x7042b382210d02 0x158c01082a90416 0x2922b1c17302e2) (w 0x237c24f40a58a26 0x168c2f58343061a 0x1a0405286df0d8e 0x88401c8213032a))) (q (q (w 0x18410681ff0432 0x1ec00481390cf2 0x2962b185f900fa 0x1394343826b0d05) (w 0x245c0ca89210512 0x14bc14b879b0572 0x1b1c28785bb0c16 0x19dc32685f90dbe)) (q (w 0x2409b81390cf2 0x2942b1807d00f6 0x138c3fb880a8573 0x1c122e0c2cb052e) (w 0x157c41847038992 0xf3420e841f0f56 0x1a0c1a588eb111e 0x170415c455f8cf2))))) (q (q (q (q (w 0x1cf40d540a5814a 0xec434286830abe 0xaac31042b9823a 0xd2c38186868abf) (w 0x19f427286830572 0xb2c34285f90abe 0x139410086828573 0xfc4343855f0cfa)) (q (w 0xae433c86e9079a 0x1a140b780d50bf2 0x168c1a142b98596 0x1e5c23c86df120e) (w 0x7fc33f871d0cf2 0x19dc13a88970382 0x193416584df0572 0x17e403c862b00c2))) (q (q (w 0x5bc371863d11aa 0x1f403d8009014a 0xb4c2ae42b98ac6 0x19fc38e85c10cf2) (w 0x9d444b81c103fe 0x240b788d50bf2 0x1576341807d00f6 0x1b7c42f80390b81)) (q (w 0x17e42d785b10dfa 0x1a0437e83aa8073 0xc4c1998687061e 0x108433c83f10c06) (w 0xe041c1834b083a 0x157433b803906fe 0x138c341867d0556 0x5bc06a82b909c2)))) (q (q (q (w 0xe6052856300c2 0x1a12052c35505c1 0xa5c2de82510e2a 0xa0c0ca82190b82) (w 0x3542008687050e 0x16a40b786e30c7a 0xae601c86c30cf2 0x22bc20f82fb02b5)) (q (w 0xb2c26f855e8667 0x157627284e10cfa 0x2cc19982b90d06 0x1f400480d50dc6) (w 0x5c42d4847302de 0x3a2059c0390bf2 0xd2c1c081ab0556 0x16cc297826c81d3))) (q (q (w 0x7042ae868301d2 0x18f406a80210416 0x1f447e867902e6 0x2cc08988910262) (w 0x9ec01c85f90cee 0x88434040398072 0xe433d851b0b82 0x3a42d885f90dbe)) (q (w 0x146c29a40b38c7a 0x88c24c868081d3 0x18f40c282a9071a 0x2ec371864d0012) (w 0x11cc36d81730a3e 0xe433d80e900f2 0x3a436841ab8bf2 0xc8415cc5f90553)))))))) (q (q (q (q (q (q (q (w 0xe433d81ab0c56 0x23f437c851e8667 0x61c31e864d11fe 0xe433d81f70312) (w 0x1be434480088703 0xe3431e88ff11fa 0x6ac31583810666 0x6ae01c867b03ee)) (q (w 0x224432683d30f25 0x1b8c0b743338226 0x3a447e83330b52 0x19e42fc80390cf6) (w 0x1f419945358356 0x2cc06a817302de 0x3a40d586790a6a 0x2ce2fc80390cf6))) (q (q (w 0x5c20d5c7c90b21 0x19e414081ab1022 0x21cc0e9867f014a 0x3a40fb8007026e) (w 0xe427087210cf6 0x2cc34184e50cfa 0x23c414d805e814b 0x64010845f0136)) (q (w 0x8242558009033a 0x854205822303a2 0xc8418f862b0d02 0x19ec0fb83131022) (w 0x1a0c27084e50072 0x2200cc0a50166 0x1c8a010c0a511f6 0x8204dc0e90502)))) (q (q (q (w 0x26c06a80218e6a 0x1384390867b0cf2 0x139433e82ab0072 0x26e00c80b30d06) (w 0x3543e683811171 0x6404d813f0042 0x1384390867b01d2 0x139433e82ab0072)) (q (w 0x157a00cc0b30d06 0x139433e867b01d2 0x2cc34184e10e42 0x6433b800f0072) (w 0x7dc40881728043 0x8406a80390cf6 0x8406a808a8137 0x6ae00786d0814b))) (q (q (w 0x5cc326807d1121 0x18ac0d5818702de 0x8406a809b014a 0x138439080190cee) (w 0x19ec07480b30d06 0x21e433c40198072 0xe642588a08043 0x138425d879d078d)) (q (w 0x7cc28487c28137 0x2ce28986de814b 0x17a074c21d033d 0x27e04f80a1008a) (w 0x1c0a080c505c1 0xe741d184da8357 0x17d447f8648842b 0xa06353865d030a))))) (q (q (q (q (w 0x19b2199c2170329 0x5fc32141e783ce 0x19ca1c0c6690d3e 0x102e335866d0f0e) (w 0x159222fc38d0c49 0x216a25dc8a90ea2 0xbd402344db8556 0x169c47786a2808f)) (q (w 0x139637086e485eb 0xc3a1bac3d106e9 0x1a431545358646 0x158e10f82968abb) (w 0x1c022c8c5ef0e65 0xe2c20a45618ac2 0x10741b588628b4f 0x16ce36d80088b5f))) (q (q (w 0x23ca2e0c8ff0bce 0xfdc42a45f58a2a 0x189628a88e687ef 0x22ea324c00f1165) (w 0xbf4179465d8a36 0xe661ed839885e7 0x20921dcc00f0771 0x3c0fc46898536)) (q (w 0x8561d2821483f3 0x153234fc5150fc5 0x1c01c454d8a2e 0x32628b80c88073) (w 0x1c3201fc00f007d 0x50c12a46e18a2e 0x126628d849884ab 0x1312302c00f0c09)))) (q (q (q (w 0x116c256409b8136 0x12b609f86e888b7 0xcb41b1884f0f81 0x1a72262c88510a6) (w 0x18d234dc69b0a22 0x220a31ac6370a22 0x7cc29e43f587ea 0x89c43d453d83e2)) (q (w 0x1a3c2888690844f 0x1cb4288865a8d23 0x1bda372c69b023a 0x18e237bc31f08f6) (w 0x18e636886f30882 0xfd2379c5a10f09 0x13c430f43f58b42 0x1b4402c87b889e3))) (q (q (w 0x1854329864080b3 0xb7c3b588c48c83 0xa9c2a782bc8ca7 0x153e0e6888c854f) (w 0xaf615e832502c9 0x1fe002800700fd 0x1aca01fc3d3007d 0x1c2192c6a50932)) (q (w 0xc32038c6df0a5a 0x87419945e58bca 0x50411d846e843b 0xcce14185b68477) (w 0x19f2018c031021d 0x2174185410f8da6 0x106418c844c88df 0x4d43614415882a)))))) (q (q (q (q (q (w 0x199c13d8614826b 0xf6c1a986648c2b 0x1c943378733079a 0x19ac15f87e10ec6) (w 0x19b439f86730186 0x30c32f89168187 0x9840d781bd02c2 0x87c2b1864b032a)) (q (w 0x7dc13b827b04f2 0x30e13e861504ce 0x5862a283350975 0x1f621a9c737110d) (w 0xd4c06146158af6 0xd4e222849c8187 0x10d41668423101d 0xc2e37e85db0616))) (q (q (w 0x97c3e980310e15 0xff41fc84010322 0x1bbc26f82e48063 0x128c22e419184a2) (w 0x195a12fc4210582 0x27a160c63102f2 0x18aa017c229005e 0x27e36f852d1006)) (q (w 0x18aa1fec1c50b69 0x109c43044358c32 0x121426b824688bb 0xf3e1e78678848f) (w 0xe4633883910c75 0x1b4224ec9310cfd 0x22a420f44a38716 0x192e2d183108c77)))) (q (q (q (w 0xb2232bc6e7112d 0xf4422941bf837e 0x4c41ec851e8593 0x199419b866a87a3) (w 0x19c33643378cd2 0x66444540678c66 0xf662bd86068333 0x13120c6c5890319)) (q (w 0x133c22e44c587e2 0xb4c29187bf0ba6 0x6fc27d42d585aa 0x11761c386d6837f) (w 0x652267c2790ea9 0x1e6c13c8523837a 0x148a267c4cf052e 0xc9a291c2970f36))) (q (q (w 0xe2c2fa46078db2 0x11b623688708beb 0x15922b0c22b0ac1 0xa42245c48b0a12) (w 0x180c3bc4509874a 0xc4c41445658b3a 0xb4621f82d08c67 0x152a32fc31f0881)) (q (w 0xc220d9c18f0366 0x812184c34d01ba 0x7360e6821705a2 0xf1a10bc17d1139) (w 0x236c08983450c1a 0x182c2ab85b102c6 0x1b1c28786df02ee 0x58e00586790c9a))))) (q (q (q (q (w 0x17b215fc4c9057d 0x146c33d42d18442 0x131437f451b8d02 0x238c00d8080898b) (w 0x39a040c16f02e2 0x20401487170176 0x2ee13e83288053 0x9e40ca822b0ead)) (q (w 0x144c343460d900e 0x98448245138d02 0x199e05d82770c1a 0x2ec13b85c50a25) (w 0x13ea05dc667052e 0x97e14b84dd04be 0x1a1205dc0bb0651 0x1a1a28bc6810a2e))) (q (q (w 0x1a1228ac67b0a2a 0x8f2333c6870a22 0xa9a060c8350182 0x172c20f423d82f2) (w 0x19be17682ca8b97 0x652359c2ed0e81 0xebc1d3879b077e 0x1d4c3ab43bf8866)) (q (w 0xe6433c46d184ca 0x230427b864d0daf 0x1b44130867f0d0e 0x1b4612585150176) (w 0x12a422183130bb9 0x1a44444868d0bda 0x13dc0ca81e903e6 0x92c368869104c2)))) (q (q (q (w 0x133c14b83bf0a2a 0x1ab428886aa8497 0x17764438713077f 0x1774346c2d90329) (w 0x3322eec27904ee 0x15943f646ab8496 0xa1c32d83990d36 0x177434880bb0a46)) (q (w 0x1abc12585ed0a2a 0xc32291c6ab0a22 0xb4c136806b0f2a 0x89c34d86e50626) (w 0x1e6c3f681950aca 0x148c35888c10d22 0x1aac31a83bf0e26 0x145405d824b0bba))) (q (q (w 0x6541d786d08497 0xa5c3cd82870dda 0x63c306828c877f 0xa341138194851b) (w 0xb6429e8194844f 0xa5c1df8227074e 0x145412583390f36 0x6540f984ca844f)) (q (w 0x92e28a824b0f36 0x1e6c14b82d90519 0x1b44347428d8496 0x144414b82d9075e) (w 0xa3413d824b044e 0x19dc1cc864c844f 0x13dc33c82770506 0x89c33f85c50d0e))))))) (q (q (q (q (q (q (w 0x217a113c5150176 0x199a125c41f0626 0xa363598227844e 0x89a1ccc5e508cd) (w 0x1e7c22d43bf90da 0xa341fc80a50e16 0x29611383bf0456 0x8ac26683af0051)) (q (w 0x19ac16082a68053 0x18b411e8650854f 0xa9c1cc82d3072e 0x172c20f83130672) (w 0x2ec0fb80290cee 0xa2c13e83bf051a 0x89c052850b08f2 0x1414115850c8053))) (q (q (w 0xa3411383bf0052 0x2943d686fe814b 0x89c14680290a0a 0xa6113828d098a) (w 0xc0433c81130dd5 0x21f4189806b03f2 0x19dc2b6862b041e 0xa428d867f0d02)) (q (w 0x144c014851704fa 0x51c0b840298052 0x122c44040a58f4e 0x138c270842f10fa) (w 0xc7205dc5130052 0x15b420e85290daa 0x144c27083f1110a 0x12240ca40bb8176)))) (q (q (q (w 0x1e8c12f87f504ba 0x138c21784f705b2 0x22d20a3c889095e 0x2ec295814709ea) (w 0x51e33380bb8052 0x212434141f9850a 0x8f61168538844f 0x7e413287a90329)) (q (w 0x2ec28b41f98176 0x7e40a386a904bf 0x9f41b0428d8052 0xa3412f8457048e) (w 0x7dc05d81f9028e 0x1eb442940bb8052 0x12142ce870b0dfe 0x199c01485170176))) (q (q (w 0x51e11583ae8053 0x1400b87430215 0x17a404a82c30066 0xe9c148841d0842) (w 0x2ec0148263074a 0xa417685148053 0xa43a080290a36 0x2ee03487848053)) (q (w 0x71e0e382d708d1 0x86433785bd0a2d 0xa240148675032a 0x211c33a41f9850a) (w 0x8840fc851284bf 0xa36014867503f3 0xa433a85bd1129 0x202a146c28d0596))))) (q (q (q (q (w 0xa34165829703d2 0xa9e09e85a8851b 0xa433a81f90519 0x7e630c81188053) (w 0xa3609f86190101 0xb0613c88410101 0x2222165c0290abd 0x1a1c33c83db0f26)) (q (w 0x44c350892d075a 0xe1c13b828d0582 0xa4063814901da 0x1fe44208528818f) (w 0x31e13b8279018e 0x74c45688c510d1 0xb064398682851b 0xecc3dd860b0961))) (q (q (w 0x1c216bc0290d8e 0xa1c32040718052 0xa436f430182ba 0xd860148818863b) (w 0xe5e01483cf013d 0xc221ccc02909e1 0x205c18641218242 0xefe3a981908613)) (q (w 0x1a1c33d83e50f5d 0x1a0a1fcc6810c9a 0x12f4341445b8dce 0x11a625f868288cf) (w 0x106211fc4af047d 0xa427644198052 0xd5e25783568913 0x1a0a1aac3550d05)))) (q (q (q (w 0xa424f448b8982 0x12c60148502893f 0x105a25ec02909fd 0xa420944178052) (w 0x12fe01485008827 0x1282260c4af09cd 0xa43a444a18052 0x10be257842e8997)) (q (w 0x175a270c0290f71 0x135c34144e78052 0x57e014815e89af 0x1b2a276c0290d8d) (w 0xa441644f18052 0x13fe014850e89eb 0x1f82280c0290c39 0xa430f45038052))) (q (q (w 0x142e01485cc8a0b 0x9aa286c0290fb5 0x20e4341426b8052 0x144625788588a1f) (w 0xb6a289c4af10a1 0xa443342db895e 0x145e25788308a2b 0x2152249c0290925)) (q (w 0x10ac341451b895e 0x148e257884c8857 0x137229cc4af0f95 0xa426c44dd895e) (w 0x14f6014886089b3 0xeca2afc0290d99 0xa423143b38052 0x9a6014826888c7)))))) (q (q (q (q (q (w 0x1a0a29bc0290a6d 0xa4149459d9132 0x16a601485b48527 0x9122cfc0290b3d) (w 0xa419542458052 0x16d601486048657 0x1c22261c4c30d05 0x12bc12a45cb8052)) (q (w 0xee601483b884ab 0xfda179c4af05e5 0x12bc2f843f7895e 0x175e40486828b9b) (w 0xd922eec0290f25 0xa401e4365895e 0x172601485c8807b 0xfa2aac0290aa9))) (q (q (w 0x12bc01c403f8052 0x1236014848c8073 0x18822d3c0290b4d 0xa41ba45e58052) (w 0x17c6014863886eb 0x16ba0f3c02903cd 0x12bc10a45af895e 0x1660148058842b)) (q (w 0x1bca04dc09b0d05 0xa446b44af8052 0xfd601483f48c0b 0x1afa04fc029013d) (w 0x91c341460d8052 0xd4e0148352848f 0x1392137c02904dd 0xa420a44e58052)))) (q (q (q (w 0x8ee11d8682882b 0x181a1fec02907f9 0x195c34146078052 0xb5601482d48c3b) (w 0x58a251c0290945 0xa423541638052 0xa601485a088d7 0xc72267c221099d)) (q (w 0x16862fc83db0fa2 0x9b230fc4790961 0x118e08e83db08c6 0xc03d81d50345) (w 0x141421284768347 0x11de222802683ab 0x19ea0d9c1b90365 0x1a1a0dcc6810932))) (q (q (w 0x1772310c6850402 0x61434f4635823a 0x60c3da862a8c73 0x19341f282008c83) (w 0xf9c129889e8caf 0x8043c484bd0912 0x17e432683830196 0x124c30585fd0d0a)) (q (w 0xd8c28846678cee 0x21bc435866f8f82 0xf4c33c83cd0822 0x12740d346838c9a) (w 0xbcc2ec88010cfa 0x1a042fc866f0a02 0x1294427466f89d2 0x16242ef866e894b))))) (q (q (q (q (w 0x12941ef83e30632 0x106418986810d06 0x19341e986790706 0x12961c1865d079a) (w 0x17e425284ed0b85 0x197647f85b2894b 0x18f42e0c5c10c55 0x5ec0c281870cc2)) (q (w 0xf4c33c84a50cdf 0x19bc27043d38c9a 0xf4c2fc864d0706 0x18d413e8676894b) (w 0x19341e984a50cf2 0x206c31e43d38bf2 0x8542cc44a58022 0x4741eb8487094a))) (q (q (w 0x21e413e86770c6a 0xc742d885bb10ea 0x17e432683830cf2 0x144a10ac3d30cf6) (w 0x1ba21e1c3c306c6 0x8541f883c30782 0x21fa1e0c3d30cf6 0xfc41ebc78f05e6)) (q (w 0x12961e9867b042a 0x1eac26280750e51 0x21dc09c800902e6 0x129428b82f30fa6) (w 0xf0c1e083c700a2 0xf4c33d821507e2 0xb404b43c181aa 0xa1403a820d032a)))) (q (q (q (w 0xc4c3408529093e 0x2444284c50e1e 0x1dbc3b286610272 0x9f41a28677078e) (w 0x17ac29685b106fa 0x1f4c31e84ed063a 0x145c023847905e6 0x17e432683830b9a)) (q (w 0x19ec10a83f10786 0xfc41eb83c107a6 0x25e1e9867b042a 0x1e3c1f787910785) (w 0xc742d888750cf2 0x198210ac3830bf2 0x18f40bd81870b82 0x85433d86390d3e))) (q (q (w 0x19341c188750cf2 0x25c343831d0b62 0x8b41fc42158bf2 0x18f40c3862b074e) (w 0xe0c33d86390d3e 0x19d2179c6870c9a 0xf06004807d80fa 0x12408981390b06)) (q (w 0xb6c0b9816f095a 0x13fc29783ef0093 0xf6c3c185dc8273 0xe9443b81390cf2) (w 0x85406a82f30f1e 0x17e404b86870c9a 0x18ac19c86808273 0xf9c02a8295083e)))))))))) (q (q (w 0x53c0a684bd079a 0x94c077816f0226 0x18f406b80db01e2 0x19e202ac0d50d0a) (w 0x1c641e683db0092 0x193402a87d30c9a 0x13fc297860b0a92 0x13b42fe84890352)) (w 0x4e434287890196 0xe0c2fc80970d0e 0x4981aa 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2140056527769685803014),(5,1294399),(7,516155),(12,1433759),(16,1540350927046377542),(17,933959),(19,13208386729564038815782),(20,2744382),(23,64080743203938902759145617),(24,1139534415615303833),(26,8597119583838369095820),(28,1058448727440711795),(30,264937001981552239853894320146),(31,3579078210303484485661),(35,111611974221965),(36,8302012201710081957911),(41,9335137998015013798062),(43,1134986279256858705),(44,76168082668444313947979808),(49,256733769015558168),(50,15100256337),(51,8855148803294063091727),(56,279249017567961114),(62,87420772081710),(63,86871284777103),(64,783713756672884880),(67,87421711663243),(68,96217939026059),(69,96217938968721),(70,9298240006267967332527),(72,114910240563337),(75,139102784815219),(77,8338914725095779025010),(78,515044718053547159299254501514),(79,648552433349550106),(82,8043618173089699971210),(85,224306882355276),(89,235303877877822),(90,14020088512500852285469),(93,1504264404861181969),(96,102266997989535),(97,6899870500373311791134),(98,1053958323832209555),(99,623994323650885639916707094553),(100,62481180038146773838015939080303616017),(101,136347831410803),(102,2039910),(104,66498742214450520209424524),(105,63173790476715710720688274),(116,1085494515534741673),(121,82209907469565501607387150),(122,12550865041),(135,188031924109394),(140,9664061455),(144,104584702257691366313418771),(149,87421711753363),(153,1058466873409249419),(154,123709756498077),(156,136903761559667),(162,981871590655615111),(163,16174620825),(165,123709286916241),(168,123157852962846),(172,8154397726069675401352),(175,3357676757271211130911),(176,136904298438801),(177,3205006992452617458615870902444054),(181,1058466323049701515),(186,986404327542382734),(198,503638009949164751317350483943600819634216),(200,13873068562593424441457),(204,2535600817311215543857482782072871),(205,31131758528153741401669642),(207,1040428282691272873),(209,1058472368014614667),(211,108816532174566936611143752),(213,1053962721878720659),(216,8560329705973257412745),(217,1053970418393014441),(218,1053944579802652841),(220,1080987061777317920),(223,75264635254997320633229446),(227,1630361895557357579),(228,17531121683048928624328710),(230,1085496718316134573),(234,4243237584543737692202),(236,837765199746654367),(238,70729023428980979902242951),(241,1414190210337841178),(242,8855148803289835233310),(243,111230030553349177599197214),(245,8670987639222433071242),(247,918831641232777354),(250,138554573168781),(252,98967925153807),(254,91277847263391892178780174),(256,563016481593065534),(264,127005338452137),(267,10551816850382868627473),(270,132503232192687),(275,8707921675711766282354),(279,68009899714159784504950952),(283,871585959134209445407457288224),(285,9003069574291767058546),(286,16175079569),(287,98968060182643),(290,2515318406800869481697668424515616),(291,76473450479738444485828722),(293,1504325985364664334),(298,986391132329042035),(300,8080516174183870578843),(303,16711491630),(308,58827831918639),(309,940939013525403965817992208413),(310,172627285327898),(311,481917599077490714),(320,76170591763440750052737057),(326,1058448728514576526),(327,846851936383459498618415382608),(328,123709555024025),(329,25840670990358),(332,220457719136328),(337,101716571029674),(339,120408268595339),(340,436897547735777312),(348,53332220182560),(350,708167595791297905581151739918),(351,4612231017211802509374),(352,842266599142613106),(356,4612231007314721243198),(357,56630754918422),(359,1523775),(360,1135039612953886895),(362,20771520163811004558438385790922932230),(363,37783175028475312564822042),(364,16712081577),(365,1058469622188712051),(367,8670987648018593210506),(368,1053962723422060682),(370,13873068562588591915064),(374,16980582641),(378,131956428898385),(384,1008901434487611423),(386,12765561280205942898703),(388,100948663623589305155469326),(389,8620648075875979903781224093188166),(395,224307956056145),(397,1892472),(398,3506238),(402,74962256262134682551304224),(403,911161652310523858267926855728),(404,128655343083563),(405,508963936658645009),(407,136904298954897),(408,132505379938449),(409,1008905832937685025),(411,916146359718113004726369271838),(416,10200801303),(417,1504330924509757454),(423,4243124977508542398470),(425,4464621029225822289934),(426,120410684416114),(427,116562393710707),(431,4612194984013112664081),(432,279240771163602961),(434,8634062599486658658419),(441,1121530463204868265),(442,37782510941169116273442847),(448,8486511167094544711713),(451,12550807727),(455,13651108582381641228307),(456,1116979579207753758),(458,1585333595798052896),(459,8043618164837053628447),(460,56630218047502),(461,15200662114420969373776),(463,136903761952921),(467,16711549081),(469,233104854622267),(471,11812544665),(473,3959832602),(476,409860003831472150),(478,132506923262127),(479,13873068562593424277617),(480,716152614698434606),(487,119859249930267),(488,120407194837127),(492,1013430327178371217),(501,37480131907821365445066780),(506,8634112174262502014990),(507,9335169526510470668403),(508,9298240000215954948158),(510,58827831894042),(513,139103053611165),(514,87421240958991),(515,1135030266232520905),(516,1135030266232520860),(517,911200040096166688525550100510),(521,1585320401323098192),(522,15054128499941815549984),(523,1585320401323032608),(524,1585320401054597152),(533,76171182131349938308202610),(535,15436898419),(536,1053969871657287846),(538,12081045520),(539,563013731606028350),(540,792729753027199111),(541,9150670557278186635437),(542,1049465718582927530),(544,4612122911575868964893),(548,1824026575072108616),(550,1837537373954220104),(551,1058470171944280203),(553,544988887400448062),(555,76473708761182573151494313),(557,842271545871089778),(558,129205167054990),(559,684626314707804176),(561,940939013525403961419945697309),(563,15235440754),(564,15235178610),(565,940945655644524570919362306096),(566,8892389116447653453993),(567,826975986208353579167042306118),(569,96217939001489),(571,108203325485551235583762470),(575,1751932692720738310),(577,33853944816845430664527916),(579,1558308699096301594),(580,1693419988130267224),(581,14161436786),(582,481941791085035582),(583,9335151511563212128465),(584,4612194984016132833342),(585,3383355),(588,508960090112901152),(589,4612194984015730008106),(590,128658296430691),(592,1657386792259289136),(593,544988886594994208),(595,16980517100),(598,1013430877135790239),(599,508963386902585358),(600,208915598770268),(602,1657386792259428400),(603,13651153631026661179442),(605,1121520015696437393),(606,208915598835820),(607,208915598835804),(608,16644882547),(609,623994324019964650324212531314),(610,139104395993307),(613,279240771163570190),(614,132506252443793),(615,1135039612953518255),(618,183624683593798),(619,1139540463198052466),(620,3394610777814538248221),(621,1540294301392265238),(622,16443482227),(623,16644243545),(624,436899747295903776),(626,3357586677029776121870),(627,34156139369264188121284678),(629,123709554925713),(630,3383358),(631,123705595469969),(632,544999332492329016),(633,716158662683549838),(634,931039717331005828323848421448),(635,136905372737755),(636,136354475475033),(639,3539006),(640,3440702),(641,3407934),(642,3473470),(643,1135039063265132714),(644,136904298537113),(645,481935743771099198),(646,279240771163602966),(647,1062978720179503218),(648,8634067138824843657331),(650,517970588104065086),(651,9335169523761758806131),(652,547222695745580433061920735368),(653,9335169526510537777267),(654,213856219643910),(655,120407194837134),(656,1049465168827113642),(657,842266599142604915),(658,224851335921670),(659,224853617901608),(660,131955691233424),(661,136905372737756),(662,3514655),(663,3547451),(664,123709823328401),(666,1504264402646474766),(667,3579078221850168524829),(668,842269347921617011),(670,522480785270915134),(673,136904298856652),(674,136904298856605),(675,213862125977699),(677,8633913992795529773222),(678,4464621029225822404656),(679,8671005639326553186472),(680,2810143),(681,279795607368001193250025349137),(682,481939041164967978),(683,3547423),(685,3350817),(686,9663930383),(687,436899746759032864),(688,1085491219483164841),(689,12349464721),(690,132506252435609),(691,12081045679),(692,1504258906900520977),(693,3481903),(694,139104932864145),(695,3547439),(696,3186995),(697,11342651537),(699,1121528813467705501),(700,76171182126769912890646554),(701,123708548259985),(702,120407194837142),(703,9298140851200600817696),(704,129207784136843),(705,1414258938337419290),(706,1085496717980950733),(707,9298276025712023183453),(708,222656742391880),(709,4612122917624927993888),(710,4612122917624391122976),(711,224306009833544),(712,940910600448647946072283291755),(713,106394622792077815088644128),(714,1121524412400894064),(715,6937411063155642406598052764287007),(716,1558374128561315866),(717,1117016416606290072),(718,1058472919582457970),(719,106394770402078996147478560),(720,563008783400542234),(721,3514703),(722,3187027),(723,1585333595798208544),(724,3959767066),(725,12765709912188456787997),(726,3449175),(727,1103505618529640563),(728,3514711),(729,986375739367628934),(730,8043483010116975058958),(731,1008893188419747873),(732,102816082550923),(733,3514715),(734,16711549097),(735,16174743697),(738,16174710961),(739,10603585551),(740,3357586662186302021646),(741,544992735422562360),(743,995412625906122888),(744,8633918497494601515146),(747,70729060313450380912541810),(748,3449191),(749,3481959),(750,517964540789899290),(752,3416427),(753,65591937160266257146192015),(754,48383209750550),(755,87421443252359),(756,995414277253963912),(758,1135039612953886896),(759,1135030266030686301),(760,76168082704473110430072864),(761,711654512695975969),(762,12987070844371908952093),(763,3449203),(764,63),(765,4612194984015662923824),(767,1099002567986659442),(768,139103321661585),(769,123709890977992),(770,1711436585663029293),(771,309521583996730918268999991344),(772,123623216872446766140735498),(774,74962255937862865265344544),(775,990879339733221515),(776,9298167934925336166493),(777,16106922065),(778,1013430326641500305),(779,129758144315435),(780,12081045649),(781,11812544649),(782,71031291772857637833588850),(783,208923115102300),(784,1135043453257482302),(785,12765709907790410276893),(786,12987070831177367224352),(788,711654513233231905),(793,183632468762698),(794,4243165518150855254045),(796,4612122915973915451417),(797,123709018407069),(800,8302025737789476413465),(804,10551803340134145040398),(805,235850210787342),(807,114856808354507320143347802),(809,8670987648018593210537),(811,5755947167478973210686),(814,986375739837390982),(815,4612194978515755728925),(819,614083850574154135671711604761),(823,120403033071645),(836,1117025214175879373),(837,8486484160886587252763),(838,136905372369068),(844,1080983763846643793),(847,4612122915973915475997),(848,1135030815786868892),(860,1504264404458881094),(861,14832836817),(862,11142342353119804121105),(864,3449209),(865,123709756252314),(866,4464634545523806371902),(868,12765583798203610259485),(871,96768432914478),(873,188023401283666),(874,119311240405195),(875,8043343424918617669661),(877,120407194738827),(878,1058448728514674830),(880,4464621029226359275576),(881,87421443301514),(887,12416549017),(888,1121520012542247048),(890,16711491729),(891,4612194984015662678045),(892,716152614698401838),(893,3514721),(894,3481935),(895,139104395993304),(899,1135009373028253852),(901,139103322218696),(904,26598950854932932344356878),(907,783713756404383878),(908,1711436585998639196),(909,716157013348991110),(910,128657558593683),(911,16643792985),(912,16644833369),(915,12416393274),(916,9150666048178987663504),(917,213310893555784),(919,102815008759955),(920,102815008776326),(921,1711436585461702748),(923,11745435801),(924,3383631),(925,846785444577869421181997219910),(930,1139543212648308937),(931,9150670557827942449320),(934,708177872841365309530366246959),(935,1135039063399211180),(936,123708816728209),(937,136351858401432),(940,94018915745931),(941,1135009373095297180),(942,104580717184511244448808986),(947,138550948733084),(948,990912328639144095),(952,123709018439833),(953,123709756219537),(954,2040035),(955,990912328639144083),(956,132506252443801),(957,11745468558),(960,1585329197751697440),(962,1504264404861067278),(964,4612231017210124419128),(965,121510599155912),(966,9150670557827942711496),(967,136904298930380),(972,138554573168849),(973,1482928),(974,16645005533),(975,132506252378321),(976,87421510361227),(977,15101264077),(978,136354543018136),(981,15101296841),(984,95667175546895),(985,120410617782426),(987,1135030259722166361),(990,409873200857022470),(991,3357685765020355543046),(992,1053963273782313164),(994,71032767710572707816292511),(995,132506990739625),(999,10551947470165694996502),(1001,123709622419609),(1002,186368428949510),(1003,10551803340134145040406),(1006,1058466873409265803),(1007,12349415569),(1010,409873200924123146),(1011,16174940329),(1012,87421376118918),(1013,13208413754460270772294),(1014,9298276008123595718808),(1015,129758144053323),(1016,123709823746201),(1020,15101239504),(1021,98416962257043),(1022,10671538191),(1023,1058470167917576331),(1025,10551816850933027127313),(1026,563012083009683518),(1030,53199082445646305766228104),(1031,9298240006267967611082),(1033,792729753094414482),(1034,3357685765020288434182),(1038,1085491220087242909),(1039,1080965077316993168),(1040,15201234135895679631440),(1041,120960976511003),(1043,16174719121),(1045,933990),(1047,1139543212648169617),(1049,123709555286161),(1051,132506722107537),(1053,15090940898555117887506),(1054,16979951784),(1055,103375628089504463544025158),(1057,16980050065),(1058,102266259726495),(1065,132506252443860),(1067,842269349062525062),(1071,183625354706958),(1074,1540294301392265304),(1078,2072744),(1082,1540294300586934294),(1083,10604445719),(1084,1540294300586934342),(1086,139104932864208),(1090,139103322202320),(1091,1532072),(1092,2039922),(1093,37783396502006285545832488),(1094,1035924683063902376),(1095,12765561280206010277917),(1097,648596970684858415),(1099,1058448728716075162),(1101,1558304301117038618),(1102,10551816850933027094545),(1103,37783396483989687744757812),(1105,716155363745603673),(1106,1842004685268148230),(1107,1824007878944710662),(1108,123709890822301),(1109,986403780672577695),(1110,102816485294234),(1111,66498447057536491931697290),(1112,86440483710397902728904721),(1115,102815008792718),(1118,28110587807869520008265734),(1119,11544101021),(1120,1376413),(1121,15503982681),(1122,1058448728514699406),(1123,1892466),(1124,123709823811729),(1125,139103322177693),(1126,96218677100583),(1127,139103322177681),(1128,15975159617400802197518),(1129,986407629500252314),(1130,98416425255046),(1132,9187577545777718304952),(1134,235850747658262),(1135,129204025663563),(1136,12550799513),(1137,10201784459),(1138,132506251927705),(1146,1085496717980573866),(1147,1504264404458881038),(1149,96217938968711),(1150,96217938993287),(1151,120407194804371),(1153,711653962940539014),(1161,87421443227783),(1163,101716571013289),(1167,126456253702278),(1168,8486335536606225973407),(1170,1504261105521393678),(1171,138544975421531),(1173,1135028616763613340),(1174,9298172442927037055132)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574498,get4 s2574498 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574498 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x159433f82bf0d01 0x1c641ed867905b6 0x12443b80558fa6 0x1a14276860b0c9a) (w 0x17e404b86870272 0x25c32b86868093 0x3be09c86850bf2 0x1934276860b00a9)) (q (w 0x1a1c34280ef0cf6 0x3c609c85f9012e 0x78c157811b1179 0x94c333852708a2) (w 0x19dc2ef80f10c7a 0xfa43b4858f0b12 0x193438c84bd079a 0x6a427f852f0c16))) (q (q (w 0xadc43a86790f12 0x17f434284890bca 0xd1409c80cb09da 0x19ec024837d0692) (w 0x1a1c18e85b101de 0x3c61c185f9012e 0x4e434281630c79 0x3bc33d804910ea)) (q (w 0x25c343831d0b62 0x3c433083830bf2 0x1a14077867b00aa 0x1a1c276860b0272) (w 0x12632685f9012e 0xd3c23f806d02d1 0xadc15683490e56 0x16c429685e506fa)))) (q (q (q (w 0x157429a4055863a 0x15943a886810c56 0x16c42d186610042 0x15d430285468043) (w 0x14f4119825700c6 0x841bc82ab096e 0x198413d867700aa 0x14042fb860b063a)) (q (w 0x13b42fe84890352 0xe0c00587890992 0x1f4c171804901da 0x5f407981668043) (w 0x1a0431587b1092e 0xa5c2e286190432 0x18f414188c1097a 0x182c29684890042))) (q (q (w 0xc7412885330bfa 0xe0c264878909da 0x8600586610092 0x14b425d82170c55) (w 0xe941a0863d063a 0x2c01086850742 0x1a1a010c6610092 0x12401080558516)) (q (w 0xbe41d285168043 0xe8c45487d30c76 0xf5414c40638092 0x38416a853f076e) (w 0x21e425b80110152 0x3b40ae834b10ea 0x16ec2d887d305c6 0x1b1428085f7063a))))) (q (q (q (q (w 0x1a1c06584890896 0x17e427685fd00c6 0x12447286810706 0x18e1d286850042) (w 0xf140ad80b906ad 0xbec03186790262 0xe74454863b05de 0x12401083a30fa6)) (q (w 0xa8417d80d080c7 0x238c2f188ae8173 0x5bc05c829f06da 0xfcc3d5841f02e2) (w 0x23c02e40b98262 0x56c0b681f1008a 0x44c40a8486808b 0x4406a80d7008a))) (q (q (w 0x16c42dd837b06fa 0xd641b6831d0696 0x18f42fc8383053e 0x107c03180b90cf2) (w 0x1402022c0210092 0x33202ec8750b5a 0x1143d583ad0a2a 0x17e403180b90cf2)) (q (w 0x861c180210092 0x1aec20085450c41 0x1242fc8021079a 0x11613d80488043) (w 0x12414587190d0d 0x17e4276860b0d0a 0x23e2e2829680c7 0x112c24082330319)))) (q (q (q (w 0x1a0444f86c5057e 0x17e414184bd011e 0xf7424482510352 0x1a1c065878907c2) (w 0x1241c180630516 0x17f434280210cf6 0x14042fb84ed0c16 0x11602286770bf2)) (q (w 0x1062031c6f51181 0xa1c377408f8b86 0x386145864c81a3 0x1c2c32681850cf5) (w 0x61407040ef8806 0x52c017883c81e3 0x19340c1862b0512 0xa74078867b0802))) (q (q (w 0x3be31e80ef0536 0x3c614486ef1085 0x61c33d803110d9 0x38407780f10c56) (w 0x3be21185fe8063 0x111414b84e70182 0xa1433e86190556 0x135c13e8479118e)) (q (w 0xc4c04b836b06c6 0x233c46486810d0a 0x19ec266856d083e 0x19340bb81850cc2) (w 0xa2c078863d0062 0x3c6222882a8183 0x7e4079c3531055 0xa5c39b820d0cea)))))) (q (q (q (q (q (w 0x1a1414486ef032a 0x25c1d282850d02 0x107c20e87790626 0x60c0c3863d0cf6) (w 0x304315828b0c9a 0x3c424840318062 0x25e01886870bf2 0x111433e850f0cfe)) (q (w 0xe9434284ed0736 0xc4c17c82ef0d02 0x214c1c180210c7a 0x17e43d18641083e) (w 0x1362060c64d053e 0x19dc23c867f0fde 0x19d40ec84b10e66 0x1f7c10f8681110e))) (q (q (w 0xf9437782970b7e 0x61c315817b0cc2 0x182c33d81850c7a 0x17e4018868709da) (w 0xc0c16686c881e3 0x16c13c81f30cee 0x17e418e85bb01e2 0x19e433d81870c56)) (q (w 0x5ec33085e70cba 0x61431e81870c56 0x16e32680c10cf6 0x61431e83a70e41) (w 0x934088411b8cf6 0x89430c80950dde 0xcc41fc83830236 0x61c31e862b00b6)))) (q (q (q (w 0xa7c060867b030a 0x16e32680310bf2 0x19e4060c22501e1 0x104a078c5e70cba) (w 0x17e4276811b0b86 0xc4343867b07ca 0xfe2078c31301e2 0x1bbc0f984a90236)) (q (w 0x3c401885f9052e 0x19e432680c10c9a 0x30629885e70cba 0x134c305889f0961) (w 0xf6c27884ed0b96 0x1fb412887690cf2 0xc434385f9052e 0x1334340836306b2))) (q (q (w 0x107446486850706 0x18f40c2867b065e 0x181a078c64d0182 0x3c410686190482) (w 0xd6434083130d0a 0x2324266841f065e 0x30431e81850cf6 0x193401886870bf2)) (q (w 0x18f43f8867a8183 0x3043158183030e 0x18aa02dc05b0c9a 0x5e431e867b0a62) (w 0x16c330817702f6 0x19bc204405b8c9a 0x193402d80310cf6 0xe9c04a86f08183))))) (q (q (q (q (w 0x254377811081e3 0x2c411c4095844a 0x4741d9888f09a6 0xa5c39384bf0402) (w 0x16ec0788685012a 0xdc4276831d0c16 0x17e43b887d30542 0x1dcc33c857b079a)) (q (w 0x15642b880310d0e 0x104404280ed0316 0x414050409582ba 0xc5c30340b1852e) (w 0x1a0412084bf09a2 0x2c4106822d0c32 0xe9427686850c16 0x25417b82ff0f46))) (q (q (w 0x17e4076818b0ab6 0x16c1e680310d0e 0x3040ae84110c9a 0x22243d24085810a) (w 0x21406087a30042 0x19e431a8888812b 0xcd444386030cee 0xf342fc85430b7a)) (q (w 0x193404a80c100b6 0x112c44584b08163 0x13b41cd84f10c16 0xc4c19c868109be) (w 0x1a1c2fc840d0ff2 0x30402d83cd0062 0x6943428251012a 0x2143cd80b104ca)))) (q (q (q (w 0xcd401740ed852e 0x994076860307da 0xa5c3cd80b10ea6 0x25404280c100b6) (w 0x1fe41898606805f 0x1a1c2fc840d06b2 0x254060805b0062 0x9041168681041a)) (q (w 0x2c6342802f0c32 0x12c425f81990cf9 0x15ac30588c703f6 0x31c33b83ab09da) (w 0x1a043428201041a 0x1842fc80310d0e 0xcd40f782c70132 0x180c36d82b31066))) (q (q (w 0x193402d83cd0162 0x254042863d0182 0xbc10f8675045a 0x180c00180a48133) (w 0x9dc19a80930fd2 0xbc30c80990a86 0x30402d8085012a 0xcc0488912805f)) (q (w 0x98c21085e90586 0x1672042c509074a 0x15342bc867d0bba 0x171410986810cea) (w 0xf3401885f9041a 0x167421d409380b6 0xcfc2d085dd0cfe 0x17a412d86ef0126))))))) (q (q (q (q (q (q (w 0x1aec17b82910066 0x1a141e685f90626 0x1a1c08980e5010a 0x4ec33b8051009e) (w 0x1b8c09e892b0cf2 0x18ac0c1863d02e6 0xc40608171005e 0x19fa019c64d00b6)) (q (w 0xb2c2d0867d044e 0x108417e83830042 0x4f433c80330ee2 0x5c406a86e30226) (w 0xc434385f902e6 0xbc31581830c7a 0xce326805b0182 0x3541be87e506fd))) (q (q (w 0xc01b807b0e2e 0x1a242578680806f 0x226c33f850f0cfa 0x44c17e82f1079a) (w 0x16ec01b86e302de 0x8433c831d0b62 0x108417183ef0706 0x18f404285f90ee2)) (q (w 0x304017862b0306 0xcc030864d00b6 0xba41528482806f 0x12c423184d9061e) (w 0x182c2d185bb0a5e 0x13b418e84ff0cee 0x1be4294849504f2 0xd642e780e301ca)))) (q (q (q (w 0x1a1c2fc83b1125a 0xc4c03083cd0062 0x2442f486ef03be 0xdc35d80330522) (w 0xbc31581830c7a 0x13e326805b0182 0xd4c33f850f0cf9 0x13437c820f012e)) (q (w 0x34c37180e50402 0x159447f86810f32 0x17e402786790c06 0x1a141e680310d0e) (w 0x96c1898061010a 0x30414880910bd2 0x16c01b86bb0066 0xbc31581830c7a))) (q (q (w 0x1114185402f8c9a 0x19f444482ab0d0a 0x14142ee867f118e 0x1a0433c81170b42) (w 0xc4c35d833907b2 0xf3401886870bf2 0x5dc31e81790c56 0x30402d84210067)) (q (w 0xde01786610c9a 0x19dc2c186170b51 0x1e2c2b1867501ea 0x45c3e982fd1256) (w 0x19e401b84ff0a5e 0x18ac02d80330c2a 0x19840bb863d02f2 0xc4060864d005e))))) (q (q (q (q (w 0x186428c40338bf2 0x96c0808103020a 0xdc3e982ff0066 0x5dc0bc863d0c56) (w 0x16c060802f0cc2 0x1d4004402f8c9a 0x15cc460403380e6 0x1b8c0834037805e)) (q (w 0x13e1d7860f036e 0xc4c10780f30d09 0x107c3408021074a 0x1ec433d88e5083a) (w 0x19d402786610302 0x18ac01788c10e6e 0x13e01780d1006e 0x14616180d10221))) (q (q (w 0x1aec01b802f067e 0xcf202dc04f05ee 0xbc02d88e500a2 0x13c17b86bb006e) (w 0x16e1ff877080a3 0x1a0434284af0199 0x23041d7822b08a6 0xf342fc808700c2)) (q (w 0x19ec19081810cc2 0xbc027805100b6 0xea2039c0370c56 0x41c08485cf04c6) (w 0x5cc2be8015080e 0x4ac03986e30012 0x16c33d81810cc2 0xbc018804f00a2)))) (q (q (q (w 0x54c00ac0370c56 0x13e01786e302de 0x4cc06584370cf1 0x19f433f88c709c6) (w 0x19ec34084af06be 0x230420e86770456 0x3f42f4827b052e 0x1ac0b780fb01fe)) (q (w 0x13c044812d0cea 0xbc01886870bf2 0x13e00a80370c56 0x19ec00a81570839) (w 0xbc02786610302 0x20aa00ac0370c56 0x540108051895e 0x2394340855d0bf2))) (q (q (w 0x13c33081810cf6 0x5601780370c56 0xa5c14388c70321 0x17f419c86810042) (w 0xbc0b085f909da 0x56201bc619083e 0x22a435d82c70c32 0x12c201bc02f006e)) (q (w 0x13b4278888b0c16 0xda415985610d02 0x17e41e688a907fe 0xe0c01780310d0e) (w 0xb92027c685034a 0x20aa02dc5fd118e 0x81433a806b10be 0x22bc089826d0382)))))) (q (q (q (q (q (w 0x13fc30785a30a5e 0xcb4429836d063a 0x19dc0d780210bf2 0x13c20f831304f6) (w 0x230414b82510b7a 0x18ac0be8661005e 0x16a027c0150c7a 0x1a0427680210706)) (q (w 0x230412885bd009e 0x13e01785f9052e 0x86433a81f900a1 0x171434081ed032a) (w 0x8401b862b009e 0x5f421a40378bf2 0x202027c0150c7a 0x107446081550432))) (q (q (w 0xbc027866109d6 0x16a027c037002a 0x80412884df09da 0x17e420e83cd052e) (w 0x1a1400a80310d0e 0x107202dc04f006e 0x1ee0178073903a 0x16c01785bd1181)) (q (w 0xdc027807b0d02 0x19f43c488c6806f 0x13e434385f90dc2 0x18c14b82510d0a) (w 0x19ec0c4862b0c32 0xbc00a863d006e 0xb24147404f8062 0x231c255867d0626)))) (q (q (q (w 0x13c42d185b109a2 0x13e434385f9063a 0x1a0401882510d0a 0x230414b81bd009e) (w 0x624315861900c6 0x18f401b867b005e 0x1a141288789002a 0x1864031829709f2)) (q (w 0xdc33d81890c56 0xbc01886870bf2 0xba00ac0150c7a 0x1b0a00ac0150506) (w 0x9ec33b402f8262 0xc600a80d90f9e 0xde2fc84ed1041 0xce43408021118e))) (q (q (w 0x58427784df0626 0x10141dd404f89d6 0x35406d87bf0622 0xb2c3308347069a) (w 0x18f4018810f0556 0x16ec2d885a30a5a 0x231c33e85f9063a 0xacc1f9867909be)) (q (w 0x13c20f83cd0b36 0x13bc0b084eb0042 0x8e409483b28063 0x33c29d85710a3a) (w 0x3e407b84d3004a 0x13b42a0801509e2 0x32424b846a804b 0x8342e28681064e))))) (q (q (q (q (w 0x94412982970506 0x17f42f58149004a 0xd1c1a684ed0c16 0xc742d8805d06fa) (w 0x13e125867c804b 0x1b4c03087bd0621 0x36c2d185b102e6 0xb2c18e80d510ee)) (q (w 0x22a42fc82b30556 0x16e33c83830c7a 0x54330800b0e21 0x13c2fc80288017) (w 0x84463867d00b6 0x19d400c86608053 0xa4027c06b00d2 0x2a014c0310c56))) (q (q (w 0x18f401083830046 0x16e43b84ca8017 0x2e01480b90015 0x1a433080b90051) (w 0x2e018862b0016 0x5cc06a84df0049 0x17e403088b70cee 0x19e434280310c56)) (q (w 0x1074465868707e6 0x35c16a40258c7a 0xdc3de88c706fa 0x18f426f82ad095e) (w 0x168c187830d0b62 0xc431585f9063a 0xfcc33c82b30626 0x1e7c34088cb0d0e)))) (q (q (q (w 0x108420e88a907f6 0x13cc0044025804a 0x1ac33a88fd0112 0x2b416a402980c2) (w 0xab41a585dd096e 0xc3418784af00a2 0x942d185f70052 0x19e4340831d0a02)) (q (w 0xfec189879f0566 0x1a1c1e688a907e6 0x17e4465841d0842 0x9634280310c56) (w 0xde33e850f0685 0x19e418e84af0b46 0xbbc17c8029005e 0x239431d86810626))) (q (q (w 0x8400587d30746 0xc431585f9004a 0x9625780368017 0x12ba014c8890015) (w 0x1a0433e867500d6 0x10742bb84e30032 0x18ac00580290042 0x18aa005c0310bf2)) (q (w 0x2c33080310176 0x17e405985a30d02 0x232c343867d0d02 0xa601080730042) (w 0x18ac44e88e510ed 0x14b433080150062 0xbe00585f9063a 0x12cc25c82430001)))))))) (q (q (q (q (q (q (q (w 0xed445385d3084e 0xc3405381250022 0x200c29a84e5124a 0x54315855d113a) (w 0x17dc18e85a30a5a 0xc431583230a02 0x198433c802f0d02 0xa4219800b0bf2)) (q (w 0xfcc010841a8003 0x208c18640118002 0x54315855d1006 0xfcc00585f90cc2) (w 0xc7401885a30a5a 0x4418980010bf2 0xe5c08986c28003 0x18ac2fc801506c2))) (q (q (w 0x4600586610062 0xc4c36a82f90049 0x18ac472841f0d02 0x1bf4330855d073a) (w 0x4d433c87d30a0a 0x2c2fc80010022 0x10aa012c031083a 0x19f41a1830d059a)) (q (w 0xc8c28283990dfa 0xffc47286810aba 0x17e433080250802 0x19e4018862b0016) (w 0x460008011026a 0x198400a855d00b5 0x44018800b0bf2 0x461c586e08017)))) (q (q (q (w 0x1dcc32685530c55 0x9600780150016 0x1b441f855102c9 0x1cac45285250b4a) (w 0x37406f800f0b1e 0x1c842518395062a 0x10441d880150d0a 0xa6007831d0df6)) (q (w 0xa42d3835d0da5 0x104400a86850e42 0x3c18e86fb0b62 0x19dc463867d1112) (w 0x5742b28876801f 0xa401286808053 0x21dc33b800f0cf6 0x13d2007c02302ba))) (q (q (w 0xaec2c480238bbe 0xbac1ee86c10912 0x32c27085010552 0x5421984e30d0a) (w 0x96010867b0706 0xe0c00a83130551 0x234a017c0210cf6 0x19f416588770262)) (q (w 0xd8c27183830092 0x162c33c839f0542 0x8433d8383002a 0xc416288368063) (w 0xc7c19086810c56 0xe0c00a82a9005e 0xfaa017c0210cf6 0x19f408788650692))))) (q (q (q (q (w 0x5241c1831909c6 0xbac010867b0092 0x5415484e1005e 0x16b4010867b0706) (w 0x32c011402f8a02 0x122011c6850892 0x112018c6870516 0x1262017c5f9005e)) (q (w 0x8433d8383002a 0x1614012849c806f 0x162c33c802f0846 0xe0c01880210cf6) (w 0xbe01b8681002a 0x13a401281a70cf9 0xbc28085d9008a 0xdc18c84490bbe))) (q (q (w 0x541c184e10552 0x9601880210cf6 0x124012827b059d 0xbe00a81b8804b) (w 0x1a92018c45f0c5d 0x93c38340378b0e 0x14623d81d4808b 0x18c202dc8dd0639)) (q (w 0x1ada02ec66b1162 0x46446840638f6e 0x15fc33d407389fe 0xff203dc5f9002a) (w 0x6d40ca40858226 0x133a043c79b052e 0x1f541a8408984fa 0xb2c02d835b015e)))) (q (q (q (w 0x143401d806f0556 0xc24187403b8996 0x2460a8866280b7 0x147a049c7371181) (w 0x1ce4047409580c2 0x7a40ca408f861a 0x2660c7854e812f 0x17c402c83210061)) (q (w 0x17e418e40318bf2 0x2962fc84fe80b3 0xaa2056c5f909d9 0x2be2fc85e5060e) (w 0x1772058c5f90881 0x17e428640b98bf2 0x3062fc81648177 0x1382063c5f90995))) (q (q (w 0x17e43c440c98bf2 0x33e2fc858a8197 0x1402069c5f902bd 0x17e428140d78bf2) (w 0x36e2fc850481b3 0x1822076c5f90a15 0x17e428a40f18bf2 0x3d62fc871081e7)) (q (w 0x157a07bc5f90921 0x17e410040f98bf2 0x3f62fc843681f7 0xcaa07fc5f90489) (w 0x17e434f41018bf2 0x4162fc84988207 0x1722083c5f90595 0x17e42aa41098bf2)))))) (q (q (q (q (q (w 0x2ce2fc80b28233 0xdd208dc5f90919 0x17e425741258bf2 0x4ae2fc83f48253) (w 0x27a096c5f90649 0x17e4306409f8bf2 0x4d62fc84e48267 0x197a09cc5f90579)) (q (w 0x17e403841498bf2 0x5362fc82d680e3 0x128a0a7c5f90bf5 0x17e409041538bf2) (w 0x5562fc82be8243 0x42039c5f900e5 0x17e402840118bf2 0x55e2fc863880a3))) (q (q (w 0x18d20acc5f90b19 0x17e4402415b8bf2 0x5862fc81fc82bf 0xba02ec5f900b9) (w 0x17e401d402f8bf2 0x58e0ee854a8077 0x1ad201fc17b007d 0x1ac0474105820a)) (q (w 0x9c2ed80da811f 0x2be05780c6804f 0x1efa0b2c5b100b1 0x4840698389070a) (w 0x14b415580f30696 0x34e02c85bb0b62 0x87c2b1891f0411 0xaac32580588243)))) (q (q (q (w 0xc3417380f882cf 0x5a602c85a3062a 0x5b6323817f0ce1 0x19d20b9c22d0fd9) (w 0x131c25e41778ac6 0x19b40bd865882f3 0x80c33a417d8d46 0x60e11186748303)) (q (w 0x4620c4c06f1149 0x20ea020c0410086 0x19d208cc0dd06ee 0x1dec33a418b8396) (w 0x63e4628674831b 0x79a0c8c03b0d29 0x3cc33e41998886 0x5b435240f38cf2))) (q (q (w 0x696146867482db 0x1cea0d3c1070cf9 0x1bf426a83dd0632 0x36c06482b90b5a) (w 0x84c04c41a981ae 0x30402181668133 0xc64369834f00da 0x155c2d686fd09aa)) (q (w 0x36c06482b901be 0xaac08380a501ae 0xaac26a85968087 0x19320d7c781063e) (w 0x6d600586790b56 0xba0dbc00b0c99 0x49407f41b98e42 0xe2c07f41258716))))) (q (q (q (q (w 0x19fc37b868081ff 0x1c840d341bd8c9a 0x46608c80aa834f 0x72e21485250ba9) (w 0x19dc326803f0cf1 0x75618280f8807f 0x75201fc03f0cf5 0x16429680c1124e)) (q (w 0xac05f80ea83ab 0x1932015c1110216 0xf8420b40eb8002 0x2294055810b862a) (w 0x2b405d806f0b86 0x164a057c0c7015e 0xe4c20a41118b4e 0x76608583950b1e))) (q (q (w 0x62606381890175 0x13142d7848f1109 0x49c0ea41dd87e2 0x1192093c0590b76) (w 0x9a0e1c1c308fa 0x115c1234027919a 0x1de03b867483ab 0x77e1d8800f0075)) (q (w 0x78e1dd88df0961 0x10a0f3c80f0791 0x42c08c40ab8156 0x1a1c0178613015e) (w 0x168c05685c30cee 0x20cc38540af80b2 0x42e2ae841d0d0e 0x19e43268139016a)))) (q (q (q (w 0x14b434280010042 0x231c05680590c16 0x10744198602816b 0x4e6324855d0233) (w 0x19dc02c864d0a5a 0x231c05a80010042 0x193408a8070816b 0x2d20f4c6770016)) (q (w 0x189434c40b589c6 0xa2c09341ed8832 0x19dc33c867b007e 0x115441b862a807f) (w 0x49e18986130642 0xaa01fc0b5007d 0x14443e086ef06ce 0x18ac28d8289105e))) (q (q (w 0xc4c19083cd0d0e 0x54c2d384950046 0x5740dc872110ee 0x17f4012803f0866) (w 0x19ec05685c3072a 0x1932015c685016a 0x6243eb81d900aa 0x1642e1852d0056)) (q (w 0x2d433d8685015a 0xae46384e30cee 0x87c10983330329 0x180a01fc2970432) (w 0x15608c832f0742 0x2d620f87ab067d 0x9b2015c0150055 0x62603082070382))))))) (q (q (q (q (q (q (w 0x1a04194849b0d0d 0x3820ecc49d0cfe 0x14b40ae85c70c92 0x5401581d900b2) (w 0x2be057867a83b3 0x3fe07f88890d09 0x19ec34080af09fa 0xac33a81d90cfa)) (q (w 0x45407041d9802a 0xf4223802683df 0x7041d980a90466 0x184015867d0b52) (w 0x2ec02c852d0182 0x2bc27e81ef01fe 0x19f40ec867b0cfe 0x1e02013c6810056))) (q (q (w 0x195201ec525089a 0x2a60ae83810126 0x98412e83010329 0x2be0ae803f04c6) (w 0x2bc0b680930cb5 0x57401f82510022 0x344322401182f6 0x574008803f02fa)) (q (w 0x19ec0bd80a902fe 0x4601581d9004e 0x1bc35c82b50079 0x79c166802f11ee) (w 0x168c34083cf0d0e 0x10bc24980590b86 0x48c08980110056 0x22240dc4027823e)))) (q (q (q (w 0x19ec0f78027007b 0x19f40d78680804f 0x1642e185a30b62 0x44230802b0926) (w 0x3c05d40118762 0x4633d80270022 0x19f433d80d30cf1 0x2ec29680c1001a)) (q (w 0x44013802b00b2 0x19e40928684801b 0x44015867d0d02 0x3633d800d1112) (w 0x461e7800f0525 0x9a2006c0150019 0x10c33e40278466 0x24c31e838d0056))) (q (q (w 0x69a01fc1150c9a 0x24c01f888910ee 0xac0ae81150c9a 0x14bc0c480c0807f) (w 0x88402c80a50a5a 0x2aa006c03f001a 0x48c2e3816901e2 0x19f402c852d02ba)) (q (w 0xfe33a80710cea 0x3401f80110ce9 0x3433a80710056 0x3633b80150cf6) (w 0x8400081390c99 0x42a008c677001a 0x19e432685b504d6 0x14bc00880210002))))) (q (q (q (q (w 0x294305852d0b76 0x19dc006849300b2 0x1a140e587ea8003 0x4d444485d900da) (w 0xaac06f80dd01ae 0x3c33e86810cf2 0xac33b84610002 0x2ec08a80ea8003)) (q (w 0x77c33e400f801a 0x3a008c02b001e 0x1a2a007c6770002 0xac05d83b90076) (w 0x19dc0008011001e 0x19dc01480108003 0x27a007c00d0002 0x341e78001047a))) (q (q (w 0x58a000c015001e 0x3e10f81210ef6 0x1572008c00b0019 0x19343248061001e) (w 0x16429686770022 0x600a80010056 0x433a81e90019 0xf3407c4001802a)) (q (w 0x3e26480fc801b 0x584030808502e1 0x1a32008c0a50ade 0x193434282870506) (w 0x14bc343826b001e 0x29430580530b76 0x19dc056842f00b2 0xaac23740218cf2)))) (q (q (q (w 0xe241c2831f0f02 0x1f7417a800c8053 0x4f43ff400d8db6 0x8b42f387ec8057) (w 0x41201dc3d10b3e 0x44401b838b03da 0x19d41108086806f 0x8844908296807f)) (q (w 0x10c3cd80968087 0x121425340438442 0x16437d803680a7 0x39c0a388be80db) (w 0x1be143813102de 0xec03785b30b3d 0xa4066403b9112 0x1642d186fb0e42))) (q (q (w 0x19ec3408461005e 0x14dc07040298762 0x184c33b80290cf2 0x228c0b740298cf6) (w 0x19341e881310012 0x19ec0178149001a 0x56433c400d8d02 0xa4343800d00df)) (q (w 0x19ec30980010cc2 0xc3404a864c801b 0xa602c85a30162 0x1f9c31588270329) (w 0xb3401483130642 0x211401581eb11ea 0xa600086610032 0x230c1ca80230191)))))) (q (q (q (q (q (w 0x1dd421786850866 0x124c2e185fd0052 0x8e24a867b0cee 0xb6409380430041) (w 0x198400781590d0a 0x19ec01186790002 0xaac06781a88043 0x231c444867d0e42)) (q (w 0x3402986870042 0x15a433a400d8cf6 0x16f437a82190c56 0x19f40dc8285032a) (w 0x19ec14480590b46 0x8427181b88043 0x19ec39082b88043 0xcc145809c8047))) (q (q (w 0xc84315822d0db6 0xfdc01182890626 0x8e176867b0e3a 0x19e416986c901c1) (w 0x1642dd80230053 0x198433d86770042 0x86006867f0002 0xa5c46082610e3d)) (q (w 0x1a040a7802f041a 0x19fc33d81bd0cf6 0x8e0108687001a 0x94419085bf0c55) (w 0x1a1438f80cb0572 0x8d41c7826e8057 0x71c00880270336 0x19f424e86750386)))) (q (q (q (w 0x17dc16c84e30086 0xac06c85e101ae 0x19dc01086870046 0x19fc00086610cf6) (w 0x54c3424011801a 0x8633d86131112 0x169c1ef83e30e75 0xa2c390864d0556)) (q (w 0xe542d8867d0762 0x1a1446380590df6 0xa433d802105da 0x19ec33b80590b76) (w 0x1c7401d40238cfe 0x8400086610cf6 0x16437d80110046 0x1bd438f4021801a))) (q (q (w 0xc84326862b1182 0x19e4067815908c6 0x16ec297860b0042 0x19dc02c80a5015a) (w 0x8c343867f0cf6 0x2232006c00d0022 0x71433a82210ece 0x87c33a40118382)) (q (w 0x1d6c26e88d88043 0x150c05a833f07e6 0x15404c82db0f1e 0x10c0d982d08047) (w 0xf3407d40278cea 0xae0e986748053 0x19d2017c1a10ce9 0x81433a4033833a))))) (q (q (q (q (w 0x10e11086748077 0x19d2029c1f703b5 0x74433a40858416 0x24e10c8674810f) (w 0x20a03cc0790ce9 0x7fc33a408383ee 0x25e10d8674812b 0x31204ec2130ce9)) (q (w 0x7dc40f40a983ee 0x2c621e86748157 0x19d205ac5390ce9 0x67c33a40c58ace) (w 0x32e47e86748193 0x19d2066c8130ce9 0xb7c33a40cf922e 0x34e36e867481a3))) (q (q (w 0x8ba06cc3870ce9 0x22c33a40dd83ee 0x37e21c86748117 0x19d2070c2a30ce9) (w 0x113c33a40e784b2 0x3c60fb85d081d7 0x19d207ec1f70bad 0x11cc33a40ff8a42)) (q (w 0x42e44b8674820b 0x19d2088c3bd0ce9 0x223433a40198032 0x47e0fb81aa822b) (w 0x19d2074c0e90ce9 0x194c33a40c38186 0x49610e86748247 0x19d2093c1cd0ce9)))) (q (q (q (w 0x23433a41318c3a 0x4d622e8674811b 0x19d2040c1f70101 0x68c33a413990ae) (w 0x53e2dc8674827b 0x19d2044c0890ce9 0x84433a41218242 0x56647d867482a7)) (q (w 0x211204cc0990ce9 0x2bc33a415d83ee 0x5861538674815f 0x32011c0230ce9) (w 0x10c01d400d802a 0x233c107862a82c7 0x3ec25086870032 0x10842f583cd0626))) (q (q (w 0x2c0248493083a 0x18041df884282d3 0x2b408085fd0c56 0x1a0433e84450032) (w 0x3400086610d0a 0xd1412480ee82db 0x43c30c80450fd6 0xe0c3f683bf0556)) (q (w 0x176c00581190ee6 0x1a1c05985b10756 0x40431580ad0bfa 0x198433b81690032) (w 0x11140b6800d0002 0x11633e86850d02 0x19e408e83db03c5 0x182c00c815d008a))))))))) (q (q (q (q (q (q (q (w 0x1a1c05980ad0b76 0x193433b868102da 0x3400086610016 0x10740148686808b) (w 0x3400580490dfe 0x1e3406e87468053 0x12140ea874509ae 0xf3430f40b38512)) (q (w 0xc4c166841f08ea 0x168c035885f02ce 0x1a1c05680590c16 0xa400c815d0166) (w 0x1984022823d0c56 0x1a1433e800d0002 0x3dc03287328053 0x1a04222816d0d0e))) (q (q (w 0x19fc342867d001a 0x11601480ad0c16 0xfc33c811d07f9 0x193433b8289098a) (w 0xfe33f800d0016 0x44c2b281730101 0x9c23185830cf2 0x14bc022803f0d0e)) (q (w 0x164052860b0b76 0x19dc014867f015a 0x4330800b0c9a 0x1ac0944027801a) (w 0x15b400c80298c56 0x19f400680010cc2 0x8a000c681004e 0x9ac33c80550052)))) (q (q (q (w 0x29430585bb0a5e 0x193433b849300b2 0x9c33e800d0016 0x222400086870d02) (w 0x4740a64001804e 0x222434383cd0cf2 0x4176852b09ee 0x34005864d0cee)) (q (w 0x46c33c4001804e 0x222443e81dd0626 0x19fc013867d001a 0xf340af40238002) (w 0x22240058049083a 0x19fc34080230d0e 0x8e00680270002 0x13dc34380110dad))) (q (q (w 0x433f802305da 0x2c3268677004e 0x56c33c4001801a 0x10741e6864d07e2) (w 0x4600588c70092 0x19dc00880fb0d0d 0x231c024841d079a 0x1a14006800b0002)) (q (w 0x1a1a000c00109c6 0x136c321400d80de 0x99c00040118c7e 0x10bc13e808c8047) (w 0x9f400040278002 0x42c16e84c28053 0xec07380330262 0x9e413b81950126))))) (q (q (q (q (w 0x9c01480010056 0xce13d8000804f 0x1a1a01fc17b0185 0x524356404580a2) (w 0x15634080450093 0x15401fc03f0be5 0x19fc33d80330c9a 0x722035c0010382)) (q (w 0x30406380a70082 0x8340f0818100c2 0x102c25a81970026 0x109422284770fd6) (w 0x2942ab80ad0bd6 0x12401180db0bb6 0xfc000401380aa 0x8dc0098680807f))) (q (q (w 0x19ec019864d007e 0x1ac05685c30cfe 0x1932009c0270052 0xa434386810292) (w 0x24433d80af0066 0x19ca009c0230026 0x9dc000402380a2 0xfe0e78000804f)) (q (w 0x2020c1d70001 0x116c000402b8056 0x1560a180008093 0x2035c1410001) (w 0x4ec000406f827e 0x29609780008123 0x2053c1370001 0x62c00040b384ea)))) (q (q (q (w 0x21e04380008183 0x2061c2790001 0x9fc00040dd84e2 0x3de139800081df) (w 0x2080c72f0001 0x1f14000411d8e62 0x2a605480008253 0x2097c7770001)) (q (w 0x148c00041378582 0x2d605a80008277 0x2068c0d10001 0x36400040d381a6) (w 0x4fe0b5800081b3 0x20a0c8870001 0x39c000414382a2 0x52612a800081cf))) (q (q (w 0x2078c0f10001 0x42c00040fd81fa 0x5363b480008217 0x2088c1110001) (w 0x47c0004151831e 0xe601c8000823f 0x20adc8ab0001 0x48c000415d895a)) (q (w 0x57e11d80008247 0x20b3c8e10001 0x23400041318262 0x4d609a8000811b) (w 0x20b4c8ad0001 0x53c00041398272 0x2260448000829f 0x31a000c1a50001)))))) (q (q (q (q (q (w 0xd5404d416b90ee 0x193204dc1390092 0x5b634286870bea 0x444009c0130079) (w 0x10e02180e6807b 0x4e009803d0111 0x193201ec0450cf9 0x184c00640458066)) (q (w 0x4c014806c801b 0x236234808c80db 0x1b20b9c58101a1 0x342036c67b002a) (w 0x3205ac173016a 0x50a009c0130052 0x19ec0368013015e 0x1b621780b48027))) (q (q (w 0x4a057c1110025 0x2009c0af0112 0x2be09e813100fa 0x5c405ac71d0781) (w 0x1bc05780d182c2 0x4d2088c4c10026 0x2bc053800900fa 0x130400980a7827a)) (q (w 0x170c0448036827b 0x44409e8029015a 0x4ea01bc0150cf6 0xac057810b0ff6) (w 0x432057c01300de 0xe34079410d837e 0x394008c01101e7 0x2d2088c15901aa)))) (q (q (q (w 0x1bc0b08171015e 0x2740ca40af8026 0x441d3802704be 0x16c433d816f01aa) (w 0x44408e401180b2 0x19ec02c85b10022 0xdc00980af1112 0x65406280de8023)) (q (w 0x4fc23380ea8027 0x74062803a806f 0x40b480370262 0x21c04d40018056) (w 0x2140d68194803b 0xde0b4818d0d9e 0x74043c48b0165 0x26e2608001085a))) (q (q (w 0x26c1e5804d006d 0x10b400e81370012 0x4a00ec4c10002 0x740608013804e) (w 0x21dc0638390809b 0x2540b2810f02ce 0xb841a2804d00c2 0x1304000801d0006)) (q (w 0x7400182e1010e 0x19aa00ec4c10002 0x1a5a011c6690046 0x13634a869d00a2) (w 0x16ec2cc81170089 0x1a04026802300b2 0x7403681c10052 0x8e00e806d0112))))) (q (q (q (q (w 0x36408a80cf052d 0x189a011c023008b 0x45c03080690242 0x21dc0c880c70176) (w 0x24c1d786610066 0x8c0608027032a 0x1840b5404d803a 0xebc330804d0026)) (q (w 0x30401381950126 0x65423481228027 0x234059816901de 0x8c00980b3003a) (w 0x19343118686809b 0x2e33c800b0cfe 0x198400880590b76 0x13600e804d0052))) (q (q (w 0x48c25583130255 0x45423480ff00c2 0x2cc0268125006e 0x74011801302d2) (w 0x19fc01e86808027 0x8e07b8012803b 0x19fc34381550d01 0x44c2cc40378d0a)) (q (w 0x24c03f80cc807b 0x9c070819502ee 0x4c01581350132 0x4c01180e6809b) (w 0x21da011c027018a 0x14604f80bb0ee6 0x2ec43b86010015 0x2e02c85bb013e)))) (q (q (q (w 0x19943ae80650235 0x16ec00586690cd6 0x44c026802300b2 0x39a005c0110026) (w 0x54005401381b2 0x9c12f81948017 0x2e022800b0182 0x97c011c0c30329)) (q (w 0x1bc0684045804e 0x2c260806f0002 0x1304053800a8003 0x40409c80b2809b) (w 0x1a8403e87290092 0xa40a781710066 0x13040058011020a 0x13404440498002))) (q (q (w 0x32c08e40498092 0x5c3f440658016 0x22c0618021101a 0xa4350872900f2) (w 0x294000801100ca 0x22400580490122 0xda000c045009a 0x231c085800b8052)) (q (w 0xf1a008c0dd0002 0x5a401140178c06 0x46008800102a6 0x652010c43f0075) (w 0x4201bc0ef02d2 0x652015c02b0112 0x440748169024e 0x17b201dc02b0002))))))) (q (q (q (q (q (q (w 0xdc0b481250162 0xec000802b01d2 0x1440dc40118022 0xde07b80108057) (w 0x4e01b80130021 0x32404b890302a1 0x11621f80d28077 0x502024c0270329)) (q (w 0x400880370076 0xec01981448077 0x10c2009c0110026 0x7c03b802b0332) (w 0x17ac004802f010a 0x154073820d015a 0x44089800100d6 0x4200fc013006e))) (q (q (w 0x1642dd801f007a 0x10c00840138026 0x5ca00fc0370026 0x4401b801f0042) (w 0x240c02240218002 0x7c0b980210306 0x4600980010022 0x4c008802f02c5)) (q (w 0x4a008c001006e 0x231c00a80110112 0x6400084e30002 0x1a0435e862a8003) (w 0x36c2b5807303ca 0x284319880c8023 0x1642d18047059a 0x7d43a780a08027)))) (q (q (q (w 0xb4217801308e2 0x65402080290452 0x1040048033007e 0x7400081c10022) (w 0x2032009c0290382 0x1400380830c36 0x4401f81950452 0x400980330382)) (q (w 0x1e01481c1003a 0x46014842f0a0d 0x164433f4013800e 0x2e009800a8033) (w 0x4e34087330d0d 0x17200ec39f0219 0x74314801310ee 0x4bc3d983cd09ba))) (q (q (w 0x2b430580590a5a 0xcda002c0050002 0x17dc02c85bb036a 0x42432c401381ae) (w 0x184400c864f00ce 0x1d3400981430b6e 0x2f413086f5000a 0x6540548231016e)) (q (w 0xcc061813b0166 0x182c02c852d0052 0x1c0058011015a 0x11e40bc40058002) (w 0x165413087c709f6 0x30c3438495032a 0x1304056860b004a 0x1601380050052))))) (q (q (q (q (w 0x1408980710cc1 0x1bbc05540058002 0x6e41a081190522 0x30c27180250002) (w 0x2e08481b6800f 0x1c00686790cf6 0x5b2003c0010526 0x1bec33d84e30066)) (q (w 0xa4c1a0856500b2 0x3c18d400d8002 0x19e400586870cf6 0x42e38007001a) (w 0x540148661000a 0x5bc00d8892800b 0x64c029400782e2 0x2e078813b047e))) (q (q (w 0x18f2006c07502e1 0x138c33d800f81e6 0x1401c80088023 0x263ac80088027) (w 0x18c31b8057011d 0x7627c807a8033 0x7e08f814906c9 0x282010c04b0275)) (q (w 0xac419d80350362 0x17c2078229053a 0x1ecc0a68129032a 0x5bc05f80bd004e) (w 0xa408080330186 0x6600c86a68057 0xb3400c80fb0259 0x224c0ba861102b6)))) (q (q (q (w 0x7401980390056 0x4c08084f90052 0x662718001000a 0x6540ad846d0165) (w 0x5bc01380bf017a 0xa400e80190186 0x14009810109c6 0x1bd4099867a8033)) (q (w 0x2fc0138611032a 0x19ea015c03302de 0x14019802b0062 0x11641b9402b8052) (w 0x654207836906de 0x5bc05f8027029a 0x4401980c30b0a 0xa4217802b0982))) (q (q (w 0x4c06181010032 0x2409d4011800a 0x2a43084009800a 0x1a4c1a580ed0066) (w 0x408f80290cfe 0x64271800e8033 0x24080811f003a 0x1400080110052)) (q (w 0xc00680068013 0xe00280010012 0x1a4a004c005023a 0x3e17a80b901f2) (w 0x179c00781470281 0x1a4c079863e801f 0x3c00e84e30172 0x29400480290bde)))))) (q (q (q (q (w 0x14001811300de 0x196c0ab86468007 0x13e414080fb0d4a 0x18440ca86f5003a) (w 0x1c08080bf004e 0xe406180130066 0x5c400d80290002 0x26001800502de)) (q (w 0x1c01386f50045 0x5bc01488e3003a 0x2e010800a800f 0x2400f800701c6) (w 0x140b781710002 0x19440c3862c800f 0x179c31f40098172 0x1a4c3288009030a))) (q (q (w 0x2942f780b9023a 0xa4003811300de 0x2a001c0050006 0x4040b780e50026) (w 0x16c33c400782e2 0x5c1ac80590b46 0x28418983350296 0xa5c3d281bb00be)) (q (w 0xe403082290dea 0x65405f80a30066 0x6c00980c3004e 0x14001816f02e2) (w 0x2600280010102 0x43d088d501e1 0x140b781710036 0x1400080810012)))) (q (q (q (w 0x2400380008013 0x9420e4007800a 0x44c33c80b9079a 0x14003806f0006) (w 0x231a002c8890007 0x3438d40078006 0x137c15580f48013 0x19842e3863d0cfa)) (q (w 0x2e0008007000a 0x2043ce815f0011 0xc000806f02ba 0x238c00d80fc8013) (w 0xc000816f02e2 0x1a1c1c681028003 0x193431e867b0052 0x1ff418740038066))) (q (q (w 0x41c18986fd01aa 0xa4350859b01b6 0x2006c4df0556 0x14006806f0012) (w 0x19f4001800b0066 0x122000c015000e 0xe00080c30ae6 0x18aa002c1470045)) (q (w 0x2602780038006 0x2434087850cf9 0x1642d180070006 0x8027000a) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h39 h43 h55 h59 h61 h80 h91 h94 h95 h96 h107 h123 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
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
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have u47 := (R u63 (R u43 (R u39 Z2399 39) 43) 63)
  have good : Claims4 f s2574498 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1161,Z2371,Z3860⟩,⟨(R Z349 u103 103),(R u94 Z1536 94),Z2768,(R (R Z4046 u27 27) u91 91)⟩,⟨Z601,(R u98 Z1950 98),(R (R Z3200 u30 30) u61 61),Z601⟩,⟨Z786,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3596,Z786⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1217 96),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3885⟩,⟨(R Z405 u80 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2884 u55 55),Z4136⟩,⟨Z631,(R u39 Z2020 39),Z3323,Z631⟩,⟨Z962,Z2266,Z3684,Z962⟩⟩,⟨⟨(R u1 Z211 1),Z1288,(R Z2643 u119 119),Z3931⟩,⟨(R u65 Z449 65),(R u98 Z1837 98),(R u123 Z2954 123),(R u65 Z449 65)⟩,⟨Z663,(R Z2061 u103 103),Z3432,Z663⟩,⟨Z1023,Z2320,Z3756,Z1023⟩⟩,⟨⟨Z300,(R u96 Z1438 96),Z2700,(R (R Z3964 u27 27) u91 91)⟩,⟨(R Z533 u27 27),(R (R Z1901 u97 97) u103 103),(R u127 (R u123 Z3045 123) 127),(R Z533 u27 27)⟩,⟨(R Z746 u47 47),(R u34 Z2134 34),Z3493,(R Z746 u47 47)⟩,⟨(R u18 Z1077 18),Z2343,Z3803,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1180 u95 95) u119 119),Z2378,Z3868⟩,⟨Z377,(R u96 (R u94 Z1541 94) 96),Z2783,Z4055⟩,⟨(R Z613 u80 80),(R u39 Z1971 39),(R u94 Z3223 94),(R Z613 u80 80)⟩,⟨Z795,(R u43 Z2228 43),Z3635,Z795⟩⟩,⟨⟨Z159,(R u96 Z1225 96),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3897⟩,⟨(R u1 Z420 1),(R u43 Z1754 43),(R (R Z2909 u119 119) u128 128),Z4153⟩,⟨Z638,Z2030,Z3333,Z638⟩,⟨(R u18 Z985 18),(R Z2270 u107 107),Z3716,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u94 (R u82 Z1319 82) 94),Z2655,Z3939⟩,⟨Z460,(R u98 Z1841 98),Z2966,Z460⟩,⟨Z671,(R u43 Z2067 43),Z3451,Z671⟩,⟨(R Z1044 u17 17),(R (R Z2326 u111 111) u125 125),Z3761,(R Z1044 u17 17)⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z1469 u30 30) u61 61),(R (R Z2726 u55 55) u61 61),Z3975⟩,⟨(R (R Z563 u91 91) u107 107),(R u34 Z1911 34),Z3071,(R (R Z563 u91 91) u107 107)⟩,⟨(R Z750 u47 47),(R u98 Z2154 98),Z3536,(R Z750 u47 47)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2349,Z3823,(R u94 (R u82 Z1107 82) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1198,Z2435,Z3876⟩,⟨Z386,(R u63 Z1569 63),(R Z2804 u114 114),Z4064⟩,⟨(R Z617 u80 80),(R (R (R u39 Z1984 39) u47 47) u55 55),(R u63 Z3265 63),(R Z617 u80 80)⟩,⟨(R u82 Z907 82),(R u43 Z2233 43),Z3652,(R u82 Z907 82)⟩⟩,⟨⟨Z187,Z1235,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3913⟩,⟨(R u1 Z426 1),(R (R (R Z1794 u97 97) u103 103) u107 107),Z2922,Z4161⟩,⟨Z648,Z2053,Z3341,Z648⟩,⟨(R u82 Z999 82),Z2276,Z3722,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1394,(R Z2670 u50 50),Z3951⟩,⟨(R Z509 u66 66),(R u39 Z1855 39),Z2977,(R Z509 u66 66)⟩,⟨(R Z695 u30 30),(R Z2089 u33 33),Z3463,(R Z695 u30 30)⟩,⟨Z1063,Z2332,Z3765,Z1063⟩⟩,⟨⟨(R u39 Z320 39),(R u94 Z1478 94),(R (R Z2747 u119 119) u125 125),Z3979⟩,⟨Z571,(R u98 Z1936 98),(R Z3096 u59 59),Z571⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z2161 98),Z3553,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2358,Z3830,(R u94 (R u82 Z1119 82) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u96 Z1213 96),(R Z2460 u47 47),Z3881⟩,⟨(R Z401 u80 80),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2872,Z4129⟩,⟨Z625,(R u39 Z2016 39),(R u63 Z3270 63),Z625⟩,⟨Z924,Z2243,Z3671,Z924⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z1259 u17 17) u27 27),(R (R Z2619 u55 55) u59 59),Z3918⟩,⟨(R u65 Z441 65),(R u34 Z1810 34),(R (R Z2938 u59 59) u61 61),(R u65 Z441 65)⟩,⟨Z657,Z2057,Z3399,Z657⟩,⟨(R u82 Z1009 82),(R (R Z2299 u47 47) u61 61),Z3738,(R u82 Z1009 82)⟩⟩,⟨⟨Z262,(R (R Z1416 u27 27) u32 32),Z2691,Z3957⟩,⟨(R u43 Z519 43),(R Z1877 u33 33),(R Z3013 u114 114),(R u43 Z519 43)⟩,⟨(R u94 Z717 94),Z2117,Z3469,(R u94 Z717 94)⟩,⟨(R Z1070 u81 81),Z2338,Z3787,(R Z1070 u81 81)⟩⟩,⟨⟨Z334,(R u96 (R u94 Z1528 94) 96),Z2753,(R (R Z4040 u27 27) u91 91)⟩,⟨Z590,(R u98 Z1943 98),Z3111,Z590⟩,⟨Z779,(R u43 Z2185 43),Z3589,Z779⟩,⟨(R Z1153 u55 55),Z2367,Z3848,(R Z1153 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1176 u95 95),Z2374,Z3861⟩,⟨(R Z352 u103 103),(R u96 (R u94 Z1538 94) 96),(R Z2776 u50 50),(R (R Z4047 u27 27) u91 91)⟩,⟨Z607,Z1955,(R (R Z3201 u30 30) u61 61),Z607⟩,⟨Z788,Z2223,Z3613,Z788⟩⟩,⟨⟨Z141,Z1218,Z2488,Z3886⟩,⟨Z406,Z1746,Z2904,Z4137⟩,⟨Z632,(R u39 Z2021 39),Z3325,Z632⟩,⟨(R (R Z967 u81 81) u91 91),Z2267,Z3686,(R (R Z967 u81 81) u91 91)⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1297 18),Z2647,Z3934⟩,⟨(R u65 Z450 65),(R u98 Z1838 98),Z2958,(R u65 Z450 65)⟩,⟨Z664,(R Z2062 u103 103),Z3433,Z664⟩,⟨Z1032,(R (R Z2323 u111 111) u125 125),Z3758,Z1032⟩⟩,⟨⟨(R u39 Z304 39),(R u96 Z1439 96),Z2710,Z3965⟩,⟨Z539,Z1905,(R u127 (R u123 Z3049 123) 127),Z539⟩,⟨(R Z747 u47 47),(R u98 Z2145 98),Z3495,(R Z747 u47 47)⟩,⟨(R u18 Z1083 18),Z2344,Z3806,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1181 u95 95) u119 119),Z2379,Z3873⟩,⟨Z378,(R u96 (R u94 Z1542 94) 96),Z2787,Z4059⟩,⟨(R Z614 u80 80),(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z3224 u125 125) u128 128),(R Z614 u80 80)⟩,⟨(R Z802 u32 32),(R u43 Z2229 43),Z3637,(R Z802 u32 32)⟩⟩,⟨⟨Z172,(R u96 Z1226 96),Z2525,(R (R Z3901 u27 27) u91 91)⟩,⟨(R u1 Z421 1),(R u43 (R u39 Z1763 39) 43),(R (R Z2910 u119 119) u128 128),Z4156⟩,⟨Z645,Z2031,Z3335,Z645⟩,⟨(R u18 Z986 18),(R Z2272 u107 107),Z3718,(R u18 Z986 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u94 (R u82 Z1325 82) 94),Z2664,Z3940⟩,⟨Z472,Z1850,Z2968,Z472⟩,⟨Z678,(R u43 Z2076 43),Z3452,Z678⟩,⟨Z1051,(R (R Z2328 u111 111) u125 125),Z3762,Z1051⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z1470 u30 30) u61 61),Z2733,Z3976⟩,⟨(R (R Z564 u91 91) u107 107),(R u34 Z1916 34),Z3086,(R (R Z564 u91 91) u107 107)⟩,⟨Z761,(R u98 Z2157 98),Z3540,Z761⟩,⟨(R u82 Z1109 82),Z2354,Z3826,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u96 Z1210 96),(R Z2456 u47 47),Z3877⟩,⟨Z389,(R u63 Z1573 63),(R Z2805 u114 114),Z4124⟩,⟨Z618,Z2011,(R u63 Z3266 63),Z618⟩,⟨(R u82 Z910 82),Z2235,Z3658,(R u82 Z910 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1242,Z2594,Z3914⟩,⟨(R u65 Z434 65),Z1799,(R (R Z2933 u59 59) u61 61),Z4163⟩,⟨Z653,Z2054,Z3392,Z653⟩,⟨(R u82 Z1000 82),Z2281,Z3724,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1410,(R Z2673 u50 50),Z3952⟩,⟨(R Z510 u66 66),(R u39 Z1866 39),Z2978,(R Z510 u66 66)⟩,⟨(R u94 Z703 94),Z2096,Z3464,(R u94 Z703 94)⟩,⟨Z1064,Z2333,Z3773,Z1064⟩⟩,⟨⟨Z328,(R u94 Z1481 94),(R (R Z2748 u119 119) u125 125),Z3980⟩,⟨Z573,(R u98 Z1937 98),(R u123 Z3100 123),Z573⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z2163 98),Z3559,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2359,Z3831,(R u94 (R u82 Z1120 82) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1214,(R (R Z2482 u111 111) u128 128),Z3882⟩,⟨Z402,(R u98 Z1735 98),(R Z2880 u55 55),Z4131⟩,⟨Z626,(R u39 Z2017 39),(R u63 Z3272 63),Z626⟩,⟨Z936,Z2261,Z3680,Z936⟩⟩,⟨⟨(R u1 Z205 1),Z1280,(R (R Z2620 u55 55) u59 59),Z3919⟩,⟨(R u65 Z443 65),(R u34 Z1811 34),(R u123 Z2941 123),(R u65 Z443 65)⟩,⟨Z658,(R Z2058 u103 103),Z3412,Z658⟩,⟨(R u82 Z1010 82),(R (R Z2300 u47 47) u61 61),Z3739,(R u82 Z1010 82)⟩⟩,⟨⟨Z289,(R u96 Z1432 96),Z2692,Z3959⟩,⟨(R u43 Z521 43),Z1886,(R Z3015 u114 114),(R u43 Z521 43)⟩,⟨(R Z719 u80 80),(R u34 Z2119 34),Z3475,(R Z719 u80 80)⟩,⟨(R Z1072 u81 81),Z2339,Z3789,(R Z1072 u81 81)⟩⟩,⟨⟨Z340,(R u96 (R u94 Z1529 94) 96),Z2755,(R (R Z4041 u27 27) u91 91)⟩,⟨Z593,(R u98 Z1944 98),(R Z3123 u128 128),Z593⟩,⟨Z781,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3591,Z781⟩,⟨(R Z1154 u55 55),Z2368,Z3854,(R Z1154 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1177 u95 95) u119 119),Z2375,Z3864⟩,⟨Z353,(R u96 (R u94 Z1539 94) 96),Z2781,(R (R Z4048 u27 27) u91 91)⟩,⟨Z611,(R u39 Z1962 39),(R u94 Z3221 94),Z611⟩,⟨Z790,(R u43 Z2224 43),Z3620,Z790⟩⟩,⟨⟨Z146,(R u96 Z1222 96),Z2499,Z3895⟩,⟨(R u1 Z415 1),(R u43 (R u39 Z1751 39) 43),(R (R Z2906 u119 119) u128 128),Z4139⟩,⟨Z633,Z2025,Z3327,Z633⟩,⟨Z970,Z2268,Z3697,Z970⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1303 18),Z2652,Z3936⟩,⟨(R u65 Z452 65),(R u98 Z1839 98),(R Z2963 u125 125),(R u65 Z452 65)⟩,⟨Z666,Z2064,Z3436,Z666⟩,⟨Z1038,(R Z2324 u111 111),Z3759,Z1038⟩⟩,⟨⟨(R u39 Z307 39),(R Z1444 u91 91),(R (R Z2722 u55 55) u61 61),Z3971⟩,⟨Z543,(R u34 Z1906 34),(R u127 (R u123 Z3055 123) 127),Z543⟩,⟨(R Z748 u47 47),(R u98 Z2148 98),Z3496,(R Z748 u47 47)⟩,⟨(R u18 Z1095 18),Z2345,Z3808,(R u18 Z1095 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1182,Z2380,Z3874⟩,⟨Z379,(R u94 Z1551 94),Z2793,Z4060⟩,⟨Z615,(R (R (R u39 Z1982 39) u47 47) u55 55),(R u63 Z3236 63),Z615⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u43 Z2230 43),Z3639,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z173,(R u96 Z1228 96),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3908⟩,⟨(R u1 Z423 1),(R u43 (R u39 Z1764 39) 43),(R Z2911 u128 128),Z4157⟩,⟨Z646,Z2051,Z3337,Z646⟩,⟨(R u82 Z997 82),(R Z2273 u107 107),Z3719,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u94 (R u82 Z1331 82) 94),Z2665,(R (R Z3944 u27 27) u91 91)⟩,⟨(R Z483 u2 2),Z1852,Z2969,(R Z483 u2 2)⟩,⟨(R Z692 u30 30),(R u43 Z2077 43),Z3458,(R Z692 u30 30)⟩,⟨Z1053,Z2329,Z3763,Z1053⟩⟩,⟨⟨(R u39 Z315 39),(R (R Z1471 u30 30) u61 61),Z2736,Z3977⟩,⟨Z565,Z1929,(R Z3092 u59 59),Z565⟩,⟨(R (R Z772 u80 80) u111 111),(R u98 Z2158 98),Z3542,(R (R Z772 u80 80) u111 111)⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2356,Z3827,(R u94 (R u82 Z1113 82) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1211,(R Z2458 u47 47),Z3879⟩,⟨Z398,(R u96 (R u94 Z1643 94) 96),Z2859,Z4127⟩,⟨Z621,(R u39 Z2013 39),(R u63 Z3267 63),Z621⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2240,Z3661,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R Z191 u66 66),Z1254,(R (R Z2615 u55 55) u59 59),Z3916⟩,⟨(R u65 Z437 65),(R u34 Z1801 34),(R (R Z2934 u59 59) u61 61),Z4164⟩,⟨Z654,Z2055,Z3395,Z654⟩,⟨(R u82 Z1007 82),Z2294,Z3733,(R u82 Z1007 82)⟩⟩,⟨⟨Z249,Z1414,Z2678,Z3955⟩,⟨Z512,(R u39 Z1867 39),(R Z2990 u50 50),Z512⟩,⟨(R u94 Z707 94),Z2109,Z3465,(R u94 Z707 94)⟩,⟨Z1065,Z2335,Z3774,Z1065⟩⟩,⟨⟨Z331,(R (R Z1499 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),(R (R Z4017 u27 27) u91 91)⟩,⟨Z587,(R u98 Z1938 98),(R u123 Z3105 123),Z587⟩,⟨(R (R Z776 u95 95) u111 111),(R u43 Z2174 43),Z3581,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1121 82),Z2361,Z3832,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1215,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3883⟩,⟨(R Z403 u80 80),(R u98 Z1736 98),(R Z2881 u55 55),Z4132⟩,⟨Z628,(R u39 Z2018 39),Z3317,Z628⟩,⟨Z949,Z2262,Z3682,Z949⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1282 u81 81) u91 91),(R u123 Z2629 123),(R (R Z3923 u27 27) u91 91)⟩,⟨(R u65 Z446 65),Z1824,(R u123 Z2952 123),(R u65 Z446 65)⟩,⟨Z659,(R Z2059 u103 103),Z3417,Z659⟩,⟨(R u82 Z1011 82),(R (R Z2302 u47 47) u61 61),Z3741,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u96 Z1433 96),(R Z2696 u114 114),Z3960⟩,⟨(R u43 Z525 43),Z1898,(R Z3016 u114 114),(R u43 Z525 43)⟩,⟨Z724,(R u34 Z2122 34),Z3488,Z724⟩,⟨(R Z1074 u81 81),Z2341,Z3791,(R Z1074 u81 81)⟩⟩,⟨⟨Z343,(R u96 (R u94 Z1530 94) 96),Z2762,(R (R Z4044 u27 27) u91 91)⟩,⟨Z594,(R u98 Z1948 98),Z3177,Z594⟩,⟨Z782,(R (R (R u43 Z2193 43) u47 47) u59 59),Z3594,Z782⟩,⟨(R Z1155 u55 55),Z2369,Z3858,(R Z1155 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1179 u95 95) u119 119),Z2376,Z3866⟩,⟨Z354,(R u96 (R u94 Z1540 94) 96),Z2782,(R (R Z4049 u27 27) u91 91)⟩,⟨(R Z612 u80 80),(R u39 Z1965 39),(R u94 Z3222 94),(R Z612 u80 80)⟩,⟨Z792,(R u43 Z2227 43),Z3632,Z792⟩⟩,⟨⟨Z158,(R u96 Z1223 96),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3896⟩,⟨(R u1 Z417 1),(R u39 Z1752 39),(R (R Z2907 u119 119) u128 128),Z4140⟩,⟨Z634,Z2028,Z3328,Z634⟩,⟨(R u18 Z974 18),Z2269,Z3706,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1316 82),Z2654,Z3938⟩,⟨Z455,(R u98 Z1840 98),Z2965,Z455⟩,⟨Z669,(R u43 Z2065 43),Z3439,Z669⟩,⟨Z1043,(R (R Z2325 u111 111) u125 125),Z3760,Z1043⟩⟩,⟨⟨Z308,Z1447,(R (R Z2724 u55 55) u61 61),Z3972⟩,⟨(R (R Z562 u91 91) u107 107),(R u34 Z1910 34),(R u123 (R (R Z3068 u91 91) u107 107) 123),(R (R Z562 u91 91) u107 107)⟩,⟨(R Z749 u47 47),(R u98 Z2152 98),Z3524,(R Z749 u47 47)⟩,⟨(R u82 Z1103 82),Z2348,Z3816,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1192,Z2381,Z3875⟩,⟨Z383,(R u63 Z1568 63),(R Z2802 u114 114),Z4063⟩,⟨(R Z616 u80 80),(R (R (R u39 Z1983 39) u47 47) u55 55),(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63),(R Z616 u80 80)⟩,⟨(R u82 Z906 82),(R u43 Z2231 43),Z3641,(R u82 Z906 82)⟩⟩,⟨⟨Z186,Z1231,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3909⟩,⟨(R u1 Z424 1),(R u43 Z1766 43),Z2912,Z4160⟩,⟨Z647,Z2052,Z3339,Z647⟩,⟨(R u82 Z998 82),(R Z2274 u107 107),Z3721,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u94 (R u82 Z1332 82) 94),Z2666,Z3945⟩,⟨(R Z484 u2 2),(R u39 Z1854 39),Z2971,(R Z484 u2 2)⟩,⟨(R Z694 u30 30),(R u43 Z2080 43),Z3462,(R Z694 u30 30)⟩,⟨Z1058,Z2331,Z3764,Z1058⟩⟩,⟨⟨(R u39 Z318 39),(R Z1473 u61 61),Z2745,Z3978⟩,⟨Z568,(R u98 Z1932 98),(R Z3094 u59 59),Z568⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z2160 98),Z3543,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1114 82),Z2357,Z3829,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1212,(R Z2459 u47 47),Z3880⟩,⟨(R Z400 u80 80),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2871,Z4128⟩,⟨Z622,(R u39 Z2014 39),(R u63 Z3269 63),Z622⟩,⟨Z917,Z2242,Z3670,Z917⟩⟩,⟨⟨Z194,(R (R Z1256 u17 17) u27 27),(R (R Z2616 u55 55) u59 59),Z3917⟩,⟨(R u65 Z440 65),(R u34 Z1802 34),(R (R Z2935 u59 59) u61 61),Z4167⟩,⟨Z656,Z2056,Z3397,Z656⟩,⟨(R u82 Z1008 82),(R (R Z2297 u47 47) u61 61),Z3735,(R u82 Z1008 82)⟩⟩,⟨⟨Z261,(R (R Z1415 u27 27) u32 32),Z2680,Z3956⟩,⟨(R u43 Z516 43),(R u39 Z1868 39),Z2997,(R u43 Z516 43)⟩,⟨(R u94 Z716 94),(R (R Z2114 u97 97) u107 107),Z3467,(R u94 Z716 94)⟩,⟨Z1069,Z2336,Z3784,Z1069⟩⟩,⟨⟨Z332,(R u96 (R u94 Z1527 94) 96),(R (R Z2752 u119 119) u125 125),(R (R Z4034 u27 27) u91 91)⟩,⟨Z588,(R u98 Z1942 98),(R u123 Z3107 123),Z588⟩,⟨Z778,(R u43 Z2179 43),Z3582,Z778⟩,⟨Z1129,Z2363,Z3837,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u96 Z1216 96),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3884⟩,⟨(R Z404 u80 80),(R u98 Z1739 98),(R Z2883 u55 55),Z4135⟩,⟨Z630,(R u39 Z2019 39),Z3318,Z630⟩,⟨Z950,Z2265,Z3683,Z950⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1285 u81 81) u91 91),(R u123 Z2635 123),Z3930⟩,⟨(R u65 Z447 65),(R u98 Z1836 98),(R u123 Z2953 123),(R u65 Z447 65)⟩,⟨Z660,(R Z2060 u103 103),Z3427,Z660⟩,⟨(R u82 Z1012 82),Z2311,Z3745,(R u82 Z1012 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u96 Z1437 96),(R Z2697 u114 114),Z3963⟩,⟨(R u43 Z530 43),(R (R Z1900 u97 97) u103 103),(R Z3017 u114 114),(R u43 Z530 43)⟩,⟨Z735,(R u34 Z2125 34),Z3489,Z735⟩,⟨Z1076,Z2342,Z3799,Z1076⟩⟩,⟨⟨(R Z348 u103 103),(R u94 Z1535 94),Z2767,(R (R Z4045 u27 27) u91 91)⟩,⟨Z595,(R u98 Z1949 98),(R (R Z3199 u30 30) u61 61),Z595⟩,⟨Z784,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3595,Z784⟩,⟨Z1158,Z2370,Z3859,Z1158⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
