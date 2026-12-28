import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2082629 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 119861129461846) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 102816619585683) (lf 977398781112287384) (lf 3457327)) (node (lf 3691192343) (lf 103366643826842) (lf 893029) (lf 3506539)) (node (lf 19193348118) (lf 1630279) (lf 132507057873069) (lf 15369207836)) (node (lf 129204361732267) (lf 63227757764691) (lf 1693419988130267224) (lf 128655075131446))) (node (node (node (lf 10134610055) (lf 133055537627226) (lf 10134610055) (lf 10134610055)) (lf 16443154611) (lf 121510733439179) (lf 3375425)) (node (lf 963870385950048390) (lf 106115557187757) (lf 127008828350631) (lf 3375481)) (node (lf 1417385) (lf 127557845983430) (lf 132506990739632) (lf 13825064995)) (node (lf 12684992683) (lf 5973385299) (lf 139104127525053) (lf 131953878499386))) (node (node (node (lf 13624270987) (lf 16241279077) (lf 13624270987) (lf 13624270987)) (lf 12282405017) (lf 68725987057741) (lf 3490127)) (node (lf 6107127819) (lf 9298010295745849426076) (lf 128108608430249) (lf 3539327)) (node (lf 100617059377319) (lf 129207314768011) (lf 134156727894194) (lf 16241680498)) (node (lf 97318524510375) (lf 48934106587207) (lf 8657838145) (lf 136352327729216))) (node (node (node (lf 3422773267) (lf 136355683172466) (lf 3422773267) (lf 3422773267)) (lf 1116998272919437480) (lf 1761487) (lf 3408225)) (node (lf 1286173) (lf 811075) (lf 130307900334283) (lf 126454038577176)) (node (lf 11879653543) (lf 1062970472097464460) (lf 136905641320629) (lf 128654538260526)) (node (lf 1080961229026328744) (lf 53332287348821) (lf 3522841) (lf 16241279043)))) (node (node (node (node (lf 1597575) (lf 126458199326806) (lf 1597575) (lf 1597575)) (lf 6863008549520194945170) (lf 1794139) (lf 3309875)) (node (lf 5838659603) (lf 35738222026805) (lf 1941733) (lf 3375473)) (node (lf 12886220952) (lf 127008023060679) (lf 139104396091597) (lf 133051376877596)) (node (lf 102816082649227) (lf 63227757748243) (lf 16712114393) (lf 138550679928886))) (node (node (node (lf 13355901063) (lf 1876064) (lf 13355901063) (lf 13355901063)) (lf 16443220149) (lf 14698569883) (lf 3506497)) (node (lf 10805780629) (lf 139100906021045) (lf 127558852591782) (lf 3539321)) (node (lf 1876141) (lf 58829979623499) (lf 1990771) (lf 14630469667)) (node (lf 11879686285) (lf 6241853525) (lf 139104060407996) (lf 12885450816))) (node (node (node (lf 95118293049483) (lf 128658296356966) (lf 95118293049483) (lf 95118293049483)) (lf 16711688375) (lf 105181121517887267174711324) (lf 3359063)) (node (lf 102814874558611) (lf 175930450911292) (lf 136904835670185) (lf 95667712540696)) (node (lf 127005875314855) (lf 8634058124478159274122) (lf 2007157) (lf 100067235512366)) (node (lf 96768768688294) (lf 1540279456911474758) (lf 3293443) (lf 14362001475))) (node (node (lf 10403111059) (lf 33539064487979) (lf 1585337444088905816) (lf 3539297)) (node (lf 121508719763613) (lf 1859779) (lf 129758144512202) (lf 136349643374616)) (node (lf 15637815465) (lf 13893165199) (lf 139104933028053) (lf 138550143057966)) (node (lf 63225610018867) (lf 66526426882073) (lf 3440927) (lf 16913031292)))) (node (node (node (node (lf 1335443) (lf 136353804124246) (lf 1335443) (lf 1335443)) (lf 8929061901273685835922) (lf 1558296054712647754) (lf 3506487)) (node (lf 100615582834835) (lf 68723570860085) (lf 57731273252903) (lf 3359091)) (node (lf 811043) (lf 127008023044231) (lf 8855504637150434525356) (lf 11678277678)) (node (lf 6862972516324592599178) (lf 133605092925651) (lf 68727329235005) (lf 113262180548666))) (node (node (node (lf 1138699) (lf 16241279072) (lf 1138699) (lf 1138699)) (lf 170427993604118) (lf 53332555817045) (lf 3227973)) (node (lf 1269787) (lf 106115557138589) (lf 66527500754985) (lf 3416479)) (node (lf 30239724216359) (lf 58829979607051) (lf 1666395641519816754) (lf 1335397)) (node (lf 15906218125) (lf 16443416787) (lf 8658067569) (lf 119859653066816))) (node (node (node (lf 113811198697611) (lf 138553901154406) (lf 113811198697611) (lf 113811198697611)) (lf 12953493657) (lf 139103053717661) (lf 3359067)) (node (lf 120409073885339) (lf 12953559217) (lf 9150666052578913616040) (lf 10201096216)) (node (lf 127005338427527) (lf 761933) (lf 68727329415221) (lf 13087653934)) (node (lf 106114751783085) (lf 14564384979) (lf 3449251) (lf 786499))) (node (node (lf 14161240211) (lf 1414163272303001642) (lf 106994141352965631956762658) (lf 3408231)) (node (lf 8117414157133615939724) (lf 1745091) (lf 129207784521898) (lf 100066027552796)) (node (lf 58827026571307) (lf 794703) (lf 9298276040563618513076) (lf 13087719478)) (node (lf 92484965266054652776169490) (lf 66526963769369) (lf 3178789) (lf 13825253454)))) (node (node (node (node (lf 581639) (lf 15369715802) (lf 581639) (lf 581639)) (lf 7852236853) (lf 1558295504352788506) (lf 3473723)) (node (lf 118209782145171) (lf 68723839311917) (lf 1612345298024710182) (lf 3539315)) (node (lf 1859747) (lf 8486466157489704943750) (lf 7584194665) (lf 12483584058)) (node (lf 1417261) (lf 8043744303020015894674) (lf 14020102025498287898684) (lf 12483076154))) (node (node (node (lf 10403029131) (lf 15436914790) (lf 10403029131) (lf 10403029131)) (lf 12282290327) (lf 68725718605901) (lf 3342663)) (node (lf 50031738724379) (lf 139101174472861) (lf 132506789404873) (lf 3408255)) (node (lf 56628003266567) (lf 129207314784459) (lf 134706483716275) (lf 15704809578)) (node (lf 166029410254886) (lf 16443482325) (lf 8658034785) (lf 126456722931776))) (node (node (node (lf 113261375774854) (lf 138554169589866) (lf 113261375774854) (lf 113261375774854)) (lf 16711688361) (lf 1135028616763703452) (lf 3539291)) (node (lf 981870491076804746) (lf 106115489988768) (lf 1630362445917470794) (lf 119856968712216)) (node (lf 8486285992611741450374) (lf 13758980237) (lf 112434676543674628493180980) (lf 11677728814)) (node (lf 132504104607919) (lf 14430134423) (lf 3383707) (lf 15436636262))) (node (node (lf 954862087519248530) (lf 103916399648939) (lf 8929260084949279064226) (lf 3309929)) (node (lf 19193348118) (lf 1745101) (lf 68727060930637) (lf 113260167282716)) (node (lf 58827831861259) (lf 925773) (lf 2039929) (lf 12214599734)) (node (lf 133602945179827) (lf 119311441666201) (lf 3326251) (lf 131955220676686))))) (node (node (node (node (node (lf 1138823) (lf 14362083414) (lf 1138823) (lf 1138823)) (lf 133603213631667) (lf 1117012018962530456) (lf 3506479)) (node (lf 5838675991) (lf 103366643761306) (lf 958565) (lf 3539307)) (node (lf 106113677893785) (lf 56630687948871) (lf 139104127639757) (lf 126454307012636)) (node (lf 102815948431499) (lf 63228026200147) (lf 1693423836756508760) (lf 131953610063926))) (node (node (node (lf 11208351879) (lf 136354072559706) (lf 11208351879) (lf 11208351879)) (lf 1548469) (lf 121510733439131) (lf 3408193)) (node (lf 1253401) (lf 106115557187741) (lf 127558852821190) (lf 3408249)) (node (lf 1482921) (lf 1663051) (lf 16175169712) (lf 13825761358)) (node (lf 11611234445) (lf 6241820755) (lf 139104597410012) (lf 133053390143546))) (node (node (node (lf 11476885643) (lf 16242221170) (lf 11476885643) (lf 11476885643)) (lf 16711606453) (lf 53332555702301) (lf 3162451)) (node (lf 6107389979) (lf 9298023808193998979228) (lf 136905372803273) (lf 85772107743256)) (node (lf 96218610196615) (lf 8043708269824413548682) (lf 134156727763122) (lf 16643981347)) (node (lf 97318524510351) (lf 48934106587159) (lf 3162371) (lf 138551351017536))) (node (node (node (lf 5570256915) (lf 138554706460786) (lf 5570256915) (lf 5570256915)) (lf 1116992775226982552) (lf 14631485646) (lf 3440993)) (node (lf 1279072875734867994) (lf 1630403) (lf 130307900334251) (lf 128653061865496)) (node (lf 1384615) (lf 1695823) (lf 139104664576213) (lf 131953073193006)) (node (lf 1080969475564863656) (lf 66526426882133) (lf 3490077) (lf 16241942642)))) (node (node (node (node (lf 1204363) (lf 128657222615126) (lf 1204363) (lf 1204363)) (lf 8929061901273753084066) (lf 51133398278171) (lf 3359031)) (node (lf 3691175943) (lf 35738222026797) (lf 2007269) (lf 3457393)) (node (lf 319523) (lf 118210990497927) (lf 139104396091565) (lf 136349911810076)) (node (lf 129205167055019) (lf 63228026183699) (lf 136905574121688) (lf 105565599039546))) (node (node (node (lf 13356032135) (lf 15435874400) (lf 13356032135) (lf 13356032135)) (lf 1499191) (lf 14698504347) (lf 3522881)) (node (lf 14563877013) (lf 103916399599773) (lf 127008761233574) (lf 3187075)) (node (lf 1876149) (lf 58829979639883) (lf 64329148555315) (lf 14631067738)) (node (lf 15906250925) (lf 7852466261) (lf 1139544861982818492) (lf 13087801408))) (node (node (node (lf 112711552966797) (lf 131956831289446) (lf 112711552966797) (lf 112711552966797)) (lf 12282306713) (lf 139103053766869) (lf 3424599)) (node (lf 120407060603027) (lf 175930450911292) (lf 9150666052579048063144) (lf 100065759117336)) (node (lf 127004935774343) (lf 1679437) (lf 68727597867123) (lf 102266258800686)) (node (lf 96768768688270) (lf 1540279456911474710) (lf 3326211) (lf 14362894422))) (node (node (lf 12013723795) (lf 33539064487963) (lf 1859683) (lf 3162467)) (node (lf 6936696433977169445004) (lf 1459221260487196738) (lf 129758144512170) (lf 138548666662936)) (node (lf 1908905) (lf 113813011087502) (lf 139104933028021) (lf 102266795671606)) (node (lf 32439284424723) (lf 66526963769429) (lf 3473695) (lf 117661569302606)))) (node (node (node (node (lf 1597587) (lf 138552827412566) (lf 1597587) (lf 1597587)) (lf 1482805) (lf 12765561280206010400794) (lf 3522871)) (node (lf 100615582834823) (lf 68723570860077) (lf 1612345848116297798) (lf 3391859)) (node (lf 1368227) (lf 7896134315035445444742) (lf 9298226494919463764140) (lf 12214255651)) (node (lf 8633859947400709554314) (lf 133605361361107) (lf 14020102025498824900700) (lf 117660227125306))) (node (node (node (lf 5033385995) (lf 16643981408) (lf 5033385995) (lf 5033385995)) (lf 1396146124410372118) (lf 53332555817037) (lf 3293509)) (node (lf 1946378251) (lf 139101174472885) (lf 66528037642281) (lf 3441021)) (node (lf 56628540153895) (lf 99740291179273090748661770) (lf 1666395641519685682) (lf 15435874339)) (node (lf 8707709976289488486540) (lf 14295916693) (lf 8658067553) (lf 12885688384))) (node (node (node (lf 113811198697607) (lf 131957099724906) (lf 113811198697607) (lf 113811198697607)) (lf 16711688373) (lf 139103053652125) (lf 3391835)) (node (lf 120409073868947) (lf 12953559201) (lf 1925227) (lf 13087473688)) (node (lf 127005875298439) (lf 893005) (lf 68727597867093) (lf 113261375242286)) (node (lf 132503030849709) (lf 14564384967) (lf 3482023) (lf 1597536))) (node (node (lf 14161436819) (lf 1414163272303001626) (lf 106994141370980030466244642) (lf 3424615)) (node (lf 8117414155484147122316) (lf 1679561) (lf 1941613) (lf 102265050841116)) (node (lf 32438747488267) (lf 925775) (lf 9150688575524852891828) (lf 113261912113206)) (node (lf 92487031319405306755432466) (lf 136903762043093) (lf 3309861) (lf 15369617486)))) (node (node (node (node (lf 2617434119) (lf 126458467762266) (lf 2617434119) (lf 2617434119)) (lf 1482931) (lf 14832853203) (lf 3506491)) (node (lf 118209782145159) (lf 68723839311901) (lf 128108608643271) (lf 3309941)) (node (lf 10773348927599370633250) (lf 14564270279) (lf 1657395039200706664) (lf 12885426211)) (node (lf 4094009387) (lf 8929188018558074372242) (lf 139104664527069) (lf 15369453626))) (node (node (node (lf 13624254603) (lf 15704342629) (lf 13624254603) (lf 13624254603)) (lf 100617327796375) (lf 68725718605853) (lf 3162443)) (node (lf 3959644179) (lf 139100905971869) (lf 132506789404841) (lf 3441023)) (node (lf 56628540137479) (lf 129206375243915) (lf 134706483585203) (lf 16107044899)) (node (lf 20267261994) (lf 14832803989) (lf 8658034753) (lf 128655746220096))) (node (node (node (lf 1812127763) (lf 133057014022256) (lf 1812127763) (lf 1812127763)) (lf 16711688345) (lf 1135028616763637916) (lf 3244381)) (node (lf 981886983818403986) (lf 581699) (lf 1630362445917470762) (lf 10201333784)) (node (lf 8486322021408760414342) (lf 15906611405) (lf 112434676557187076642734132) (lf 11677769774)) (node (lf 132504104607917) (lf 14430036119) (lf 3178773) (lf 15704342595))) (node (node (lf 1237015) (lf 103916399648923) (lf 8929278099347788546210) (lf 3359083)) (node (lf 19193348118) (lf 1876173) (lf 110016382146554406048989228) (lf 117658213859356)) (node (lf 90068884478223274941366282) (lf 925793) (lf 13872528070710125199448) (lf 12214640694)) (node (lf 102816485367955) (lf 136903762043033) (lf 3359023) (lf 133054732320846))))) (node (node (node (node (node (lf 1204359) (lf 14362124374) (lf 1204359) (lf 1204359)) (lf 133602945163411) (lf 1117012018962432152) (lf 3522863)) (node (lf 47832447000599) (lf 102816283967642) (lf 1876195) (lf 3309933)) (node (lf 10805805208) (lf 56630687883271) (lf 139104127639725) (lf 128653330300956)) (node (lf 129205167038635) (lf 63228026216531) (lf 136905641238745) (lf 133053121708086))) (node (node (node (lf 13355835527) (lf 138553095848026) (lf 13355835527) (lf 13355835527)) (lf 1482901) (lf 121510733373595) (lf 3440961)) (node (lf 1261056275853262868) (lf 139101174472891) (lf 127558852821158) (lf 3424633)) (node (lf 1876137) (lf 50033081294923) (lf 16175136944) (lf 14362001443)) (node (lf 15906218155) (lf 7852433491) (lf 139104597409980) (lf 136351925076026))) (node (node (node (lf 13624369291) (lf 16644874360) (lf 13624369291) (lf 13624369291)) (lf 12953510057) (lf 68725987057693) (lf 3293523)) (node (lf 50031738707987) (lf 1581121) (lf 136905372803241) (lf 10200834072)) (node (lf 127005338443943) (lf 8634004080183119200394) (lf 1099011914909499570) (lf 16644333688)) (node (lf 97318524477583) (lf 48934106488855) (lf 3187075) (lf 13825065027))) (node (node (node (lf 5570453523) (lf 138555109113976) (lf 5570453523) (lf 5570453523)) (lf 1116998272785121432) (lf 6510321753) (lf 3490145)) (node (lf 121506840682651) (lf 1663171) (lf 130307900137643) (lf 131951596797976)) (node (lf 15637749927) (lf 183623744045126) (lf 139104664576181) (lf 133052584837166)) (node (lf 1466419) (lf 66526963769431) (lf 3359007) (lf 16643981379)))) (node (node (node (node (lf 1335435) (lf 131955757547606) (lf 1335435) (lf 1335435)) (lf 8929043885775664726162) (lf 51133398212635) (lf 3408183)) (node (lf 5838659591) (lf 35738222026781) (lf 1892455) (lf 3482023)) (node (lf 352291) (lf 127008023109831) (lf 132507057627309) (lf 138548935098396)) (node (lf 129204361715851) (lf 102157552558725185994768402) (lf 2072701) (lf 12482797626))) (node (node (node (lf 891803995751956615) (lf 15704342624) (lf 891803995751956615) (lf 891803995751956615)) (lf 170427993702438) (lf 990912328639266970) (lf 3547567)) (node (lf 14563942553) (lf 139100906021037) (lf 1908841) (lf 3375485)) (node (lf 1026919682631073954) (lf 50033081278475) (lf 64329148424243) (lf 786467)) (node (lf 12684992653) (lf 14564368595) (lf 3129472) (lf 113262583201856))) (node (node (node (lf 112160656171146) (lf 133056342933606) (lf 112160656171146) (lf 112160656171146)) (lf 16711606441) (lf 139103053766861) (lf 3490135)) (node (lf 102814874558603) (lf 175930450911292) (lf 8855486620552901755048) (lf 102264782405656)) (node (lf 100617059360903) (lf 630859) (lf 66528306159701) (lf 105564793733166)) (node (lf 96768768655502) (lf 1540279456911376406) (lf 3350935) (lf 14630469699))) (node (node (lf 14161207443) (lf 33539064422427) (lf 63229100089443) (lf 3309923)) (node (lf 8117288054694580748428) (lf 1646787) (lf 129758144315562) (lf 10940022812)) (node (lf 1400875) (lf 6510207053) (lf 136905641074869) (lf 105565330604086)) (node (lf 63225878470707) (lf 53332287332377) (lf 3490079) (lf 119860592590926)))) (node (node (node (node (lf 873787397950750854) (lf 14630518874) (lf 873787397950750854) (lf 873787397950750854)) (lf 3557187605) (lf 1558296054712647706) (lf 3359035)) (node (lf 118207768879239) (lf 68723570860061) (lf 1612345848116297766) (lf 3424627)) (node (lf 1400995) (lf 8486430125394151096454) (lf 9298240007367613317292) (lf 12215148598)) (node (lf 8633913990596238000266) (lf 133605361377491) (lf 14020102025498824900668) (lf 119859250413626))) (node (node (node (lf 5033517067) (lf 16912449632) (lf 5033517067) (lf 5033517067)) (lf 12282388647) (lf 68725987057755) (lf 3342661)) (node (lf 3959660571) (lf 106115557073053) (lf 13282196226605860028456) (lf 3359103)) (node (lf 30239724199943) (lf 120410416455883) (lf 1666395090623021106) (lf 15436374118)) (node (lf 1433647) (lf 14832836821) (lf 8658067521) (lf 12885729344))) (node (node (node (lf 113259295359110) (lf 133056611369066) (lf 113259295359110) (lf 113259295359110)) (lf 16711590041) (lf 1135028616763703500) (lf 3473755)) (node (lf 120409073868939) (lf 106115557105825) (lf 59930565173323) (lf 113259898847256)) (node (lf 6715398561535624495238) (lf 14832738507) (lf 68727597867061) (lf 117659421818926)) (node (lf 106114751783081) (lf 14564384919) (lf 3514795) (lf 1597541))) (node (node (lf 10182981059645553156114) (lf 1414163272302936090) (lf 133606435250403) (lf 3457383)) (node (lf 8117414157133615890572) (lf 1745097) (lf 68727060930667) (lf 105563585773596)) (node (lf 58827831894059) (lf 7584096333) (lf 9298262528114529304756) (lf 117659958689846)) (node (lf 102816619602099) (lf 119311441764505) (lf 3326245) (lf 126457662455886)))) (node (node (node (node (lf 4764917767) (lf 128657491050586) (lf 4764917767) (lf 4764917767)) (lf 12685058227) (lf 14832853195) (lf 3522875)) (node (lf 819738705199775878) (lf 68723570745373) (lf 128108608643239) (lf 3342709)) (node (lf 1384611) (lf 15638012103) (lf 132507057856689) (lf 12886237248)) (node (lf 7315365933) (lf 8929206032956583854226) (lf 139104664527037) (lf 126456320278586))) (node (node (node (lf 10403045515) (lf 15705350250) (lf 10403045515) (lf 10403045515)) (lf 100617260679318) (lf 68725987057749) (lf 3342667)) (node (lf 6107127827) (lf 139100905906333) (lf 136904835915977) (lf 3473791)) (node (lf 88858040197222780681601030) (lf 129207314800843) (lf 133605898215603) (lf 16107462768)) (node (lf 20267261990) (lf 16443416725) (lf 8657969249) (lf 131954281152576))) (node (node (node (lf 3422740499) (lf 136355548954736) (lf 3422740499) (lf 3422740499)) (lf 16711491737) (lf 1794263) (lf 3318163)) (node (lf 981886983818403978) (lf 614467) (lf 1630362445917274154) (lf 10201374744)) (node (lf 1384489) (lf 14832738445) (lf 139104933028083) (lf 15369355310)) (node (lf 132504104607913) (lf 972895731106496662) (lf 3293461) (lf 15705071722))) (node (node (lf 1677910035) (lf 102816351084699) (lf 827491) (lf 3391851)) (node (lf 2342938) (lf 1876181) (lf 139104396091627) (lf 119857237147676)) (node (lf 102816082665643) (lf 1728595) (lf 1693423836756607080) (lf 15369420854)) (node (lf 133603213615283) (lf 136903762026649) (lf 3408175) (lf 136353267253326))))) (node (node (node (node (node (lf 1335431) (lf 15369683030) (lf 1335431) (lf 1335431)) (lf 133603213598867) (lf 1117012018828214424) (lf 3277107)) (node (lf 3691175955) (lf 1548349) (lf 1908965) (lf 3285391)) (node (lf 12886220956) (lf 12027736546106338197510) (lf 130307900154029) (lf 131951865233436)) (node (lf 129204227498123) (lf 50033618214931) (lf 16712114409) (lf 136351656640566))) (node (node (node (lf 11208417415) (lf 827488) (lf 11208417415) (lf 11208417415)) (lf 2007221) (lf 14698569931) (lf 3473729)) (node (lf 10805780631) (lf 103916399665309) (lf 1044962122311188646) (lf 3449251)) (node (lf 1482925) (lf 58829174317131) (lf 132506990739632) (lf 14362632278)) (node (lf 12685025453) (lf 5704933397) (lf 139104597278908) (lf 138550948364346))) (node (node (node (lf 13624500363) (lf 16913309820) (lf 13624500363) (lf 13624500363)) (lf 12953510041) (lf 105180088500219139439820828) (lf 3342675)) (node (lf 50031738707979) (lf 21475369020) (lf 132506789159081) (lf 10939990040)) (node (lf 100616656707719) (lf 8634058123378647646346) (lf 133605831098546) (lf 16912769148)) (node (lf 96218744414351) (lf 47834326425623) (lf 3260675) (lf 13826023502))) (node (node (lf 12013707411) (lf 1531963) (lf 8657838173) (lf 3514795)) (node (lf 121506840682637) (lf 1728707) (lf 129207851638955) (lf 133051108442136)) (node (lf 1450153) (lf 13893197967) (lf 134706483601589) (lf 136351119769646)) (node (lf 32439284441139) (lf 53332287348761) (lf 3408159) (lf 16644595832)))) (node (node (node (node (lf 1597579) (lf 133055269191766) (lf 1597579) (lf 1597579)) (lf 8929061900174174208146) (lf 50033349713947) (lf 3424567)) (node (lf 5838921751) (lf 68723839311931) (lf 57731273482279) (lf 3539313)) (node (lf 417827) (lf 127007486173319) (lf 139104127393965) (lf 11677319203)) (node (lf 129205167022219) (lf 102158438020455122562727954) (lf 68727329366109) (lf 13087752250))) (node (node (node (lf 335897) (lf 16107044960) (lf 335897) (lf 335897)) (lf 170427993702422) (lf 1810525) (lf 3178821)) (node (lf 972865490711134356) (lf 139100906021021) (lf 66528037642343) (lf 3391869)) (node (lf 1368103) (lf 58829174300683) (lf 1666395641519816786) (lf 1335392)) (node (lf 15906349229) (lf 14832804051) (lf 8658067577) (lf 117660629778496))) (node (node (node (lf 112161729912970) (lf 136354877866086) (lf 112161729912970) (lf 112161729912970)) (lf 16711606425) (lf 139103053766813) (lf 3539287)) (node (lf 120407060603019) (lf 21475885121) (lf 9150634525732254580904) (lf 105563317338136)) (node (lf 127005875364007) (lf 6241755211) (lf 66528306159669) (lf 11677491246)) (node (lf 96218677297294) (lf 1540278906820018198) (lf 3416479) (lf 14631329882))) (node (node (lf 12013756563) (lf 32439015923739) (lf 106993846205060452603936802) (lf 3342691)) (node (lf 8117414157133615939732) (lf 1679555) (lf 1062978719843958954) (lf 95667980976156)) (node (lf 32438747504683) (lf 7584096335) (lf 139104664330421) (lf 12214362166)) (node (lf 63225610002451) (lf 66526426865689) (lf 3522847) (lf 13825212494)))) (node (node (node (node (lf 1105927) (lf 14630559834) (lf 1105927) (lf 1105927)) (lf 7852171315) (lf 1558296054712582170) (lf 3391803)) (node (lf 118209782161559) (lf 68723839311925) (lf 1612345848116068390) (lf 3506547)) (node (lf 1466531) (lf 8486466154191170060422) (lf 1974385) (lf 12482723875)) (node (lf 8633913991695749628042) (lf 133605092909203) (lf 14020102025498824769596) (lf 12483035194))) (node (node (node (lf 9597722763) (lf 15435874405) (lf 9597722763) (lf 9597722763)) (lf 12282388631) (lf 53332555816989) (lf 3162439)) (node (lf 6107144219) (lf 139101174472877) (lf 136905372803303) (lf 3383707)) (node (lf 56628540203047) (lf 129206509478091) (lf 134706483716307) (lf 15704342563)) (node (lf 166029410254886) (lf 16443449557) (lf 8658034801) (lf 15369502784))) (node (node (node (lf 113261375774858) (lf 136355146301546) (lf 113261375774858) (lf 113261375774858)) (lf 12953395353) (lf 995415378645057692) (lf 3490139)) (node (lf 837755303000948874) (lf 12953460897) (lf 59930564976683) (lf 117657945423896)) (node (lf 8486322024707362447522) (lf 15906480331) (lf 112434528969722038816768052) (lf 119858445107246)) (node (lf 132503030849705) (lf 14430134471) (lf 3547567) (lf 1876163))) (node (node (lf 954862087250813074) (lf 1414162721943142426) (lf 8634112179769926238370) (lf 3506535)) (node (lf 19193348118) (lf 1876169) (lf 62129722712109) (lf 13087506460)) (node (lf 58827026554891) (lf 794701) (lf 9298276040562678857908) (lf 119858981978166)) (node (lf 100617462112403) (lf 136903762043081) (lf 3309863) (lf 128656685744206)))) (node (node (node (node (lf 4765048839) (lf 131956025983066) (lf 4765048839) (lf 4765048839)) (lf 12148170901) (lf 14832853147) (lf 3350935)) (node (lf 963853893275631750) (lf 106115557187765) (lf 128108608413863) (lf 3252619)) (node (lf 1417379) (lf 15638143177) (lf 16175169768) (lf 1597603)) (node (lf 11879686315) (lf 1744981) (lf 139104664395965) (lf 128655343566906))) (node (node (node (lf 11476787339) (lf 16108003440) (lf 11476787339) (lf 11476787339)) (lf 12953510069) (lf 53332555767837) (lf 3457359)) (node (lf 3959644171) (lf 9298023808194401697964) (lf 136904835915945) (lf 3506559)) (node (lf 88859811084653856798556166) (lf 129206509461643) (lf 134156727894226) (lf 16241279011)) (node (lf 166029410254886) (lf 1761367) (lf 8657969217) (lf 133053792796736))) (node (node (node (lf 5570224147) (lf 138554572243056) (lf 5570224147) (lf 5570224147)) (lf 864791196094234776) (lf 1794255) (lf 3375457)) (node (lf 981886983751221386) (lf 680003) (lf 1630361895557480490) (lf 15369175064)) (node (lf 7046766631) (lf 15906480269) (lf 136905641320661) (lf 126455514972206)) (node (lf 864788446912544936) (lf 1777753) (lf 3424537) (lf 16107724912))) (node (node (lf 1677910023) (lf 103366643826858) (lf 860261) (lf 3457387)) (node (lf 2342934) (lf 1026937276964864194) (lf 132507057873101) (lf 10469769244)) (node (lf 96218878664843) (lf 50033618231379) (lf 1693423836756607064) (lf 126456051843126)) (node (lf 133602810945683) (lf 136903761928345) (lf 3440943) (lf 138552290541646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20cc433c36f0ff9 0x21ae35b85e490d3 0x21be07d886d8c42 0xd822ffc6a70bfd) (w 0x12bc41948718346 0x1adc31048739056 0x21de43682cc90eb 0x217441783f10dc9)) (q (w 0x21ee06180fa90f3 0x18aa43ec8230f4a 0x21fe167862b8bae 0x17b416785d50c51) (w 0x220e05882809103 0x1894442c6a70d49 0xb3c444c57d110f 0x223606187969117))) (q (q (w 0xbfa447c4750945 0x1a9c33143f987f2 0x15ea449c6a51123 0x21ac32f4895895e) (w 0x176435a85ac912f 0x226e35b86a09133 0x197c44ec6b70d69 0x1adc30a489f8b5a)) (q (w 0x22862e986748c2b 0x227435048a38932 0x2254452c5ad113b 0x22a6350857c914f) (w 0x182a455c8750bf5 0xba4274489b9136 0x59426848ad85ca 0xd861b082fe915f)))) (q (q (q (w 0x73a458c5d70bdd 0x4dc0dc48b38316 0x22de0b68282916b 0x20ca45cc1bb0162) (w 0x207a45dc85d06f6 0x80c13f48bd86f6 0x207c21b8706917f 0x16b2461c37b1183)) (q (w 0x175c36048c58d7e 0x17aa2f7c5ef0b5a 0x21ea463c6010d1a 0x30c07e48c9811e) (w 0x23360ba81ba9197 0x233e08b82070029 0x15da468c28f0591 0xa442ca48d3844e))) (q (q (w 0x146a46ac5af0aaa 0x74c29048d78966 0x13cc27a881f11b3 0x72c02084ec91b7) (w 0x237e143888291bb 0x18842f582cb01fa 0x17ec30085d90ba6 0x238604080fe8bf7)) (q (w 0x1692471c21b0411 0x1882472c1a1034a 0xb2c13888e78c2a 0x1eca474c5b3051e) (w 0x13f428f48eb8206 0x196c34f863091db 0x1292223c44705d6 0x15742a148ef829e))))) (q (q (q (q (w 0x23ce27e84e891e3 0x23d6166886d01fd 0x23de3e182a30f4d 0x1e2a47cc2510259) (w 0x23de47b82b9055e 0x23ee3e587270029 0x19922ecc5d90d59 0x23f631486658cce)) (q (w 0x190247fc68d0c7d 0x174430746418cce 0x17662ec85e49203 0x179635786b10c45) (w 0x33c00a4903859a 0x1adc32849058196 0x185a484c65f120f 0x24362f3890b8d62))) (q (q (w 0x243e3c585c10f2d 0x40c47585b30f85 0x244e2da88349223 0x1e52488c9110b82) (w 0x24163c78719120a 0x1cae3e7872b0029 0x241406880c9019a 0x245648386ac920b)) (q (w 0x245e3a387e90029 0x1c763d5871d0029 0x1cbe39787d30029 0x1c663c787190029) (w 0x17d417585cd0c69 0x246e35d85ac9233 0xadc2d481ab05b1 0x23e612b88f8923b)))) (q (q (q (w 0x7221fcc3f507f1 0x174c300491f829e 0x248e31381bd1243 0x36e06e800b01b5) (w 0x8c206ec6b70c15 0x221c2bf460b9136 0x8c406e8620924b 0x24a60f28272924f)) (q (w 0x8c4495c5d50c21 0x122c2d1492d8bda 0x1a9c325492f8912 0xf34499c5e91263) (w 0x192635b8648926b 0x8ca49bc9010bd1 0x52495c5ed1256 0x1af249cc7710e2a))) (q (q (w 0x16b4300893b8d1a 0x181249fc1bd127b 0x74416c46058bae 0x8f24a1c2b71283) (w 0x113417f4945829e 0x1dd41f28786928f 0x1ac435749498ef2 0x25362ea85ec9297)) (q (w 0x1d5414f81d50259 0x69c3c988070e4e 0x211c3a388f8929f 0x23e24a8c2a1054a) (w 0x1dac3be87150542 0x3e649a80f88e2b 0x17b40de85d50c05 0x201c393812c8bab)))))) (q (q (q (q (q (w 0x254e31782ea8e4f 0x255608a811704fd 0x255e244848b0b49 0x4b247cc95511f2) (w 0x23e43a3c8470e8e 0x17d24aac25104ae 0x73a2e6c11b0b9a 0x8d400a85f5807a)) (q (w 0x5f4141827f00de 0x256e245854092b3 0x9fa4aec2a50501 0x2586140895f8086) (w 0x7224b1c8fd0599 0x62c27649658316 0x25a649883cc92cf 0x13aa4b5c55d0a81))) (q (q (w 0x248c166496d88ea 0x25be35886529247 0x1f024b8c4750a8d 0x3da4b9c5b50b5e) (w 0x15742c549759162 0x25e647f85ea92ef 0x25ee40684b71011 0x25f62d985af1065)) (q (w 0x25fe2db85bd1065 0x26063d985b90f81 0x26042e085bb1065 0x51425d84a89303) (w 0x1de42dc87869307 0x17fe2ff860e930b 0xadc307c1db05b1 0x174c2f580fe930f)))) (q (q (q (w 0x24d407f46018c02 0x12a24c5c7551313 0x53c0e7498d829e 0x26461c2881a931f) (w 0x264e147828d0e19 0x16b416688750d69 0x21624cbc29b132b 0x12aa4ccc7050536)) (q (w 0x3fa4cdc2e305d2 0x17d414148819102 0x1d4400a45f58312 0x1c8c00a499d8e22) (w 0x11b441647238f8e 0x87e10f8078933f 0x268637f80b71029 0x268e41585b9109d))) (q (q (w 0x2696242848b0a7d 0x269e02881890395 0x562300c6010379 0x59429241598226) (w 0x1afe33386be9353 0x17bc07f45ed8bda 0x20bc2dc885c9357 0xc7c29249ad92fe)) (q (w 0x26c62e9868a935f 0x26ce3aa83e50ecd 0x1bfc41a843b1029 0x6840d784ec936b) (w 0x19ee35b867a936f 0x98a4dcc4ad0a49 0x1a524ddc121024e 0x1adc34846958d4e))))) (q (q (q (q (w 0x26f60b585248d23 0x165a4dfc16703bd 0x79413f49c19206 0x271635085829387) (w 0x1aca4e3c37b1019 0x174635285970ba2 0xa02359c4890a25 0xb2a4e4c21b0446)) (q (w 0x239c13949cb8c42 0x17fc11648e78596 0x17fc0df49cd837e 0x7b40ba89cc8bff) (w 0xa140d08192939f 0x1aac2e149d18502 0x46c00085f113a7 0x5c60b8817713ab))) (q (q (w 0x15fa0bbc4ad0af9 0x1ac434949d787e2 0x2766279851e8d27 0x6fc301894d01ed) (w 0x6ec45582cc93b7 0x17142e1800093bb 0x17160ec89c68b87 0x14ca4efc5490b29)) (q (w 0x226c2c149e18a96 0x67c0ca489b8462 0x185c35885fc93c7 0x55e089815693cb) (w 0x279e3d281750ecd 0x187245bc287116d 0x121423c45d78bae 0x11427844798232)))) (q (q (q (w 0x13cc2ca461d8086 0x27ae1b9882e93d3 0x27b601f804109e1 0x27124f7c37b0ff1) (w 0x13f427549f1895e 0x1a2c2e9862693e7 0x1a2e14385a68ba7 0x13f42d149f58a92)) (q (w 0x27e60f6853493ef 0x1fba225c44b128d 0x8842d3494793de 0x27f62a485a693f7) (w 0x1a3433f49ff885e 0x16a411485a29403 0x6840d381ca9407 0x281e0b081ca940b))) (q (q (w 0x9ca504c2b30b4d 0x5d426e4a0b83da 0x19f6358867c941b 0xec41cd460d8c1a) (w 0x284627985a8941f 0x175c1384a13850e 0x285e25c851e942b 0x16a250cc1370459)) (q (w 0x1aac3214a1b8772 0x287625684928c87 0x173e2e785fd0375 0x1ffa31dc6ab0c75) (w 0x12b42c14a1f8a96 0xa1408a89d09443 0x288e15285a693a3 0x1ef2512c4f50b31))))))) (q (q (q (q (q (q (w 0x1a9c3394a2786e6 0x28ae0b181589453 0xbfa305c60b0af9 0x5a42674a2d876a) (w 0x185a517c51f0a46 0x48413245cf8b9e 0x28c62d187c28c2f 0x15d2519c3af05fd)) (q (w 0x1e2a2bac58b044e 0xfa42bf4a358502 0x162c0b584cc946f 0x28e650084dc899b) (w 0x6ea51dc1550949 0x28ac11e4a3d9242 0x1b4c3638014947f 0x290611182d88d8f))) (q (q (w 0x290e091812703c2 0xbac00089d30c5d 0x79c0f589d48c5f 0x167c114857693a7) (w 0x47608e8014948b 0x291e16c816704c5 0x29262c5848b0ae9 0x8f2525c373103d)) (q (w 0x80c1424a4d8406 0x29461508282949f 0x168a48cc9190235 0x17fc1194a53876e) (w 0x11de24284768bff 0x29562d985c10f85 0x116a4b1c96308d1 0x1d8a22cc45905f2)))) (q (q (q (w 0xee429f445b86e6 0x13241fb858a94af 0x29660b5858a8993 0x5252dc5a70ed1) (w 0x11a252ec0990136 0x298607d8a5f912e 0x151a531c08301f5 0x1ac42f34a658406)) (q (w 0x29a62e0882e94cf 0x22762d6889d0afd 0x227c2344a6b8a96 0x29be4b786b894db) (w 0x10d4538c5ad0822 0xcb43174a738b66 0x11d429f4325864a 0x29de486827494eb))) (q (q (w 0x8bc53cc93701fd 0x88c0d7812c94f7 0xb2a53eca590b46 0x15ca53fc5b50536) (w 0xb2a540c2210a76 0x144a492c5bb124a 0x9bc29a451386b6 0x7742904a8389be)) (q (w 0x2a1e27a84d8950b 0x194a544c4b70a49 0x105c43d8a6794ce 0xdfc3174a8b8186) (w 0x2dc20b437f870e 0x6ac2894a8d8656 0x146a289c5250a3e 0x1a3432a4a8f8d12))))) (q (q (q (q (w 0x143417f46558cfe 0x9fa33fc9af0a42 0x24d2548c2210452 0x24d6531808307ce) (w 0x73a549c435082d 0x24242344a07940e 0x3f254ac4151213 0x18f22f6c5ad0bda)) (q (w 0x419985cb0c3e 0x2a6628184e8952f 0x145254dc2030a81 0x58414185250b3a) (w 0x8840aa82090242 0x129429f8547046a 0xc4c17a831d0732 0x134254ec47509d6))) (q (q (w 0x159c2af812d0a02 0x2a8611a8540953f 0x2a8e0b282ff153e 0x55455184b908b5) (w 0x1c4425184ab02ca 0x116e23a87510eba 0xa1c551c2cb0e99 0x1bbc14182a3154b)) (q (w 0x2a4c06180b70e96 0x1ac435b86230ca2 0x10d42c986af0d5a 0x158c3b387690b72) (w 0x1d6417f85490abe 0x2a741eb83090a7e 0x13cc3a9875708b6 0xcfc1a0833b008a)))) (q (q (q (w 0x1c4427884eb0646 0x2c23a87510eba 0x63c2b382088677 0x11d419d853f0a8e) (w 0x1b2222dc00b0e22 0x1ec04083dd07ea 0x2a761b8875887eb 0x24dc1174aa78ea6)) (q (w 0x2aae27e87689553 0x86c556c5010259 0x1d8a557ca59099a 0x16dc2d78aab9556) (w 0x192c44884689563 0x2246230898a8c97 0x11a41bd84351555 0x150c55783df113e))) (q (q (w 0x1d5c3ae87110abe 0x3fa4c5c75908be 0xdfc559c3cb1266 0x224455ac30506ee) (w 0x1d6c387874f1123 0x117c3ab875f0062 0x11843aa808f0eb2 0x1d64230898b1366)) (q (w 0x16f42d98aaa9317 0x2a9c3ac898b1557 0xdaa22dc45b0e92 0x150a4c5c461062e) (w 0x2ade2af83f3155e 0x13f455cc36f0ec5 0x17bc07d4abb8ed2 0x2afe21b8a6c957b)))))) (q (q (q (q (q (w 0x2af2560c08f01f1 0x29d455b4ac3811e 0x11845534ab78abe 0x2b1e0c78a4e958b) (w 0x524564c4bb0949 0x159c2b1812d0a2a 0x11d419d853f030e 0xcee17c875d0e22)) (q (w 0x24d2565c63505d5 0xff43648083156a 0x157c2a18aaf07be 0x1d6c388870f0e9e) (w 0x1d5c3af80310eba 0xbaa55ac75908be 0x187c31a8a6d0866 0x23404480010b96))) (q (q (w 0x22443ad870f0e9e 0xc43ad870f0e9e 0x117c3ab87590ebe 0x1d640618ab51366) (w 0x1d541cf845f0eae 0x2aea31acac70e96 0x29b2448ca6d086a 0x18d45534ab5885e)) (q (w 0x18d622d833b158a 0x1b2255dc03d06d5 0x2abc1fe8759126a 0x1d74388855f0a86) (w 0xcec3af83030162 0x124c0af813c958f 0x193433386770932 0x17dc323838f0792)))) (q (q (q (w 0x17242e5865d0c3e 0x1d3c04680890002 0x118c20480f90e1e 0x1d4c18180b10062) (w 0x14a43ac89b30eaa 0x13c4235822b073e 0x2b1c19d875f0086 0xc5c31a8abb0ea6)) (q (w 0xcec3a88ac50eaa 0x2aac3ac40f988b6 0x16b207cc0f9027b 0x1abc35883178d72) (w 0xa1c07986ee8677 0x1ab42c985950876 0x2ac42d686b50d6e 0xef41dc87670ed2))) (q (q (w 0x14fc2a4855f0ac6 0xec02284e10eae 0x3e627980f90682 0xff436480851355) (w 0x14fc23a8543155e 0x1d7455b87550abe 0x1afc326439f8e22 0xa1222dc3cd0b5a)) (q (w 0x18d6467854709c6 0x21ec07d874b0162 0xc543ab83f50bde 0x1d4407c846108ba) (w 0x191e2f7887a87eb 0x1d5422f8757011e 0x1d5c55a842c8d73 0x1d643a989b31122))))) (q (q (q (q (w 0x1d4431a874b0d72 0x1ac433084688c6b 0x1afe21a85930d5e 0x2246377844514d9) (w 0x1d5431a80b11585 0xe7e1cf80f907ea 0x13c446781a50321 0xc541ee46358a8e)) (q (w 0x15fa52ec46114ba 0x164c35786b10d46 0x32c44846a3886a 0x26cc3518757085a) (w 0x1da452e87590ece 0xedc2af85630772 0x1d2410285430a92 0x18d423a813d073e))) (q (q (w 0x1d4407c801509e6 0x245454940cb8e22 0x1d6421a80c30b26 0x25a21cfc45f0eae) (w 0x16b435d89b3011e 0x1d7c1fa87550606 0x1c4400a82050e92 0x2ac41cf87590ea6)) (q (w 0x233c3a5855f0ece 0x15242b187690a8e 0x13cc19184e10a7e 0xfd607c80cb0ea2) (w 0x128c2558165153d 0xd0c1fa845d0626 0x1da43a58ab1073e 0x157c2b188cf0ece)))) (q (q (q (w 0x138429f85470a92 0x1c4407c80cb0646 0xbe427987510eba 0x3e6323874a8197) (w 0x1da41cfc2af0ddd 0x296c1fac435086e 0x227c2348635886a 0x117c3ab808301f2)) (q (w 0xed43ac86c9154e 0x1d5455783df07fa 0x1c442af8ab70a86 0x24943a646a38eba) (w 0x152414380d90546 0x138c2a1827f050a 0x140018a650406 0x158c35f87688d5f))) (q (q (w 0x10d453646bf8a92 0x4b428287691123 0x3e404186c90496 0x150c0fc875d0e22) (w 0x1d5c27986af0d7e 0x18d6217863481f3 0x1ae43a586bf14da 0x1d644d980f90e92)) (q (w 0x118422f87550eae 0x164a07cc76709e6 0x152444e46af8676 0x1a8c07c8aa68d73) (w 0x52c56440f98196 0x1292351c12d0a2a 0x48454f84a30056 0x14fc2b385630d46)))))))) (q (q (q (q (q (q (q (w 0x3e22b3c2f908ea 0x1c440658567027a 0x24ec33a40cb8eba 0x4f624980f98b5a) (w 0x13322b3c763095e 0x1d8a33aca59155a 0x199c32646a386f6 0x24960c788ce8d7f)) (q (w 0x9dc49dc5d70d81 0x18fc1b249698b5a 0x1d4a31fc6bd0d1a 0x18b4309468d86de) (w 0x16b411786c10c27 0x18fe31f85ac94b7 0x1da452ec5b30eb1 0x2aae1ef8468953f))) (q (q (w 0x32c17f84ff0d45 0x1332065c75d0ea2 0x1adc32f875d1556 0x25a2351c5ad0d6a) (w 0x1af42d64aab8186 0x32e06587588d7b 0x2ab63b1837b0eb1 0x1a32557c08f01f5)) (q (w 0x133255bc76308c2 0x164c1ef89b30a92 0x1ad435b86ad14da 0x117c3ab84350b5a) (w 0x1d8c2de84f30eba 0x1a342818769156e 0x197434d46b58ec6 0x156617585590c66)))) (q (q (q (w 0x226425785bd1389 0xec426687671366 0x2adc35a82ff075a 0x32c3a8875d0b7a) (w 0x124a35ac7630ebe 0x1ad43ac46b7895e 0x27161f38a6c8d6b 0x19d412a8ab78d92)) (q (w 0x1d541d883ad0e22 0x13f43b484350722 0x13fc17f83930eae 0x32c3ae87510d6a) (w 0x2b0e4d98a6c9577 0xe4c3ab84351576 0xbfc1c884fd0ed2 0x1d743a886b509fe))) (q (q (w 0x19d255dc7590196 0x16d43b3874d04a6 0xeb41d88abb1562 0x13f427f876905fe) (w 0x1d443ae87110d6a 0xa411e46758196 0x58c25246b58956 0x1292563c4bf1577)) (q (w 0x29f42d34ac98292 0x157417f83ad075e 0x18c41754a7d8a06 0x2b36047822e8c63) (w 0x128c252802b0625 0x2b4618784aa959f 0x22be25188af0955 0x2b0a569c4b70b15))))) (q (q (q (q (w 0x1d5c5698759086a 0xe4c1c883ad0762 0x13f427f876905fe 0x32c3a8875d155a) (w 0x29f454f46758cea 0x1c4433a8ab10ece 0x32e06587510eba 0x1d8a33ac55d0b45)) (q (w 0x30c13b468d8d1a 0x2a7e18083dc94fb 0x2ac62b081f90a85 0xbaa56ac0c3082d) (w 0x8842bb42eb8c66 0x12d2319c53f0a8e 0x57e249849902be 0x7fe0fe81ff11c5))) (q (q (w 0x4b42b08ab10a86 0x147c29184c5033e 0xbfc556833709da 0x1c443ae80cb0ea2) (w 0xe7c3a54337954e 0x28ba1cfc0c3016e 0x2ab43ae80cb066e 0x12d60cf8522866f)) (q (w 0x147a09ec4ad0279 0x19cc2498ad7895a 0x195a339c6bb0d4e 0x24ec2d646578cce) (w 0x24ee1ef8a6c8d77 0x1a8e21a855f0d45 0x67c0968ab103fd 0x1c4428f8523098a)))) (q (q (q (w 0x19ca0ffc5430eba 0x16b45398a6d0782 0x7fc2768323086a 0x14fc23580cb0d46) (w 0x2b143aa83370abe 0x12d427641ff8ebe 0x7fe0ff87588ce7 0x105c16588750ca1)) (q (w 0x1d2c191874d0172 0x4b415689b7056e 0xa1c10e8a590dde 0x169421783b508a2) (w 0x1c440ff87690cea 0x157c2a180cb0eba 0xadc3a641ff866e 0x1d6452c812d0b82))) (q (q (w 0x19d42d283b5043a 0x1d743888a5d0ed2 0x2872328c55f0a86 0x1934333851f0cee) (w 0xff43648083079a 0x4f42c5464d87be 0x1d4c1818ab90c9a 0x117422f87550eb2)) (q (w 0x11ac32881ff0eae 0x1d7c065855f0a7e 0x159c3af413d866e 0x28bc3b141ff945e) (w 0x11c1a1456786de 0x11a2326c4eb09d2 0x9ca328c4350cc6 0x1a9c32846778d76)))))) (q (q (q (q (q (w 0x16e43ac46a38d4a 0x1aec3ae81fe8d77 0x1d7c3a983030ece 0x7fe29f846b0eaa) (w 0x22443b48ab50b45 0x1d5c3ac89b30d76 0x4f43b381ff08be 0x159c3a941ff8196)) (q (w 0x32c2b3c7590eba 0x1a8c44a4875827a 0x1d5c517875f0ec6 0x1d644d9887508be) (w 0x7fc2a485630ed2 0x4f43b386bb0eba 0xf720ffc0cb066e 0x1a8e180833780f6))) (q (q (w 0x4f40ff84610acd 0x29bc20a413d8196 0xa8c14041ff8b5a 0x4842688a3a8acf) (w 0x233c00a8191040a 0x6840c846bb861e 0x1aec346487584f2 0x1d443ae8711115e)) (q (w 0x12d4096468d808e 0xd0c22e8acf0976 0x11c11087510eba 0xbe42af868d0e22) (w 0x12d62a3853f0eb2 0x194435386a50afd 0x1d9c29f85491366 0x12d419e875708c2)))) (q (q (q (w 0x25b42b1855f0ed2 0x32c23a84e90a7e 0x55225ac759027a 0xac00a8ac7040a) (w 0x18cc2c384a3094a 0x11c43a853f0b52 0xd54388896d0a8e 0x1d743a884b505fe)) (q (w 0x4f4065847509d2 0x194625b851e896b 0x16cc3b3855d0ed1 0x14fc25a87590b72) (w 0x3f209ec13d08ea 0x12d632986b10bce 0x87a23cc2e908f1 0x46423b421f80ce))) (q (q (w 0x83e08b820e88ef 0xe620aac11302a9 0x122c2b9439985ce 0x11ee08c847a8ae7) (w 0xc4a18cc2e30631 0x45c106431385c6 0xe76173839c841b 0x6520c8c1150321)) (q (w 0x4540c94195822a 0xd0e17283428327 0x56a1cdc2e70735 0x45c108415b8226) (w 0xc5617183148423 0x82a2b8c48b0ae1 0x45c104420b822e 0x194e24588d28413))))) (q (q (q (q (w 0x65a2bbc48b0aed 0xb941a34197822a 0x14462448510868f 0xd221a2c2e50689) (w 0x121c265434985ca 0x134624384d08997 0x133a28ac4890a29 0x45c47144cf890e)) (q (w 0x1a961738a0e8d1b 0x2a02358c11513c5 0xee452246bb8916 0x22562df8a688e23) (w 0x5ea43ac11710e9 0xb74199417b821a 0x156e241855a8667 0x7ca2abc4830aad))) (q (q (w 0x43c0f841f3821e 0x13ee24084fa83e3 0xe321c7c2df071d 0x42c09f438d85be) (w 0xc1e16d8306827f 0x11ba238c11108e1 0x444239446f8222 0x1c56123871488e7)) (q (w 0x235a469c5b913ad 0x25444aa48d78b6e 0x254616e8a9691c7 0xc92086c10d02e1) (w 0x17044b1417185ba 0xdfe16f837e864b 0x265a4aac11f12b1 0x172400049598b6a)))) (q (q (q (w 0x172e2e580008b93 0x46a000c5c70001 0x17cc08d45c78be2 0x16b636085ac8237) (w 0x178a2efc6a70bbd 0x18b42f045e38cce 0x17c6355866a8bc3 0x18c22f9c6ab0c6d)) (q (w 0x1a1c000462d8d3e 0x177632e85dc8003 0x1722318c65d0c89 0x197417545c98cba) (w 0x17e630f85f885d7 0x522e5c61f0b95 0x46400a41138226 0x45608a80148233))) (q (q (w 0x5208bc1170029 0x1cc400a411f823e 0x18de39a80148c3f 0x52322c7410029) (w 0x1bb400a465d8e7a 0x19ae3a280148ccf 0x4b200ac7390029 0x340964007800e)) (q (w 0x46008812c801b 0x11c2096c71f0259 0xb84237447185c2 0x11ce170847288df) (w 0x11ba238c47d08e1 0x11f4239446f88fa 0x1a1e174847688e7 0x1aea23dc48508f5))))))) (q (q (q (q (q (q (w 0x122c388469f8762 0x46617481188d4f 0x4b230fc7d50c3d 0x1f6431b412d8fae) (w 0x19163f186448c6f 0x199a32ec7df0cb9 0x1f9c33546678dee 0x563ee80148cd7)) (q (w 0x23e2355c5b511a1 0x16cc44846bb854a 0x48426785248d83 0x133e51786b30356) (w 0x1502376c2370d19 0x1c08b46f780e6 0x1bdc1cc4711801a 0x30c53146f78a7e))) (q (q (w 0x1cc64b783168e3f 0x148a39ac32b14e1 0x20453d473986b6 0x1d0625889188e7b) (w 0x28fa3a2c0430325 0x3623eac00500da 0x224614087d78086 0x105247cc8990c41)) (q (w 0x1ab44b7859711be 0x232a46fc899062e 0x265e4628919929a 0x3fa304c5c90c11) (w 0x2dc55749d78106 0x283e2848a2e93c7 0x151a50ec3af14ad 0x29ea1d8c5410762)))) (q (q (q (w 0x6ac3594a3b811e 0x1af2522c51f0a4a 0x6bc2884a579402 0x2242e54a5d8b4e) (w 0x1732534c0ff011a 0x245420b42998532 0xa5421d80b90b32 0x29c62af8ad294df)) (q (w 0x1662540c43b1519 0x20c4d54a979206 0x23e647c82ce9573 0x12b416788870b05) (w 0x1c4ce48878a3e 0x150a4cec00d0022 0x2b660f28ac586fa 0x99256dc94d01f9))) (q (q (w 0x298a56eca4d0292 0x12dc2894adf816e 0x147c2798a9695c3 0x23c4404a97896e) (w 0x2b8e14382d89103 0x165a572c38b02e1 0x17642c94ae78676 0x94c12c899c8bb3)) (q (w 0x14042914ae98eba 0x1a4c0f2853295d7 0x17b246fc31711be 0x69428a4aed816e) (w 0x8c0894aef89e2 0x17462e8857e95e3 0x2bce1f480831565 0x1a8416589f50afd))))) (q (q (q (q (w 0x2bd632786490c56 0x2bde27d82eb0d09 0xb6257cc0b501f9 0xc1a57dc1db0542) (w 0x168a31cc5cb0c72 0x2bf62b48a5d94ba 0x148257fc5690b45 0x10ec20a4b018a02)) (q (w 0x1cc3ea4b03816e 0x16a411485728fab 0x11d45174b058b46 0x26763ae899c960f) (w 0xfd621783f50b51 0x2c26228845305fd 0xe7c3778b0b8b52 0x2c363ae8751016e))) (q (q (w 0x2c3e29181a70b51 0x11a2529c3b514a5 0x1062588c6810cca 0x67427d4a839506) (w 0x128a27dc5930b2e 0x128a589c3090972 0xc7428f4b158612 0x2c66167874c962f)) (q (w 0x14fa58dc47509d1 0x2a8a58ec5630722 0x1502551c2870572 0x17c1c74b1f8aca) (w 0x11221c7c3c9079a 0x13a2224c62d0cb6 0x11a2316c4ff0672 0x1a1427d465b91fa)))) (q (q (q (w 0xbcc28a44fb85d6 0x2c6c27880cb034a 0xc7425240cb88ea 0xa9414146858956) (w 0x2c8604780fe91fb 0x11d458d83550c99 0xa0c10e820c8c9b 0xc7c4764b23850a)) (q (w 0x2c9e0f2822e964b 0x63c594c0cd0505 0x105413585969657 0x1a544b7894b0a66) (w 0x128a596c91b062e 0xa3c4ca4b2f8602 0x2cce279851a9663 0x2cd6140819f0e89))) (q (q (w 0x237a59bc1850a29 0x13a246fc54b070a 0xa0a59bc4f1166e 0x2c1259cc2a1030a) (w 0x27d41654b058a12 0x13f432849f5913a 0x128c01581549677 0x86c1074b3d894a)) (q (w 0x2241e74b3f847a 0xc0c1b24b418712 0x2d1626182fe9687 0x2d1e1fb83f305fd) (w 0xbfa58ac4bd1629 0x15d21fec3ff07fa 0x26aa2bac2f50986 0xce454c4b49811e)))))) (q (q (q (q (q (w 0x141415685a89533 0x15ac15485a69697 0xa0c037820c969b 0x14ba5a8c27f169f) (w 0x14925a9c91b0d2a 0x14044ce8b5582ce 0x80411e4b578a3e 0x2d6e1be83dc96b3)) (q (w 0x2d7615381f50501 0x16a25afc0b11579 0x14825b0c505057a 0x26725b1c4c502ce) (w 0x11e42744b658ad6 0xaec15e899c96cf 0x5e41c585ca96d3 0xfd4565874b1506))) (q (q (w 0x1d3c3ad84330862 0x136427984df0e1e 0xe2e1c18ae482f3 0x10bc21b8b610ddd) (w 0x2a0e5638b3c89b3 0x2672572c1af0b4d 0x21fc3344b618a1a 0x2db604080fa96d7)) (q (w 0xa025b5cb6b08d1 0x7f42a14b6f8406 0xa5c1654b718ac2 0x162c2b08b5696e7) (w 0x1694157845696eb 0x16925bbc55d0cea 0x16c2e44b798a16 0x2df643f865896f7)))) (q (q (q (w 0x1d625bfc3df0d81 0x16c31c4b8194da 0x104420a801d0066 0x3f25c1c3cb0792) (w 0x6940c84b858162 0x1d8c27a851a970f 0x254c31d83329713 0x12b418284928c77)) (q (w 0x1524030858b0b86 0x2e2e236852f0a6a 0x14bc29a82170ab5 0x2e3e5c58952971b) (w 0x169258cc25b1631 0x12dc5c44b918a0a 0x93c5414b89895a 0xf9c3648b891507))) (q (q (w 0x2e263b088990d12 0xbfa57ecafd05fd 0x2a9257fc44b15fe 0x13cc31085a504b6) (w 0x29a2552c899156e 0xc1a55bc0fd0166 0x2e4e1e583c9003a 0x13ea5c1c3851705)) (q (w 0x2d9a1a9c59306a6 0x11a227dc323091a 0xacc4ce48939126 0xbd422b4b67856e) (w 0x12c40998494972b 0x2e66152827e972f 0xe145c184fb0821 0x146a27dc9070c92))))) (q (q (q (q (w 0x1a6c2ab4b9b895a 0xd54516455785d6 0x2e7622785a6945b 0x2e7e4628657082d) (w 0x2e8610c83ab0aad 0x2e8e2cc859306ea 0xe445d2c55f0a7d 0x16645d08592974f)) (q (w 0x22643568ba29743 0x22645528a8e9753 0x2a3e1ef858b095a 0x2d82552ca5f1195) (w 0x1494522856102ce 0x2d8625b8ad30a3e 0x13f45928a5305fd 0x2eae10e820894a7))) (q (q (w 0x76c29181af05b1 0x2a1625d8a84975b 0x28ca5d7c2070509 0x241c5c14a3386aa) (w 0x2e0e234865f0c92 0x10545d8c0c10c75 0xf8432b83751767 0xe1453688c514e6)) (q (w 0x1d5c3ac874f0eb6 0x1d543b2876908be 0x1d8c54e875308c2 0x2cb43a54bb589a6) (w 0xe143b3854b11be 0x2e2c3af48df8eaa 0xcc45c4841512a6 0x195c3498a2906ea)))) (q (q (q (w 0x246c53983df07c2 0x11ec53688c5062e 0x1d6c3a88bb50ec2 0x1d541c2870f0e9e) (w 0x1da43b2876311be 0x1d4c230845f0eae 0x7c246fc759153a 0xd344a841f18c0e)) (q (w 0x104404680890182 0x21ac48380ff01fa 0x25463108b188c0f 0xf9c36486078c0e) (w 0xe14269870f0d82 0x1da43b284610eaa 0x2a743a9845f0eae 0x12dc5414b198eb2))) (q (q (w 0xcc45c78414965b 0x195c3498a290652 0x231418b891b14e6 0xf9c3648b2d0ebe) (w 0x11ec36083df07c2 0x1d6c3a88b190ec2 0x1da43ac870f0e9e 0x117c3ab8765070a)) (q (w 0x2a743a984610eaa 0x26cc36048df91be 0x1d5c3b4875911be 0x2a743a9846108be) (w 0x1d5c360876891bf 0x2c6654e875308be 0x12f4539837d0279 0x11d40658a830646))))))))) (q (q (q (q (q (q (q (q (w 0x2ecc20840cb8ed2 0x19b423984930782 0xdd45d082eb0a32 0x246c4b7894b1452) (w 0x1b24065875f062e 0x134c58c83e107ce 0x11843aa874f0eb6 0x1d4c22f87570ed2)) (q (w 0x15e43b18529153a 0x13d45d48a6c8197 0x1d6c2bc80cb0ec2 0x1d8c29487690e9e) (w 0x2a743a984611586 0x1d2c0fe8b568197 0x20c2a4887b0a86 0xffc27986c90b26))) (q (q (w 0x4f42618b750a3e 0x19844a586691162 0x1d2412786c88783 0xf2c047808307ff) (w 0x197c32483c106fa 0x2ec21e0c76908d2 0x14662088415069a 0x130c09e837d0c0d)) (q (w 0xf7c1f386c916ea 0x2a7438784d30782 0x181e1e189aa8783 0x19e42e5830502bd) (w 0x2e841758acb09aa 0x10541948331017a 0x2d843af86070822 0x246c35686571452)))) (q (q (q (w 0xf7c1f08899118a 0x15e41e087611702 0x1d54387874f0eb6 0x117c3ab876908c2) (w 0x145c2948a9d0ea6 0x2b0c3ac88df0196 0x2a743a984610eb2 0xf8439885188197)) (q (w 0x1d3c3ad84d314da 0x2b2a0afc385153a 0x10441ba833114d2 0x23141f0894d0cae) (w 0x1d3c3ad876114da 0x57c3b183850e1e 0x13ec32f415f8eaa 0x22644a843c188d2))) (q (q (w 0xf041f386c91366 0x2a74387874f09fa 0x14d21e0c7550eca 0xbac34d44d583ca) (w 0x1a4c2088b8d0652 0x11b446283170cae 0xf9c3648b2d0ebe 0x29b41f289b307c2)) (q (w 0x57c1e0876108f6 0x1d6c3a88765070a 0x1d5c23087550e9e 0x163454e875308be) (w 0xf060f2854082bf 0x29b44d9855d151d 0x1d4c23087550ec6 0x1d64065815f153a))))) (q (q (q (q (w 0x2abc53183fe89f7 0x1d542ae85a5073e 0x115a1ffc4fd0eae 0x15244fb85a516d2) (w 0x23b425684c70af6 0x146627e82f305ea 0x104c1918b0709d1 0x146409e8b0d06fa)) (q (w 0x241c44283ff0ece 0x19a432f86631162 0x13f43ab875d08d2 0x32c3ac815f09f6) (w 0x2a743a9846108be 0x1b2443589508827 0x104c4d983e707fe 0x1d4c230875508be))) (q (q (w 0x1d64065815f153a 0x240456643ff89f6 0x150448d874903ca 0x2b4c3648477049e) (w 0x157453683df07ce 0x13ec1ff8ac30ea2 0x11843aa875902be 0x32e0658a9d0ea6)) (q (w 0x57e54e845f0ea5 0x1d643b484350eae 0xcfc0c843ff8196 0x13641fa84e909d6) (w 0x11843aa433f89fa 0x1d621faca9d0ea6 0x22ba209c0cb08ca 0x2e4a26cc4a3063e)))) (q (q (q (w 0x14ca27dc9530be6 0x18ac55145198a92 0x16a42a4852f0d32 0xcfc27e89f708d6) (w 0x10dc377842f155a 0xfd41c287590196 0x2a743a987570eca 0x1afc27d460787fe)) (q (w 0x2a743a7875b118a 0x19e617c8b0489f7 0x10cc218848d09f5 0x1d943ab83850196) (w 0x172a34dc75907ea 0x17456581790662 0xf2c1e48535003a 0x1afc32b867d0d26))) (q (q (w 0x1d7c23688c5062e 0x1d6c30387610d36 0x10cc1ff870f0e9e 0xe143ac80cb0862) (w 0x11943ab876507ea 0x5e60af80cb0eb2 0x23b21fac16102a9 0x14dc5b4813d098e)) (q (w 0xcfc27e89f70b52 0x2ab421b86ef085e 0x32c1ff81790eae 0x4f654e87530eb2) (w 0x13ec462840b15b5 0x1d6406584310866 0x2a743a984610eaa 0x24a43a5433f891a)))))) (q (q (q (q (q (w 0x18d42a08287073e 0x1d9a1cfc42f0b4e 0xe7c2a4855d0afe 0x246c18b88851216) (w 0xffc3a8833f08ee 0x4f43ac80cb02f2 0x1442065c4130eae 0x57c065413d85f2)) (q (w 0x57e1c283ca8197 0xa020bcc3850791 0xe14559433f919e 0x27c21ffc083073f) (w 0x22942c144139132 0x13ee2858ae888ef 0x76c5b246078a3e 0x13ec5b385230b4a))) (q (q (w 0x2a2a27dc607098a 0x76c57446078102 0x1a6e2b285a48c6b 0x9d2364c4b51501) (w 0x13ec3b446ef8bae 0x16cc3a687670ec6 0x32c2e085b90b7a 0x9c04e40cb8eb2)) (q (w 0x1d260d585a48e1f 0x1dca3a5c0b90829 0xdec3bc474f86e2 0x1d4e1bd87828ea3) (w 0x1e0a3abc1890505 0x5b40dd475986e6 0x1d463a887828eb7 0xa123aec36f0f05)))) (q (q (q (w 0x11d4278475f8316 0x1d8e1f887868ec3 0x6ea3b2c3f112c5 0x2fc2e547679156) (w 0x87414247698176 0x3449c48a58506 0xa0a455c77d0022 0x7141fa48df81a2)) (q (w 0x1c45541c58046 0xedc1d6853e87eb 0x25460c582829157 0xe624b1c1d30395) (w 0x56c0e749b3875a 0x1ac40e749f1940e 0xaec2d346b1839a 0x2a3e04189889507))) (q (q (w 0x9fa54ec1450949 0xd5c1a14aa383fa 0x1012556c4f109d6 0xfd2201c40305ea) (w 0x81c14043f58efa 0xad415883f4880b 0x2ace0b2815a8efb 0x2b0e58d847515dd)) (q (w 0x2b6e0fe85610a81 0x9fa574c1450391 0x6ea577c28300de 0x6b40274b058c0a) (w 0xfd2583c0ed01de 0x3f2586c25104ae 0x7642914b19816e 0x2d86514849496af))))) (q (q (q (q (w 0x148a5b2c1ed0a61 0x18140df4b6783a6 0x2dd6466879696d3 0x2e060d3821d0585) (w 0x45a493c927059d 0x8841044b8980d6 0x1fba5c5c5470a7e 0x2e3e4178b8d86e6)) (q (w 0x73a5d4c1891645 0x5525d8c1150226 0x2ece25184ab02ca 0x2ed63cb81751059) (w 0x9c25dbc3091765 0x2e1c27449e593ca 0xc7c2544b8789e2 0xc3618684aa9773))) (q (q (w 0x38a5ddc44f0df5 0x38e139861b0bc6 0x169c2d2835b08ad 0x2ef60f685328bc7) (w 0x16925dfc1ed0459 0x11f44ea4bc18442 0x19f433842e185c2 0x2f0e0d785148ce3)) (q (w 0x12aa4f2c9e5037d 0x14fa5e2c023004a 0x1a1c2a04bc78aba 0x2f2e09b882a9793) (w 0x12925e6c5431061 0xfc42e84bcf896e 0xa4413845d18a96 0x143c2d44bd183ce)))) (q (q (q (w 0x5d423684da97a7 0x2f5e236853097ab 0x147a5ecc55d1535 0x9e41044bdb8986) (w 0x16941aa821d09de 0x13ba281c5030b46 0x168c2d2842104f2 0x9e420d85a68843)) (q (w 0x1bdc346842709e2 0x1cc28182e7168e 0x22ac2ae85410a7e 0x8242108b7697bb) (w 0x22ac5ee812b0912 0x150429f80730a06 0xab42d244218aba 0x86c24387110a0a))) (q (q (w 0x108452c858b0d1a 0x150429f82e700e6 0xd5c27844218aba 0xdcc3c8450389d6) (w 0x2f761b787ac96ef 0xdc44174bdf8f66 0x2044d54be18ff2 0x6e649e81b897c7)) (q (w 0x1de25f2c137127d 0x23c47a4bcb9796 0x2f9e04783ca91eb 0x13ba5f4c5bf059d) (w 0x9743888507030a 0xbcc17d83390802 0x109c59b43398436 0xb9c21083950672))))))) (q (q (q (q (q (q (w 0x14fc039868d1156 0x1d643b943398a82 0xce41e886f689df 0x1be219cc8ab0a7e) (w 0x26ba5f5c791016a 0x122438882ff02ce 0x13a42788adb030a 0x1bdc31684270d1a)) (q (w 0xb9c455833907a2 0xce62a0853f00e6 0x25ea316c50109d5 0x146c5f6c783155e) (w 0x1884313886b1362 0x1ec2313c4ad059e 0x189c3d987c314e6 0x2af2313c25f1222))) (q (q (w 0x1de436d8803010a 0x16f441a491186f6 0x8b2488c9110b62 0x24443c18bed126e) (w 0x4bc07a862704b6 0xd0c18784ab01b2 0xa0c0588045022e 0xc8c1be81e50842)) (q (w 0x6c40d784f309e2 0x18b4266848d09d6 0xecc1c98a1d174e 0x1c440c2850305fe) (w 0x1cc3468a590436 0x162c24382e70a82 0x1bda313c53f0672 0x1eca488c53f084e)))) (q (q (q (w 0x1141a1493786f6 0x24441ca828308c2 0x13ac0d7862705ea 0x1a340c2850309e2) (w 0x121c52c821b0e22 0xb9c03983390b16 0xa0a19cc5410a7e 0x189e28184eb1786)) (q (w 0x1912488ca150b59 0x26c6421800d000e 0x28560ea81d1000d 0x2f0e0ea81d10e21) (w 0x1e6c00680070e31 0x45408981c897db 0x2fbe096800d000e 0x2bc25f8c36f107d))) (q (q (w 0x2bc60e581c9007a 0x2fb25f9c3710f21 0x2bbc5784bed8022 0x2fbe0088bee97eb) (w 0x5f45facbf50505 0x108c1d7839c97ef 0x16941dc8572873b 0x1c725fdc5a917f3)) (q (w 0x1edc003800d0022 0x2ffe0e98af097fb 0x30060a680930479 0x300e2a083b10ca5) (w 0x1ec2602c3710f65 0x6942914c078656 0x302e1b887ac9813 0x224c2bf4c0d8f66))))) (q (q (q (q (w 0xa140d082809127 0x86c11a8260981f 0x1a141894c1182c6 0x304e23a84a48627) (w 0x150a60ac22304fd 0x58c0e44c1780e2 0x2fe45a54c1982ce 0x12aa5a5c2ad0a0a)) (q (w 0xab45a84bf98602 0x30761d783989837 0x69450dca1b0ae5 0x2b942d14c1f91ca) (w 0x30865f9879695cb 0x308e0e781810d61 0x1ffa612c37b107d 0xdc43fd4c2786e2))) (q (q (w 0x30ae2858b669853 0x604616c50509d5 0x30c61b88796985f 0x30ce0be8a050505) (w 0x305261ac35f009d 0x286c2b84c158436 0x27be1b889ee8ae3 0x286e21a84370e19)) (q (w 0x1be261bc1130479 0xdbc40f4c3986de 0x1b0a61ec7ed1877 0x1b6261fc70b07e2) (w 0x1e82620c82307e2 0x14944f74b7796ee 0x311610d823c9887 0x311e3cb84370de5)))) (q (q (q (w 0x20d2624c4fd0a41 0xdc43e94c4b984e 0x313e0a6823c989b 0x31461298259000d) (w 0x251c629c9ef13d5 0x315621a8788928f 0x1fb262bc5870a4d 0x60c1414c5986e2)) (q (w 0x31761b786d498b7 0xdc43fe4c5f87e2 0x209262fcc5f18c3 0x317c43c4c63888a) (w 0x286c63186fc90f3 0x287e50f87fa9437 0x169262fc37b10b9 0xc0c3b94c638aba))) (q (q (w 0x192e325815e98cb 0x1b6a633c46d0efd 0xd6c2884c6986f6 0x169c2d2818b18d7) (w 0x31be1138c1518db 0x1b6c638c3710da9 0x31d60c58aac98e7 0x2b1263bc18b09e1)) (q (w 0x316440a4ac58a92 0x207c1b987ec98f3 0x26d650d89b498f7 0x101250dc3710fed) (w 0x31ac2d34c17982e 0x31f61138c6b8b4a 0x3072637c29f18dd 0x5440e64c1d8846)))))) (q (q (q (q (q (w 0x732640cbc518ff 0x18b2641c021004e 0x6ac0e44c858302 0xfc0ca4c87834a) (w 0x48460c8c89839a 0x237a645c16702c6 0x130c29348df855e 0x323625b85208a4f)) (q (w 0x29b2647c7451391 0x13142924c918b82 0x325627e85a49927 0xa040218c1701b1) (w 0xcac20b4c9784fe 0x326e0ba84da9933 0x327618f831b111d 0xbfa25fc4bf0949))) (q (q (w 0x196264fc4ff0972 0x16e44324ca18c0a 0x1eca651c97d106a 0x23e2489ca551226) (w 0x228c35e4a558b82 0x2e45cf48a388da 0x1e1c1f486ca973f 0x1b1c1f4866a994b)) (q (w 0x32a60d78522994f 0x32ae1f283e90db5 0x32ac37483e71065 0x200c1f886d6995b) (w 0x14ec039820e995f 0x32bc4084cb18442 0x31844194cad995a 0x20b41f386e29967)))) (q (q (q (w 0x32de01f81c8996b 0x32e61be86570e95 0x73246ec18d11b9 0x5940e64cb7996e) (w 0x4400a4cbb82d2 0x94c41e8c51001a 0x7ec1404c5184b2 0xa0c0c48b8883f7)) (q (w 0x17e431e4b898502 0x18f60c58a908bf3 0x32f60ee81db07e9 0x3bc07a8039009d) (w 0x32fe2b782fe809f 0x330617982f90801 0xe7223dc2e908f5 0x91c586439d80e2))) (q (q (w 0x32ae6558cae961b 0x28ca516c2e51459 0x443884a3385ce 0x28962d88a248e23) (w 0x15d2627c09b189d 0x444170457585ee 0x2d2e0938b4a85c3 0xb2a64fc489193d)) (q (w 0x26943194caf8b82 0x155e24185568c67 0x31ba31dc2dd0c75 0x16dc4534c6f824e) (w 0x29ae2d78a6a914f 0x270233fc1290cfd 0x16e43b249c18b6a 0x2dce2da8b728ecb))))) (q (q (q (q (w 0x1d02661c5bd0a35 0x16ec443447f88fe 0x221e2dd8af48e83 0x16257ac5bb059d) (w 0xd0a02bc0570006 0x16627484eb008e 0x305a388c12d0e21 0x2c5d44c17840e)) (q (w 0x18d60ec86349753 0x1742598c5b51661 0x170454b45d18b5e 0x2fb63cd8bec952f) (w 0x33161d885770a81 0x35a663c14d167d 0x270206bc003000a 0x11b424a4cc98536))) (q (q (w 0x6bc5f7899c9997 0x33362928523090e 0x652667c3710df1 0x33460e48cb7034a) (w 0x914669c23f17dd 0x29be1958a6e99ab 0x335e00780130e39 0xbec66cc48900b1)) (q (w 0x72a66ec48519b7 0x8fc4ce4c099812 0x22145104cdf848a 0x121c24485209443) (w 0x338e668852299c3 0x8145fe817f023d 0x2bc266bccd703f2 0x1a142684ce58086)))) (q (q (q (w 0xdec3f74ce7894a 0x13a4023819099d3 0xb442d24ceb89d6 0x13ac281851499db) (w 0x2134257886099df 0x33ce0088bb099e3 0x7540968a15001a 0x443354a1583a2)) (q (w 0x211467ac007001a 0xc4e18984aa99ef 0x20c440a815f1005 0x203c2a5881299f3) (w 0x33f619584de99f7 0x148a67fc9bd04c5 0x1a406c4d018a16 0x341607281049a07))) (q (q (w 0x341e150829f17dd 0xa02684c1a516cd 0x1d141404d0b80d2 0x343e07981049a1b) (w 0x137a688c2031805 0x142c2d446558caa 0x34561c2852e9a27 0x2de268bc4c70a49)) (q (w 0x9fa68cc50b0ae2 0x121466a4d1b834a 0x210c2a5884699ab 0x152c4d84d1d908a) (w 0x34008866b122e 0x9fa68ecd1d000e 0x15450a4d1f846a 0x3400881189a43)))))))) (q (q (q (q (q (q (q (w 0x1c42691c485000e 0x440894d2583ea 0x217c2a5885a9a4f 0x1c2c21d88229a53) (w 0xa0c02280d89a57 0x12bc2be4d2d95de 0x34c60c58bf49a5f 0xba417282ef166d)) (q (w 0x34ce0388546966f 0x34921cac3950a7d 0x34d614282830556 0x2d2a69bc12718f9) (w 0x34e61508185117e 0x31ac5fd813d0ae5 0x1a1c18884a8827b 0xa1401e8a048ae7))) (q (q (w 0x34f60a681ce9a77 0x32da69dcd3b04fd 0x6ac5fd4d3f834e 0x33bc0d584ea9a83) (w 0x105456285969a87 0x226432b86ad158b 0x1ab44f44d45918a 0x351e1f28a6c93d3)) (q (w 0x226e1f480851135 0x348a6a4c1ed045d 0x348a6a5cc151832 0x353e12c8d4d84a6) (w 0x3546121824d1a45 0x1b1a6a9c2a90501 0x1c36f800d0022 0x1c00a46df8dbe)))) (q (q (q (w 0x355641e8011001a 0x4526abc17d15dd 0x4b46acc011000e 0x356e11e822302c6) (w 0x1fb26aecd231989 0x1c8a6afc45d08c2 0x1fcc008800d000e 0x12543388c9a9ac3)) (q (w 0x18144664671826e 0x359605a86fc9ac7 0x2cf26b3c0fd1196 0x5d44f24d69896e) (w 0x121c244851e93cb 0x5d405a87049ad7 0x179c485827104e6 0xcac40a4d6d9ace))) (q (q (w 0x30c6b24d6f8fde 0x13ec3388bec9acb 0x13cc1698bef04fe 0x9241fa812d022a) (w 0x18dc236851d095a 0x440038645096e 0x1224388896b001a 0x13f42858d551a46)) (q (w 0x8b227dc25904a6 0x183609b8c9b0c1a 0xa945f68ccd03da 0x147412483f509e6) (w 0x191425b863708da 0x25ac0068011000e 0x355469184890e22 0x96412984fd0a16))))) (q (q (q (q (w 0x147427d82d88ce3 0xcac54544fb8ce2 0x267431a81c88ce3 0x3400381150226) (w 0x12242858011025a 0x183231ac25904a6 0x2fb2306c1ed08da 0x2cf431b860d1732)) (q (w 0x45427d8635036a 0x1c6aa896b0c8a 0x4b400687110022 0x13f428583f51a46) (w 0x924129848909e6 0x4dc4e744fb84b2 0x18344f98c508c1b 0x26c45cc8bed0c6b))) (q (q (w 0x45c08a863712d6 0x4b4691824907ea 0x26c24e7c25304b2 0x1a340c8896b0c6a) (w 0x348c12483f504ce 0x18d60da825304b2 0x1e6c545c2a50b49 0x1c24588390c6a)) (q (w 0x13ec12c8253139e 0x31446768c488c6b 0x1a344b589b10c1a 0x121c41c8a8b17da) (w 0x13ec31a800d0916 0x964691824907ea 0xe54421463584a6 0x35542d1860d08ae)))) (q (q (q (w 0xfd415c82d11892 0x20e417d8d230492 0x121c2c582fd0802 0x2a2c5f6825b05ee) (w 0x13ec31a80110916 0x122c2d2825304b2 0x94c27d86350022 0x9240da8d6904b2)) (q (w 0xe5612982591a46 0x76431acce117dd 0x9641298395133a 0x23c04086d6872b) (w 0x76c62b85a48f37 0xe5627d8395056e 0x16e427dc3f114d9 0x1caa4cec8310dce))) (q (q (w 0x1c333872f086e 0x1cba4e7c00d0022 0x31460068011000e 0xc01181950395) (w 0x20c3c94c5782b6 0x20c3ba4ccd8d9a 0x1b823cdc79b0d96 0x232a676c1370102)) (q (w 0x35ce0dd8d71918e 0x18da628c82918a1 0x20e40068011000e 0x35de09b8bbe9aeb) (w 0x18024d8c0111361 0x358c2d64d79826e 0x4dc0dc4d638b72 0x1e1c09b884e8373)))))) (q (q (q (q (q (w 0x1e546b188229af7 0x5d46b94d7d903a 0x1af26c0c8551aff 0x23c1184d838b62) (w 0x361e05a8b6c9b0b 0x30b258fc1fd163d 0x61445f4c2d830a 0x362e0d381c89b13)) (q (w 0x363602d81eb0465 0x26026c7c35f0a29 0x2c226c8c9130ad6 0x28f42f54d93942e) (w 0x36565338b02947b 0x365e22e808f1005 0x2efa5dec3851779 0x1a84309857d091e))) (q (q (w 0x1bea247c8990b5a 0x36664098801173a 0x366e24584870b15 0x23343c081371091) (w 0x2c1044d9d837a 0x9fc11a81c89b3f 0xb9c17886329b43 0x9746b04da385d2)) (q (w 0x80c2a14da584aa 0x185e09386169b4f 0x7326d4c14f190d 0x22c44654dab8286) (w 0x36be1bd88029b5b 0xa62657c62b195d 0x110423f4297852e 0x11fe31086aa8533)))) (q (q (q (w 0x1106220843d1595 0x4fa1a0c34109e1 0x36bc406401b8036 0x34ee0c48d3a827f) (w 0x16b21c9c39305fd 0xaa43934db1960a 0x33ec5b24db3855a 0x240c2ca4b65901e)) (q (w 0x36de50084da9b6b 0xc4a6dcc0510395 0x111437d4dbb978a 0x36fe05f85c29b7b) (w 0x1bea25fc145097d 0x36dc6c14dc1816a 0x1bbc2d64d8389ea 0x75c0e987268ddf))) (q (q (w 0x20040618a929b87 0x1aaa19ec323067a 0x14045b34a938c56 0x272c43588ca9b8b) (w 0x16d614785b51b8f 0x37262a383b10731 0x372e3f583711005 0x135e2cc84d7082d)) (q (w 0x2b164a5896f1589 0x200a6e6c2b50e4d 0x20044cb8dcf8b66 0x374e12b87269ba3) (w 0x40c12882d9056a 0x374422f8dca9bab 0x17144014dcb8f26 0x7540e887268b8b))))) (q (q (q (q (w 0x37326e8cdd504a2 0x243408042b18562 0x14926e6c275121b 0x22c2e14dd58972) (w 0x2d422280e29baf 0x16cc4d540e3852a 0x7341b484aa9bb3 0x377652a87ae9bb7)) (q (w 0x200a6efc54902ed 0x16842914ddd9bba 0x378e55985249bc3 0x2a326f2c5bb11f1) (w 0x8c5594de794ce 0x3de43580f69567 0x26526f4ccad1139 0x1ebc4018deb8b82))) (q (q (w 0xe961d2855a9bdb 0x16aa2adc21d13f5 0x49c11080f3186a 0x82c005806f00ce) (w 0x6c461a42118422 0x2c037806701e6 0x16a429c8cb11716 0x25a2108c2110b4e)) (q (w 0x15742d345ab818e 0x30d60f6867693f7 0x169a2e2c5c51bb9 0x31246454def844e) (w 0x1c9c09f8c4982d6 0xae46e889bb1bde 0x4fe6ee8dcb1026 0x200c40885b90bd9)))) (q (q (q (w 0x4fc37d8793016a 0x16dc697413f8b8a 0x361c5dd88009ba3 0x11a433488b110f6) (w 0x1dd436b879b195a 0x204440185b9085e 0x1c9c68089c69777 0x1e4c5dd825104ae)) (q (w 0x17146ee8dcb1026 0x3f209fc803027e 0xe544e345c59162 0x204c6ee813f1006) (w 0xadc393413f9b96 0xce427989de9777 0x10d42cc433992da 0x7ac6c6867693bf))) (q (q (w 0x2e5a6c6c5ad0c26 0x17242e3866d08e6 0xd6c17f44738b86 0xce25cbc523135e) (w 0x1544298433988ea 0x1724337811b08de 0x4d4098805b0b96 0x16e0f68bbf1a92)) (q (w 0x9ca0bbc88502ed 0x154c14c45518186 0x16542cc88d5092a 0x2024279846b026e) (w 0x5bc3b084ed09e2 0x1f2419e81bb02da 0x11ca14cc5b30e4a 0x79c13781010116))))))) (q (q (q (q (q (q (w 0x253409b8d8d045a 0x28a42d68613118a 0x9be0b781731236 0x2ecc07e80170ed1) (w 0xd942cc83010882 0x1d844b6832309e6 0x5b4137880908ea 0x1f2414c87eb0376)) (q (w 0x1d543ba8725100a 0x195c320894d1022 0x1ab42d68605118a 0x16cc48d8a291132) (w 0x134c29488131006 0x4fc0dd875484df 0xcf6098822c8533 0x21c04585c30b8e))) (q (q (w 0x5cc13682690202 0x9bc14982910532 0x1dd439288050f92 0x23144a6813f0eaa) (w 0x16cc2d686130c0a 0x9be3c988131006 0x25a2239c8cd1015 0x11ca46ac0bb03d6)) (q (w 0x181409f875504de 0x204c40185b30b5a 0x4c4170426f8f26 0x2fc14981bf026a) (w 0x2f4446a896904e2 0xb862d685d70c0a 0x1ab42ca84f309d5 0x4c45df48d59132)))) (q (q (q (w 0x123c237866f0b9a 0x201426988d50522 0x11ac2d686130e4a 0x7b4170816f02da) (w 0xa440ba880a8523 0x33ec5b281ed05c2 0x246c34a826f101e 0x4fc3aa87751022)) (q (w 0x204c40185b30f26 0x16b4302829884df 0x36fa148c8130b66 0x243413b42998176) (w 0x123e2d98be485c3 0x1dd419c88091006 0x1ab40ba880b02da 0xce640185b31132))) (q (q (w 0xce446ac26d01f9 0x204c2d988c5129a 0x1d543c988030522 0xa642e34291827e) (w 0x6fc14981350262 0x18144b4827117a2 0x16a149c5ad0bae 0x184c505893f026e)) (q (w 0x246c34a85ad0bae 0xa4c0ba816f02e6 0x201439285b303da 0x253414988d50f92) (w 0xa4440781ed118a 0x1f2440185b304de 0x1d543ba8725100a 0x16e3c98813027e))))) (q (q (q (q (w 0x274a137c0871bad 0x5bc0b981350262 0xa4e0ed8aea8523 0x275219cc1751221) (w 0x170449f48d58262 0x14d2486c1371006 0x11bc1d2c531074a 0x171c2e685f10d3a)) (q (w 0x275623a84209223 0x8b4134c269037d 0x16b4302861316cb 0x12925e8c5c1026e) (w 0x363623a85411bbe 0x8426dfc1e508e6 0x11d46c686851612 0x200c2e087cb100e))) (q (q (w 0x37b414686fb050e 0x16c40887af0f26 0x25a40198b7a8423 0x844405817509be) (w 0x17c42388dbf14b6 0x4d4098811b0b8e 0x184c4428b65025e 0x16b448d867d0c0a)) (q (w 0xa2c2e08529062e 0x20445e888090512 0x1d5440187af1bda 0x1c943c98775027e) (w 0x16aa108c7c9100a 0x17c1c685c902e6 0x1a4c29885350a9a 0x25a21c6c631062e)))) (q (q (q (w 0xe3423781750532 0x4d408d85c70be2 0x296c3098bbf067a 0x84440781ed0b5a) (w 0x1c9440287c917a2 0x170409f87550eea 0x37b4144828b1006 0x84640887af0f26)) (q (w 0xf7c4058b111935 0x1bdc2c5846b08ea 0x1144584844f097a 0x318c4fd84f3085e) (w 0x17043e588070aba 0x284214cc8091006 0xcc40084dd089e 0x14646cc40c7818e))) (q (q (w 0x31c2e480c500c6 0xe94237817512d2 0x171c2e685f10d3a 0x2efc09a81310236) (w 0x16b433e86930c26 0xa6440781ed062e 0x1c9440287c9121a 0xa1c40185c10b1a)) (q (w 0xa3437d82890516 0x1ebc6f682110af2 0x4fc3aa87750f26 0xacc5dd406380b6) (w 0x8462dc893e818b 0x13dc2d48d931019 0x19b42388c9b09e6 0xae406385c913a6)))))) (q (q (q (q (q (w 0x363413a880b1b82 0x1f240f281eb0522 0x1f2c3928807100a 0x4d409788090a52) (w 0x146c40640c78262 0x12944f984f3095a 0x5b40f5c47512da 0x31c19c82711016)) (q (w 0x2f944048211025e 0x221418b867d1216 0x16e444c86891236 0x11bc2a78530818f) (w 0x1722108c66d0236 0x6f409a82110176 0x9c419e817302de 0x203c0f68a0b0672))) (q (q (w 0x1a4c3028613018e 0x2f9418b85ad1216 0x1e4c39288050f92 0x16c09f87550eea) (w 0x200c40885b900c6 0x31e5f287748177 0xa661ca880d0b7a 0x318a19ec2b71a9d)) (q (w 0x11ac19e8c9b09e6 0x1146039868c874b 0x186450083a50a7e 0x5d42ae81e504e2) (w 0x1e4c02d89d51016 0xe92238c13f0eaa 0x202c238896b14ae 0xe5440685bd13aa)))) (q (q (q (w 0x200c03182991012 0x1e4c09f875500b6 0x16f449f44718176 0x16942828d4e89ef) (w 0x11ac2988549067a 0x13cc5cd433d9016 0x4bc19e84eb094a 0x202c138816d09ee)) (q (w 0xce448586930d12 0x203c0f683171132 0x1e4c14c880908e2 0x16f409f87550eea) (w 0x16c05d8395101a 0x9a205dc80300c6 0x1814309822d026e 0x200c40885b90b5a))) (q (q (w 0x9643934299826e 0x82219ec50504a6 0x14fc093847180e6 0x1a1c288c51112d6) (w 0x318c4fd835b067a 0x1e4c14c83950aba 0x2ec143806300b6 0x4fc3aa8775091a)) (q (w 0x16b43098bbe8533 0x2f9219ec8110b72 0xcf41ca880d0b7a 0x1e4c09b8299101e) (w 0x16c09f87550eea 0x9a214cc0631006 0x20442dc85ad0c0a 0x4fc3aa88030176))))) (q (q (q (q (w 0x184c3ba822d0f26 0x200c40885b90b5a 0x4bc6df880884d3 0xbfc2b185a6867b) (w 0x30c4008a990896 0x1f2c40384750d0a 0x2024143896908e6 0x202a239c5ad0c0a)) (q (w 0x11cc0b6817503d6 0x16b43028809067a 0x2264344891b110a 0x16e46d841eb825e) (w 0x19bc2a785cc867b 0xe3402f846f0a66 0x40418b86930422 0x5bc13682110b92))) (q (q (w 0x7b419e817502e6 0x4d409881eb101e 0xc5c4a6869304d2 0x1f2440885b9118a) (w 0x1dd43c98725100a 0x200c02d813f0eaa 0x202a0f5c2990176 0x203c4ea896b074a)) (q (w 0x8463ba81e503da 0x202c1ad83a50a21 0x27542ae8c6313f6 0xa1c09f87550f26) (w 0x18c02d83950176 0x9a614c880903d6 0x19bc2e5805f1a91 0x864298853308de)))) (q (q (q (w 0x5d40b9816f1222 0x13dc09a81311b62 0x184c1088269101e 0xc5c2d6867d0d26) (w 0x1e4c39288050f92 0x202405d858d0eea 0x4fc3aa82990af2 0x7ac1ca880d0b7a)) (q (w 0x17e401806300b6 0x22d2031c4fd0a45 0xed45cb40bb82ea 0x10d40618ac4826b) (w 0x13b209fc0c31252 0x2d120f5c19f0356 0x84629185250a1a 0x169210cc17504e1))) (q (q (w 0x75c62442698446 0x9a6113826884db 0x23ea14cc46d0a69 0x5ac564433d8122) (w 0xe960b488ec871b 0x1942237c4bb11d9 0x19f426f44738a16 0x144623684f7862e)) (q (w 0x11fa28cc42f0b45 0xcac506447f90d6 0x153621a8aa48a67 0x16ae3e186c10f61) (w 0x1dda2e3c3e518c1 0x18240f945c98d82 0x17c6590878683e7 0x208a304c94d1641)))))))))) (q (q (q (q (w 0xfd2318c865086a 0x1ff2336c2a70556 0x19be1b8882308be 0x2c8434ec43514bd) (w 0x18844358b208e4b 0xb3c39287b0921b 0x244c2e48725921a 0xb3445b81ba927f)) (q (w 0x283622f874e916f 0xb3c605493f927e 0x24fc392845f121a 0x22043c447259226) (w 0x1c9648987250f86 0xf944a488810f81 0x243650687769103 0x1c9249fc8b11641))) (q (q (w 0x1c9648983bf1102 0x2ca2440c45f1815 0x67c69a4a118312 0xdc46b04a9983be) (w 0x11a42c88994954b 0x18a444286650afe 0x164648982cf0c4a 0x2fbc0be82ab1b41)) (q (w 0x1c0068c369593 0x2c46692812d0022 0x2b240e9837b10bd 0x2a642924ac9908e) (w 0xdec05884ad10be 0x21ac44280fd0b06 0x2b2416786210c4a 0xf942c888471622)))) (q (q (w 0x118a2c8c1071226 0x53406881cf00a6 0xaac0be89551a6a 0x2a660d180f292ab) (w 0x3f40588ac99a6a 0xaac167862110d6 0x244c2c8884519ee 0xaac5644b29820e)) (w 0x3f434e87b09593 0xf9456480b101a2 0x1edc3e187c117fa 0x1a7648981071652))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053922586415644778),(13,10847144907794660253719),(39,66498447197157976790245524),(43,13825851535),(44,8707921672962785788108),(45,1135024766325276758),(47,117660227911766),(49,139104396075184),(93,11142315362309506523183),(98,9335016377732847435862),(99,7896026189055526617135),(101,1425454),(107,102265051635847),(109,119859250954395),(110,3383607),(113,563003283695091741),(123,27716173846),(124,2941056),(134,2170465435547780508135207559380998),(137,873790146729820294),(138,873792345753075846),(139,873796743799586950),(140,124804368777350),(141,14905419600110310195234),(142,873791246241448070),(143,873793445264703622),(150,107214464712872),(154,8892357585753643434160),(158,626472622208523650349258932396),(159,8458542304514384256673518287552571),(170,819750800968704134),(171,1035927981531660455),(172,1035923583082487942),(173,1035927981128999046),(175,12618090910408166268950),(184,247615514018881117781284241414),(187,1896143544818540660),(188,12618090910408166268998),(189,10994736874783114616842),(200,837765199746654346),(201,1053937981860438154),(202,1053944578930204810),(203,1053944579064422538),(220,576517380843626538),(226,100067437764751),(245,129206173704365),(248,14757656497436332810258),(249,2312358120432819174024336059219974),(253,846779546430816403),(255,576511335945879578),(260,837769598330101906),(261,1089973376620331187),(262,1089971177462849682),(263,1089973376486105234),(264,75264524628591470422917293),(268,11585037196439035723823),(271,116560246309013),(308,16980476085),(310,1139543209359564969),(311,14351864157160289263626),(328,2028404386284037923464322595741730),(329,132506923311277),(331,123617277192009961460531234),(332,13651108587333000773682),(344,7896075762190894997590),(368,265739868624338966),(373,1824012830304206914),(387,1468229558850871302),(390,1040455773166624934),(393,8523413693231168536710),(394,1035941177416278150),(395,3408000),(396,1035945575865442438),(402,436899747295928380),(409,12175328513094859710474),(411,972895731106496535),(412,4722848401019082522671),(413,3121280),(414,64684283546847403920375894),(415,73449401725068866288173190),(416,1058470171944239243),(417,981897982156300426),(418,1053955576194228362),(419,1053962173263995018),(420,1053962173398212746),(425,63140926257732844179407102635525439554),(432,584376615431939790232647909516),(447,247615514129579597171806781446),(453,284756435538809092576119111686),(454,127008761110697),(455,846853145309220565352855535686),(457,73450656243290664481652930),(458,139104932995265),(460,981902380739747986),(461,1089988771796639890),(462,133055739748507),(463,517963990832963606),(466,1139543212647915689),(472,133605831123122),(480,134156727894067),(506,819754099772031030),(508,8412692696941886718105),(510,9187505488733100589209),(511,517963990832963609),(513,136354006220952),(514,1094478076094660755),(521,576527280341049432),(528,9335174031210683580598),(544,15053106169082507141186),(547,247617025508246573941046919196),(548,307039356319764441765379588124),(549,9335079443522806939842),(552,116010960470195),(556,138553297944732),(557,576509136654090262),(567,1139543212648358057),(568,950361788171845811),(569,1139547611097522349),(571,70376865202264),(572,16242229475),(573,16242262243),(575,157788307726395),(583,563006584780152879),(602,2842650),(607,1121523315976298665),(612,1121530462063894697),(613,1117024664621465768),(614,75264635363109006095352008),(615,623996742093032377857938653384),(616,1117024664621220008),(618,1666430276136091730),(619,63145347830456800377835441619514777626),(620,74962256293719262833090758),(631,131955221250102),(635,576519582752784426),(637,576527279267217433),(641,129207784546474),(648,4722884455657577725994),(649,9298244509318241878237),(650,1135039063399170220),(652,139104597409885),(659,1121528814205739184),(665,109411771653779054783848495),(678,4722929486155488100411),(680,1414180314800414770),(683,36272091640008665385680948),(684,307044495029306091031446962228),(685,139102986346675),(691,869297544366366874),(696,9150688575525389566132),(697,8634121186418619629703),(698,9298280542513911234761),(699,1135043461982617780),(712,2810155262947070324712512126554185123345653825),(725,9298140903428007329856),(726,3539072),(730,68725584175163),(737,14351864145614343323654),(738,3547162),(739,1117005963795832919),(740,8043600139995532951606),(741,15089733908562725388294),(742,15089887040847405711394),(743,21139677226),(744,37783396492990289057120281),(745,3023169),(746,19260629030),(747,3547451),(748,10589007627788848300124),(750,3318037),(751,3449113),(752,3547417),(753,9335151499467107565724),(754,3121473),(758,1048602),(759,2351232),(760,1288165845084602455),(761,3187015),(762,846779546028261515),(764,2711851),(765,1364693503376883777),(767,2029367053930761338902),(768,3154427926),(770,3547439),(771,3394610777814538313753),(772,28790415415),(773,38690090862208706373009430),(774,4243233078742134218799),(775,1085473625686253728),(777,3547447),(778,3383611),(779,136352328163480),(782,129207784136843),(783,80273610948709),(787,76171182131347188388020378),(789,3547457),(790,1085496717980573866),(791,247613398103490317664657686534),(792,9298276025712023183453),(793,9298276039463033012434),(794,8892141388229699272872),(795,1035908187906162790),(796,252563344687434976083396608006),(797,32040223946947669793529866),(798,1103511113872875695),(799,70374046384198),(800,3514703),(801,3187027),(802,1089951383434608754),(803,70374851567638),(804,3383639),(805,316947410253454002462005059606),(806,601710194387062244390360170690),(808,136905372827879),(809,138555110105300),(810,1562807901146923050),(811,3514715),(813,1445725855640420440),(814,1080944184179867760),(818,3514721),(819,702641815480746012),(821,1116972981198831736),(822,6973711533059362496566),(823,136347495702618),(824,3948017612972643278870),(825,1085497268340605101),(826,1139547611231781084),(827,576493741612089370),(828,9335169527061703000269),(829,3383659),(830,3416427),(831,72846340898429289400500397),(834,127008761258150),(835,15705358563),(837,139104597278781),(838,102266796662930),(840,3383667),(841,3416435),(842,3449203),(845,1139544312226742453),(846,23021416379846726914566008718168144153652086186071),(847,136355885244595),(849,972895731105456151),(850,1103514963975757970),(851,136355885326525),(853,175930249584699),(855,576529479565672540),(856,8633913992245169733770),(857,1135037413930401964),(858,8523413676186859257991),(859,13208413754460270772294),(860,134698765328472),(861,1139516821147582617),(862,3473536),(863,3514711),(864,68725987041368),(867,684627416971264024),(868,4612167953620597448730),(879,810742502202212376),(886,102266595106962),(887,576493741612023834),(891,9003105606939157643476),(903,819746951604134034),(904,1026919683100868776),(906,869298642199461942),(908,837749804301860922),(910,864771402066083904),(911,1288079527045980185),(913,927821796849270862),(914,9298276011422532771927),(915,963869287847886934),(917,981864992377716826),(919,80273610948704),(920,2842752),(922,4722848418613416312911),(924,132505983885488),(926,3691397145),(928,1085497260689260609),(930,1053937981860438171),(931,1135006073687965820),(932,1139544858761240749),(933,12765561280206010277917),(935,113261912268854),(936,16107618358),(937,131953609941046),(939,846779546028163211),(940,131953609793590),(941,20268277807),(942,1080963972637253686),(943,1058448728716075162),(944,1094503917571096746),(945,9150404769024406110233),(946,4464548965583463874585),(947,21542330410),(948,15089733922307694616582),(958,7121294492848293650486),(973,117659959230487),(1002,1035943925054292115),(1003,981878737481195666),(1075,1117005965339533409),(1076,136353267253361),(1077,3383583),(1078,2629919),(1079,21542158358),(1080,8707854107422429126827),(1081,1117019159009239136),(1082,851278747542053002),(1083,157788509052988),(1084,9150666037730405523545),(1085,157236270161942),(1086,10552654622728702066710),(1087,29059186753),(1088,120409408938048),(1089,103366643826715),(1090,3449209),(1091,12655605966224877092929),(1092,1445725857251229800),(1093,576527280542384193),(1094,102261024579611),(1095,1094503917638443206),(1096,65893393987040003142942866),(1097,4722911482202741768280),(1098,16107184193),(1099,2892063),(1100,3383424),(1101,38690090808156164995727385),(1102,70376865300568),(1103,2891904),(1104,3481959),(1105,4722884455657577693222),(1106,102816485294234),(1107,544999334170386520),(1108,1855553423341944936),(1109,133605831155925),(1110,15839617219),(1111,74962256293719262832951494),(1112,3547423),(1113,1058448728514674830),(1114,1360143716006092842),(1115,96725208244848655849758767),(1116,1360190454108643355),(1117,16644964472),(1118,131956025860186),(1119,1094478076094898346),(1120,8855419025868775497821),(1121,1080983767806124125),(1122,3506304),(1123,2482463),(1124,1288079527045980215),(1125,19193880635),(1126,166033436925999),(1127,8965991420966902775942),(1128,1441222257891876923),(1129,1693419988130209817),(1130,136123914015001899112730721856100543578118),(1131,1657391190910009385),(1132,1085497268139057325),(1133,574470071142725062103885766746),(1134,1062978716488294539),(1135,1139531114798727325),(1136,19193585689),(1137,869297543963680892),(1138,139104596893867),(1139,4722659249834732961818),(1140,4612122903329330577450),(1141,725165861937872960),(1142,139104396075240),(1143,1044962122311065775),(1144,1139547611231568050),(1145,1139543212648317130),(1146,576508585421799479),(1147,851266649557827642),(1148,1048641),(1149,963850593868234838),(1150,1139516821147566234),(1151,3481935),(1152,3449143),(1153,209465555558460),(1154,707150362641645626),(1155,3383643),(1156,1562819445952053336),(1157,3416379),(1158,100062068424758),(1159,105565599572026),(1160,4125806661722910743014263376384913609589063714),(1161,16913006721),(1162,3121499),(1163,1134987379708313724),(1164,28790448187),(1165,3440768),(1166,1139531664957218976),(1167,1040432131049119914),(1168,3481903),(1169,576496490458243110),(1170,73450914385104509913620614),(1171,576496490122625046),(1172,1414228693312036890),(1173,1292563332980850710),(1174,157783609884694),(1175,16980418780),(1176,3449175),(1177,2810143),(1178,436896997308579865),(1179,12885827648),(1180,819735405792378934),(1181,119305602343004),(1182,2482304),(1183,29058850871),(1184,869298093920985248),(1185,1139516820342284448),(1186,1040432131183337622),(1187,1966286),(1188,1117010367546597430),(1189,3416445),(1190,3514655),(1191,64684652643872754857623598),(1192,1058449279075868826),(1193,1747451636638908482),(1194,4624919286609197157265663151374493),(1195,16980418748),(1196,8389140509),(1197,133606032556210),(1198,1139516821147631770),(1199,846779546229497995),(1200,103366643826827),(1201,1085463729074946190),(1202,1058448728581857446),(1203,1062978718233223343),(1204,576493191252230170),(1205,1139547611231699122),(1206,1094504467595583658),(1207,3416411),(1208,1094503917571162290),(1209,136352327803005),(1210,29058351126),(1211,1139547611231748312),(1212,2744607),(1213,9187528005075795230806),(1214,16644055165),(1215,16644055153),(1216,16644571265),(1217,1085494517078286505),(1218,136351656714294),(1219,1139543209829310624),(1220,48384350666774),(1221,69520872489724782211874950),(1222,1044962120432017583),(1223,1040432130981970062),(1224,8486484121853924925523),(1225,1134992872366907451),(1226,8590467132),(1227,8590680123),(1228,9298212941231439749181),(1229,15503745190),(1230,1089954680828477532),(1231,1053905541636317280),(1232,119857237196827),(1233,136354877939814),(1234,16309330130),(1235,932347939015483531),(1236,132502963691687),(1237,1048598),(1238,16644964481),(1239,132505715417264),(1240,8929251051358054056050),(1241,981904030141407378),(1242,138553096110173),(1243,129206173802669),(1244,16174678121),(1245,136351657074840),(1246,16174678185),(1247,105564995961004),(1248,563013731270271036),(1249,103366643761203),(1250,576514084792098841),(1251,131955757424726),(1252,12550840474),(1253,226507985788988),(1254,247725470450532390),(1255,68916815309192502525001821),(1256,8633918497494601515146),(1257,16616688732438838669006218255830958086),(1258,9335174031210683621558),(1259,19193847833),(1260,16175136877),(1261,211692274780946454),(1262,576496490458243114),(1263,114852675792881974801817660),(1264,13651153631026661179442),(1265,1288079527045947421),(1266,3947873480190435123238),(1267,9150422825756194070571),(1268,15201184540225491075132),(1269,16106913871),(1270,129207784038539),(1271,16107815009),(1272,8486322025257252274310),(1273,1139543212648317098),(1274,96723400612533925896192065),(1275,1139544862318485724),(1276,13651108582383788974135),(1277,1139547611231649980),(1278,139102986403957),(1279,139100838338653),(1280,3481963),(1281,139104060407989),(1282,103915594293390),(1283,96218677321870),(1284,1139544860908855477),(1285,11585073225236054728730),(1286,120408737849398),(1287,76473708761179824573751496),(1288,846779546028187787),(1289,139102985756733),(1290,8412584591307564245134),(1291,132506990731465),(1292,1396172513025081391),(1293,128656685744225),(1294,133605831188693),(1295,9298248997517256466510),(1296,1896143544818540632),(1297,1139544860908855483),(1298,14020088508102268911676),(1299,131954280882240),(1300,3449191),(1301,126455515504774),(1302,1026942225639629000),(1303,9150670557827942875336),(1304,9003074078441485598784),(1305,1026942225236975816),(1306,7084396498901283635258),(1307,13872528070710125060121),(1308,1914089222441615402),(1309,5838921778),(1310,19260629034),(1311,8486326530506415587462),(1312,106115020226720),(1313,1080970025589129376),(1314,1135039612953886924),(1315,74960522106096258303393944),(1316,9298280542513307254996),(1317,131956025802831),(1318,1094477526070509718),(1319,1094477526070542490),(1320,869297544030929050),(1321,76473450479740094625972418),(1322,794689),(1323,2973824),(1324,136905573990569),(1325,70372435574806),(1326,9335151511563212128460),(1327,1292603468309823576),(1328,4722803382616940822550),(1329,157236001456153),(1330,1094498968359362743),(1331,2842911),(1332,15090724729621026455562),(1333,68727597850712),(1334,70375254491224),(1335,316950432973898962650358308893),(1336,9187573055923462799573),(1337,563003285842837578),(1338,1099011915513651410),(1339,1292566082363932698),(1340,2547734),(1341,3691397142),(1342,1414180314733232170),(1343,175930249584669),(1344,12765709907790410670109),(1345,1139544860908757149),(1346,1085497268072095913),(1347,13356005721448725102666),(1348,136905372786864),(1349,1139544861982597307),(1350,12765628834750780792861),(1351,48384350666777),(1352,134702725243050),(1353,238052656554043),(1354,38689205310399632647012378),(1355,616566985867709923647262564412),(1356,66497856833793073716871316),(1357,1099011914909311159),(1358,1044962122311000233),(1359,972895731106103367),(1360,1099011914909278375),(1361,1094478076094881962),(1362,927840490828922977),(1363,13825851438),(1364,157783609982998),(1365,576510784042319914),(1366,8670987648019868237962),(1367,157236001693722),(1368,1121529911972389045),(1369,1049465169229701263),(1370,121504625598552),(1371,15090724729621026455581),(1372,8590647321),(1373,127558852821161),(1374,8590147606),(1375,576514084724998173),(1376,396364600662482970),(1377,76171292834334579537576138),(1378,8458366497383761163934009743867930),(1379,136904701657257),(1381,1837523629186318402),(1382,170430141227058),(1383,70126220951341723301773506),(1384,1040455772629418119),(1385,1121530463808970968),(1386,1558296054712582203),(1387,16175169641),(1388,134156726722611),(1389,1121529913046163637),(1390,5030639290387257434695406313472150),(1391,1288079527045734425),(1392,76171514199766513923948765),(1393,106114684551229),(1394,139104597278893),(1395,576529479565541436),(1396,1040428282691272873),(1397,132506923172013),(1398,8590680093),(1399,103366643761299),(1400,7158129430352400441490),(1401,66526292623385),(1402,21475827777),(1403,277331515939669829996165742636),(1404,19193618461),(1405,1085473625619144864),(1406,5132066196407620016681475903127746),(1407,626472924218563573681246240962),(1408,1085496718383251629),(1409,1558314196654506013),(1410,29058523178),(1411,66498447071048940483936394),(1412,9335079443521531822237),(1413,76473265980758765432438941),(1414,106114416058422),(1415,1139543212715376813),(1416,68915671624575129729958038),(1417,1085494518957662409),(1418,1121523315976626377),(1419,132506990485703),(1420,19193880605),(1421,1094504467595583690),(1422,1139544311555875029),(1423,1139544311555645621),(1424,19193847863),(1425,8929066404872709161106),(1426,1139543212648243401),(1427,170436315242518),(1429,1058449279075721355),(1430,9187564043226314031257),(1431,127558852821063),(1432,8389140539),(1433,1657454963591094376),(1434,70729097265498520244568235),(1435,1135039063264878779),(1436,1058452027854921882),(1437,1139547611097555175),(1438,8560329705972183711912),(1439,8929061901822569136274),(1440,1540294300318351379),(1441,1504258906229694538),(1443,9187505488733838868674),(1444,8590647351),(1445,9335169527061300076717),(1446,1139547609687875765),(1447,73146948904729977818603690),(1448,8929070911221921120426),(1449,576524531696156754),(1450,16175136937),(1451,132506990420143),(1452,842273746773524627),(1453,972895730300797011),(1454,842273747780214938),(1455,10402922518),(1456,1896072624640639014),(1457,136905372827817),(1459,132506990272685),(1460,238047421874214),(1461,576514084792107073),(1462,157233853972505),(1463,1094478076094898330),(1464,1121529911972421813),(1465,175930249584693),(1466,1360189349228707887),(1467,131955221282874),(1468,1139544862318100653),(1470,23287824449),(1471,119305401016411),(1472,9298023808193931911324),(1473,174243681585005869207664093169994271572002),(1474,2343067),(1475,8670987639222433071242),(1476,58639839069350577686372486),(1477,8966135548799832473746),(1478,13825351776),(1479,16107815008),(1480,1139544861915447469),(1481,103375185313602399407587406),(1482,995415378108162204),(1484,1139516821147631786),(1486,1139544860841705629),(1487,4722780864068108902429),(1488,517250467903357363642553964616033355006018),(1489,4237315833064303522961313530593001906169913410),(1490,1121529913046376658),(1491,1121529913046393045),(1492,8929066404873044705419),(1493,851282596369686674),(1494,132504104575136),(1495,1094477525197996179),(1496,7158124910807975280774),(1497,8523413684433464967302),(1498,1053944573828915243),(1499,69823804979450584575099014),(1500,1040450824424702118),(1502,111829918476942290041921591),(1503,1396179110363324454),(1504,1139540460714762419),(1505,564559297937638673671957897362),(1506,127008760782983),(1507,1139547611231699154),(1508,1099011915446534322),(1509,1035927976296177703),(1510,1098993769745629280),(1511,1121528813870399654),(1513,1139531665762648237),(1514,109412029912708484048576559),(1515,13651113095330943262770),(1516,9335174031210079281335),(1517,136905372827849),(1518,927847083938684992),(1519,113262583488576),(1520,16107815024),(1521,8590385177),(1522,70375656841263),(1523,1540279456911474743),(1524,21475762241),(1525,927843788289327131),(1526,837768498281513018),(1527,8412526042313250930856),(1528,131956764057679),(1529,113262180704314),(1530,7158183480145401471146),(1531,7158183480145401471149),(1532,127008760971335),(1533,9335169527061367193780),(1534,864790096045736000),(1535,72844938756707061037490322),(1536,824256600088977543),(1537,1135043461848514738),(1538,12885549120),(1539,8043645166094993940544),(1540,1085464278965002382),(1541,113262583357504),(1542,13825998912),(1543,102816283992218),(1544,136352328212647),(1545,1094503917638443174),(1546,12550840490),(1547,1099011912359174291),(1548,11745444009),(1549,76473487157030168680571050),(1550,995413179554291858),(1551,76473708765660331235451051),(1552,13825949754),(1553,6862977020473640075402),(1554,16108003425),(1555,138552290541665),(1556,133054732320865),(1557,139104395583661),(1558,1139539913509134509),(1559,1139539913509036205),(1560,12482895930),(1561,842269349196808334),(1562,4722884429816101527578),(1564,927827292729384988),(1565,1080983763846643791),(1566,1080983771161567322),(1567,9150287705671201398812),(1568,9150566928848098377817),(1569,127557174689889),(1570,100617462005910),(1571,837755298839748666),(1573,16913121404),(1574,1597519),(1575,968374537145409671),(1576,98967590600800),(1577,16107814991),(1578,9297978721614351261750),(1579,4746653355894328173782950527434919),(1580,119860592648282),(1581,846779545893945483),(1582,927825093706129432),(1583,136355548954721),(1584,136353267253345),(1585,1139547611231781052),(1586,7600878270131204579382),(1587,8486321992267675230262),(1588,10201473048),(1589,9335151511563211866284),(1590,626471413208682846405227020459),(1591,9335133471323024957615),(1592,113259899002904),(1593,13825671192),(1594,71032730812578761746538634),(1595,1058470170803527855),(1596,14631419994),(1597,131956026753114),(1598,9335133493863080435884),(1599,1040428282691043463),(1600,1040455770549117063),(1601,96768768532615),(1602,1085496717980590253),(1603,130303873360038),(1604,70729023428980979902275750),(1605,128655344132265),(1606,1121528814205984944),(1607,8633918499143869104299),(1608,53332488683585),(1609,136905372336297),(1610,1139544862318485692),(1611,73753441096000287909757084),(1612,12765628834750780792858),(1614,1094503917571219657),(1615,72846525446946367144100034),(1616,2842927),(1617,16913465473),(1618,9150404799260976144438),(1619,74959009283906837427200087),(1620,132503836164269),(1621,117657945710681),(1622,136353804386393),(1623,238050777505852),(1624,134704335896755),(1625,16644685944),(1626,1053925882802675799),(1627,96768768655499),(1628,15828256725347812728861),(1629,128104850071694),(1630,8892199938323725557814),(1631,76473598022154291630325941),(1632,119311374590104),(1633,1657386792527921249),(1634,9298276039463032750258),(1635,73146875099735434166681735),(1636,563013731270271005),(1637,13208386729564038815782),(1638,963872585039691799),(1639,113260167438364),(1640,8744810635517526139046),(1641,68915892985501815422681256),(1642,8375691104809345474732),(1643,4929100957977402469016370397888576),(1644,8671001163217602461900),(1645,1058471821681836238),(1646,129207985979598),(1647,869295345074798638),(1648,16175112368),(1649,8892384588107202551974),(1650,7158129430351393734795),(1651,9150666051479267508390),(1652,13825351758),(1653,8707921672960638042284),(1654,8486186851289478258711),(1655,9298240006267967209642),(1656,9150675058121249792105),(1657,4624869764775942602002249773301894),(1658,9150611980242568675448),(1659,1116991675178483832),(1660,103372086783084842814472214),(1661,9298249001915302977622),(1662,13355924648408021327914),(1663,9150670528137773056152),(1664,139104395591853),(1665,981870491076845706),(1666,121506840666264),(1667,68915893012529460567990440),(1668,132502896615595),(1669,846779546229465235),(1670,70729097265498520043225259),(1671,66497856779740532003995788),(1672,9298276039463032807607),(1673,1139543211641372845),(1674,13651113095330339184727),(1675,132504641470633),(1676,76473708765689468830515373),(1677,1067456478330634413),(1678,76171477310752275358351477),(1679,846779546565165223),(1680,564562924715097516459835867270),(1681,124806650757288),(1682,8412557571359201657000),(1683,564559297457987292910505246854),(1684,9298249016208954138736),(1685,9150566931049000927325),(1686,8043694750228364476572),(1687,13872528070710125273191),(1688,8670843516337842946223),(1689,1094498966211616915),(1691,1139542662825083061),(1692,76473708734137883092770989),(1693,842270998598623371),(1694,824254950485901447),(1695,851276548451647627),(1696,76473708765660331235483821),(1697,9298240006267967250602),(1698,601692661014597148005957599258),(1699,576527279267217495),(1700,1396179110363324438),(1701,1022419931495760042),(1702,1121521114738426024),(1703,136904432951468),(1704,136904432869548),(1705,1139513522210095258),(1706,1053941280395296874),(1707,846779546028318867),(1708,68915929865476964667949194),(1709,564557786411420262863350186122),(1710,76171477315255875388407976),(1711,14429143118),(1712,927840490828922958),(1713,544994385293959215),(1714,119857236893723),(1715,157244793782331),(1716,75264524642109965081100456),(1717,1974501),(1718,70730203930466475263279151),(1719,981897975645864011),(1720,20334731323),(1721,50031738871850),(1722,1035926881885814886),(1723,11437499296285878313007),(1724,56628540203030),(1725,9150620988537844391975),(1726,74962034874220484760387631),(1727,58829979476015),(1728,8929278036666497851439),(1729,563012083009732650),(1730,170430141227046),(1731,1288061932712206361),(1732,8966176069101918019757),(1733,851276548451680422),(1735,1135039063398908045),(1736,134703060787329),(1738,1292601818639646749),(1739,120402966142999),(1741,16711983320),(1742,11142887389289425362991),(1743,837769598330101899),(1744,6936818045462236225706),(1745,138555110088899),(1746,1121509568456892494),(1747,1099011913835569335),(1748,1067480117562171565),(1749,792729753027199111),(1750,29058883643),(1751,14362222678),(1752,8590319658),(1753,9335016375533689962582),(1754,4722929496601989226556),(1755,1914089222441812010),(1756,932341891634380939),(1757,8523413693231168536719),(1758,7895909093815544946774),(1760,963856087936098331),(1761,8892294512816187367510),(1762,132506923163821),(1763,576510784445055035),(1764,8966135553199758000274),(1766,270248416054034454),(1767,117656402239574),(1768,1693419988130340967),(1769,7896075757243361075286),(1770,132506654941360),(1772,8389402646),(1773,8523413689380864647334),(1774,14362869846),(1776,1139543211708489904),(1777,8892366571509669748870),(1778,991297),(1779,10588913034053053702173),(1780,9150548914451669524596),(1781,6510092348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082629,get4 s2082629 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082629 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b022e3c5c708d1 0x29c34e4ac987ca 0x1c94120824b0152 0xa140d082c28d3b) (w 0x231c0df47258502 0x2ca60b688c781fe 0x6bc5a2c1a50505 0x2dee4e4872496cb)) (q (w 0x1eca5cbc0530399 0x1a745cdc91311f2 0xb6c16f83ce8d3b 0x43c03081f2879f) (w 0x2eee0298c7e83e7 0x32a5e8c30106d5 0x31260be8c379b62 0x2aba220c44108d1))) (q (q (w 0xa0a554c08f1552 0x244c47c4a999532 0x326e22f8c2698ff 0x13b269ac4350b2d) (w 0x22c45574d8d8a0e 0x366614d86f89b27 0x1fe26dfc1e51475 0x69c6464a97952e)) (q (w 0x297c5904dcb835e 0x36360c28d8c94bf 0x375e4898b490ed9 0x375a6efc8810f61) (w 0x93c34e4c7f98fe 0x14c0e7469d98fe 0x375e328882a98ff 0x37b604789a11579)))) (q (q (q (w 0x10244d5808f1219 0x208c1f28a5e9bdf 0x37c66518b4894bf 0x11a46f9c8971631) (w 0x37c44a486f10eee 0x37c64da8ca3077e 0x2c6249fc93f0cd1 0x40c6f84df59162)) (q (w 0x11146134df784b6 0x1d3a2e3c5c7199e 0x37dc22f85c7127e 0x24fe12d8ca30206) (w 0x37c26fbc1dd1925 0x1fd26f7cca31bde 0x297c3bb4df186e2 0x37e6123893e94bf))) (q (q (w 0x29826fdc45f1851 0x37e434e4a61816e 0xdec1f2885c9bfb 0x36fc3bc4dff88d2) (w 0x328c5af82809c03 0x23c700825b05a6 0x91c34e8dfd0ef2 0x5b46d8469d8d3a)) (q (w 0x3a407282809b63 0xfd2701c1071bfb 0xa0c0b68dbf1892 0x244c08380e901ca) (w 0x312612e82550d3a 0x37f4392841f08b1 0x1c9634e82551892 0x28ec3b6894916d5))))) (q (q (q (q (w 0x1a74489842f077e 0x2dea392c72503ca 0x1c946fe8459083e 0x2dee12787258d3a) (w 0x1f9c67b8955186d 0x5b40fa83bf108a 0xa0c0fa89130b22 0x29c34e80e501d2)) (q (w 0x16463928b7b0496 0x10bc2c88d470f81 0x41c5bd869d1226 0x16466fc869d1c06) (w 0x91c70047259736 0x2dee2d8882e92ab 0x107c4aa82d30501 0x1644392810308b2))) (q (q (w 0xf9c36745918d3a 0x11a421a8c588d3b 0x25562c881088e4b 0x2b9a5cdc4350c95) (w 0xdbc4294ae7886a 0x18b60c2862c986f 0x2e6e3d88b9b0f7d 0x3126096800d1ab1)) (q (w 0x1bda6a3c3a30891 0xf0c20a4d598aba 0x29646914dbf8cae 0x4400680d89c03) (w 0x141469684ec9c07 0x32696c45f030a 0x2cf2702c961055a 0x9bc4a94e0782c2)))) (q (q (q (w 0x92c1208b109c13 0x346e1568d1a9c17 0x29b44628dbf1579 0xaa411385a49b7f) (w 0x298621b8a609c1b 0x2af435f840b0795 0x9fa205c8c514da 0x107c141475b8eb6)) (q (w 0x2d3a707c1a515ca 0x2bba5a7c127034a 0x836106800b0326 0x384609b83031145) (w 0xa02686cd0d04fd 0x26c2709c5a9083e 0x312427549b19086 0xab45a24e159a46))) (q (q (w 0x385e29189ee968b 0x2de40cf85690421 0x344a70cc2ad0506 0x386420f8e1b855a) (w 0x11c27281929c3b 0x16a434f8b45085a 0xabc06885a70502 0x29b2272c8df089e)) (q (w 0x2b2a34fc89d13fe 0x22c41b6843f156e 0x310a46fc5ad14da 0x2fea4ffc16102ca) (w 0xa043888203168a 0x115c4974b4592ae 0x2d12621c2fb05fa 0xf9434f4e1f855a)))))) (q (q (q (q (q (w 0x387e0908e1e9c43 0x388e6af8aed0df1 0x389642f8435103d 0x217a713c3bd043d) (w 0x362714c7070536 0x2dc40f4e2b807a 0xc541ee4e2d8e0e 0x112640b84489c5f)) (q (w 0x38c612e850b18a1 0x379a719c9bf0a45 0x207c42980fd086e 0x2c6271ac7071c5a) (w 0x38de21b8de79bce 0x38e63838aed103d 0x38ee6248e030509 0x10fe221843f1595))) (q (q (w 0xb7c3e687350fb5 0x38f60618dbe8887 0x38fe3ca8aed0de5 0x2de412e825517f9) (w 0x390e05b8dbe9c83 0xf845654e458de6 0x253453488df07c3 0x17b446280b306da)) (q (w 0x2ce3cc878d0e2e 0x344a3c6c1e50ced 0x93c4c048df857a 0x16a46c88e309c8f) (w 0x39264c089130b4e 0x23e2725c1610a41 0x24444184e4d9c8e 0x20ac13989d50512)))) (q (q (q (w 0x1de409b81310522 0x20b43e8872d104e 0x4c62bc883502de 0xa46400808f0eed) (w 0x244613f8d1b1891 0x255c4888b4f0e21 0xba417184a29223 0x393e0fe8d0c969f)) (q (w 0xdfc2e580890795 0x24c421984311596 0x3f4060891b14da 0x16b44d588b1011a) (w 0x25bc1a684169ca3 0x362729c433062e 0x1bea72ac003000a 0x38ea72bc80115da))) (q (q (w 0x68c0754e3b8e22 0x316a72cc2ab0506 0xf945354c5b8556 0x397611087109cb7) (w 0x397e001800501bd 0x1912730c0c30ed5 0x114c5e94e6383da 0x2b243d24bd3857a)) (q (w 0x215a732c7a70f2a 0x2c445b4e6793ce 0x2534315860501fa 0xc18a48b78b5a) (w 0x1492734c34307ba 0x2d946924e6b8976 0xab46c44e6d8a46 0x141415e8c629cdf))))) (q (q (q (q (w 0x794490875a9ce3 0x23c5908a7b0bd6 0xa1c06587790eb7 0x20cc1278a551006) (w 0xabc3ad4e7394aa 0x18841634e759006 0x1bfc4f18e7790d6 0x205447a89131cea)) (q (w 0x200c3bc8e730196 0x97462848f594aa 0x9544178e1d1ce7 0x23d44d589130b7e) (w 0x1f4c4148779011e 0x93c52a88331006 0x23d66f28a551066 0x387606680c90e5d))) (q (q (w 0x35fc6b981310379 0x260422f88150186 0x1a4c49085b5118a 0x179c2f5894d1216) (w 0x205406180cb155e 0x1de447a879708be 0x15c2098ca551006 0x26044cb4e75844e)) (q (w 0x117c40a824f1cf3 0x4c452a88f50f2e 0x1bfc14682c68263 0x38c45b142c7889e) (w 0xaee15e82bb18a2 0x5d42ae89f71059 0x2d45058dcd1062 0x392414382bb0dfe)))) (q (q (q (w 0x20bc4858621058e 0x26042df85e710d6 0x23c4d58b211226 0x4c42318e4d0ef2) (w 0x295440188f50f2e 0x28f407e41318196 0xb1e45b88c48577 0x2fe245bc9130196)) (q (w 0x35bc26f836508d6 0x386473948f58fde 0x1f4c41480fd0162 0x4dc6eb49f78f2e) (w 0x17ac49081bd1417 0x20bc12a8e3113ee 0x1e5c16389810b7e 0x1e5c06588b70ef2))) (q (q (w 0x13b2163ce4d14aa 0x2f4c0c285050686 0x2aea2f5c45d08c2 0x16d441a48b782d6) (w 0x4c422e8815058e 0x5cc46a45b594aa 0x21c045828b0512 0x40416481bb037a)) (q (w 0x16b44a6862b0c0a 0x1f443968827118a 0x117440a80c30ef2 0x282c6b881bc810f) (w 0x16fc12a882f1c62 0x117440a80871302 0xb1c0658e4d0ef2 0x21e2da8a550262))))))) (q (q (q (q (q (q (w 0x1e82045cbc117f5 0x3624705410186de 0x105c1c584148263 0xa26181849882e7) (w 0xa2e3fb84f50ff1 0x1c9a163c36f0ffd 0x69c654438b854e 0x1c00886668933)) (q (w 0x4043c845b5801a 0x27de0ba8cfc91ab 0x3400380110cb9 0x7b41c285349417) (w 0x216421a881c9577 0xafc0d680ec9783 0x6b60d38d0081db 0x2fe627581a119d5))) (q (q (w 0x114629f84510a81 0x11c629f84710a81 0x16427483550b51 0x39d42d24d7197f2) (w 0x9fc29c85a49baf 0x2d2c15681309c33 0x39260d784ea9c63 0x9747208dcb17f9)) (q (w 0x6f2720c55d04aa 0x18243b641bd8c06 0x303423087af037a 0x1d343b687b9026e) (w 0x21c60641bd810e 0x1db45a487ae8c13 0x3936043860908c2 0x9fc739c1e50465)))) (q (q (q (w 0x39ee1be842c9ceb 0x35a2492c9250a05 0x2cec23d4e7d84ba 0x16f43de8e411cfa) (w 0x6f472689131302 0x18ba0dec0870f66 0xc9c09c83818702 0x2d0445183c9065e)) (q (w 0x23fc18183e51686 0x4e648d89310d7a 0x160c0df84b10219 0x22411e812f060a) (w 0xf940bc815f00f6 0x79410b824f0f82 0x11b41c28b530a6a 0x226435087a90f6a))) (q (q (w 0x1a5449886bd1242 0xcbe3dc874d1236 0x80c3c581751555 0x1f546e4462f83ca) (w 0xcbc3df862f0a8e 0x118422f87af0f62 0x1ecc3dd86870c12 0xcbe043874d037a)) (q (w 0x13a45fc841d0b51 0x10c4219863a883b 0x18ee1c284150832 0xc8c31d8031170d) (w 0x134c13380c30832 0x38c43e14031870a 0x1ec1258a6b17fa 0x93c3e083e502be))))) (q (q (q (q (w 0x25bc018878b0482 0x11e448d83171262 0xd8c3da87b70f7e 0x11843d7845f0f62) (w 0x362424c87bc8063 0x92c2c18bfd095e 0xf944cb878b0482 0x2264350824f0f82)) (q (w 0xc43dc87af0f62 0xcbc304846108be 0xc604387b3037a 0xc2197c17514f9) (w 0x1bd2018c1bd1c8e 0x93c0de4499886e 0x12b411a84a48c77 0x1a842a485830a82))) (q (q (w 0x2a323eac899113a 0x195456a4a7d886e 0x2cbc0bc465582ea 0x1062555c7bf08f6) (w 0x18e4597c0c10662 0xf2c1e4808d0112 0x2aac317854306fa 0x22742c18549095a)) (q (w 0xc5c350893112de 0x1ec41f288991236 0xd8c230845f0f5e 0x1ea438d87bb0c12) (w 0x12340de874d0f66 0x18ec3e089810062 0x10746b8462f810e 0x152428c8414883b)))) (q (q (q (w 0x30c18b889d12de 0x2ff45a585050f16 0x1f041f2824b0482 0x1efc23087af070a) (w 0x164a28cc45f0f62 0x10d45c14639922a 0x1c6c3df85190f86 0xd8c4c0848d0f52)) (q (w 0x1ebc1f2845f0f62 0xc4317860908c2 0x1ecc31d87c1037a 0xf943ea4519810e) (w 0x146423a84610f5e 0x26043e0862f0c12 0x1ecc0de80310c76 0xe544f74031810e))) (q (q (w 0x44731832e810f 0x2fb4003800d1aaa 0x67c62441bd87ea 0xcba304c1690a33) (w 0x2ec42a462f83da 0x2ee3d18785109a 0x6ec0b68b8511f9 0x1f566ce8bec8c77)) (q (w 0x2432555c1371995 0x359c3ca490d9642 0x21e0438c609677 0x1e7c3c08d771091) (w 0xcac08684de9683 0x1e643d2801d0962 0xb6c0f781e90f22 0x8b45df8231092a)))))) (q (q (q (q (q (w 0x28a448081371146 0x11b418b867d1236 0x1dac4fb8772803b 0xc5c33e846d003a) (w 0x1e74317877e803b 0x240405d8b41003a 0x181418b890b1236 0x117402f401d8b5a)) (q (w 0x8c43ca81ef811e 0x17a258c137177e 0x1dcc3c3845d0272 0x1ddc3bd87130ede) (w 0x7bc6a441398962 0x4e43ce877f1036 0x181400e80bb1682 0x7648d85ad1202))) (q (q (w 0x2ee152891117f5 0x20ac3cb89011aed 0x7448d87791062 0x218430687a4803b) (w 0xadc68c413990ae 0x4e42dc8c5103df 0x744c289ad1346 0x96c12b82510176)) (q (w 0x14d205dc0cb0062 0x25a426f8139881e 0x246c34a817503da 0x2d42258c3170cfa) (w 0xa8c08182d9166a 0x27de5f280ca9223 0x12b425785250f05 0x152c5a8857d033e)))) (q (q (q (w 0x1e1c58687890e2a 0x99c12880bb13ee 0x1a84018825b003a 0x212a257c0cb1132) (w 0x10d41b786af13b2 0x12b4404845d1036 0x152c535857d07ca 0x12bc42787f510a2)) (q (w 0x96c05d88990d42 0xa8462444af8062 0x203a4ecc281050a 0x3264410845d011e) (w 0x1c2422289d90162 0x8b411881e51222 0x246c18b890112de 0x210c42a8863026e))) (q (q (w 0x12bc3c2884d0ff6 0x96c12b8251003a 0x7605d80cb0062 0x5b4151825116a1) (w 0x2a0426f87970dfe 0x19f440a8d6f0962 0x200c18b845d12de 0x20ac41a8e1108da)) (q (w 0x1fbc41687791062 0x2ec0658031003a 0x12be12d8ca2803b 0x7601880bb003a) (w 0x22c405dc8cb0f3d 0x2d2402f44b18b5a 0x1e04258881d08ba 0x121c6a081bc89bf))))) (q (q (q (q (w 0xb6412d8257167a 0x11ec12881030572 0x29f431786f2837b 0x242c0658031037a) (w 0x1e4242ac31712de 0x137c00e88550c5e 0x18be06583171216 0x1dcc0de8a7d0de1)) (q (w 0xc5c485896f0c5e 0xc406584df003a 0x1e54227891c8c5f 0x40c12b88cd17da) (w 0x2cc02f485584a2 0x2334379879508ba 0x18bc01884df10aa 0x2ce06585ad0c0a))) (q (q (w 0x181405988cd0f21 0x2ce06584df0b5a 0x2fcc26fc8cd0195 0x12c625885ad0c0a) (w 0x207422e8b4900b5 0x181426f462f8f02 0x2c8402d44df8b5a 0x22c426f879508ba)) (q (w 0x2cc258862f0b5a 0x16c466876a80b7 0x32c2d686050c5e 0x18ea02dc4b10166) (w 0xc42d686051162 0x1462059c05b0196 0x94459e8b51090e 0x40c258c2d904ae)))) (q (q (q (w 0x388c23144df8546 0x7402d84df06e2 0x18be204803108f6 0xa843fe82591ac1) (w 0x29b425883e5053e 0x1be43f584450b22 0x137c1b88d5f0ffe 0x16c059862f0062)) (q (w 0x196202dc01d08f6 0x16c61440b39bea 0x16b43028b7480b7 0x12c602d80cb105a) (w 0x26aa317cb190dfd 0x137c31788151b2e 0x1de42d688b10962 0x7423d803100b6))) (q (q (w 0x214c1ca885680b7 0xe543fe44b190b2 0x23343d244df8ff2 0x6f430c892104b6) (w 0x16f42dc85b30962 0x18be1ca8e34837b 0x7b432c85d704ed 0x1c2c4f380c314fa)) (q (w 0x6f431787870f4a 0x16e42d984b10196 0x137c20480310b7a 0x16c01885bd0b72) (w 0xc402d84af003a 0xae468c8006837b 0x1a2c6e644df84a2 0x1c2c21680b50d4a)))))))) (q (q (q (q (q (q (q (w 0x19e41a284df01ae 0x12ec2258003000a 0x4bc25286850626 0x117402f808f0bfe) (w 0x26b442289e703da 0x1e1c3d288230fce 0x16cc25880cb04b6 0x16c0de85bd0b72)) (q (w 0x35e018847b003a 0x16f46518b2d10bd 0xe5443041bd8b66 0x16e40de80d710b6) (w 0x7423d80310b7a 0x2d417040d780b6 0xd1612b8c5085c3 0x28040df812f11e9))) (q (q (w 0xcbc30c892111fe 0x1bfa30cc1750812 0xc4c25d84df05c2 0x365c2ff812f094a) (w 0x26b430c881508ba 0x7b40ba882904b6 0x2cb441742e19062 0x137e41a8ca30b62)) (q (w 0x20b43bc879705c2 0x11ec065803101ae 0x6f206bc05b003a 0x7402d85b9010e) (w 0x27aa043c03108f6 0x1aea0dec7ef072a 0x6f44d68dd70a16 0x35c04384df054a)))) (q (q (q (w 0xc423d801d00b6 0x16e1f2889c803b 0xb6412b81db0fa9 0x21e12881030572) (w 0x1e4206bce37199d 0x35e05d80d71196 0x16b430288b1010e 0x21e49e808685c3)) (q (w 0x16c6bd8d850f0d 0x17a26fc91b1202 0x22c459d845d121a 0xb8404386198b5a) (w 0x1e8469787a4810f 0x11c42a48d9d0f3a 0x181444c86a104a2 0x1a1c12d80cb0b5a))) (q (q (w 0xc4065801d010e 0xb860ed8cf6810f 0x40c15c82d904ae 0x2be4385462f84a2) (w 0x6fc301894d0c5e 0x4dc3d2885713ce 0x268c2dc8985135a 0x32c018825b010e)) (q (w 0x180e0ed8d22810f 0x18ee15b82b31a45 0x2c2a33cc54900b5 0x2cf409684b90a3a) (w 0xb6412b848b03b6 0x94408182b908e2 0x186445880d68d17 0x7434580d78b5a))))) (q (q (q (q (w 0x348a043c031010e 0x95c128863b0c1e 0x35e08180d68d17 0x27bc01880870d16) (w 0xadc1598cf6810f 0xb6412882e08d4b 0x26b2170c3950d4a 0xb8612b82e104b6)) (q (w 0x1f5609382b318d5 0x279c42ac0b50575 0x96c06587a50e16 0x16e425882e10206) (w 0x163401880870b7a 0x76c3888d0c810f 0x76c72782e183ba 0x23d468088e291eb))) (q (q (w 0x244615289570b1a 0x24f61528e0f1515 0x21c00e891113dd 0x1c446e440878062) (w 0x874114854093cf 0x1144245871093ef 0x2eb4585cd231806 0xc412d825704a2)) (q (w 0x2cea596c087003a 0x35c5964b419632 0x16cc61340d78062 0x27bc04380d7165b) (w 0x16f42d9885e81af 0xad412b8b0a9687 0x214a5bac25105b2 0x1e9a5c1c7a102ea)))) (q (q (q (w 0x121c5224bad9196 0x300e1708bbf85f6 0x3506095829f11e9 0x29026b8c25b0061) (w 0x1c446ae4d419a82 0x35de67082571abb 0x348c6628bbf0e21 0x35c45dfcd7703ba)) (q (w 0x35060188afb1a82 0x367671d845d0e4d 0x22c42918b8516c9 0x96c6518d770b5a) (w 0x35dc16a8c029aef 0x740188d4104a2 0x296a043c0d7010e 0x79439380d7811e))) (q (q (w 0xa8c6868257161a 0x21e04389ee9807 0xb6452082b70689 0x35061288c50868b) (w 0xd146bbc1dd03b6 0x383e05a86ee868b 0x2dd465182870dfe 0x35dc3cb825b05b2)) (q (w 0x35de3cb8175068a 0x5d408188550dfd 0x38446bb8b8e9c23 0x7406580310f2e) (w 0x2e3a6bbc087105a 0x96c5df4345868a 0xd144f5825115f6 0x21c3f7801d0062)))))) (q (q (q (q (q (w 0x24445c743459aee 0xc40438d77003a 0x20540598a80803b 0x20d42c8880308ba) (w 0xd1408186ff003a 0x21c3f7882d1aee 0x7601882470062 0x21e61a8d451061)) (q (w 0x2ce27e868b0839 0x440068b3d0c6d 0x122428e8be5000e 0x18646fa8cce868b) (w 0x2d04379441d8b5a 0x18a345cd670c33 0x27a2059c0b305ae 0x1d1c70a8d1d1132))) (q (q (w 0x95c12d82b516ea 0xb0416c828704a2 0x328c12882d915d6 0x1072488cce104b6) (w 0x2444081825b1946 0x1076018801d0166 0x32f4691834519d5 0x95c065841d03b6)) (q (w 0x96c0598ca304a2 0x3142059c031003a 0x95c00e80b30526 0x2ce4a3803104a2) (w 0xd163ff837310bd 0x1076151810305b1 0x24466708aeb1c75 0xb642c88aeb0e4d)))) (q (q (q (w 0x2d246ce49e988ba 0x24444f482a10e2a 0x96c12b82511946 0x99c670841d00c6) (w 0x348c66d8e3a8e2b 0x2ab466d8c489223 0x1d6c39349e99a46 0x2cac4f4875b88ba)) (q (w 0x2bac3ad891095d7 0x76c12882d1161a 0x32c00e871503ba 0x764a380b30062) (w 0x72059cdc10f25 0x383a00ec031048e 0x1a940ba85b50b72 0x31445f68d551886))) (q (q (w 0xadc15982b9072a 0x396c32246a5850e 0x34003801119ee 0x191615a8b750e8e) (w 0x96c12882d31bde 0x32c3528ce100be 0xc400e845f08c2 0x5d40618dcc8d4b)) (q (w 0x1de43cb8815011e 0xa1c02f86a5105a 0x74230845f0196 0x2af2352c03105a2) (w 0x4405a865d0b7a 0x16d4047800d000e 0x31441fa8bed1886 0x1c5615b82b30572))))) (q (q (q (q (w 0x2c2c0f688430c89 0x2fb46aa825b0672 0x944081877d056a 0xdec71c4339850e) (w 0x1c545a183390c8b 0x117c23082d100be 0x30c2d886ee8673 0x20bc40a883502ea)) (q (w 0x1c5419c882d0f2e 0xc406582870d4a 0x7422f846100be 0x33846808cf48673) (w 0x1a942dc8e208d4b 0x3552352c39504a2 0x9443178bed1ac6 0x1c0a317c1db072a))) (q (q (w 0x311c6c0843717aa 0x11ec6be8b3d0176 0x169c279851d0aca 0x29b421789cf0b52) (w 0x253450085f107ca 0x17c06588c50d7a 0x2ee22f8c4308c2 0x1e9442b8d7f1045)) (q (w 0x76c31780bb0b72 0x117c02f80cb0d4a 0x118401883950672 0x35fc40a40bb803a) (w 0x32c05d882d0f2e 0x360205dc01d08be 0x2c2c1f28d7d14d6 0x76c67b874717da)))) (q (q (q (w 0x94408182d904b6 0x1d6e14889aa8c5f 0x117c2308e3f1c7a 0x1e9c6bf88248efb) (w 0x16e42d984b11223 0x18bc4da85170efa 0x18be22f846100be 0x944081860f18a1)) (q (w 0x1bfc14a8dcc95d7 0x5d404780c315d6 0x1de43cb8815106a 0x32c05d862f105a) (w 0x117c230805f0062 0x33da05dc339003a 0x208a317cc6b0cf2 0x152402d87a51c7a))) (q (q (w 0x6ac48e85a5085e 0xb6412d89ad0c5e 0x18be02f82510206 0x23144a68e210be1) (w 0x117c32245f184b6 0x35cc40f4679803a 0x19e42de87a11706 0x118401880cb0c5e)) (q (w 0x2ec19c801d08be 0x2af412d897e8673 0x20bc40a808f0186 0xc419c87790f2e) (w 0x7422f846100be 0x347402d43398176 0x2f02317cb0b19ee 0x18146ff8e65119a))))))) (q (q (q (q (q (q (w 0x96c46285ad0cca 0x117c230805f1686 0x30c2d88abc92ff 0x20bc40a8835011e) (w 0xce44bf87790f2e 0xc4065845f0176 0x2ee00e846100be 0x385219cc63b17f1)) (q (w 0x122c03181db04a2 0xce627e83390b4a 0x4435689df0e55 0x13cc44c800d000e) (w 0x1d1c5fc85b30912 0xa1c12882b51a46 0x1df6257877c92ff 0x118402f897f136a))) (q (q (w 0x7405d833908be 0x2ec1498d410062 0x328c317497f8062 0x2bac16c825b03b6) (w 0x118402f82510206 0x7401880bb0672 0x1df402f462f92fe 0xce422f89b508c2)) (q (w 0x18bc00e80310176 0x12bc3c680868efb 0x20d422f88150062 0x1bfc14a8779003a) (w 0x1df43cb88351342 0x117c19c862f136a 0x21e05d801d0062 0x17c018845f0e29)))) (q (q (q (w 0xce6043801d08c2 0xdf42a28cf11095 0x160c5f3854919ce 0x35240f2812f026e) (w 0x296c6c283e500b6 0x2fb46918cf7011e 0x184c46286bf07ea 0x12be44c86a10b5a)) (q (w 0x15242b8896d09bd 0x12bc0cf81ab0b4a 0x137e22f8a5e895f 0x2b52257c4af05b1) (w 0x2314191842f0cae 0x205462881eb123a 0x17c22f84af0f2e 0x96c4d6846105b2))) (q (q (w 0x32c00e82510206 0xce404380bb0062 0x11842f8805e8177 0x21c19c825b135a) (w 0x1de219cc031003a 0x17c22f83391bda 0x2ec12d89ad08c2 0x2ee0438031003a)) (q (w 0x231473289190eb5 0x1e5c46488148673 0x23144a683390ef2 0x117c12d89ad00be) (w 0x21c00e84610062 0x2bec35d40878176 0xa942f840bb8206 0x1a9219cc031010e))))) (q (q (q (q (w 0xc4152895711ea 0x159470a44af810e 0x12bc27e8d2d0b4a 0x25bc20a838510c2) (w 0x2dc21b89e30bce 0x16e44c2870b1046 0x255c00e845f0672 0x21c05d8395054a)) (q (w 0x16e457643398062 0xce437d88011022 0x74230839508be 0xce601880870176) (w 0x3142257c2510061 0x255c25782e11a02 0xc404382a50672 0x16941138c5085c3))) (q (q (w 0xce417084fd1a5a 0x21c05d82a5003a 0x36fc26f40bb8062 0x10bc0588461138e) (w 0x1aec0cf891d11fa 0x40c12d841d135a 0x96c4d6867885c3 0xc4043801d05c2)) (q (w 0x159463542e18176 0x270c52d4339824e 0x31444d6819f095f 0x137e128825b083a) (w 0x96c4d089ad1579 0x1de4401808f09be 0x118415280bb05c2 0x21c018801d08be)))) (q (q (q (w 0x206457687008177 0xa843a38e3b0b66 0x300a170c29f0546 0x40c12d8afb1946) (w 0xc400e846104a2 0x2c9a26fc0bb010e 0xb6465e8d0d011e 0xb8449f825115f6)) (q (w 0xc422f80870176 0x246c4808e57003a 0x7423084df08be 0x137e05d8d711946) (w 0x2b343c489490b91 0x9fc0f285c9938e 0x246c6018901033e 0xb84128825b083a))) (q (q (w 0x74230845f010e 0x137c05d8b430062 0x7422f8b430c8a 0x3472170c4df0176) (w 0x16c52d85490782 0x1c9c0478cf71a46 0x107465e8afb1946 0x16e128810304b6)) (q (w 0xf061288afb1c75 0x117c72b80bb1bdd 0x35c426fc01d08c2 0x21c23080bb00b6) (w 0xf022f8c01d0062 0x16cc42388131bf2 0x117c230805b0be2 0x2ec0438031003a)))))) (q (q (q (q (q (w 0x17240c289c280b7 0x117c48d890103c2 0x11841518b4305c2 0x16c043825b083a) (w 0x786018801d0176 0x16c12d8b4309bd 0x16e01881e10176 0x20bc0cf85b1095d)) (q (w 0x31441508afb05b2 0x20d4047859104a2 0x2ec02d87791006 0xc400e8461010e) (w 0xc4123803104ae 0xa044b080d8803b 0x16e71e8e448063 0x21e36c86470d99))) (q (q (w 0x2ee1f380830815 0x743d886cf0f5e 0x786230845f036a 0xb860088d2313cd) (w 0x11a41a883a30891 0x2bcc07f886b0cbe 0x1caa1d1c7cd0106 0xf06008800d000e)) (q (w 0x38405d83a31045 0x102e34f88108747 0x32b415c858d0746 0x1b621d1c1b5003a) (w 0x1b1436b86d11ca2 0x92465683a30dba 0x118422f81b5003a 0x107604186e88747)))) (q (q (q (w 0x1bf43ca80b51579 0x16a043c0870176 0x20c36186d9086e 0x2afc400405b810e) (w 0x16e656805b0df6 0x1ba2043cb5f1689 0x20c20544498d3e 0x8fc12280870892)) (q (w 0x924656805b054a 0xe8c23081b5003a 0x13f4542405b88be 0xe8e41f8a0a810f) (w 0x1b9202dc05b03c1 0x2cc07e41e198ba 0x31455c86de8817 0x3160da801d056e))) (q (q (w 0x1072224c1db1a01 0x6d400e89ab0d3e 0x3140da801d195a 0x107611f8249048a) (w 0x1c9c40886b91279 0x16a4285880c895f 0x197c234842f06de 0x12bc05980fd10d6)) (q (w 0x31420e87eb0e4e 0x8fc1248245195a 0x2ce0da801d08c6 0x38d2062c12f16d1) (w 0x107622e8e2306de 0x1ff2257c10515f5 0x107226fc6d507e2 0x7471d8d39095e))))) (q (q (q (q (w 0x2cc22e8c43036a 0x357a20ec245047e 0x2302257c6f9157e 0x21ac32f846906de) (w 0x12be22e84af0d16 0x11a42178d13139d 0x12bc345886b0cbe 0x137a257c45d1886)) (q (w 0x1074257859186e2 0x8fc05981b5003a 0x38dc395441d848a 0x3400389e9002a) (w 0xadc6b085b50022 0x310c11f8245083a 0x2ce12480b308ba 0x33da1e0c8190781))) (q (q (w 0xae44f784490d3e 0x12be1f887a4883b 0x33da2e4c44913dd 0x10742e486df07e2) (w 0x7411f8249048a 0x11a2059c0b3036a 0x232c3c5441d8b22 0x16c0598c0a8b93)) (q (w 0x2d742e487b080b7 0x3f43d780b108ba 0x31245cc40b393ae 0x17c64ab8d250b93) (w 0x18be3b081a51635 0x1c9a322c4610f21 0x204a33ccd6108c2 0x11a421a87ff08c2)))) (q (q (q (w 0x1a96465886b0cbe 0x1a94322c6450f25 0x333407f46a586e2 0x1a941df85ef1196) (w 0x2192352c1b5003a 0x164238ac6eb07e2 0x743528cad08c2 0x29b22c8c249036a)) (q (w 0x1d6e20486a5936a 0x1662257c4af0d99 0x120c1d5816f15ee 0x1ab41b782dd0656) (w 0x2e7c7298ae70dde 0x12bc06182951132 0x30fc38a846109be 0x26d40da801d195a))) (q (q (w 0x357c3f5416f8812 0x1b523b0c371095f 0x743b083711572 0x17323bec591036a) (w 0x15fc01784410aaa 0x17a443588850cbe 0x2004041819901fe 0x1f3440b83c11046)) (q (w 0x118441287290db2 0x6d400e877d08be 0x11062c88249047e 0x1736656845d1881) (w 0x102e59d845d0815 0x26d422e8dbd1025 0x19a4458840a8e53 0x1102205c72908d2))))))))) (q (q (q (q (q (q (q (q (w 0x6d400e85910b9a 0x10d461344418492 0xdec712459188d2 0x1ca623489ef08be) (w 0x1c52220c2450881 0x204a3bec41d086a 0x39b2423c6eb07ce 0x76c55248f599c2)) (q (w 0x118c068828111ea 0x1ca43b083bf0b8e 0x742e68249047e 0x11061248441036a) (w 0x11042c8c77d0b21 0x110612481b5003a 0x17a40ed8a210a49 0x200404180ff0e52))) (q (q (w 0x32b436c83c11046 0x204a394c1b5003a 0x1ca421a86eb0176 0x117c2308cad08d2) (w 0x7411f82490882 0x275c3934441836a 0x1ca61e086df08ba 0x1106122889f0881)) (q (w 0x1a920b7c16f0eb5 0x191a352c3c1056a 0xac436f8bed0106 0x32b4352875b056a) (w 0x1a962f787288563 0x2fb467b83f10a9a 0x7415a87470dbe 0x171c2054729836a)))) (q (q (q (w 0x6d400e85cd113e 0xac20b7c72902de 0x740b7845f08c2 0x10d4352416f836a) (w 0x33dc68889b10ba2 0xa843a386df1a46 0x7411f824902de 0x9142208287036a)) (q (w 0xac643c846882df 0x1ec2205c36f1ac1 0x1e2c3e188810a9a 0x1ebc2308c0a8883) (w 0x1b3c22083e70a9b 0x16c0b781b5003a 0x171e1f386c08883 0x1ec437a80d116b9))) (q (q (w 0x1eba2e8c435088a 0x74367845d138a 0x2c6437a46a5836a 0x90c3e040b38166) (w 0x21ac32f846907e2 0x174435287b10166 0x16c0b786cf0f86 0x3c2059c1b5003a)) (q (w 0x1ebc14189550346 0x1bd422e82ab01a2 0x10bc21a84450f62 0x2c453144458f86) (w 0x80c45882ab0502 0x29845cd86690dea 0x1ec41f3808308d2 0x2ff422286a50a9a))))) (q (q (q (q (w 0x7436787c30166 0x110402d816f036a 0x3c41dd80768167 0x2ae436740eb81d6) (w 0x6d400e805b02de 0xfc412687c08883 0x11043d7845d0b56 0x7402d816f0d9e)) (q (w 0x217a02dc0b3036a 0x1c444b540b3858e 0x7be09381ee82df 0x21ea163c4fd19d5) (w 0x11160af84419266 0x4122a6c2a11b11 0x310439245ab8546 0x20922e8c591104a))) (q (q (w 0x30c41246a5975a 0x12407947258f4e 0x26c08c4729856a 0x5d442c475b8132) (w 0x121c25147618f4e 0x1c440038a3e8efb 0x4b40038d2690f3 0x1d246354881801a)) (q (w 0x23d615b8b908e93 0x21e248ccc470f29 0xb1402d4879848a 0x24f60ee8e6a9267) (w 0x24fe6c486871a21 0x1e524aac37b0745 0x270e379897f816e 0x1aba4e2c3df1569)))) (q (q (q (w 0x5a425249c789ea 0x2c415d49cf8292 0x16d638085b493bf 0x1c0637283e71019) (w 0x1e4a405ccb51015 0x1be24f3c6cd07ce 0x282e37e87050a66 0x18dc33584130cb9)) (q (w 0x183e15a860e9443 0x316a51fc1b11b1d 0x88c69b4a5f819a 0x7be1ca81ee94c3) (w 0x387a552c06b1a15 0x297c2f54ab5824e 0x2afe0938d188bd7 0x356a240c48115ed))) (q (q (w 0x43c4e94acd8342 0x8460948210821f 0x34d24e9c5b315cd 0x338409a4ae78b66) (w 0x4fe2d9813e826b 0x1722575c1a51891 0x255c43c45c98e22 0x13d44164879854a)) (q (w 0x2c2e1ff86da95ef 0x14fa586c0d10acd 0x8fc6284b1b85ce 0xa8414f8cf69677) (w 0x23144a68d669683 0xf3e1e787c8968b 0x33ba5a4c87308ed 0x67c2f84b5d835e)))))) (q (q (q (q (q (w 0x8fc15288bf05b2 0x1c0c05c881a8be3 0x25960a0896496bf 0x1e5a5bac14f19cd) (w 0x2fd23c9c79307ca 0x7c259bc18b166e 0x290431a40018002 0x7c612280cb03b2)) (q (w 0x18d641a83e51025 0x338a4a0c2b51281 0x25546284b91829e 0x2e7e61f86fe9737) (w 0x241c1398ad90e95 0x794197474b8c2a 0x2eb664481c8865f 0x2fba5dfc3c50925))) (q (q (w 0x1e4c3d24bd5848a 0x30fe1be8af29807 0x17c2623c4131055 0x5f462445f1848a) (w 0x31760a08cb698b7 0x380a515ca2b1499 0xab406a803d140e 0x62445f82850552)) (q (w 0x80408a4a078406 0xcf2644c2830502 0xa1c491433d812e 0xd060c68340996b) (w 0xa1265ec3910a85 0x1ec2667c18b0402 0x10bc19244998932 0x33c608380ae99b7)))) (q (q (q (w 0x45a14cc3850531 0x62c14284f105ca 0x283c17f4ccf999e 0x33d647c878a941f) (w 0x1a9262ec1d718b9 0x5040e44d0b886a 0x18844fa4d1383ae 0x68416349f59132)) (q (w 0x1d5c64442c793e6 0x13e084804e8eaf 0x34ca644c2df1a8d 0x287422a4d1980de) (w 0xe061c483809a4f 0xe26485828f027d 0xb2a696c4b51931 0x54c56846298c52))) (q (q (w 0x34ce02986b095a3 0x59c62d4d35829a 0xa1269bc1cd039e 0x158c65e4d398312) (w 0x35061cb8546997b 0x121c2674d47840a 0x1df426c44cf948a 0xbb417188ae89b3)) (q (w 0x356e0ed8c488efb 0x357e1aa835b09d1 0x12dc25281611925 0x6244f84d639ad2) (w 0x20fc3ef82fe9ad3 0xb9c0098b8a9ae3 0x89403c4d7785d2 0x13f402c4079815e))))) (q (q (q (q (w 0x36064c988e69afb 0x21643ff8c991049 0x36f602a86b09b1f 0x1f0c27a85b114dd) (w 0x1bd43d887bb0f5a 0x19c43954a6f8f7a 0x1ec04d80150e46 0x36fe06184148e47)) (q (w 0x20ca6e0c87b14ce 0x35bc3034dcd9bca 0x181e3bc882d0db6 0x37b6303889f0839) (w 0x37b43bb8be30db1 0x1fdc6bf87ec9bdb 0x1e045f288489aff 0x37d604086469bdf))) (q (q (w 0x35126fcc36f0f2d 0x204437478d8f1a 0x121466c486f8596 0x24a64948ac499b3) (w 0x37fe17982f508a9 0x3142701c56115a5 0x1aaa707cd6106e2 0x349a708c3890c46)) (q (w 0x349e326847506b6 0x188431186151251 0xa3c21780c30d56 0xdb45b985568c2b) (w 0x274c360862b0756 0x244c30a43ab8b5a 0x36fa30acc79181a 0x2dce1be89298e62)))) (q (q (q (w 0x387e3f78d2d1059 0x35fe0ec8d7f154d 0x23360ec88cd154d 0x2872553c35b145d) (w 0x371439c845519aa 0x335649980cb03b2 0x38861aa81eb0e71 0x1cf2711c2d70e71)) (q (w 0xee42a18e2583ca 0x37041be8e2308aa 0x10bc08186db0102 0x388e124877908b2) (w 0x964307825318a1 0x25f422c8e231c63 0x185630a89970b66 0x25f6002806b1c5d))) (q (q (w 0x86c4be8cd50411 0x185463c4cd58a86 0x25f434646159896 0xebc1dc85430492) (w 0x11fe23f80fc9897 0x1e3614a80b90f19 0x1bb2711c3970411 0x18e464c46ed80d6)) (q (w 0x366c266463989ea 0x289448a8c98899b 0x4fe485813e922b 0x38d62c5849b0a7d) (w 0x11ac2eb832f0a81 0xcac64c86550cb2 0x27bc303432f8186 0x15041298e228cab))))))) (q (q (q (q (q (q (w 0x251a711c2490a7e 0xf7c66d46158c2a 0x2bdc4174cdb8f62 0x250412b8d2295ef) (w 0x2a1a71cc10304a2 0x232c40a4a878656 0x24264848ad49c7f 0x310640a8c4114d9)) (q (w 0x39064168d6f15a9 0x1692722c9811689 0x14e46d488e51b16 0x53c5ba8d23047a) (w 0x7412080970496 0x24b649680fa9b17 0x128a398c7311c81 0x121424389a507ae))) (q (q (w 0xd6c58e84569c8f 0x2052326c64d08ea 0xbcc5ca4e4d9cf2 0x394627e8a2e972b) (w 0x195c03d8b5b1b7d 0x348a5adc8c50c8e 0x39e462c4e578aca 0x16fc1654e4d9c9a)) (q (w 0x16f42e087bc9cb7 0x399626189469cc7 0xa343a585bf1395 0x1ecc37f882f0186) (w 0x1bb447849cb902a 0x38d41ee46ed87b2 0x12dc4f789ca9c6b 0x272e2ae858b085e)))) (q (q (q (w 0x86c38881a70e71 0x2c742a084570bc6 0x2e544e58687099a 0x272e2ae8a591b36) (w 0x20b440a832f0fdd 0x1fe419788529cdb 0x2fa42e98cc29cf3 0x174c73c881e8ba7)) (q (w 0x32c7368e6300b6 0x16943a481c909e6 0x86c38882bd11ca 0x1a1c2a08451046a) (w 0x272c58484c3097a 0x29646cd8267085e 0x39342ae858b095a 0x28cc73445d38c2a))) (q (q (w 0x9a470a89b706aa 0x193426684fd18c6 0x157452c8d9b172a 0x36fc2df8b7c9397) (w 0x28ce40a87b3105e 0x28cc7318b5b1879 0x130c18e83dd06fa 0x1bb42e989cb1612)) (q (w 0x39342ae8d9b0b16 0x174e30a8267085e 0x16e43fe832f0961 0xcbe73685b91046) (w 0x1ff24e5c9ad1689 0x33da519c7ef0b72 0x76c5adcc510b72 0x38dc6284b7d83ba))))) (q (q (q (q (w 0x76c2da83c11aaa 0x16d654287391afe 0x20b261ec9ad1355 0x32c0ba8e670b72) (w 0x16e440a4cc384ce 0x195c6df4d7f9046 0x128466885209c6f 0x82403583dd0936)) (q (w 0x115c50e8cbd0436 0x115a726c1d90e72 0x158c2cd85650b6a 0x16d41978b448b6b) (w 0x16342178e4d0196 0x151a5a2c2670a2e 0x2d143438b8b12fa 0xcba5a2cb9504ce))) (q (q (w 0x32c00e8ded0b6a 0x115c39c8a0f03b2 0x16342178b45075e 0x2e5430a8c430ba6) (w 0x19347284b458a2e 0x18546218b451bdb 0x36fa5a2c9cb172a 0x150c32f837d120e)) (q (w 0x159410d8607083a 0xb641368bef0206 0x10bc0ec8ce11a02 0x18542e98b450572) (w 0x166c2a1426d84ce 0x2740aa806b150a 0xc241ee84a9004e 0xf72726c01d0972)))) (q (q (q (w 0x151c2cd806b162e 0x3934343853f1716 0x2dcc58bc9a51612 0x174c30a842f04da) (w 0x24b2136c267168a 0x16e409786e90102 0x40c291860719a2 0x99c21781d905b2)) (q (w 0x2dce06189850572 0x2c4c32c8ced16d1 0x14dc6df8dc11612 0x330c197837d0916) (w 0x2dcc065801d162e 0x1634217826d130a 0x99c5a285d30c2a 0xac2136cc790a2e))) (q (q (w 0x95c3884b17935a 0x40c71c89430a8e 0x36fc1be89a5162e 0x2264462865f0cae) (w 0x19525b4c9ad0e62 0xae419c8b69003a 0x2d14217826d18f6 0x395a136c6150ba6)) (q (w 0x1642d281dd03b6 0x1b6a32ac4fd00c6 0x2c5a5b4c7791bea 0x2da65b48b73913e) (w 0x1142726c9ad085e 0x393471c80590b36 0x114c15c865504ce 0x26b45b44e398c2a)))))) (q (q (q (q (q (w 0x19542178e39003a 0x31ec30a84530572 0x114c15c826d0caa 0x9b62e98615168a) (w 0x115c50e8b910d0d 0x28ba5a2c1d90e72 0x16d65ca859b0b6a 0x16d4736832f1265)) (q (w 0x99c2178b450196 0x145c30a8c430b1a 0x2d162dc89328b6b 0x16d25b4c823102a) (w 0x2e5430a8c431bda 0x16d62e9826d1396 0x8fc6708d0117dd 0x1cc24e5c24503b2))) (q (q (w 0x32c162842f00b6 0x18542e9826d1396 0x2e446618d729723 0x174c13689cb0196) (w 0x114c32a4b918c2a 0x2e445b446558572 0x18544e580cb0caa 0x9b62da826d0ba6)) (q (w 0x31ec13689ad132d 0x1bb41ee426d84da 0x12f424d82ff075e 0x23d4631868706b6) (w 0x388c1298d230c76 0x15746cd858b14b2 0x185413385d304da 0x2e543268aa684db)))) (q (q (q (w 0x16d666c8a528937 0x20ba2e9c42f0e61 0x1cc45928c9d188e 0x19564c083df1066) (w 0x2c2432a89811275 0x9b41e889a51c8a 0x205232ac42f0c2a 0x260432a87b116d6)) (q (w 0x195613683df085e 0x101c39c81d90039 0x9b41da8b9508ae 0x328446646ed8caa) (w 0x20b417f89af1c82 0x10bc37684531052 0x185432a826d076a 0x1cc44d685d28e63))) (q (q (w 0x294c229849a8ba7 0xf7c3268b488937 0x126c41789ad1066 0x185413685d31052) (w 0x1a2459985a48e63 0x21cc45388990a92 0xae45848c9d1056 0x126c4d6882f0e62)) (q (w 0xf7c2e988291066 0x126e30a865504da 0x1bb42e9c9ad14d9 0x126c13683df085e) (w 0x32c1978a6c8ddb 0x26bc28f81d90b36 0xf7c2c6842f0a2e 0x255c584831f0936))))) (q (q (q (q (w 0x1bb430a86550572 0xf7c21785d304da 0x174a18fc49b04da 0xc7c37684530b6a) (w 0xf7c30a842f0936 0x16e44e2431f84da 0x9b418f8823102a 0xcbe1e88542863f)) (q (w 0x19642eb827303ca 0x20b437f80b91932 0x11a224dc55d0fde 0x2b6420a45b59cc6) (w 0x19a42eb80c30aa2 0x16d22a8c65f120e 0x14fc2a886870ca2 0x115c1ad83df07a2))) (q (q (w 0xed42f182870936 0x1854136831f0aba 0x2e43a5449b885e 0xf446a7853e8aa3) (w 0xed42f1849b056e 0x9b418f86150aba 0x174e19287b08937 0xed42f1828719b5)) (q (w 0x126c40a86150aba 0x30ea32ac26d063e 0x205432a86ed872a 0x185418f849b0fda) (w 0x1edc65786588937 0xcac14382b90822 0x269441e895706fa 0x2c2441488190fe6)))) (q (q (q (w 0xfdc30a842f0936 0x186a24dc26d063e 0x87413a85431972 0x13b44db8c5102da) (w 0xa1c2ae88ed098a 0x225416642758172 0x2e43a5862104ea 0xa1c2ae86ff0f66)) (q (w 0x348c10e832e84eb 0x23b426284e9136e 0xc9437a46558aba 0x19542da865f0aa2) (w 0xa1c2ae83df04ea 0xe544f781bc84eb 0xf7c2e941bd84ea 0xd540de8815050e))) (q (q (w 0xed42f1845706b6 0x10bc30a849b0aba 0x2054376826d063e 0xd6c1aa81bd0fda) (w 0xed421784570bc6 0x9b418f86150aba 0xc943db41bd8936 0x20a44ab82870572)) (q (w 0xc7c1fb81bd1612 0x10bc30a826d07be 0xbbc1788454837b 0xf741ef890884db) (w 0xb8c17389810e46 0xcac3e98013001e 0x9d63e387cf0fba 0x91c0658b57162d)))))))) (q (q (q (q (q (q (w 0x9d42dc865f1266 0x13a43ee8c99120e 0x166c2ae87e70fa6 0x35dc29f80c304da) (w 0xb9c17287cf0f8e 0x10bc13381bd05d2 0x215c57a87ba837b 0x21942dd87c284db)) (q (w 0x379c379427592e6 0x1ffa18fc7910f3e 0x2a3442c43259b32 0x18621fbc7ff0e1a) (w 0x1e543d386f31b2a 0x154658186f88937 0x15441958b030e09 0x38b436445518822))) (q (q (w 0x2f943b645b590a6 0xbec57045d38f72 0x37fc1da840708aa 0x7f40be87108c2b) (w 0x3a46fe82830c33 0x12ec61080e981ca 0xcfa32acd6b0a26 0x366c570433f9422)) (q (w 0x1bb60de8c208d93 0xdc4391cde50ff9 0xa02398cc0d1b9a 0x2b8230cc2830c32) (w 0x27423a5c7311ad6 0xdf454f4819919e 0x54c04d8a4c912b 0x10c0648114914f)))) (q (q (q (w 0x1852466c8bf16de 0x1eb230ac6c907f6 0x23e43dd46c98e46 0xdf413a86c90e6a) (w 0x287421786870c66 0x2ec2364c74b0d0e 0x1c008800d00aa 0xbec39c81d703a6)) (q (w 0x28743768adb08aa 0x1c8e364874b0d0e 0x23b63f78a550f59 0xeac1f6819d0901) (w 0x216441d86e31742 0x29b422187351296 0x2f943bc419d862e 0x42407543ab9056))) (q (q (w 0x32642a380b112fa 0x25bc1ef837d050e 0xc5c536819d132a 0x244c34385170a52) (w 0x244c47683ab1bde 0x15e4217801d0ba6 0xd2c4898dff15b6 0x1b24376845506ba)) (q (w 0x1d2c3438a1d08b2 0x144a075c7230196 0xbec0758a9b0b0e 0x287436486ed08aa) (w 0x3ae63c874b0d0e 0x24f46ae86551281 0x150c3438a710436 0xebc1dc8a1d076a))))) (q (q (q (q (w 0x764670873908aa 0x7f46ae419d837a 0x2dbc4dd434b9a1a 0x391c1a5860f01ca) (w 0xd2e151893d003a 0x25bc49088b90829 0x328c06583170d7a 0x1a1c50e863306fa)) (q (w 0x10bc37682a30696 0xd2e22c80eb033a 0xd763b98be30da9 0x1de4221cbe30db5) (w 0x144e1ae83710903 0x174e3f785b30ffd 0x4dc0408b290505 0x20ac3bc86db01ca))) (q (q (w 0x2cb412d82a31c62 0x308412d80cb0a26 0xd2c0de819d0c2a 0xd2c12480eb08b2) (w 0x462075cc7901d6 0xf64526419d8192 0x5266d381490697 0x1ffc3fb828b09b5)) (q (w 0xc440a884aa8a27 0x32408a827e8c2b 0xcfe508833f119e 0x1eb43fc865b17d1) (w 0x3340ce46558fde 0x196e57b8834833b 0x2332364c9031449 0x297c0064723914e)))) (q (q (q (w 0x1e0c47086e48e97 0x3ae07589469173 0x452484c10304c5 0x16bc67a493b8312) (w 0x25ce0de87a70f4a 0xebc1dc83b519a9 0x11546ff8d270f2e 0x16bc4b981d90e72)) (q (w 0x3ac0de87a70f4a 0x1b324e2c1bd16ee 0x25343b5801d11c2 0x25cc3cb8933118a) (w 0x1e942d789c50196 0x259a4b9c1bd0f4e 0x378a4e2c35b06aa 0x1c440eb81c90286))) (q (q (w 0x37943de41439b8a 0x1a8c11749cb90ba 0x1a8e41587790d6e 0x24043518de517b9) (w 0x21a413a891b1452 0xa8c5fa42759396 0x81c0a182751786 0x150c23581e503fa)) (q (w 0xee450e83b51b4e 0x271422a8cd9075e 0x3ac22c818b1a4e 0x33b4116414392e6) (w 0x9d648d890114b6 0x1de436587631921 0x28643b6427584ea 0x246c48082750f72)))))) (q (q (q (q (q (w 0xebc1dc854303ca 0x32c00e8aa708aa 0x328c6ff8143085e 0x28ba13ac0eb1a4e) (w 0x291c072828309c6 0xee450e854303fa 0x2a9c00e8455075e 0x25cc22c82750546)) (q (w 0x3ac6938dff0286 0x199415883aa84eb 0x74065842f118a 0x3ac693814304ea) (w 0xbf422a42759946 0xee46d346a385f6 0x277c5b74763875e 0xf640b6818f159a))) (q (q (w 0xd6c35180cb09da 0x194c6d3845506aa 0x9d410180eb0ec6 0x50e4b981430d46) (w 0x9d642581370f05 0x21a642581b90f05 0x1fba1d5c36f0755 0x29b4417497394da)) (q (w 0x20d21d5c9730756 0x33d24b9cb4316f6 0x2ffc72c49d19226 0x296410380e91a46) (w 0xee450e8b710a86 0x11545a383af0776 0x3a6351818b138a 0xee45b88a5904bd)))) (q (q (q (w 0x36c427643bb875e 0x220a4efc35b06aa 0x277c22a488383fa 0x38ca4efc9130776) (w 0x28b45a38d8d06b6 0x249e04089269433 0x740658a1913bd 0x1a8c6ff845901d2)) (q (w 0x6f4075814313a2 0x2d1c1dc84cc81d3 0x277e3518dff08aa 0x23b4434836f0901) (w 0x74065816d1226 0xd6c1aa89c509da 0x6f44e880e913be 0x3a60758d270286))) (q (q (w 0x50c22a8b471895 0x1a8c0758d271bfe 0x6e4065486981d2 0x5b4080873903b2) (w 0x21a41ad835509da 0x1e743b587970b66 0x349c0de87910f4e 0x3532080c0e901d6)) (q (w 0x1ce42748d8d03ba 0x183a434c35b06aa 0x3802307cb3901ca 0xebc1dc8a1d16e2) (w 0x3852434c86908aa 0x4d41ad8b7103ba 0x183c4348b4707a2 0x96469141358d46))))) (q (q (q (q (w 0xeac1ef84cd0ac2 0x27142748d8d0196 0x25cc4ef835b06aa 0x10bc0748101026a) (w 0x349c6ff814308b2 0xd0c33940e981d6 0x8dc1ee83150006 0x11541d783b90a86)) (q (w 0x9345f685011c42 0x4060de8dff0486 0x2ac427484c51a45 0xf441ad8e210a3e) (w 0x50c0808a2d168e 0x1a8c0758d271bfe 0x6f43cb88d501d2 0x13a46c68d508203))) (q (q (w 0x1d8c22a835b06aa 0x3a407581430202 0x3ae6f3885681d3 0x40637a8de70f75) (w 0x3a209accb7119d 0x321c70c41438c9a 0x130419c800702fa 0x54430a85730972)) (q (w 0x6f61578957067e 0x291a1d5c8b10d05 0x22445cc44559486 0xe5c29d8459854a) (w 0x291c0ec8e4e8983 0xa944dd810505b2 0x183e0828a468ae7 0x1cc415285730672)))) (q (q (q (w 0x1aea2b9c0e90dda 0xa940ec867397ee 0x7440ea8d9c8d47 0x1a8c19c867310d3) (w 0x255c1df8573003a 0x3a43768731054a 0x2c7c68b8bee8673 0x6f40ec86871856)) (q (w 0xa944ab83391612 0x6f607486ed0e62 0x15ce5238afb1c9d 0x98a339c1dd1ab5) (w 0x23f40fe86731a2e 0x6f42b980e51bfa 0xa944ab83391612 0x6f607486ed0e62))) (q (q (w 0x6f44d689ef0901 0x744a086ba837b 0x1bb419c81bd0206 0x21a20dec0e90e62) (w 0x62c5cc8bf503fa 0x38ba19cc2a512ae 0x101c72a8397154a 0xa9465e828108b2)) (q (w 0x14e42718a8a8ae7 0x2c746af84568ce7 0x15cc0fe860e90d3 0xce400e8b95054a) (w 0x1bb439883bf0286 0x19cc1bd01d2 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053922586415644778),(13,10847144907794660253719),(14,1425561),(24,8043627195683594010770),(39,544755279586764162646475473044),(43,13825851535),(44,8707921672962785788108),(45,824229107063062575),(47,117660227911766),(49,139104396075184),(60,65289816399338940839149714),(67,9335137998015349399721),(69,9335169527061367193779),(89,1135039061318140001),(93,576514084724989977),(98,238055474978858),(99,7896026189055526617135),(101,1425454),(107,70374583099442),(109,119859250954395),(110,3383607),(113,563003283695091741),(116,76171292748756839694975170),(117,74962034432816043828830237),(118,41875144472763757057525538908229812372),(123,27716173846),(124,2941056),(128,70729244699792236700360768),(134,2170465435547780508135207559380998),(135,2028404386284037923462673126735878),(137,873790146729820294),(138,873792345753075846),(139,873796743799586950),(140,124804368777350),(141,14905419600110310195234),(142,873791246241448070),(143,873793445264703622),(150,107214464712872),(152,601709891897159250223108923542),(154,601697498894834647785387901062),(156,111829881506892948152139803),(158,626472622208523650349258932396),(159,126039482375448200147861563),(161,4929207435329440567276729204752540),(164,73753441154561926472589481),(170,819750800968704134),(171,1035927981531660455),(172,1035923583082487942),(173,1035927981128999046),(175,12618090910408166268950),(183,626472924476817994559859818664),(184,247615514018881117781284241414),(185,7017998479299053705295266750611462),(187,1896143544818540660),(188,12618090910408166268998),(189,10994736874783114616842),(200,837765199746654346),(201,1053937981860438154),(202,1053944578930204810),(203,1053944579064422538),(206,1022419930287661190),(214,139104395698349),(220,576517380843626538),(222,5030639291295021850191835728199862),(226,100067437764751),(240,1080977170467921944),(245,129206173704365),(247,1139543762806513837),(248,8892199938872944361518),(249,282270278373146871828672757766),(253,846779546430816403),(255,576511335945879578),(260,837769598330101906),(261,1089973376620331187),(262,4908922536848503224489126426689708),(263,1089973376486105234),(264,9187564032778806100141),(268,11585037196439035723823),(271,116560246309013),(308,16980476085),(310,1441288235905450090),(311,14351864157160289263626),(314,8855473083357954695207),(324,13208332681419566997542),(325,8855491110951476633678),(328,981902378725490711),(329,132506923311277),(331,123617277192009961460531234),(332,111829881547431942942285874),(344,871584749913088801013112774748),(349,3154460698),(355,76473450479738993235148974),(368,73450656238788712510881960),(373,1824012830304206914),(387,1468229558850871302),(390,1040455773166624934),(393,8523413693231168536710),(394,1035941177416278150),(395,3408000),(396,1035945575865442438),(399,70729761343769473828216890),(402,9298086840439994327101),(407,1099011914305560754),(409,12175328513094859710474),(411,972895731106496535),(412,5030639287365902242464101163253916),(413,3121280),(414,6752197464743073595478),(415,73449401725068867697614982),(416,1058470171944280203),(417,981897982156300426),(418,138554572914812),(419,1053962173263995018),(420,1053962173398212746),(421,8966086009753754329254),(425,63140926257732844179407102635525439554),(430,927841588998045774),(432,584376615431939790232647909516),(447,247615514129579597171806781446),(448,2332724718724998253253191903821830),(452,126039482375448200147902523),(453,64684505060910222651138134),(454,127008761110697),(455,846853145309220565352855535686),(457,73450656243290664481652930),(458,139104932995265),(460,981902380739747986),(461,1089988771796639890),(462,133055739748507),(463,517963990832963606),(465,1080962878159519856),(466,1139543212647915689),(469,2973983),(472,133605831123122),(477,5050921696969480116896857270435992),(480,981883686357368922),(487,188030850195478),(496,123314123386405015691821122),(506,819754099772031030),(507,856730678146122925657738149979),(508,8412692696941886718105),(510,9187505488733100589209),(511,517963990832963609),(513,136354006220952),(514,1094478076094660755),(517,7600869300870537158753),(521,576527280341049432),(526,106394622638973022024507484),(528,9335174031210683580598),(543,15052993577442286780445),(544,188572351553558),(545,83571474432055),(546,4243161012903638163478),(547,247617025508246573941046919196),(548,139104395731117),(549,9335079443522806939842),(552,1099011914909302966),(554,614090802156015483349516943512),(556,76472601740338977031028882),(557,576509136654090262),(567,1139543212648358057),(568,9003105606937009897652),(569,1139547611097522349),(571,70376865202264),(572,16242229475),(573,16242262243),(575,68723839295514),(576,100065759723616),(583,563006584780152879),(588,8043645193034236928064),(589,9298140900133431820346),(599,113255738163278),(600,8633945489401927565418),(602,2842650),(607,1121523315976298665),(608,5132056293793409743988146189066396),(612,1121530462063894697),(613,1117024664621465768),(614,9187577558973267247304),(615,76171477306278366437540040),(616,1117024664621220008),(618,1666430276136091730),(619,63145347830456800377835441619514777626),(620,9150666051479267909830),(623,9150512885652569923662),(626,9335169514413695025309),(631,131955221250102),(635,576519582752784426),(637,576527279267217433),(641,129207784546474),(648,4722884455657577725994),(649,896344759624742151614636867626),(650,1135039063399170220),(652,1026919682966642856),(659,1121528814205739184),(665,109411771653779054783848495),(678,8966176071850697089197),(680,856725236946691794672770834514),(683,36272091640008665385680948),(684,307044495029306091031446962228),(685,139102986346675),(691,869297544366366874),(696,9150688575525389566132),(698,9298280542513911234761),(699,1135043461982617780),(712,871585959134056320821640306779),(725,869298644482007192),(726,3539072),(730,4868357726706999575875812680392733),(737,14351864145614343323654),(738,3547162),(739,563003285842878489),(740,76472970675220451356410024),(741,15089733908562725388294),(742,1116976276981891161),(743,21139677226),(744,871585959134110393705593569377),(745,138552290582606),(746,19260629030),(747,3547451),(748,10589007627788848300124),(750,3318037),(751,3449113),(752,3547417),(753,9335151499467107565724),(754,3121473),(757,9335110965419515945117),(758,1048602),(759,2351232),(760,9335146982121907085472),(761,3187015),(762,846779546028261515),(764,2711851),(765,1364693503376883777),(767,2029367053930761338902),(768,3154427926),(769,8892353066758370107560),(770,3547439),(771,4746623651378014314599671686455355),(772,1049464069583937707),(773,38690090862208706373009430),(774,4243233078742134218799),(777,3547447),(778,1040455773166362759),(779,136352328163480),(780,73450656103665879947215002),(782,129207784136843),(783,80273610948709),(787,76171182131347188388020378),(788,235304078811196),(789,3547457),(790,1085496717980688557),(791,1094503917571096749),(792,9298276025712023183453),(793,9298276039463033012434),(794,1135024762164027481),(795,1035908187906162790),(796,2596457949340253374254621141884954),(797,1139535513248047272),(798,1103511113872875695),(799,70374046384198),(800,3514703),(801,3187027),(802,102260353384506),(803,70374851567638),(804,3383639),(805,316947410253454002462005059606),(806,42041764574133293921150175010570649756),(808,136905372827879),(809,138555110105300),(810,72543150100197622191685710),(811,3514715),(813,1135039063197065312),(814,1080944184179867760),(818,3514721),(819,702641815480746012),(821,1116972981198831736),(822,6973711533059362496566),(823,136347495702618),(824,3948017612972643278870),(825,626471110792936145695645524139),(826,1139547611231781084),(827,576493741612089370),(828,810742502201671758),(829,3383659),(830,3416427),(831,72846340898429289400500397),(834,127008761258150),(835,15705358563),(837,157244794028188),(838,102266796662930),(840,3383667),(841,3416435),(842,3449203),(845,1139544312226742453),(846,7084234324780115484736),(847,9334899248403843915864),(849,76473450295073266436792473),(850,1288168046524317820),(851,136355885326525),(853,175930249584699),(855,576529479565672540),(856,8633913992245169733770),(857,1135037413930401964),(858,8523413676186859257991),(859,13208413754460270772294),(860,134698765328472),(861,1139516821147582617),(862,3473536),(863,3514711),(864,68725987041368),(867,684627416971264024),(868,38690238422652148918001724),(879,810742502202212376),(886,8966113035201688486074),(887,576493741612023834),(891,9003105606939157643476),(896,8855401009271242760281),(903,819746951604134034),(904,1026919683100868776),(906,9298275989428407902297),(908,837749804301860922),(910,864771402066083904),(911,1288079527045980185),(913,601708682491751311825274593437),(914,1135026965348057115),(915,963869287847886934),(916,66498041301226114029617291),(917,981864992377716826),(919,80273610948704),(920,16644686016),(922,4722848418613416312911),(924,132505983885488),(926,3691397145),(928,1085497260689260609),(930,1053937981860438171),(931,1135006073687965820),(932,9335151511563211866289),(933,8412557569709195894923),(935,113261912268854),(936,16107618358),(937,131953609941046),(939,58639839069354977142194310),(940,131953609793590),(941,1022435325195247754),(942,1080963972637253686),(943,1058448728716075162),(944,9298212957725321977899),(945,1094496219781619895),(946,4464548965583463874585),(947,21542330410),(948,15089733922307694616582),(958,9150666051479402201283),(966,73446966471072129072193565),(969,963872582959571002),(973,117659959230487),(1002,9335151511563211907253),(1003,981878737481195666),(1029,1053959970750283865),(1036,601709588411321238805166506118),(1059,9298122867041077305433),(1066,32438747480093),(1075,1117005965339533409),(1076,626471110792931657491261612188),(1077,3383583),(1078,2629919),(1079,4722659249834464329753),(1080,8707854107422429126827),(1081,1117019159009239136),(1082,851278747542053002),(1083,157788509052988),(1084,5132019140479514595132232758034582),(1085,157236270161942),(1086,10552654622728702066710),(1087,29059186753),(1088,1026919682631073959),(1089,1094478076094881819),(1090,3449209),(1091,12655605966224877092929),(1092,1445725857251229800),(1093,576527280542384193),(1094,102261024579611),(1095,1094503917638443206),(1097,4722911482202741768280),(1098,972895727079022663),(1099,2892063),(1100,3383424),(1101,38690090808156164995727385),(1102,70376865300568),(1103,2891904),(1104,3481959),(1105,4722884455657577693222),(1106,102816485294234),(1107,8966158069546815512711),(1108,1855553423341944936),(1109,133605831155925),(1110,15839617219),(1111,74962256293719262832951494),(1112,3547423),(1113,1058448728514674830),(1114,1360143716006092842),(1115,15503999145),(1116,1288161447038353520),(1117,16644964472),(1118,131956025860186),(1119,1094478076094898346),(1120,8855419025868775497821),(1121,1080983767806124125),(1122,3506304),(1123,25841342136342),(1124,1288079527045980215),(1125,19193880635),(1126,73449401725068868234485894),(1127,8965991420966902775942),(1128,1441222257891876923),(1129,1693419988130209817),(1130,1080977172749623354),(1131,1657391190910009385),(1132,1085497268139057325),(1133,574470071142725062103885766746),(1134,1062978716488294539),(1135,1139543211641249949),(1136,19193585689),(1137,869297543963680892),(1138,139104596893867),(1139,4722659249834732961818),(1140,4612122903329330577450),(1141,725165861937872960),(1142,13825998926),(1143,1044962122311065775),(1144,1139547611231568050),(1145,1139543212648317130),(1146,1139544861915488429),(1147,851266649557827642),(1148,1048641),(1149,963850593868234838),(1150,1139516821147566234),(1151,3481935),(1152,3449143),(1153,209465555558460),(1154,707150362641645626),(1155,3383643),(1156,74960522079073560222245021),(1157,3416379),(1158,1288129555496386647),(1159,105565599572026),(1160,9298140900131284541487),(1161,16913006721),(1162,309519165923766794971609792538),(1163,1134987379708313724),(1164,981886983817895994),(1165,3440768),(1166,1139531664957218976),(1167,1040432131049119914),(1168,3481903),(1169,576496490458243110),(1170,601709891823448838970495361158),(1171,576496490122625049),(1172,576511335945879611),(1173,1292563332980850710),(1174,30239120113686),(1175,16980418780),(1176,3449175),(1177,869295341987176495),(1178,436896997308579865),(1179,12885827648),(1180,819735405792378934),(1181,7158178969948368552070),(1182,132506654875817),(1183,623996742166801316661771559085),(1184,869290946961080477),(1185,1139516820342284448),(1186,1040432131183337622),(1187,1966286),(1188,1117010367546597430),(1189,3416445),(1190,3514655),(1191,64684652643872754857623598),(1192,1058449279075868826),(1193,1747451636638908482),(1194,1080962878159519841),(1195,16980418748),(1196,8389140509),(1197,133606032556210),(1198,1139516821147631770),(1199,846779546229497995),(1200,103366643826827),(1201,1085463729074946190),(1202,8670811988390934077609),(1203,1062978718233223343),(1204,576493191252230170),(1205,1139547611231699122),(1206,1094504467595583658),(1207,3416411),(1208,1094503917571162290),(1209,16913399937),(1210,29058351126),(1211,1139547611231748312),(1212,2744607),(1213,9187528005075795230806),(1214,569517707998579937309007175827),(1215,981886977240703003),(1216,16644571265),(1217,1085494517078286505),(1218,136351656714294),(1219,1139543209829310624),(1220,48384350666774),(1221,69520872489724782211874950),(1222,1044962120432017583),(1223,1040432130981970062),(1224,8486484121853924925523),(1225,1134992872366907451),(1226,8590467132),(1227,8590680123),(1228,9298212941231439749181),(1229,15503745190),(1230,1089954680828477532),(1231,1053905541636317280),(1232,119857237196827),(1233,136354877939814),(1234,16309330130),(1235,932347939015483531),(1236,132502963691687),(1237,1048598),(1238,16644964481),(1239,132505715417264),(1240,1089970077414260850),(1241,981904030141407378),(1242,138553096110173),(1243,129206173802669),(1244,16174678121),(1245,136351657074840),(1246,16174678185),(1247,105564995961004),(1248,563013731270271036),(1249,981886983817609243),(1250,1058467422225785007),(1251,4722929496602325114972),(1252,12550840474),(1253,136355549544560),(1254,247725470450532390),(1255,1040455771018895529),(1257,563013731606028348),(1258,9335174031210683621558),(1259,19193847833),(1260,68915893003518413156712602),(1261,211692274780946454),(1262,576496490458243114),(1264,13651153631026661179442),(1265,1288079527045947421),(1266,3947873480190435123238),(1267,7896044216647773003834),(1268,71032435610616092207415434),(1269,16106913871),(1270,129207784038539),(1271,16107815009),(1272,8486322025257252274310),(1273,1139543212648317098),(1274,9335043363591919697985),(1275,133605830926517),(1276,13651108582383788974135),(1277,1139547611231649980),(1278,139102986403957),(1279,113261040427105),(1280,3481963),(1281,139104060407989),(1282,103915594293390),(1283,626471110534501579180253347979),(1284,1139544860908855477),(1285,7342811698354348181614135569932316),(1286,120408737849398),(1287,626472622171585122908642017474),(1288,846779546028187787),(1289,139102985756733),(1290,8412584591307564245134),(1291,132506990731465),(1293,128656685744225),(1294,133605831188693),(1295,9298248997517256466510),(1296,614090803520885369427733774424),(1297,1139544860908855483),(1299,131954280882240),(1300,3449191),(1301,73450729886136376067539078),(1304,9003074078441485598784),(1305,136353267327054),(1306,7084396498901283635258),(1307,13872528070710125060121),(1308,1914089222441615402),(1309,5838921778),(1310,19260629034),(1311,138554573168781),(1312,106115020226720),(1314,1135039612953886924),(1315,74960522106096258303393944),(1316,9298280542513307254996),(1317,131956025802831),(1318,1094477526070509718),(1319,1094477526070542490),(1320,869297544030929050),(1321,76473450479740094625972418),(1322,794689),(1323,2973824),(1324,136905573990569),(1325,70372435574806),(1326,9335151511563212128460),(1328,139104328958133),(1329,157236001456153),(1330,1094498968359362743),(1331,2842911),(1332,15090724729621026455562),(1333,68727597850712),(1334,70375254491224),(1335,5111761502069282085085689812615227),(1337,563003285842837578),(1338,1099011915513651410),(1339,1292566082363932698),(1340,2547734),(1341,3691397142),(1342,12765628837499559862301),(1343,175930249584669),(1344,12765709907790410670109),(1345,1139544860908757149),(1346,1085497268072095913),(1347,109412398870107956041179215),(1348,136905372786864),(1349,1139544861982597307),(1350,12765628834750780792861),(1351,48384350666777),(1352,134702725243050),(1353,238052656554043),(1354,38689205310399632647012378),(1355,41376907115493029329946129243985944636),(1356,66497856896844568011686036),(1357,1099011914909311159),(1358,1044962122311000233),(1360,1099011914909278375),(1361,1094478076094881962),(1362,103366643605651),(1364,47832447205402),(1365,108203104088588605979025455),(1366,8670987648019868237962),(1367,157236001693722),(1369,1049465169229701263),(1370,9335169496821240537242),(1371,15090724729621026455581),(1372,8590647321),(1373,111829881506892948957519927),(1374,8590147606),(1375,9335169527061702738093),(1376,396364600662482970),(1377,76171292834334579537576138),(1378,8458366497383761163934009743867930),(1379,136904701657257),(1380,563016480385097815),(1381,1837523629186318402),(1383,70126220951341723301773506),(1384,1040455772629557383),(1385,1121530463808970968),(1386,1558296054712582203),(1387,16175169641),(1389,1121529913046163637),(1390,5030639290387257434695406313472150),(1391,1288079527045734425),(1393,106114684551229),(1394,139104597278893),(1395,14020088509750865256508),(1396,1040428282691272873),(1397,1067478468093370536),(1398,8590680093),(1399,103366643761299),(1400,7158129430352400441490),(1401,66526292623385),(1402,21475827777),(1403,1080992561818869856),(1404,19193618461),(1405,1085473625619144864),(1406,5132066196407620016681475903127746),(1407,626472924218563573681246240962),(1408,1085496718383251629),(1410,29058523178),(1411,66498447071048940483936394),(1412,9335079443521531822237),(1413,5608328165147517059159),(1414,986394433817034909),(1415,1139543212715376813),(1416,68915671624575129729958038),(1417,1085494518957662409),(1418,1121523315976626377),(1420,19193880605),(1421,134156727894211),(1422,1139544311555875029),(1423,1139544311555645621),(1424,19193847863),(1425,8929066404872709161106),(1427,170436315242518),(1429,1058449279075721355),(1431,1558304301049856011),(1432,8389140539),(1434,70729097265498520244568235),(1435,76171182131326297667141807),(1437,869295344940548192),(1438,8560329705972183711912),(1439,8929061901822569136274),(1440,9150454359204419666040),(1442,869295341517414447),(1443,9187505488733838868674),(1445,9335169527061300076717),(1446,1139547609687875765),(1447,15571148995),(1448,8929070911221921120426),(1449,576524531696156754),(1450,16175136937),(1451,132506990420143),(1452,842273746773524627),(1453,1116991675178483841),(1454,76171182140359338062487722),(1455,8486484144393913065499),(1456,1896072624640639014),(1457,136905372827817),(1458,130304678666394),(1459,132506990272685),(1462,157233853972505),(1463,1094478076094898330),(1464,1121529911972421813),(1465,74962256181087484129321052),(1466,74962256293718160435437736),(1467,131955221282874),(1468,1139544862318100653),(1470,9150670534185087017089),(1471,119305401016411),(1472,9298023808193931911324),(1473,8855491099955487432747),(1474,2343067),(1475,8670987639222433071242),(1476,58639839069350577686372486),(1477,8966135548799832473746),(1478,13825351776),(1479,16107815008),(1481,103375185313602399407587406),(1482,121510666248348),(1483,932341891634348167),(1484,1139516821147631786),(1485,131953476337832),(1486,1139544860841705629),(1487,1116978479696125980),(1488,517250467903357363642553964616033355006018),(1489,4237315833064303522961313530593001906169913410),(1490,1121529913046376658),(1491,1121529913046393045),(1492,8929066404873044705419),(1493,851282596369686674),(1494,8633913992795529773222),(1495,1094477525197996179),(1497,8523413684433464967302),(1498,1053944573828915243),(1499,69823804979450584575099014),(1500,1040450824424702118),(1501,1040445325188653191),(1502,111829918476942290041921591),(1503,108202698242201286385262615),(1504,9298212975316300472413),(1505,564559297937638673671957897362),(1506,127008760782983),(1507,1139547611231699154),(1508,1099011915446534322),(1509,1035927976296177703),(1510,1098993769745629280),(1511,1121528813870399654),(1512,113813010628679),(1513,139101979648157),(1514,68915892985504014513070252),(1515,13651113095330943262770),(1516,9335174031210079281335),(1517,136905372827849),(1519,113262583488576),(1520,16107815024),(1521,8590385177),(1522,70375656841263),(1523,1540279456911474743),(1524,21475762241),(1525,927843788289327131),(1526,837768498281513018),(1527,8412526042313250930856),(1528,131956764057679),(1529,113262180704314),(1530,7158183480145401471146),(1531,7158183480145401471149),(1532,8707921672960839467182),(1533,9335169527061367193780),(1534,864790096045736000),(1536,824256600088977543),(1537,1117010367815032890),(1538,12885549120),(1539,8043645166094993940544),(1540,1085464278965002382),(1541,113262583357504),(1542,13825998912),(1543,102816283992218),(1544,136352328212647),(1545,1094503917638443174),(1546,12550840490),(1547,1099011912359174291),(1548,11745444009),(1549,76473487157030168680571050),(1550,995413179554291858),(1551,76473708765660331235451051),(1553,6862977020473640075402),(1554,16108003425),(1555,138552290541665),(1556,133054732320865),(1557,139104395583661),(1558,1139539913509134509),(1559,1139539913509036205),(1560,12482895930),(1561,842269349196808334),(1562,4722884429816101527578),(1563,1080992560543703119),(1564,927827292729384988),(1565,1080983763846643791),(1566,16644964374),(1567,116006597615641),(1568,9150566928850178768986),(1569,139103590629532),(1570,100617462005910),(1572,1026919682631098536),(1574,1597519),(1575,968374537145409671),(1576,98967590600800),(1577,16107814991),(1578,9297978721614351261750),(1579,4746653355894328173782950527434919),(1580,119860592648282),(1581,8412557569709665771688),(1582,1085468127255666827),(1583,136355548954721),(1584,136353267253345),(1585,1139547611231781052),(1586,7600878270131204579382),(1587,8486321992267675230262),(1588,10201473048),(1589,9335151511563211866284),(1590,626471413208682846405227020459),(1591,9335133471323024957615),(1592,113259899002904),(1593,13825671192),(1594,71032730812578761746538634),(1595,1058470170803527855),(1597,131956026753114),(1598,9335133493863080435884),(1599,932341341542989959),(1600,1040455770549117063),(1601,96768768532615),(1602,1085496717980590253),(1603,130303873360038),(1604,37480390175752495265579036),(1605,128655344132265),(1606,1121528814205984944),(1607,8633918499143869104299),(1608,53332488683585),(1609,136905372336297),(1610,1139544862318485692),(1611,73753441096000287909757084),(1613,138553162956897),(1615,72846525446946367144100034),(1617,16913465473),(1618,9150404799260976144438),(1619,74959009283906837427200087),(1620,132503836164269),(1621,117657945710681),(1622,136353804386393),(1624,134704335896755),(1625,16644685944),(1626,851250702679662630),(1627,96768768655499),(1629,128104850071694),(1631,76473598022154291630325941),(1632,119311374590104),(1633,9150638998538911440939),(1634,9298276039463032750258),(1635,73146875099735434166681735),(1636,563013731270271005),(1637,13208386729564038815782),(1638,963872585039691799),(1639,581900129672843494267743715462),(1640,8744810635517526139046),(1641,68915892985501815422681256),(1643,4929100957977402469016370397888576),(1644,1058471821144867020),(1646,129207985979598),(1647,869295345074798638),(1648,16175112368),(1649,8892384588107202551974),(1650,7158129430351393734795),(1651,9150666051479267508390),(1652,13825351758),(1653,8707921672960638042284),(1655,9298240006267967209642),(1656,7969858216743157285012),(1657,4624869764775942602002249773301894),(1659,1116991675178483832),(1660,103372086783084842814472214),(1661,9298249001915302977622),(1662,13355924648408021327914),(1663,9150670528137773056152),(1664,139104395591853),(1665,981870491076845706),(1666,121506840666264),(1667,68915893012529460567990440),(1668,132502896615595),(1669,86447494243346115463979099),(1671,66497856779740532003995788),(1672,9298276039463032807607),(1673,1085468127255675049),(1674,13651113095330339184727),(1675,132504641470633),(1676,133605830647955),(1677,1139541010403442861),(1678,76171477310752275358351477),(1679,846779546565165223),(1680,564562924715097516459835867270),(1681,124806650757288),(1682,8412557571359201657000),(1684,9298249016208954138736),(1685,9150566931049000927325),(1686,481935743771074586),(1687,13872528070710125273191),(1688,8670843516337842946223),(1689,70729798237268071574225031),(1690,70729798237272470224715911),(1691,8412557569709665730702),(1692,842270998598467723),(1693,842270998598623371),(1694,824254950485901447),(1695,851276548451647627),(1696,1094498968694833299),(1697,9298240006267967250602),(1698,601692661014597148005957599258),(1699,1094498968694874259),(1700,1396179110363324438),(1701,1022419931495760042),(1703,136904432951468),(1704,136904432869548),(1705,1139513522210095258),(1706,1053941280395296874),(1707,846779546028318867),(1708,76473745663672971553325268),(1710,76171477315282263801692328),(1712,927840490828922958),(1713,9187564043226314096814),(1714,119857236893723),(1715,157244793782331),(1716,69520134529876093897367686),(1717,1974501),(1718,70730203930466475263279151),(1719,981897975645864011),(1720,1080980472493310064),(1722,1035926881885814886),(1723,133603750527158),(1724,56628540203030),(1725,9150620988537844391975),(1726,76473450479738995181469900),(1727,136354072633434),(1728,76168082596369125777752090),(1729,563012083009732650),(1730,170430141227046),(1731,1288061932712206361),(1732,8966176069101918019757),(1733,626472622245417136849222557849),(1734,1058458625931436205),(1735,856730678146176996341057290266),(1736,134703060787329),(1737,238050106335258),(1739,120402966142999),(1741,16711983320),(1742,68915671611059932532801622),(1743,837769598330101899),(1744,6936818045462236225706),(1745,138555110088899),(1746,1121509568456892494),(1747,1099011913835569335),(1748,1067480117562171565),(1749,792729753027199111),(1750,29058883643),(1751,14362222678),(1753,9335016375533689962582),(1754,4722929496601989226556),(1755,1914089222441812010),(1756,932341891634380939),(1757,8523413693231168536719),(1758,70729761343779924155121798),(1759,1558296054712647739),(1760,414381199000559638),(1761,8892294512816187367510),(1762,132506923163821),(1763,576510784445055035),(1764,8966135553199758000274),(1765,1121528813870096557),(1766,16643784769),(1767,117656402239574),(1768,1693419988130340967),(1769,7896075757243361075286),(1770,132506654941360),(1771,1139547061408858300),(1772,8389402646),(1773,8523413689380864647334),(1774,14362869846),(1775,105559626563648),(1776,1139543211708489904),(1777,8892366571509669748870),(1778,991297),(1779,481935743771074589),(1780,9150548914451669524596),(1781,6510092348),(1784,126457662455905),(1785,23690174493),(1786,576510784042360857),(1787,136905372475561),(1788,102262165332026),(1789,133055604736097),(1790,995398333932773533),(1793,9187573055923462799541),(1794,76472970648195005167239307),(1795,70126220951324129169359015),(1796,247613398103490329210603626506),(1797,8412557571358731739286),(1798,139104060137653),(1799,113261778665640),(1800,8965680623108684783675),(1801,9335115471218233794738),(1803,129756197945441),(1805,1139543211641364653),(1806,842259452384034912),(1807,8634004020802041372698),(1808,1085496717645291693),(1810,12012937241),(1811,134702188167317),(1812,9298239962829606625341),(1813,981870491076804751),(1815,569517707998579937309006938246),(1818,616567893005273939377871536278),(1819,1932094823784398907),(1821,68916815340722098231640220),(1822,4722803382617142648891),(1823,157244793290811),(1825,4722803382617142648861),(1827,133606166798551),(1828,1058470169930997930),(1829,1085497268139008167),(1831,73450877464594764864536748),(1833,576514084724908058),(1834,119857237680263),(1836,6899861494274374975636),(1837,175929444278332),(1838,1103507265045233832),(1839,119859250946183),(1840,837769592356388891),(1841,131954281291873),(1842,136904835711177),(1843,9150639005139001606187),(1845,132506654736553),(1847,9335147005211651268781),(1848,9335174031210683146397),(1849,1396214294466838550),(1850,93698687838172068329078806),(1851,19260776508),(1853,990912328102002771)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082629 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fd40fe81d50e21 0xa944ab818b1732 0x2c7c27182688ae7 0x2e646fe8a470c1f) (w 0x5940164891854a 0x14fc1e883d90642 0x15c33980590b36 0x291c18580e511fa)) (q (w 0x22440fe88cf0e22 0x2cac4ab8b0908a6 0xce42f58573054a 0x3a43768731037a) (w 0xce42f58573003a 0x1cc437680e9037a 0xce61da83ba837b 0xeee3f78e630ca9))) (q (q (w 0x1a1c4b58b630e21 0x314c1dd45738ca2 0xeee2ae8a5907be 0xeea0b7cd2302dd) (w 0xaa41568d9d0ae6 0xefc19c85e30b42 0xce6621855d085e 0x5f463181ab17e9)) (q (w 0x7452c8e3b055a 0x310c19c83fb04aa 0x3a40de855d0dda 0x29641e888f08673) (w 0xd542768d9d04f2 0x115c2d082a9055a 0xeee2ae83bf0bc6 0x133471d82ad16f1)))) (q (q (q (w 0xebc1da8b7114b2 0x10842428b950776 0x157437683390286 0x2720a1c0e9037a) (w 0x13341d78e351caa 0x23f45778b950bc6 0x2964129825b15d6 0x2a2c4ab835b168e)) (q (w 0x1bb40a18395054a 0x50e07481bd0aba 0x114c5a38e650b15 0xabc4ab8b090aba) (w 0x3a437681bd0286 0x2dbc3eb88be8287 0x6f66a38a9b0d4e 0xce65b78043117d))) (q (q (w 0xeee0e982691b39 0xeec00e8e0d04c9 0x1ce4507851f0976 0xeee1ad8763077e) (w 0x29341ed875b115d 0x5222b9c14f140e 0x80c4b08e050b3e 0x2b7404c80d88293)) (q (w 0x15cc70681491032 0x2e5462188a71b16 0x5263b1845706b6 0xeec0a486870379) (w 0x3a46218b9508ae 0x5260a186ed0ec6 0x313c0c9801d0c2d 0xabc46688bf0672))))) (q (q (q (q (w 0x3a437682030292 0x51c51541498286 0x63c6ce875b149a 0xd544e284ed1c1a) (w 0x21a4326845706b6 0x39bc3b183bf1886 0x9920dec0e90286 0x293409881470c1e)) (q (w 0x336446688bf0136 0x1bb40de8453055e 0x4c60a180e90292 0xf720a3c5b90f2d) (w 0x1a1c2508149880e 0x2646a38b59048e 0x178c5ca84590982 0xd6e15287630406))) (q (q (w 0x4c41ad8dfd0be1 0x50c376820301d2 0x8fc04d887886b7 0x62c0de8723119a) (w 0xa945cc835b0a9a 0x3a409886ed0406 0xab46a8409b8286 0x2f6445381190672)) (q (w 0x4c62ae8da7072e 0x4c43438e6f1aa1 0x50c04d86ed17b2 0x31343e3409b81d2) (w 0x287c3fe409b8136 0x313c04c811481d3 0x7944734131847a 0x2c420a1c14f047a)))) (q (q (q (w 0x8469e41bd982a 0xd6e69f85f48673 0x16cc42d839510c5 0x25d432c43bb8b7a) (w 0x115e1748b1a880f 0x19d42ae850905fe 0x15c0164459925e 0x153645880fe8983)) (q (w 0x8422b9c1370bfd 0x28ec3b9459b83b6 0x28ec3bf459f8fd6 0x28ec36545a19012) (w 0xc7e18f87948bc7 0x26222f5c02302b5 0x25bc20a45f18606 0x94c5f7460f8bce))) (q (q (w 0x8c6f1464d84b2 0x72a32ac1c90396 0x2022339c1c91566 0x2d42353c7751af2) (w 0x316a376c2a504a6 0x964376825312ae 0x16d440f4723854a 0x1cc6113825e8b6b)) (q (w 0x3f239cc07b01fd 0xdec418475b90da 0x1f5e2a686688ec7 0x3fa3f5c46112f9) (w 0x2c04f4819947a 0x6ac54448698006 0x2c672486d8ca2 0x2246143899490f3)))))) (q (q (q (q (q (w 0x36122ddc5bb13e9 0xeec43048cd9202 0x53445943bb8b72 0x23f61138d3691cf) (w 0x28124bac15f0f61 0x14408b497d80aa 0x53c255498998fe 0x274602d87b2938b)) (q (w 0x118a0ffc38503fd 0x54c35a49df81a6 0x1ad60dd80ca82a7 0x1ecc73185870a3d) (w 0x27d64c089130b4a 0x6b4262822317f9 0x1ecc73189f50a3e 0x2f324fac9131302))) (q (q (w 0x3142503c37d070a 0x244c2d281ad0446 0x16fc417851f098a 0x283e4c089f50b82) (w 0x28662308de70fdd 0x14bc34c88b115bd 0x205450c8803070a 0x10bc22586db08da)) (q (w 0x16a400e86ff105a 0x69c0e98bd30a06 0xbfc23c8831033e 0x15ac2b4855d18a2) (w 0x20ac2628a0f0a92 0x148c328851f17b6 0x1f4c41489131302 0x27d42e085bf105e)))) (q (q (q (w 0x27d62628b548ad3 0x283e12e825518a1 0x26845468a6716d9 0x2c2421788150dfe) (w 0x130c2d387790896 0x1f4c2c582230486 0x7b405a8aa89433 0x150c4878831143f)) (q (w 0x107c20d86ff0502 0x90c2d38779089e 0x260448982230436 0x2d1c40184631b22) (w 0x20b43e98d911432 0x283c36d84fd06c6 0x16fc417850b0a12 0x260448985690912))) (q (q (w 0x27d4628490f8f66 0x16fc417850b121e 0x260448985690f66 0x2c43078a62921f) (w 0x10bc6e087971aa6 0x88c10d85a7140e 0x20c4fa8c511b22 0x118422f8803102a)) (q (w 0x283c36d890f0fde 0x1ecc2df882f0a16 0x16fe2b489131302 0x1054194833106fd) (w 0x179c00f896f082e 0x204531892d126a 0x2c40618a34803f 0x1eec38d87b5003e))))) (q (q (q (q (w 0x244c2b48e6309fa 0x1efa00fc5bf0b82 0xa042a1878b143e 0x113c20f841b0dea) (w 0x16fc2e0801f0f62 0x7e48985a7085e 0xebc72a8d031c5d 0xbfc5848d5312c2)) (q (w 0x162c33884c30f16 0x2d1c3d887ad15a6 0x7c3d7845d08c2 0x1eac28484890102) (w 0x15a473184fd0f76 0x1db412a86cf0436 0x16fc2e089810486 0x244c11185a7085e))) (q (q (w 0x27d45fe401f9b22 0x398c2e0850b003e 0x260448985690b7e 0xdfe2378478803f) (w 0x15ac261c2230b4d 0x16fe0b688188ad3 0x170628f81690a45 0x2a3a307ca670831)) (q (w 0x1c679490f8602 0x6044b14913801a 0x6b438849359226 0x97412a8c489303) (w 0x283e60a8b50940f 0x78a50cc1ed1475 0x12dc5a74a258246 0x1f7645687dc9457)))) (q (q (q (w 0xd92516cb4f159d 0x20419580ff12f2 0x28be0f6873c92f3 0x183e061860f1195) (w 0x15ac51ac8f917f9 0x147c2c5850b13ea 0x7c51a4a3d803e 0x2de251aca3d098a)) (q (w 0x28f451a81ad0b0e 0x11843cd89aa946b 0x28d41218255003e 0x28f600f89aa946b) (w 0x1de436d89a110dd 0x2fda437c01f0f66 0x6842d44a4383a6 0x297e28589f31c42))) (q (q (w 0x246a533ca3511d9 0x2a362988a718d2a 0x2d4254fc01f11f1 0x6046244aa789c6) (w 0xfa404183ca9563 0x1fb449487909567 0x1e3621d878c9253 0x5ea566c2af04fd)) (q (w 0xd41a783330bf2 0x9cc6df84190336 0x1a5c2eb865704ee 0xd606185350d32) (w 0x2b120bdc5b10ffd 0x28540e6419b8876 0xcce19d859484ef 0x6da19dc01f1189))))))) (q (q (q (q (q (q (w 0x2c42f641b78bf6 0x17e60c08e488baf 0xc5c03f896f02e5 0x5ce21d80b7157a) (w 0xb3a2fdc01f1329 0x1c9a34cc2c5003e 0x724574849d1602 0x341a50ac18b1b86)) (q (w 0x28e435e4ac584ae 0x2b3e21a84689473 0xc7a1c5c2ab0715 0x370c5444ad99232) (w 0xa840e88bf495bb 0xeac5434adf82fa 0xa7c15087268757 0x26ce21489b295c3))) (q (q (w 0x290a398c7310b15 0x16c41994aef9b96 0x1d9c5f44b0189ea 0x1c421483988ecf) (w 0x27dc14085470762 0x6ac59b49f783fa 0x722581c1af185a 0x283a2f5c1cb0bd6)) (q (w 0x318c5074b11983e 0x374a58bc19f0356 0x54463f4b1b84a2 0x49c2b58c6a964b) (w 0xaa454885a49653 0x11b452b84da9523 0x32ac4dc847694af 0x1ebc0ec87cb0d46)))) (q (q (q (w 0x17c6d7880d1bca 0x2cae2dc88028d47 0xb3c3d746a38d46 0x3772596c8990c42) (w 0x20446d7880d072a 0x249c3d746a38d46 0x249e0978253003e 0x1b5a56ecadd1021)) (q (w 0x129456e8255124e 0x20343ba8811096e 0x37943d749279b5e 0x36bc40681d915bb) (w 0x2ce644587ae9667 0x16bc3d7888914fd 0x22a644c88a89113 0x2ccc53fc525095a))) (q (q (w 0x203449385af19f6 0x249e35188131b5e 0x76440985af14fd 0x2cce0ec865494ff) (w 0x2b746d78a7f1019 0x5f43264a7f8d46 0x2ccc0ec88071687 0x29fc4088ddd1667)) (q (w 0x249c6d7880d00be 0x2034599805e94ff 0x152c4088ddd1b5e 0x1a8c409892714fe) (w 0x305450a46a3901e 0x62c6d7880d08f2 0x1a8e02f86a308f6 0x2a4460d846f0e4d))))) (q (q (q (q (w 0x11ec27e805f08f2 0x222a237cdaf101a 0x147c408888b895a 0x222e445851e924f) (w 0x7c393856b124d 0x13f42d285490f5e 0x11ea493cdaf101a 0xaa4493437f86fe)) (q (w 0x20341bf805f0e4e 0x17c23781851b5e 0xa946eb437f88f6 0x17c27e837f072a) (w 0xdfe6d7880d08f6 0x33ec2d7801d1bd1 0x203435186511022 0xdfc40984791b5e))) (q (q (w 0x11ec2718a0e88df 0xcca237c46f00be 0x13cc4088cfb0b5e 0xa1c5708a8504b2) (w 0x36bc406805f08de 0xcce1bf881308f2 0x11be4098cfb1b69 0x20041d680d10859)) (q (w 0x9744d784350802 0x1524569880302ce 0x240c2cc8595085e 0x1c9c161846f1022) (w 0x11ec27984e10a02 0x1ebc00f881308f2 0x372c4df40d1850e 0x222a237c811191a)))) (q (q (q (w 0x11e4068846f19f6 0x222a068c7af003e 0x7c23d8cfb154e 0xdfc19980d10f5e) (w 0x17c6d7880d0d46 0x13865a8805e88df 0x61427189bf1919 0xccc068847b09c2)) (q (w 0x11bc408805f0d46 0x36bc406847906fe 0x36bc544880c81a3 0x49c09181df08f2) (w 0x11be19986a301a2 0x2bd429281770c49 0x77c237881119f6 0xdfc6d7880d0d46))) (q (q (w 0x48c19987af003e 0x2ce2068c0d1024e 0x323c131417799f6 0x149435d8a0f02d6) (w 0x77e15281ef072a 0x2cf4353801d0f35 0x77406886a30eaa 0x2cb46d7880d0a4a)) (q (w 0xcce5f2880881a3 0x152467d8db30b49 0x33ec454437f9116 0x34425b8811095a) (w 0x77a237cdaf101a 0x17c291846f09fa 0x77e3518daf101a 0x2042237c56f1515)))))) (q (q (q (q (q (w 0x11bc67d84e19152 0x77c0ed851d0e4e 0x12ec256805f165a 0x203406884b71022) (w 0x2a2c67d446f9b5e 0x77c28e84e10a92 0x12dc40884ad00be 0x77e6d7880d01a2)) (q (w 0x1ebc1bf850902ed 0x204423782ff03be 0x17c25d84b9096e 0x36bc40688070f96) (w 0x1d52068c0d1095a 0x1a8c0688809018e 0x272427e874481a3 0x20420bbc269182a))) (q (q (w 0x373c40983951656 0x34400f8daf101a 0x1c9c0ee89bc81a3 0x20320efcdaf101a) (w 0x30721bfcdaf0892 0x354c5118543182e 0xdfc0ef81fd0aca 0x77e02f80d1054a)) (q (w 0x7f430c8c1d0a85 0x28e21bfcc170246 0x77c6ee446f8656 0x108c038839883bf) (w 0x373c4ca4423875e 0xa1c3d781df1026 0x2b8425d833289c3 0x204c6e7877509c2)))) (q (q (q (w 0x17c6d7880d03be 0x62c13c8bc88667 0x253c57084bb0ce6 0x36bc40680d104ce) (w 0x138402f83330196 0xe2c44486fa8adf 0x25ec25d881115c2 0x36bc406805f1012)) (q (w 0x152425681df1026 0x1314662438b8ade 0x62c13c87270d0e 0x32c6e1867302fa) (w 0x20340ef80d10666 0x15bc114805f1b5e 0x72114c38b091a 0x20343e58b1b1486))) (q (q (w 0xcce02f82291b5e 0x17a44428cad0b05 0x98c4e480b101f6 0x204c6e783330f36) (w 0x2044256805f03be 0xe2e56e88108667 0x1252199c16b0666 0x373c06340f981f2)) (q (w 0x36bc4bd81df1026 0x1a1c56d40c78666 0x32c5218d310e4e 0xccc26284b7018e) (w 0x3446d7880d0f96 0x1a1a114c22900be 0x2b6c199c27f0316 0x2cb224acdc303fa))))) (q (q (q (q (w 0x8a406380cb03b2 0x20340ef88131b9e 0x379440840c79b5e 0x2dc460b89b28453) (w 0x18641c58e030ac2 0x370c0ec81d7100e 0x17c0688daf101a 0x77c4098dcf1122)) (q (w 0x36bc40681d90f5e 0x20340ec84e08717 0x125411444e19b5e 0x7643d7838b09c2) (w 0x17c0688daf101a 0x204c6e788f88453 0x393c393438b83be 0x1ebc0ee81db15c2))) (q (q (w 0x3446d7880d0716 0x2cf202fc22900be 0x31c068880908ea 0x12921c5c05f0452) (w 0x20241c5847502c2 0x2f9402f80c701a2 0x373c3ba82290eaa 0x203202fc1df1026)) (q (w 0x17c0638daf0a4a 0xaac1538bee80bf 0x3461958418818f 0x14620efc0b50bd9) (w 0xe2e16c822982ce 0x17ea24ac3950f11 0x116a270c2c5051a 0x152c357445b8606)))) (q (q (q (w 0x17ee23a8aac8adf 0x3122328c46d16a5 0x347c0c5817d18fa 0xe8a339c141107e) (w 0x50433982a9055a 0x50411183a28ce7 0x1c1c4ac885e8d47 0x1a8c15082ab0f7a)) (q (w 0x1f7c3ab46a38ce6 0x1972353c6a3029a 0x347a066c0c9019a 0x332237dc6a302fa) (w 0x1ef460b885d1a52 0x217c11f82270486 0x34c40f843b0e0e 0x34941d1895f0cba))) (q (q (w 0x217c0a0883f0df6 0x33438386a30ce6 0xe8a21dc14d0d4e 0x88c0e48c19034e) (w 0x2f0c56f8bd48cbb 0x1f7c41f81f50402 0x19cc54f87bc8ce7 0x4f6530813c8ce7)) (q (w 0x10ee21d86730479 0x10ec339c07b1479 0x28f2351c3a3048a 0x10ec03d86a3047e) (w 0x5f432e827e8d47 0x10ec11c82370d46 0x10ee03d89aa8473 0xf3232ec01f062d)))))))) (q (q (q (q (q (q (q (w 0x1bca0bcc1790522 0x1e82351c6fd15aa 0x26b2353c81f0186 0x1bee00f8ca303de) (w 0x2ba2393c1ed12d1 0xa846d0474583ae 0x299a3aac1d102fa 0xb1454f475794a6)) (q (w 0xe961d280628eeb 0x62c0e581611165 0xcf6049833c900f 0xf02037c06f1c55) (w 0x1c42404c24b0482 0x11b4546480d83a6 0x22261b587c6907f 0x16d642f85b50e0d))) (q (q (w 0x2b9a445c99f1055 0x1eba2f2c2cd0bca 0x1c12448c7bf12ea 0x196c28d48a997ae) (w 0x20ba28dc01f105e 0x17943f647018e02 0x17963ff87ef0f5a 0x189a481c36f1719)) (q (w 0x27420c7c18f0c3a 0x2742313c0cb11f2 0x29ac41a48f9803e 0x32b449988331062) (w 0x32c493cca3003a 0x253e3aa82030492 0x15f426d854f0219 0x280403f807d11ae)))) (q (q (q (w 0x1af455e86890d42 0x20b444588731132 0x209c41886db105e 0x32c49987d11066) (w 0x13cc23d80b119ce 0x375c5a58ab50df6 0xa8409082350492 0x80c0f78755003a)) (q (w 0x278444a863e80ff 0x1a541ef83ef02e2 0x5c48d889d00fa 0x2054397854b1356) (w 0x20c441a86db0fde 0x24cc41988270e5a 0x22745cf874b1946 0x1fbc40a854b02e6))) (q (q (w 0x1cb441888350db6 0x32c4998833104e 0x7944a7846108ba 0x4840fa82010406) (w 0x8dc3aa801d0252 0x1f603f82491946 0xa944ab82450e21 0x200a03fc07d03ea)) (q (w 0x43622e89ab0106 0x20f40b8c18b09d5 0x1a84348853108da 0xfc441c8cdf0afe) (w 0x121c24484a51266 0x314467b8d1d0dbe 0x91438889b11a46 0x7946518235048e))))) (q (q (q (q (w 0x1fc03e81f50406 0x764670407d8492 0x24cc66f8c2500ff 0x4a442288290b72) (w 0xb4413f41738492 0x8fc3aa8cd31892 0x2d1466f41f5848a 0x91411f8c5119ee)) (q (w 0x20ac52b883087df 0x38744da4531927e 0x11ec493815308ba 0x14c441a85290ade) (w 0x27644998185105a 0x9fc0b68245047e 0x5cc0fa83ef0542 0x1a0a0a9c24900fa))) (q (q (w 0x11ac298c4db0b8a 0x196c0a98831198a 0x24cc416816d0162 0x614122823f13b2) (w 0x7d41f782a104fe 0x54e124807d02e6 0x6942d48dfd0209 0x9fc11f838b048e)) (q (w 0x5cc0fa83ef0542 0x54a2a7c24900fa 0x67c0d2854f0a46 0x7d41f782a104fe) (w 0x54e03e81730492 0x9240a9854f1945 0x24cc29189ac82a7 0x67c0d281531066)))) (q (q (q (w 0x7d41f782a104fe 0x32c124807d02e6 0x1f603e817303ea 0x54e22e84610135) (w 0x15240b9c5b91125 0x15c41238153195a 0x16942d4842f04d2 0x14fc20d86f683eb)) (q (w 0xb445f7454f943a 0x1fe03f8bf085a3 0x1fcc15b82b305a2 0x9141688c4308be) (w 0x7d415b82b90566 0xacc12282d083eb 0x2552168c489056e 0x27ba2e2cbef03b2))) (q (q (w 0x8fc2e2468980a2 0x17160fa8489048a 0x6940e5850b0d11 0x1ae42d3468983a2) (w 0xc8451080131612 0x11841b48403195a 0x16e4082868900aa 0x72c28584cb0912)) (q (w 0x5344a181d1034a 0x17146438da9048e 0x7d60fa82d1048a 0xb460fa850b18bd) (w 0x219c22f871f1045 0x217423486691162 0x1ba403e87a5135a 0x32b40fa8811085e)))))) (q (q (q (q (q (w 0x49c2d2857102a6 0x91c15b82d10b52 0xb460e882d10a46 0x7d4122823f19ed) (w 0x38f440841f585a2 0x10d41b887fd08c2 0x7d465188650cde 0x19e2168c07d0f4a)) (q (w 0xe8c536836f07ca 0x25043a381f1086a 0x15c60658245047e 0x10d412384fb0dbd) (w 0xb4411f82450e8e 0x13ee06581f51946 0xf942e2c3710c89 0x1d2322c07d05a2))) (q (q (w 0x15541c3811b0bba 0x2acc01780a50aa6 0x40c3668ccd146e 0x1e640cc80e10ae2) (w 0x192433485e10e2e 0x17141df8663110a 0x1e9c21a84690cbe 0xefc66680fa805f)) (q (w 0xbc3798247016e 0x11a42e286691162 0x13ec3d384350c8a 0x32c0fa8ca305a2) (w 0x328c4cb402f80fa 0x36a429142d183ea 0x32c168802e870f 0x91c2e68a6c805f)))) (q (q (q (w 0x385a168c1f51946 0x207a27dc1d11b52 0x2f04291846b1b06 0x13ec22f8ddb104a) (w 0x7240c0816d1b52 0x10b227dc14f03a2 0x10419085070726 0x4a402a887911ba)) (q (w 0x11e4174842f0806 0xc641228dc50996 0x1a1c0c081c9029a 0xb4427d845d03a2) (w 0x237402a431983ea 0xc6612383188727 0xe6a201c1af1c2d 0x41466287290766))) (q (q (w 0x385c0d782d9046a 0x32dc43c8041085a 0x744093800f0016 0x7d4123845d085e) (w 0x5346438e168737 0xc640e8839b00aa 0x328c46242d185a2 0x165c059431983ea)) (q (w 0x253412483188167 0x20044eb86d88737 0x174227dc45f08c2 0x30244f745079946) (w 0x91c28381d105a2 0x6d401783190cca 0x91c27d824903ea 0x9240da802f0736))))) (q (q (q (q (w 0xb462d3883483eb 0x1b6c4cb810d1029 0x7d43cb89ad048e 0x1b6a086c24900fa) (w 0x91e4d58083048e 0x91c18ccd011945 0x7d40e8845d1006 0x1e5a123c249021a)) (q (w 0x205403e839b932e 0x92408682470632 0x2cea086c1d103ea 0x37020fac10d048a) (w 0x102a123c385086a 0x92401783c108be 0x9140da81f10746 0x7c60fa810d047e))) (q (q (w 0x358403f82d717dd 0xbc12283c108be 0x8fc0fa810d036a 0x2e32017c24903e2) (w 0x117c5c6407f88c2 0x1e5c4178997102a 0x32c12489ad1266 0x16b2086c07d005e)) (q (w 0x22c41f781db0632 0x7436d810d13ae 0xbc124845d1006 0x7d61228c5083e3) (w 0x7d40ed83191189 0x7c440a88cb129a 0x1f43cb810d0492 0xfbc0ed831880fb)))) (q (q (q (w 0xbc065807d1266 0xbe11f810d0492 0x1f67338cc3028d 0x1eb2086c5b50ff1) (w 0x10d471e41478202 0x251469d8d0283e3 0x58c4e48c4883eb 0x91651587de847f)) (q (w 0x9265f781411759 0x1fe218cc55d0e91 0x15ac3ea417b82f6 0x102e179834687df) (w 0x105c35182951049 0x179c485896f04e6 0x256a139cd651ace 0x293c0d0823f1a46))) (q (q (w 0x13ee11181630406 0x1f0c07e819b0bcd 0x1d6c16586f50f62 0xb9c532419b803e) (w 0x2dba283c1150232 0x13ee101823d09f6 0x1ebc3df82990f61 0x1efa2b8c7bb0f72)) (q (w 0x7c3dd87b9107e 0xe541b88a668b6b 0x17760eb8e6a8b8b 0x11a22f0c1271835) (w 0x2adc21f464587ca 0x19be2448aea887f 0x7a2a6c54d0d51 0xbc00f43bb8776))))))) (q (q (q (q (q (q (w 0x1a461ca8a668d13 0x2b3a2a7c1530a9d 0x2c0c0b846a98b66 0x1ae65158aee82e3) (w 0x244a364c5b10d91 0x1cc3f546fb825a 0x5de09381768e3f 0x2c5a394c3950ead)) (q (w 0x16c44e34755834e 0x5e61df81788eaf 0x2c421c0c2df0701 0x181c40a475b855a) (w 0x5ee0bd85e48c0f 0x5c22f2ce7701fd 0x16dc20941718c5a 0x15be2d7856e8827))) (q (q (w 0x1d6a2d7c5b10c71 0x94400345b1824e 0x14c6d5462d84ae 0x1d6e44383ca8c73) (w 0xa0451184230a85 0xf940b947d5854a 0xab41548d228fd7 0x35606a8d388fe7)) (q (w 0x2522400c7f30b4d 0x40c1c548399642 0x34ac075483d84a2 0x3ae432870b1046) (w 0x1224421809b0b45 0x255c2e444898916 0x337400645c9854a 0x35944bf483f93d2)))) (q (q (q (w 0x20c444580f890bb 0x42458340f99056 0x264c43b8d6690cf 0x11844da8877863e) (w 0x117401788f90d12 0x359c4a6833a90f3 0xbc22e89b5063e 0x1a24314433b88c2)) (q (w 0x282a443c02f11f2 0xa1c14685a909e6 0x179c4a6867d110e 0x11742308ad91ace) (w 0xcec01788f902a6 0x30e437f433b8196 0x1184166828d0e0e 0x126408042cd8d12))) (q (q (w 0x12663d887b30f5a 0x359c4358621059a 0x1174017846115b2 0xb1400f8876859b) (w 0x79c2ab859690ef 0xfc41f680e3052a 0x1b6437e877706da 0x38e2d987cd0fda)) (q (w 0xa543828d2d0df1 0x16cc23480e3027e 0x25bc4a5865f1b1e 0xbc2f3886b0c0e) (w 0x26d429484991ace 0x21dc071c31f1aca 0x27b4403413f936a 0x350c2ad871083cf))))) (q (q (q (q (w 0x25b40e58c9f0356 0x45c0a2818d13da 0x150430a888f0956 0x11d41cb83d70722) (w 0x117466e815314ea 0x31d218fc45708c2 0x12ec54e41e783ce 0x155e642883f07db)) (q (w 0x30bc2fd8d9f1989 0x20fc5ba818102e2 0x10522abc4750aae 0x32a45fb44b5896a) (w 0x31d22adc1d30f8e 0x145402c46fd831e 0x27b46a181ca8e0b 0x148c304851e8f9b))) (q (q (w 0x39aa27fc50309fe 0x12ec609850382c2 0x117402c8501107e 0x38a2304c2f908c2) (w 0x248c13983251bf2 0x32c4da802f11f2 0x155c0798209025e 0x2c30e818f19ce)) (q (w 0xc8c1a18121035e 0x18245618515147e 0x328c1d881e502a6 0x14fc1de8b1d174e) (w 0x118422e80590722 0x10ec1ee460985f2 0x221e001831510ef 0x14540d2888f955a)))) (q (q (q (w 0xe4458e8ba71946 0xbe4230845d00b2 0x145645582f50c12 0x11746518461111d) (w 0x223c4438190911f 0x221e0da8ca308c2 0x45411b802507b9 0x344c0a08c5d039a)) (q (w 0x80c44380cb03ae 0xe445d38b1d05e2 0xbd41d886090e3e 0x1454280883f1156) (w 0x117423082f900b2 0x10d45e581be910f 0x6fe2d686af0c0a 0x181636c80810eed))) (q (q (w 0x6fc37580810f11 0x328c0b689ab0c0a 0x2ab430e8282837f 0x32c00e84f3037e) (w 0x164280883f03ce 0xc5404e83dc837f 0x6fc13c8aad0006 0x221c5c581e7003a)) (q (w 0x1c7c28a8501107e 0x117423080590c12 0x2c7445582f905ea 0x14fc2a48ba70762) (w 0x234c37541bf8722 0x208a28ac83510ca 0x182621a86d911a6 0x221e36d808114b5)))))) (q (q (q (q (q (w 0x1826304888f8ef2 0xf74012802b1a6d 0x328c4d54095812a 0x25418a83dd00f6) (w 0x145204ac461003a 0x328c44c86a10c12 0x133e26782b08a2b 0x197c04a8515111e)) (q (w 0xbf42308b8b1132 0x2e9c65181e505f2 0x6fc1c8853f0a92 0xec438f8b1d08ba) (w 0x19da04ac8ab05ea 0x1e5c3d9828f0186 0x18266518835102a 0x22722e6c5cd1139))) (q (q (w 0x18c42e684350e2a 0x328c44c865f099e 0xac00186b0899f 0x25c1ee8315004a) (w 0x80c30484cf003a 0xbd42308095005e 0x7945d388ab05f2 0xe4429f85490762)) (q (w 0x25658e845d037e 0x32dc67381d31ab9 0x351c0a781170496 0xec458e82f105fa) (w 0x25400e8615174e 0x2c6088dbc85eb 0x7430a82f51716 0xe445d383b108c2)))) (q (q (q (w 0x164217ac095037e 0x118428a8c41113e 0x2e9c65183b103ca 0x11741c8853f0a92) (w 0x4fa267c2f5163a 0x16462cb828701de 0x16422e6c7251b1d 0x4241de81531946)) (q (w 0x6fc32f89070b9a 0x328c2e886611296 0x118422e8ba7163a 0xe4429f854905ea) (w 0x36c01c80f48b23 0xa1c2c8803981be 0x241c4a585cd0b2e 0x4242e8865f0cc2))) (q (q (w 0x2e9c651815308c2 0xe4429f83bd0a92 0xbd458e845d037e 0x3ba06dc4cf1a8e) (w 0x244442c40ed81da 0x1e540ba88e88b23 0x2f0447c8591086a 0x32dc0b482648b23)) (q (w 0x1854477814f022e 0x351c06d85910196 0xbc422e82f5099e 0xec40f28ba7163a) (w 0x38a06dc095037e 0x38e162845d08c2 0xbd6651893d16e5 0x118428a84cf84c6))))) (q (q (q (q (w 0x14fc2a48ba703ca 0xbc58e809508ba 0x16461c883b101b6 0x127c337852113dd) (w 0x348402a82770396 0x250213bc121003a 0x65457445978206 0x7469082771aba)) (q (w 0x2c03583dd0b22 0x36c0178b8b000a 0x2c7445582fd08c2 0x6fc1c883b1174e) (w 0x40c07740db812a 0x1e3433b86ff050e 0x2e2c3bc8d19110e 0x3be3cb80c3005e))) (q (q (w 0x3bc3d9828f0ced 0x20d440a87970186 0xec40f2815301b6 0x14fc1de8ba71946) (w 0x36e58e845d0722 0xa1c2ee8b01105d 0x1cbc37f833f0e96 0x7432b86151502)) (q (w 0x1fbc3bc8887118a 0x118441a882d102a 0x328c0f282f105fa 0xe4429f8549174e) (w 0x81c04a845d037e 0x2c741d880db0406 0x35744b189ee81df 0x17d45fa8145038a)))) (q (q (q (w 0x62410189d3050e 0x37ac47b41c5919e 0x29f4386833f050e 0x195c0e287ff10b2) (w 0x11841338ca3118a 0xbf4230861518b2 0x14fc2a48ba705e2 0x25422e81bf0722)) (q (w 0x3bc58e83b101b6 0x9de6f586ce838b 0x1f021dec3f102e5 0x9dc1de88651382) (w 0x294417a8d5c877b 0xa1c13c827b077a 0x9ee10181e50a2a 0x266217ac01d099d))) (q (q (w 0xa0c19280b11a5a 0x51e3a58183028e 0xc44255802707b9 0x60e2818154804f) (w 0x310413d81470779 0x80c65181e50a2a 0x60c25284bb1aba 0xbd401388cf16e6)) (q (w 0x3bc0e2801d0a2a 0x6fc04a80db0406 0x14fc0f28ca30a92 0x22ac58e83b1174e) (w 0x118417e82f10722 0x1d94080402788ba 0x156c14380eb04ee 0xfda04acadf1486))))))))) (q (q (q (q (q (q (q (q (w 0xac432f89070aa2 0x1d2c4da8c41012a 0x2ecc0a2831f1aba 0x233c1be83d70956) (w 0x368c31985771946 0x391c013845d08c2 0x266c09a40958406 0x36e0a28a9d02d2)) (q (w 0x1c4425d8e4b0949 0x2eda075ce1b0a12 0x249441f82ff03ce 0x9c22e8461185a) (w 0xf72077c2031c8e 0xbfc29d830909b2 0x406723815314ba 0x215a09ac3f11139))) (q (q (w 0x1e1c3fe882312f2 0xabc19f4147826a 0x51e0a381e08307 0xc041eb853f0a92) (w 0x26b408082f3115e 0x274723845d08c2 0xbfa0dfc2070406 0x3bc0df8b1301d6)) (q (w 0x254723802702a6 0xb9c1718148812b 0x274013809505da 0xf7204ac2070406) (w 0x2d3c22b80eb8b0a 0x14fa077c2e705c6 0x2b7c12f40eb81d6 0x391c56387111766)))) (q (q (q (w 0x81c101809d01de 0x2cf456f87308293 0xf4c1eb853f0b0e 0x2b1c38880ef0292) (w 0x80c723809d012a 0x389c6784095840e 0x96c46783db0e96 0x2b1c1fd8b4f0946)) (q (w 0x25429f85871c8e 0x1d2c10f8cf0813b 0xb9c1ec88cf15be 0x2b1c1fd8711013a) (w 0x25400e8e47004e 0x3be56f8c10813b 0x1c4400e800f06b6 0x368c70d88ae8293))) (q (q (w 0x52446782ed05c6 0x25472381530e22 0x25400e80db013a 0x2a740b48ae8812b) (w 0x52435c89ea813b 0x740c4809d0e22 0x1cbc23087ef1c8e 0x1b6a06dc207012a)) (q (w 0x2543bc80db0e7a 0x1b6a04ac20303ca 0x253447040db91c2 0x20473986110293) (w 0x2a620dfc4ab025e 0x3f437880b10556 0x6fc3bb85d51632 0x4bc101815308ba))))) (q (q (q (q (w 0x2e1414141bf8956 0x3ca0e2c2ab0346 0x71615581c5170a 0x17540e28b190d85) (w 0x1dc0a981bf0db2 0x52c3888207004e 0xc44255812f1c8e 0x25430a801d0196)) (q (w 0x346c2d4409588ba 0x161c2a0414b855a 0x6fe2a383d70946 0x594440814b0aee) (w 0x15041eb84a30956 0x9c0a980950a8e 0x30c3c840959c8e 0x2c3c45741c58fda))) (q (q (w 0x87e17981e18a1e 0x25bc25c89ad062d 0x35bc10f841905fe 0x20543cb882d0186) (w 0x30c068421f8946 0x9de61b8c3b01a3 0x25bc13b857d0ff9 0x235448d8885062e)) (q (w 0x9de25684b9135a 0x87c13b81e105fd 0x12ac25181651102 0x1174173837d07ae) (w 0x142c58741e188c2 0x14145fc85a8843f 0x6fc66281e10aae 0x128c25581651102)))) (q (q (q (w 0x151c2a083d70a92 0x9c0a9845d08c2 0x126a0dfc0951c8e 0x3d20f0c9b504e6) (w 0x9de19d82738212 0x1fb43f78e110f21 0xbc621a876484f7 0xe5c10482350955)) (q (w 0x82604a81bf07ae 0x339c11d877d0201 0x391c285850f0a0a 0x247c19d42f58242) (w 0xaf40d081a712da 0x54c2ae82f50b52 0xbf62c384a485eb 0xbf2075c0eb0945))) (q (q (w 0x1c4211ac53f046a 0x8d42bb82f5116e 0x6fc04a8e47004e 0x223a11ac2090a7e) (w 0x359a0a3c9ad028e 0x16a217acd6514ee 0x1c44130850f056e 0x1a1425282ff02d6)) (q (w 0x35dc723802702a6 0x15740df8095046a 0x392a130c2090a7e 0x14242d489810976) (w 0x51a18fcb1305fe 0x740c883010bf6 0x4840b281450946 0x143c4be85a8828f)))))) (q (q (q (q (q (w 0x1c440aa8c2f0202 0x1574130831f028e 0x9c0a9845d08c2 0x14fc2a481e51c8e) (w 0x1ac00580051aee 0x25410482351716 0x26d40714101837e 0x98622e82b5028f)) (q (w 0x1e8437980b70b5d 0x1e443ca87a70f3e 0x15443881ca863f 0x1174230834902a6) (w 0x6c407981468763 0x97c0e882610762 0x51e0aa815308ba 0xc7c6b28d8114dd))) (q (q (w 0x3ca130c973136a 0x96c130804b12fa 0x54c22e8461028e 0x6042fd414782aa) (w 0x51c28688d88763 0x11840aa849f0762 0xbfc07582fd08ba 0x18cc5638b150e22)) (q (w 0x3464033806b0202 0x35dc5c580050016 0x82429f8549046a 0x391c04a81bf03ca) (w 0x6e43bc406b804e 0x11841ae40959056 0x1e846fa86e481d7 0x1e5a080c783103e)))) (q (q (q (w 0x20543bc86db1bea 0x51c1b78100828f 0x25cc22e80eb81d6 0x20fc0c085ea8203) (w 0x117437e81008373 0xa3c6e341bf88c2 0x205441a88eb0f2e 0x38443de420992e6)) (q (w 0x8d642f881f0f42 0x13a2104c9ef0411 0x350a17ec35f06b2 0x118422e8cdd0452) (w 0x6e412e81be8453 0x1ac22e84610452 0x8a65828668837f 0x1ac0b689ef0129))) (q (q (w 0xd6623080cb12e6 0xd64556818f01d5 0x118422e81bf003a 0x26d45b940eb92e6) (w 0x1c1417e80f3037f 0x61413e8077012a 0x21d400e80cb02da 0xe5c0c786fd155a)) (q (w 0x33142bb863308e2 0x54c22e846101d6 0x3ae4b9806b004e 0x194c0c2824d1891) (w 0x33740c78a9b155a 0x252c2c9872486b3 0x26d40dd85fd0576 0xbf4279861d01e6))))) (q (q (q (q (w 0x1c146758191057e 0xbc065897302a6 0x351c1ac801d00ee 0x1174230802701d6) (w 0x2174351435d82da 0x6ec2fe82bb12de 0x37c0798323136a 0x6840c381a3170e)) (q (w 0x32c0a9816d06ba 0x351c1ac801d00ee 0x118422e802701d6 0x1a9c1b781c4830f) (w 0x17641a241bb9342 0x26d40dd80fd038b 0xec27981af01e6 0x2ab427884eb0c3a))) (q (q (w 0x1dc1ac818719de 0x54c22e8461003a 0x3ac6a38973004e 0x61e4b981c48077) (w 0x1bf434589730bdd 0x6ee230845d0076 0xafa0e2c61d01bd 0x42407642bf8bf2)) (q (w 0x54c03b81bb06b3 0x1bf46a381c5004e 0xbc01d846108ba 0x1f3455641bb81d6) (w 0x92c41f818106bb 0x3ac01d81bb06bf 0x11c201dc45d08c2 0x3ae00e86fd06be)))) (q (q (q (w 0x182434588970839 0xd740c0883f14b2 0x7140178359136a 0x54c4b986fd08e2) (w 0x1dc1e8854103ca 0x9c230845d01d6 0xec2a4853f072e 0x3cc0df80948377)) (q (w 0x64443a820304fa 0x25cc0a9845d08c2 0xac20dfc16d0196 0x18241ac89b50452) (w 0x63c30e8471005e 0x5b452c82fd037e 0x1ac677883f0e0a 0xf442a081e512e6))) (q (q (w 0x118422e80eb00ee 0x32c29f8397004e 0x54c01d85490376 0x1884435868a837f) (w 0xbc47c8359059e 0x25cc0c7861d08e2 0x118422e80eb00ee 0x32c29f8397004e)) (q (w 0x54c01d85490376 0x3cc19181e0831f 0x6140d18e5f170e 0x63c5568875023e) (w 0x3ac03b81bb037e 0x14fc0f2837d072e 0xec2a484570a82 0x9c0a9845d08c2))))))) (q (q (q (q (q (q (w 0x2a6c12685768077 0x2d1c185832081d7 0x1314013800905fe 0x13fc02c8501107e) (w 0x1174230803b19ba 0x6ee04088c6831f 0x24e431b86c7026e 0xe5c1038546837f)) (q (w 0x19a4062802c838b 0xf6404a85d100ae 0xbfc3198ca30616 0x7140df8009031e) (w 0x2ab40c8816d01d6 0x140441f806b004e 0x118466e84ff00b2 0xec065801d08ba))) (q (q (w 0x3ae4c982f4818b 0x3c17f84c716a9 0x140441f8027018a 0xec66e84ff00b2) (w 0x1a2a062c45d08c2 0x324c2bb418f912e 0x79c0eb802708e2 0x164280883f018a)) (q (w 0x117401d8cdd09fe 0x63c2e841bf88c2 0x79403b8609009e 0x54c64981310496) (w 0x344c6a38689004e 0x79c01782bf18ba 0x3140eb81bf0282 0x13fc02c8501107e)))) (q (q (q (w 0xec22e846119ba 0x1fa470887aa8283 0x5043c787cf0fa6 0x3140f381bf005e) (w 0x13fc02c8501107e 0x11742308cdd0076 0x344412486268077 0x4840178689049a)) (q (w 0x8d44174059824a 0x4961a58a64818b 0x5061ec82370a8d 0x16601d816700b1) (w 0x252c2ca836f15ed 0x396c3b386230ec2 0x9cc14380c502f6 0x5ee171811f0092))) (q (q (w 0x23e40bd8e5f06b1 0x117401d815308c2 0x9c03b8689005e 0x9408f417b9a8e) (w 0x5ec0658cb7039a 0x93c13083dd05c6 0x18cc38885490b12 0x117423089a50a7e)) (q (w 0xbc6a3803b004e 0x8f40f2812500b2 0x37c43382cc82f7 0xbc0a9845d196e) (w 0x6fe23084c0831f 0x1d8428d836f04f5 0xa1c43f89dd0d1e 0xbc0248273018a))))) (q (q (q (q (w 0x23e40df811f059a 0x1dc388818f0196 0x93c6cd84ad05e6 0x1174230858b099a) (w 0xec035802702a6 0x1640178d470d12 0x32c41eb83d105ce 0x63e11e812502f6)) (q (w 0x4a40dfc32106c1 0x33441a481950346 0x132c00e8cb70392 0xf441eb818f04ca) (w 0x1174230817b05ce 0xec035802702a6 0x5ee0928059005e 0x9942918cd10039))) (q (q (w 0x4240768878831f 0xf720e2c02f02a6 0xb8c22b81e18b12 0x1c440c7821105ce) (w 0xec013817b19c2 0x8f40928059005e 0x6a40d3827682f7 0x63e017815303a6)) (q (w 0xf046288e1117f9 0x63a108c74717da 0x63e0e9801d00ee 0x1dc08480f50599) (w 0x69c0d4802f02a6 0xf406f4229831e 0x93c4f78608846b 0x5ec108818f0452)))) (q (q (q (w 0x9c230823d03ca 0x351c017845d0076 0x2c1a092c12500b2 0x124025810901be) (w 0x12e0a081248093 0x37e22e8461027d 0x496358817f039d 0x50611d83d90a8d)) (q (w 0x15da06fc03b01bd 0x2a84013817b849e 0x183a06fc04b01be 0x38443dd42118656) (w 0x12a114c81d0f3e 0x5ee013817b1542 0x3d407682351409 0x366c1e889a481eb))) (q (q (w 0x12408480f4846f 0x397c0e240f5805e 0x220407a80cb02b2 0x1ac0a9845d046e) (w 0x37c02580590076 0x351c013817b00ee 0x397c65a80f2838b 0x3d4065815911f2)) (q (w 0x4bc01786890092 0x33dc14782f08093 0x1b7c5f683c117fa 0x79430480490e8e) (w 0x5ec03b81c5198a 0x1ac013815301be 0x1640178d4708ba 0x6dc47c40498096)))))) (q (q (q (q (q (w 0x22fc0a6816d0196 0x1a243a582ab0226 0x2204101812f005e 0x395469d815881bf) (w 0xb9c44080df01b2 0x80c53284fb0916 0x12c0a080491536 0x1ac22e8d4700b2)) (q (w 0x12e23089468093 0x37e50280599486 0x4a40d481ab037d 0x6940d181be81eb) (w 0x4840a980f50bd6 0x2e2c1e885870252 0x37c2388577000a 0x117423080030692))) (q (q (w 0x56c00480230056 0xec024812102ae 0x8d206fc02700d6 0x2cc32d40f59a32) (w 0x2ce2f381871296 0xc7c53789930d16 0x338a0a0c01f136a 0x50409f801d03a6)) (q (w 0x37c01d845d08c2 0x4fe02484710a92 0x38a0a0cdf50da9 0x11744da813f04b6) (w 0x12423885770076 0x166c080413f804e 0x11c42bb825b1aee 0x51a080c0270092)))) (q (q (q (w 0x2c02a415986e2 0x3b403b817b800a 0x82407841878212 0x61c0d481a703a6) (w 0x37c092845d01ea 0x9c09f81010076 0x8220d4c46102a6 0x6840d180f119c6)) (q (w 0x3d40c381a90392 0x54c22e8461024a 0x4fc01380df0076 0x19c6a040df8202) (w 0x69c201406780ee 0x51c0768d190072 0x54c22e84610212 0x40400f813f0092))) (q (q (w 0x9c06f801d00ce 0xa840d18d0e8073 0xe40a9810914a2 0xe2a03bc02700ce) (w 0x37e0948a510542 0x5b40cf8e170129 0x48430c82830196 0x385c43740958252)) (q (w 0x7c04a82871702 0x2d9403b8e5901be 0x11740358461181e 0x9c03380390092) (w 0x14942c3845680ef 0x25cc65181db0b36 0x20455e4095803e 0x1de4076c6db01bf))))) (q (q (q (q (w 0x1b52080c37101eb 0x1184080877301be 0x9c03b80b1012a 0x74c02540778092) (w 0x1dc00e817d0bd6 0x12403581210072 0xe40b38b9a8073 0x20b432d846e80ef)) (q (w 0x27bc4b988150fde 0x118403b81c902da 0x1de00e845d0076 0x3fc1f580c11c11) (w 0x324c4a687fd01fa 0x75c46283770d82 0x1dcc33c87ff0ba6 0x1f143f687f10e42))) (q (q (w 0x163c2be409586e2 0xdf448d8735110a 0x18cc651883308de 0x72464984ad02da) (w 0x20d441681d70a4a 0x25440a87ef18a2 0x9c23083bf00ee 0xe4024845d0076)) (q (w 0x2046ec4077803a 0x37e1fa87470dbe 0x7c4b98df71945 0x1bac080c0811356) (w 0x23140a486e08213 0x42608485b3091e 0x424065809513dd 0x11841df80df0e9e)))) (q (q (q (w 0xe4024845d00d6 0x40436d409580ee 0x1dc04a8c510ef2 0x3142024c0390092) (w 0x29146b8407782c6 0xbdc17d848706de 0x1dc4ff8d611102 0xec01384610092)) (q (w 0x1dd43d940398072 0xc5c4b780d08077 0x33dc5c585b906fa 0xf046288d6117da) (w 0x72024cd550022 0x1e9446986cd1916 0x25bc44284190186 0x1de19583171236))) (q (q (w 0x1dc2dc82110f49 0x204233867080ef 0x3460bd81ca812b 0x1e9404a86e9003a) (w 0x7c2dc898503ba 0x3460eb80d0812b 0x37e10c8a130a65 0x37c36688d30f49)) (q (w 0x2214068801d0196 0xc5c48d890b0cfa 0x7940058195012a 0x1dc1be85471716) (w 0x28cc4cb879080ef 0x3824323407780ee 0x10642188433065a 0x1cdc41d87db1b7e)))))))) (q (q (q (q (q (q (w 0x34204ac5b90186 0xdf45c5800b032a 0x234c371801d012a 0xc5c48d896f110a) (w 0x1e043cf88570b72 0x32da03bc0770fee 0x19540eb81951352 0x234c36c801d03ae)) (q (w 0x208c2dc891b110a 0x1174230815300ee 0x5d404089da80ef 0x7406586db1796) (w 0x1de43cb80c31916 0x12403b8815105a 0x117423085290912 0x1ac01c84710aba))) (q (q (w 0x12601c8153043e 0x9c285818f0a45 0x1c4203bcd470072 0x115c2a082ff1a2e) (w 0x1dc29185090b3a 0x117401385290912 0x99204ac03908c2 0x13c19d40d1805e)) (q (w 0x25400e802f02a6 0x7403385230a12 0xe424480270492 0x1dc22e84610a52) (w 0xcf411e40678092 0x2204388800d01a2 0x12241df806702ce 0x118422e85290072)))) (q (q (q (w 0x1c42033c04900ee 0x25ac2ae84590992 0x54c024807700ce 0x14a401c8489004e) (w 0x252013c46108ba 0x169c03b871102ce 0x9c2a4854108e2 0x14a401c848902a6)) (q (w 0x1c42013c46108ba 0x25ac4fd8675035e 0x25344658c7a8093 0x19e5bb8689118a) (w 0x19a03bc5ef0d15 0x19e230845d004e 0x25641988730af9 0x3463fa8d2f0ff9))) (q (q (w 0x2214068836f0129 0x15744d68be11236 0x9c03384710a92 0x9e01c806b08c2) (w 0x27ba033c0c30ddd 0xe6c40a409588c2 0x25622e89ad012a 0x9c04a84ff1af9)) (q (w 0x117401c85290912 0x934024409588c2 0x54c01380950842 0x117429480390912) (w 0xf4452c402788c2 0x54c2ae8bc70092 0x117429480390912 0x1494025404988c2))))) (q (q (q (q (w 0x98a04ac16702d6 0x16e409a40d18406 0x15246288cf70dbe 0x7406885410296) (w 0x31245668d9c81a3 0x6ac2f540df8e22 0xab40be82030b52 0x25406880df0296)) (q (w 0xe424480270092 0x118429483bf00d6 0x1742013c15308ba 0x223c01cc8990cbe) (w 0x328c10181e5003a 0x12452189468093 0x348c174845d08c2 0x54c01385391002))) (q (q (w 0x348c17480588093 0xf4c0164059804e 0xbcc266805707aa 0x118402283430232) (w 0x21da016c28308ba 0x2d1c2c584cd063a 0xa4c4b9802d1b1a 0xba423a815704be)) (q (w 0x81c29e8d23090a 0x7402488010406 0x54c013853900b2 0x20bc1d580da805b) (w 0x1fbc41a8779105a 0x76c33f4057902a 0x2b4c25b83f304be 0x7401686870096)))) (q (q (q (w 0x348c174804900b2 0xb601385390406 0x1264a6836f1171 0xdbc40f8cfd10a5) (w 0x126024868108ba 0x19943568ba30d51 0x144c21a86810cf6 0x1fc43ff87f90516)) (q (w 0x14a402487c50fda 0x15e44b9845d08c2 0x74291826300ae 0x6140be81a50a32) (w 0x1174230802d02da 0x80c691848508d6 0x54c01385391002 0x2e04291804a805b))) (q (q (w 0x54c29c8801035e 0x348c01682a10556 0x7842bb402d804e 0xbcc17c8543062a) (w 0x4641a18d03072e 0xaac4db8e55008a 0x11840c2847504fe 0x303c0a9814b08ba)) (q (w 0x1160138d23005a 0x97a024c0b301f9 0x1524024404b803a 0x46414383970a86) (w 0x12c0be8d3b04fe 0x7c02280b108c2 0x39540a9814b136a 0x348c0168c0f08ba)))))) (q (q (w 0x5f40254049804e 0x21b402482ab04fe 0x1143438d23005a 0x16241974049804e) (w 0xe4425e836080af 0x12140a985430b16 0x25841a482e90d0e 0x68c0d2845d08c2)) (w 0x16602b82a104fe 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053922586415644778),(13,10847144907794660253719),(14,1425561),(15,1572993),(19,133605831139508),(22,8966085996559145001128),(23,1581239),(24,8043627195683594010770),(26,2332739577330310856690096788619310),(28,76171477202680176610115681),(29,1572960),(34,8966176083945324970152),(36,616567589740625711262242078888),(37,864791196094283944),(39,544755279586764162646475473044),(43,1121529912442413234),(44,41377170878458387180646896787678183597),(45,824229107063062575),(47,14362787926),(49,139104396075184),(51,576510784109502506),(55,981883135527706767),(59,119859250954368),(60,65289816399338940839149714),(62,9150639005139001679915),(63,14429331552),(67,9335137998015349399721),(69,9335169527061367193779),(77,1094496220117393614),(78,1040455770481967273),(93,576514084724989977),(98,76171292834325231071346800),(99,68915745429563624255717533),(101,1425454),(102,8855279414832968810608),(106,986391134678147211),(107,70374583099442),(109,157240364105783),(110,3383607),(113,5111768929709407058352803260072028),(116,9298276038911934242894),(117,9298140883634650308650),(118,684617518547394586),(119,74960558995079156492247207),(122,819738703655862298),(123,27716173846),(124,73148646198809851159380006),(134,76171182126839191989092464),(135,2028404386284037923462673126735878),(137,873790146729820294),(138,873792345753075846),(139,873796743799586950),(140,124804368777350),(141,14905419600110310195234),(142,873791246241448070),(143,873793445264703622),(146,8633913992245639692430),(150,107214464712872),(152,532372856547274895651708911754),(156,111829881506892948152139803),(158,76473708765688922161774764),(160,62265288096862595518521399),(161,4685689757393953524971057843757082),(163,8043618185733815140448),(165,1139531664554606765),(169,16309264599),(170,819750800968704134),(172,8043618185733815140431),(173,1035927981128999046),(175,12618090910408166268950),(183,76473745663674068514472104),(184,1058470169796796589),(185,544999333096554584),(187,1139543209426722990),(188,103371201177185291808202822),(189,13825630351),(193,76473524082046261934661766),(200,837765199746654346),(201,1053937981860438154),(203,1053944579064422538),(205,623995230087018452404345995290),(206,1022419930287661190),(214,139104395698349),(220,4766935775170271871863816046633128),(221,247723820847513625),(222,68915671624570731549229206),(239,8590417949),(243,71032730812578761746538665),(245,129206173704365),(247,1139543762806513837),(248,4722929486155488092219),(249,282270278373146871828672757766),(250,4685776416824698670783515229126811),(253,846779546430816403),(255,4722884447410435317786),(261,1089973376620331187),(262,4908922536848503224489126426689708),(263,1089973376486105234),(271,139104395952301),(276,601709589296787478936485183585),(282,981886983751221391),(284,1080966727188471920),(287,8412557565311350792346),(290,136904701403248),(291,37783175050993312379396118),(308,16980476085),(310,1441288235905450090),(311,14351864157160289263626),(314,8855473083357954695207),(317,73450287249848645936857153),(324,13208332681419566997542),(325,8855491110951476633678),(328,981902378725490711),(329,132506923311277),(331,123617277192009961460531234),(332,111829881547431942942285874),(349,3154460698),(355,76473450479738993235148974),(360,1098999267974938720),(368,73450656238788712510881960),(373,1824012830304206914),(387,1468229558850871302),(390,1040455773166624934),(393,8523413693231168536710),(395,3408000),(396,76473745663680669208248497),(402,9298086840439994327101),(409,8486524694388450672815),(411,972895731106496535),(412,824254950485975175),(415,73449401725068867697614982),(416,1058470171944280203),(418,138554572914812),(419,1053962173263995018),(420,1053962173398212746),(425,63140926257732844179407102635525439554),(429,842269349196906635),(432,584376615431939790232647909516),(447,4949509651067026421044859769364655),(448,284756435391235138334423597062),(451,8892371075659052998829),(452,126039482375448200147902523),(453,8412584595705812050080),(454,127008761110697),(455,846853145309220565352855535686),(457,71335294254816056803713158),(458,139104932995265),(460,981902380739747986),(462,133055739748507),(463,517963990832963606),(465,1080962878159519856),(466,139104396075177),(477,133049564938337),(480,981883686357368922),(487,188030850195478),(496,123314123386405015691821122),(502,1085494518957334697),(503,9335174029561348759733),(506,819754099772031030),(508,8412692696941886718105),(510,9187505488733100589209),(511,517963990832963609),(514,1094478076094660755),(515,23286988822),(517,1053962173196869770),(521,66528037625944),(528,9335174031210683580598),(529,121510397894811),(541,1237120),(543,708131929195815115869850451997),(544,188572351553558),(545,83571474432055),(546,4243161012903638163478),(547,247617025508246573941046919196),(548,139104395731117),(549,9335079443522806939842),(552,1099011914909302966),(554,614090802156015483349516943512),(555,16376553667),(557,4722830402015615115286),(567,4722852930459380867114),(569,1139547611097522349),(571,70376865202264),(572,16242229475),(573,16242262243),(575,68723839295514),(576,100065759723616),(586,9187564022332639903798),(588,8634058124477420765248),(599,113255738163278),(600,8633945489401927565418),(602,50583642456090),(607,1121523315976298665),(609,139104597278901),(616,1117024664621220008),(618,1666430276136091730),(619,63145347830456800377835441619514777626),(623,9150512885652569923662),(624,4362559517),(626,9335169514413695025309),(631,131955221250102),(635,576519582752784426),(637,1094477526070411414),(643,73449143448125039587704966),(648,4722884455657577725994),(652,1026919682966642856),(659,1121528814205739184),(664,486447590205112346),(678,3088406),(679,134156727894237),(684,307044495029306091031446962228),(691,869297544366366874),(692,139104932823221),(695,563016481593196636),(696,7505090787060779112545626662371378),(697,3800277004654618165270),(698,9298280542513911234761),(699,1135043461982617780),(715,869290946961055897),(719,963883582169399346),(720,1035945574254034994),(725,869298644482007192),(726,3539072),(728,9335169527058078810285),(730,73148646198845036336513074),(733,1139531660124684353),(735,11476000790),(736,16175169705),(737,14351864145614343323654),(738,1139547611097399393),(739,563003285842878489),(740,9334921798841533825192),(741,15089733908562725388294),(742,856730678146176996345218302044),(743,21139677226),(745,138552290582606),(747,1269888),(750,132506654728361),(751,3449113),(752,9335142475223409205418),(753,819738700904022040),(754,4362567702),(757,8486322025807343861928),(758,1048602),(759,2351232),(760,463919145969901590),(761,3187015),(767,2029367053930761338902),(768,3154427926),(769,8892353066758370107560),(770,981884784526180375),(771,579421832443605263012655235131),(773,38690090862208706373009430),(774,4243233078742134218799),(775,50033282596923),(777,3547447),(779,136352328163480),(780,73450656103665879947215002),(782,129207784136843),(783,80273610948709),(788,235304078811196),(789,3547457),(790,1026926829456531591),(791,1094503917571096749),(792,9298276025712023183453),(794,1135024762164027481),(795,1035908187906162790),(796,932341891634372743),(797,1139535513248047272),(798,1103511113872875695),(799,70374046384198),(800,3514703),(801,3187027),(802,12987084355170791555159),(803,70374851567638),(804,3383639),(805,316947410253454002462005059606),(806,9187505475537081852076),(808,4722888963655520280658),(810,8892366571509669814442),(811,3514715),(813,1135039063197065312),(814,3408064),(818,3514721),(819,702641815480746012),(821,1116972981198831736),(822,6973711533059362496566),(823,130304208887976),(825,1573015),(826,1139547611231781084),(830,3416427),(835,15705358563),(836,1499265),(837,157244794028188),(838,102266796662930),(840,1139547611097399374),(841,3416435),(842,3449203),(844,2621505),(845,1139544312226742453),(846,7084234324780115484736),(847,9334899248403843915864),(850,1288168046524317820),(852,1585335794821455960),(853,175930249584699),(855,576529479565672540),(856,8633913992245169733770),(857,1135037413930401964),(858,20268302378),(859,13208413754460270772294),(860,9187564043223696793773),(861,1139516821147582617),(862,3473536),(863,3514711),(864,68725987041368),(868,4612194984015327404092),(886,76473745659151227903459498),(891,9003105606939157643476),(893,8412526041763293757582),(896,1080981568514555993),(903,819746951604134034),(904,1026919683100868776),(908,837749804301860922),(910,864771402066083904),(913,76473745659151227903459503),(915,4722884429266077171738),(916,626472924403062544563535626318),(917,981864992377716826),(919,80273610948704),(922,4722848418613416312911),(924,2343063),(926,3691397145),(928,1085497260689260609),(930,1085494515534741673),(931,1135006073687965820),(932,9335151511563211866289),(933,8412557569709195894923),(935,113261912268854),(936,16107618358),(937,131953609941046),(938,9335174000420800831661),(939,563013732679901276),(940,131953609793590),(941,626464155262989654142745059350),(942,1080963972637253686),(943,1058448728716075162),(944,9298212957725321977899),(945,16241279089),(946,4464548965583463874585),(948,15089733922307694616582),(954,65),(969,963872582959571002),(973,117659959230487),(1002,76473561196225635710099634),(1003,2891798),(1006,15839289450),(1013,544999333096554583),(1017,1139535512979595432),(1024,9335151504415446753448),(1027,1058448728514699406),(1028,981885335624687706),(1029,1053959970750283865),(1030,72846193157825370428661928),(1036,3154460694),(1052,10552654620529410121815),(1054,8412584595705207955609),(1055,8670951612624034693288),(1059,9298122867041077305433),(1066,32438747480093),(1076,117657945956491),(1077,3383583),(1078,136905372786861),(1081,1117019159009239136),(1085,157236270161942),(1086,10552654622728702066710),(1088,1026919682631073959),(1089,1094478076094881819),(1090,3449209),(1092,909835989467381838),(1093,1053968764360220768),(1094,102261024579611),(1095,819738703655862322),(1096,846824134927031085112714854422),(1100,3383424),(1101,38690090808156164995727385),(1102,70376865300568),(1104,3481959),(1105,4722884455657577693222),(1106,102816485294234),(1107,8966158069546815512711),(1108,916146356987535491015058538524),(1109,133605831155925),(1110,15839617219),(1111,74962256293719262832951494),(1112,3547423),(1113,1058448728514674830),(1114,1360143716006092842),(1117,16644964472),(1118,131956025860186),(1119,1094478076094898346),(1120,8855419025868775497821),(1121,1080983767806124125),(1122,3506304),(1123,25841342136342),(1124,1288079527045980215),(1125,19193880635),(1126,231453036568614),(1127,8965991420966902775942),(1128,1441222257891876923),(1133,574470071142725062103885766746),(1134,1062978716488294539),(1135,1139543211641249949),(1136,19193585689),(1137,869297543963680892),(1138,139104596893867),(1139,8670811988390866698375),(1141,725165861937872960),(1142,13825998926),(1143,1044962122311065775),(1144,1139547611231568050),(1145,1139543212648317130),(1146,1139544861915488429),(1148,105565397712943),(1149,963850593868234838),(1150,9039931519648803373198),(1151,3481935),(1152,3449143),(1153,13825351759),(1154,707150362641645626),(1155,3383643),(1156,74960522079073560222245021),(1158,1288129555496386647),(1159,109407313256473),(1162,309519165923766794971609792538),(1163,1134987379708313724),(1164,981886983817895994),(1165,3440768),(1166,1139531664957218976),(1168,3481903),(1172,65894058065295563966529614),(1173,1292563332980850710),(1174,30239120113686),(1175,16980418780),(1176,3449175),(1178,596758131740044746872449204366),(1179,12885827648),(1180,819735405792378934),(1181,7158178969948368552070),(1182,132506654875817),(1184,869290946961080477),(1185,1139516820342284448),(1186,1040432131183337622),(1187,1966286),(1188,1117010367546597430),(1189,3416445),(1190,3514655),(1192,1058449279075868826),(1193,1747451636638908482),(1195,16980418748),(1198,1139516821147631770),(1200,103366643826827),(1201,1085463729074946190),(1202,8670811988390934077609),(1203,1062978718233223343),(1204,576493191252230170),(1205,1139547611231699122),(1206,1094504467595583658),(1207,3416411),(1208,1094503917571162290),(1209,16913399937),(1211,1139547611231748312),(1217,1085494517078286505),(1218,136351656714294),(1219,1139543209829310624),(1220,512565815771121345115649622159),(1221,69520872489724782211874950),(1222,1044962120432017583),(1223,1040432130981970062),(1224,8486484121853924925523),(1225,1134992872366907451),(1226,8590467132),(1227,8590680123),(1229,15503745190),(1230,1089954680828477532),(1232,119857237196827),(1233,136354877939814),(1235,932347939015483531),(1237,1048598),(1238,16644964481),(1240,1089970077414260850),(1242,138553096110173),(1243,129206173802669),(1244,16174678121),(1245,136351657074840),(1246,16174678185),(1249,981886983817609243),(1250,1040455772025577647),(1252,12550840474),(1253,136355549544560),(1254,247725470450532390),(1255,1040455771018895529),(1257,563013731606028348),(1258,9335174031210683621558),(1259,19193847833),(1263,963883582505574547),(1265,1288079527045947421),(1266,3947873480190435123238),(1267,7896044216647773003834),(1269,16106913871),(1271,16107815009),(1272,8486322025257252274310),(1273,1139543212648317098),(1274,16712081577),(1275,1094498968627798197),(1276,13651108582383788974135),(1277,1139547611231649980),(1278,139102986403957),(1280,3481963),(1281,139104060407989),(1282,103915594293390),(1283,1121521663084945561),(1284,1139544860908855477),(1286,120408737849398),(1287,1089974476467519658),(1288,846779546028187787),(1291,132506990731465),(1292,63227757551671),(1293,128656685744225),(1295,517961789863288861),(1297,1139544860908855483),(1298,1080969475833340076),(1299,131954280882240),(1300,3449191),(1301,136905372786883),(1302,8560329705974331457736),(1303,63225878470681),(1304,9003074078441485598784),(1306,9335174030109896728768),(1307,13872528070710125060121),(1309,5838921778),(1310,1572886),(1312,106115020226720),(1313,8892204445222357557421),(1315,74960522106096258303393944),(1316,9298280542513307254996),(1317,131956025802831),(1318,1094477526070509718),(1319,1094477526070542490),(1320,869297544030929050),(1321,76473450479740094625972418),(1322,794689),(1324,136905573990569),(1325,70372435574806),(1327,9335137998015013953709),(1329,157236001456153),(1330,1094498968359362743),(1332,15090724729621026455562),(1333,68727597850712),(1334,70375254491224),(1336,3039360),(1337,563003285842837578),(1340,2547734),(1341,3691397142),(1345,1139544860908757149),(1347,109412398870107956041179215),(1348,136905372786864),(1351,48384350666777),(1352,1139540460647653546),(1353,238052656554043),(1354,38689205310399632647012378),(1355,41376907115493029329946129243985944636),(1359,1572929),(1361,1094478076094881962),(1362,103366643605651),(1364,47832447205402),(1365,108203104088588605979025455),(1367,157236001693722),(1368,8670996634326321684648),(1372,8590647321),(1373,111829881506892948957519927),(1374,8590147606),(1375,9335169527061702738093),(1376,396364600662482970),(1378,68915893012529460567990425),(1380,563016480385097815),(1381,1837523629186318402),(1384,1040455772629557383),(1385,1121530463808970968),(1386,1558296054712582203),(1387,16175169641),(1388,8634058124477018112058),(1391,873804443132747949),(1393,106114684551229),(1394,139104597278893),(1398,8590680093),(1400,7158129430352400441490),(1401,66526292623385),(1402,21475827777),(1404,19193618461),(1405,1085473625619144864),(1406,5132066196407620016681475903127746),(1407,626472924218563573681246240962),(1408,563013732679901244),(1412,9335079443521531822237),(1413,5608328165147517059159),(1414,986394433817034909),(1415,1139543212715376813),(1417,1085494518957662409),(1420,19193880605),(1423,1139544311555645621),(1424,19193847863),(1425,8929066404872709161106),(1426,1040445325121503367),(1427,170436315242518),(1428,9335174029561348718773),(1431,1558304301049856011),(1432,8389140539),(1434,70729097265498520244568235),(1435,76171182131326297667141807),(1438,8560329705972183711912),(1439,8929061901822569136274),(1440,9150454359204419666040),(1441,75264044855605821913292971),(1443,9187505488733838868674),(1446,1139547609687875765),(1447,15571148995),(1448,8929070911221921120426),(1449,576524531696156754),(1451,132506990420143),(1452,842273746773524627),(1453,1116991675178483841),(1454,76171182140359338062487722),(1455,8486484144393913065499),(1456,1896072624640639014),(1458,130304678666394),(1459,132506990272685),(1464,1121529911972421813),(1466,74962256293718160435437736),(1468,1139544862318100653),(1470,9150670534185087017089),(1471,119305401016411),(1473,8855491099955487432747),(1475,8670987639222433071242),(1476,58639839069350577686372486),(1479,16107815008),(1481,103375185313602399407587406),(1482,121510666248348),(1483,932341891634348167),(1484,1139516821147631786),(1486,1139544860841705629),(1487,1116978479696125980),(1488,517250467903357363642553964616033355006018),(1490,1121529913046376658),(1492,8929066404873044705419),(1493,851282596369686674),(1494,8633913992795529773222),(1495,1094477525197996179),(1497,8523413684433464967302),(1498,1053944573828915243),(1500,1040450824424702118),(1501,1040445325188653191),(1502,111829918476942290041921591),(1503,108202698242201286385262615),(1504,9298212975316300472413),(1506,127008760782983),(1507,1139547611231699154),(1509,1035927976296177703),(1511,1121528813870399654),(1512,113813010628679),(1513,139101979648157),(1519,113262583488576),(1521,8590385177),(1523,1540279456911474743),(1524,21475762241),(1525,927843788289327131),(1526,837768498281513018),(1527,8412526042313250930856),(1529,113262180704314),(1530,7158183480145401471146),(1531,7158183480145401471149),(1533,9335169527061367193780),(1534,864790096045736000),(1536,824256600088977543),(1537,1117010367815032890),(1538,12885549120),(1539,8043645166094993940544),(1541,113262583357504),(1542,13825998912),(1543,102816283992218),(1545,1094503917638443174),(1546,12550840490),(1547,1099011912359174291),(1548,11745444009),(1553,6862977020473640075402),(1554,16108003425),(1555,138552290541665),(1556,133054732320865),(1557,139104395583661),(1558,1139539913509134509),(1559,1139539913509036205),(1560,12482895930),(1561,842269349196808334),(1562,4722884429816101527578),(1566,16644964374),(1567,116006597615641),(1570,100617462005910),(1572,1026919682631098536),(1575,968374537145409671),(1576,98967590600800),(1578,9297978721614351261750),(1579,4746653355894328173782950527434919),(1582,1085468127255666827),(1584,136353267253345),(1585,1139547611231781052),(1586,7600878270131204579382),(1587,8486321992267675230262),(1588,10201473048),(1589,9335151511563211866284),(1590,626471413208682846405227020459),(1591,9335133471323024957615),(1592,113259899002904),(1593,13825671192),(1594,71032730812578761746538634),(1595,1058470170803527855),(1599,932341341542989959),(1600,1040455770549117063),(1601,96768768532615),(1602,1085496717980590253),(1603,130303873360038),(1604,37480390175752495265579036),(1605,128655344132265),(1608,53332488683585),(1609,136905372336297),(1610,1139544862318485692),(1611,73753441096000287909757084),(1613,138553162956897),(1617,16913465473),(1618,9150404799260976144438),(1619,74959009283906837427200087),(1621,117657945710681),(1622,136353804386393),(1625,16644685944),(1627,96768768655499),(1629,128104850071694),(1631,76473598022154291630325941),(1632,119311374590104),(1634,9298276039463032750258),(1635,73146875099735434166681735),(1637,13208386729564038815782),(1639,581900129672843494267743715462),(1640,8744810635517526139046),(1643,4929100957977402469016370397888576),(1648,16175112368),(1651,9150666051479267508390),(1652,13825351758),(1653,8707921672960638042284),(1659,1116991675178483832),(1660,103372086783084842814472214),(1662,13355924648408021327914),(1663,9150670528137773056152),(1664,139104395591853),(1665,981870491076845706),(1666,121506840666264),(1667,68915893012529460567990440),(1668,132502896615595),(1669,86447494243346115463979099),(1674,13651113095330339184727),(1676,133605830647955),(1681,124806650757288),(1682,8412557571359201657000),(1688,8670843516337842946223),(1689,70729798237268071574225031),(1690,70729798237272470224715911),(1691,8412557569709665730702),(1693,842270998598623371),(1697,9298240006267967250602),(1698,601692661014597148005957599258),(1700,1396179110363324438),(1701,1022419931495760042),(1703,136904432951468),(1704,136904432869548),(1705,1139513522210095258),(1707,846779546028318867),(1708,76473745663672971553325268),(1712,927840490828922958),(1713,9187564043226314096814),(1714,119857236893723),(1716,69520134529876093897367686),(1717,1974501),(1718,70730203930466475263279151),(1719,981897975645864011),(1722,1035926881885814886),(1723,133603750527158),(1725,9150620988537844391975),(1726,76473450479738995181469900),(1727,136354072633434),(1730,170430141227046),(1731,1288061932712206361),(1732,8966176069101918019757),(1735,856730678146176996341057290266),(1737,238050106335258),(1739,120402966142999),(1741,16711983320),(1745,138555110088899),(1746,1121509568456892494),(1747,1099011913835569335),(1748,1067480117562171565),(1750,29058883643),(1755,1914089222441812010),(1756,932341891634380939),(1757,8523413693231168536719),(1758,70729761343779924155121798),(1759,1558296054712647739),(1760,414381199000559638),(1762,132506923163821),(1764,8966135553199758000274),(1765,1121528813870096557),(1766,16643784769),(1768,1693419988130340967),(1770,132506654941360),(1772,8389402646),(1774,14362869846),(1775,105559626563648),(1776,1139543211708489904),(1778,991297),(1781,6510092348),(1784,126457662455905),(1785,23690174493),(1789,133055604736097),(1793,9187573055923462799541),(1795,70126220951324129169359015),(1797,8412557571358731739286),(1799,113261778665640),(1800,8965680623108684783675),(1801,9335115471218233794738),(1803,129756197945441),(1805,1139543211641364653),(1806,842259452384034912),(1807,8634004020802041372698),(1810,12012937241),(1815,569517707998579937309006938246),(1819,1932094823784398907),(1821,68916815340722098231640220),(1822,4722803382617142648891),(1823,157244793290811),(1825,4722803382617142648861),(1833,576514084724908058),(1834,119857237680263),(1837,175929444278332),(1838,1103507265045233832),(1840,837769592356388891),(1848,9335174031210683146397),(1850,93698687838172068329078806),(1853,990912328102002771)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082629 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf742548aa50e1d 0x1ac184836080d7 0x16429b855f0b0e 0xd240d281a300ae) (w 0xa8400e896104fe 0xba4230804915be 0x348c016845d090a 0x9c022868702a6)) (q (w 0xf741db85768093 0x7241cb84a10a86 0xaac0d380d91a06 0x11740be8d3b04fe) (w 0x303c0a9814b004e 0x15c00e803880af 0x117423080491946 0x54c691802d0296))) (q (q (w 0xe601380450d0e 0x328c02b801d01d9 0x303c05881530296 0x21b441740498ef2) (w 0x36c2f3867d150e 0x20b43f78815003a 0xaac4da891480af 0x1ae413f882f050e)) (q (w 0x11ac024805702fa 0x9c3438c0f0162 0x11843f7845d102a 0x1de40a9814b106a) (w 0x9c6918039105a 0x205201cc045005a 0xa6c6f540499c3e 0x11a4086886d173e)))) (q (q (q (w 0x25bc32f8d8f06de 0x12407e85e710d6 0x2a5c3fe4057936a 0x1b5419287650d92) (w 0x12402b87f70ffe 0x7d400e80cb11f2 0x1a24453819d136a 0x2c42308039005e)) (q (w 0xb40a5845d181e 0x11434381531a46 0x26d4071802d804e 0xb403b403988ba) (w 0xe412d8ca308ba 0x98c43689ee8073 0x118434380390b2e 0xe60138d23005e))) (q (q (w 0x98a022c4750371 0xbc2cb8b8f10da 0x25bc65183168093 0x26d43038ad504b6) (w 0x1e5c4168d6f0092 0x1143438039102a 0x9c691846103a2 0xe6016845d005e)) (q (w 0x5d42f3867d19f9 0x1fbc3cb882d1c7e 0x174c0a04049902a 0x5d40178cfd0ee6) (w 0x15c6d6868280af 0x15e0248bf31436 0x15c41286051bb1 0x126017846b0092))))) (q (q (q (q (w 0x17a202bc02f02b1 0x1a9409b805996c2 0x38fa035c8510f12 0x20ac3cb8bcb00b2) (w 0x1484256806b0b66 0x15c4b9850103b6 0x1e4202bc45d005e 0x1dcc2e980598282)) (q (w 0x12423a80570fda 0x118401c801d0196 0x9c691846b08ba 0xf7201cc02f005a) (w 0x98c0568309014e 0x14dc2b1868705fe 0x169c4fd85050a1e 0xe415b891d0b52))) (q (q (w 0x12141748153005e 0x19d201cc0271a46 0x1da024c9fb035e 0xc8202bc01f057a) (w 0xfe417f849d0942 0x169c2878c870ac6 0x121417480570b52 0xb422e801d0072)) (q (w 0x54c0138d230d0e 0x1ffc13d87ac80af 0x1de0e9894680d7 0x2563c883890f59) (w 0x1dc70b8523171d 0x1fbc04a87fe814f 0x252c2cc85cc815b 0x2b644c985e712de)))) (q (q (q (w 0x7c4da84990d16 0x1e5435587b08167 0x3cc05480f081a3 0x72c0bd8af10166) (w 0x29c279866f0362 0x15c03b82e902a6 0x348c0168039003a 0x29e230845d004e)) (q (w 0x10d44168a870fdd 0xd142cc80c501a2 0x197431086ad0cfa 0x236a054c01f1132) (w 0xa2c11480c5150e 0x197432d867d068a 0x72424e85210152 0x29c14381a1035e))) (q (q (w 0x1184343805700ee 0x9c691846b08ba 0x15e00e8039005a 0x16a403589030189) (w 0x1146e281ab034e 0x1174230801d00ae 0xb40138d2302a6 0x1643b940458072)) (q (w 0x118400f83710fda 0x11740168039008a 0xb422e8045028e 0x185a022c039003e) (w 0x309a02bc1530092 0x11fc41a40599c22 0x16660280c300b2 0x20943ca8b310f61)))))) (q (q (q (q (q (w 0x30c400f8996814f 0x197405380ad0153 0x117402b80a788c2 0x12640758ad880af) (w 0xc441ee80ab01e6 0x45c0b681a30342 0x168c03b8cb70392 0x14e429e8205046a)) (q (w 0x36a40a78945024a 0x54c22e846108ea 0x1de04b801d05d2 0x371403580591495) (w 0x15c00e80770d0e 0x348c0168039008a 0x166230845d004e 0x1643ca80a90f21))) (q (q (w 0xb401c846108ba 0x69c1c98a0480b3 0x141429c85a9189e 0x1dc343805915ca) (w 0xe40228057003a 0x54c2308d23005a 0x59c4b24027804e 0x9c0b389bc805b)) (q (w 0x1ffc26f86c0804f 0x10d43ff40398fda 0x11840138946808b 0x1e5c1438882804f) (w 0x15e35582cb01fa 0x226431080270f66 0x328c41a88c5129a 0x9c3bc844304a2)))) (q (q (q (w 0x253402b40599946 0x1ecc44c88c50c42 0x20d402c8027005e 0x159426140579946) (w 0x15e013815300ae 0x90c00f82550901 0x15e02b802704a6 0x54c2308a09184d)) (q (w 0x309a02cc057004e 0x9c23080590aca 0xdc401c405980ae 0x117423082530b1a) (w 0xe602c8057004e 0x1660fe829f192d 0xe601c8251004d 0x1ae01381530985))) (q (q (w 0x1de22e8039014d 0x150c03b83970061 0x89c111821b00d6 0x325a035c02708ba) (w 0x1de0fe82270446 0x1e9204bc5651505 0x8d407940a79c22 0xdc402b4037806e)) (q (w 0x29e6f280a68153 0x1fb43ff80950cb9 0xe402b845d08c2 0x7f40a9806b012e) (w 0xa0204ac0a9004e 0x7c04a82a70bae 0x2a6013806b0072 0x342a022c0450fd9))))) (q (q (q (q (w 0x7c462894d0152 0x9c03580970072 0x2ae22e805702a6 0x1ec441286ab0f29) (w 0xe40358153012e 0x2b6054845d004e 0x150c1be83711251 0x1e2c05387a68167)) (q (w 0x2cc00f8561132e 0x226431080ad0156 0x54c04b8095003e 0x9c02b803900d6) (w 0x9e054846108ba 0xf2201cc1d71019 0x26240e740578606 0x13a433784f080d7))) (q (q (w 0x14d40f28944812b 0x25e294846b08f2 0x17a053c08f0efd 0x29a054cddd005e) (w 0xf2c1e48be718ca 0x1ab44b784d68157 0x30c44c831700ce 0xc0c23686b680cf)) (q (w 0xc65528030815b 0x1be141806f04fd 0x1052059cd651385 0x157452c40c5880e) (w 0x1be414687ac81a3 0x17a44808d4881bf 0x3ae730877681c7 0x151c49c81e501ad)))) (q (q (q (w 0x3c00987cb14ca 0x7c174800905ce 0x2c6459086f081af 0x3c6047878681db) (w 0x1d418385f30bb5 0x177c05283a7042a 0x3fc57985e900ca 0x20439e801907d2)) (q (w 0x19611384c28033 0x15d203ac45d0135 0x253457c409b8a52 0x366c111816e814b) (w 0x180a079c9fb01a2 0x6bc6284101927a 0x319c3c041098446 0x45e2f5801c821b))) (q (q (w 0xf8209ac8cf0ebd 0x124079413f94d2 0x50614f8aa281e7 0x1f540a082590e21) (w 0x15243ab41478aba 0x54e22f87b08293 0x55e3d883850c1d 0x19ca0acc02f11f1)) (q (w 0x90428c416f805e 0x22c453186cf0496 0x7c2d6802f0f6e 0x53463f8053039a) (w 0x54a0c3c02f0e3a 0x1e2c0c3802f0186 0x5640654153805e 0x239a0a9c15302b3))))))) (q (q (q (q (q (q (w 0x54c38e815900a6 0x28c20c3c02f0f5e 0x13cc0ff842f0b1e 0x280400084db00c2) (w 0x1ee428886bd0662 0x1efc23d852b15a2 0x1c6c3d4801f0456 0x1eec13380170f5e)) (q (w 0x85c2a4802f0f62 0x88c17c804e80c3 0xe641d783b300ee 0x13e6d38c011a6e) (w 0xbc3db81e500c2 0x31fc0be816d00a6 0x13a030c549029a 0x5f4029802f0406))) (q (q (w 0x15c2027c14d18fe 0x13c23d8ad114e2 0x1edc00f854900c2 0x19443dc4061805e) (w 0x7c3df847b15a2 0x13a03bc02f0f76 0x13e0a6805311fa 0x1efc1c2806100ed)) (q (w 0x1ebc3db87b1009e 0x61c0ac845f005e 0xbc3d7871d02a6 0x13c0178a9e809f) (w 0x1861d680ae809f 0x13e0028003009d 0x205c4208d151009 0x349203bc48308fa)))) (q (q (q (w 0x2be243823d02d6 0x20544188b0b1005 0x566598883482a7 0x1afc1e541878f2e) (w 0x6560028cc6831f 0x34d2030c3b300c1 0x1b427d41a38006 0x80c5328dc900e2)) (q (w 0x16e42d984b08353 0x1446b441b1803e 0x74c0e441b78006 0x7ca0dcc14d02fa) (w 0x5ac67341bf8066 0xea42c941c5894a 0xa5c5658553113a 0x226435686210592))) (q (q (w 0x656049819483c3 0x2f3a0f9cb5d09d5 0x21ea0fac8811a46 0xb5468342098102) (w 0x33841288bee8423 0x86656282d8842b 0x5f4150806f12c5 0x102467082190206)) (q (w 0x8640b582148433 0x328c2eb42198a4a 0x864131821b0ace 0x1634292816b005e) (w 0x17aa10cc219020a 0x86464984b71686 0x8662928ce1005e 0x290457d816b17dd))))) (q (q (q (q (w 0x149410c822999c2 0x1b6c44d88328433 0x350c59b42358ef2 0x20620f9c18b03e6) (w 0xeec2f642378102 0xbc5f187848477 0xe2a124c01d0dce 0xeec418425f84a6)) (q (w 0x2a7c3df42498492 0x31bc5a842498492 0x862130c02f0316 0x1f5c322421983b2) (w 0x4840b28bac84e7 0x8ee11d883084ef 0x23c40784611851 0x9ee41883bb1356))) (q (q (w 0x9ec3c287391c15 0xeec462894d1086 0x37ec410427b9062 0x9ec3d180c30517) (w 0x4fa13dc8310476 0x1184410880f0182 0x1cfc614837708be 0x20c411d88410fc2)) (q (w 0xeec462894d14da 0x10bc032413f9062 0x10d4145429b827e 0x4fe4318831027e) (w 0x23843c2428b8536 0x16ea158c02f0537 0x20c44ce83f1085e 0x93414d42bf8dce)))) (q (q (q (w 0xac43df82bf10c2 0x20c41dd88c5129a 0xa2c4d8827b0dce 0x31c3d1413f827e) (w 0x210c05b80c30e12 0x149442d40b78492 0xc0c24b836f095a 0x23c3c2814f109a)) (q (w 0x117c22e87fb101e 0x26ac51480b71042 0x6840e4812f1236 0x8ec1dd8249034e) (w 0x2de09f81211062 0x216c68088d110c5 0x1b9c2cb87bf06de 0x1fec05a87090106))) (q (q (w 0x208422e880f08be 0x4fc5fb87a30186 0x8ec3f180b70492 0x20c41dd88990c42) (w 0x2de41883bb1356 0x2dc0e9876310b5 0x13c205bc249027e 0x2512063c1cb06ce)) (q (w 0x69c6a5413f8436 0x26541358a5a8477 0x926162801f157a 0x1d140e98c1517f9) (w 0x9ae0a781c9005e 0x53c0e4823b04fd 0x1eac0358bde8477 0x9ac3de814f0402)))))) (q (q (q (q (q (w 0x1c72135c02f0316 0x8ec03483390c3a 0x62c13589450ebe 0xf6c434426b805e) (w 0x2ff428e8241131a 0xbc27681eb03c6 0x30640a781c9128a 0xbc38e898f0082)) (q (w 0x117c0ab80b683c7 0x6ac191805512da 0x22420abc00b03d6 0x15213dc7b10882) (w 0x150c1f4827b08be 0x2ff412182270f82 0x2443d786cf02ae 0x78c005806d0132))) (q (q (w 0x53c4c781c91832 0x1ec017826b0f16 0x9cc3d94099928a 0x139c3e0842d085e) (w 0x7c22f83131aa2 0x4c43d7818100f6 0x1c74034806d029e 0x251404c87ab031a)) (q (w 0xf9c3d94069805e 0x78e01787af02af 0x1a40f1897104f5 0x4c403d826b0f16) (w 0x1b3c3d5806d029e 0x2640c6871d0122 0x160a034c02f128a 0x35443e083e90a9a)))) (q (q (q (w 0x12ac36787af095a 0x24c6278c230952 0x1a400180290042 0xbc00f894500f6) (w 0x2cfa014c26b029e 0x1a6135814f02de 0x9940b5890f1319 0x28c014802f03ee)) (q (w 0x15e401787af00d2 0x117c041827a80d3 0xe43de83730f5a 0x9345fe81810392) (w 0x1e2c0a787b703ee 0x1f0413587af0052 0x83a036c02f00d2 0x1a43e0806d0486))) (q (q (w 0x55c017826b0052 0xd2034c02f0f5e 0x1eb422f87b1070a 0x1ef40e2846b06e6) (w 0x1edc0fb8039049e 0x7943c584d3029e 0x1d3413580b70052 0x9041074035805e)) (q (w 0x1b3c3d78029006a 0xbc3a6826b00d2 0x86c1258ab0806b 0x1a436780350392) (w 0x1d34014814f0f6e 0x5ac66b4035805e 0x53c01781c91902 0x2ff40d5896c80d3))))) (q (q (q (q (w 0x7e403481690a32 0xbc3db8c1308ea 0x1c42036c029029e 0xbc01487b70436) (w 0x1ef42308bde8127 0x59c017809303a6 0x18fc34981388127 0xc043d8831712d2)) (q (w 0x1eb4235898d08ba 0x1c44230838d02d6 0x72410d816d0302 0x1b405b80350126) (w 0x9ac3c5802903ca 0x1d340a787b7003e 0x148c0e24029805e 0x1d34014847b029e))) (q (q (w 0x11746034035805e 0x53c3d6831306ca 0x271418080290f76 0x1eba036c02f0e9a) (w 0x23fc036830d13ae 0x1b3c2d686bd1162 0x53c00f8035049e 0x1d34014847b178a)) (q (w 0x53c0e18cd1005e 0xd6017874d0052 0x1ac4005843b167d 0xa40a7801f006a) (w 0x320a01ac02f0e9a 0x34940578b89139e 0xd40be827904fa 0x23bc0a787b70f56)))) (q (q (q (w 0xbc3a6802908f6 0x1b63398944806b 0xd6017874d006a 0x1eb41868ab90f5d) (w 0x71412786cf06e6 0x251410d80390f7a 0x11ec01a81c902de 0x1d340a787b7003e)) (q (w 0x1b201ac02f0052 0x14c028871d040a 0x1b6017874d006a 0x90c126886d03e9) (w 0x90401388688127 0x15465b81d3001a 0x8601780210f6e 0x1da41f183271595))) (q (q (w 0x1ebc4b4847709ee 0x335c2358017004e 0xe40e4806902da 0x25143c581e50436) (w 0x12b40b58021149a 0x1ea438d87b7003e 0x1eb401487bb0f6a 0x1d340a7803500da)) (q (w 0x1262010c02f0f82 0x21a403a845d006e 0x88c1128241128a 0x74c527800d03f2) (w 0x317465b803f007a 0x844c6802500aa 0xd40bd80290f6e 0xbc036874d029e)))))))) (q (q (q (q (q (q (q (w 0x289c01787b70126 0x86017806d0f5a 0xbc3de802f126d 0xc230809e806f) (w 0x25141208c0d0016 0xdc0eb8bfd03f2 0x840e6898f033e 0xbc3a68035029e)) (q (w 0x369c61f87ae8017 0x1b3c00586b10262 0x90c11382410f82 0xdc0eb8bfd03f2) (w 0x844c781cd033e 0xa43a6814f0f56 0x2c02005c02f006a 0x9dc29240218a96))) (q (q (w 0x10c421989528053 0x1ba41ca86e4806b 0x16cc37585b90b7a 0x1f541138cfe806f) (w 0x2b7c326802f004e 0xa945fa827d12ae 0x26b451b88ba807b 0x31ac2a485e9110a)) (q (w 0x193402f8d31007a 0xa9407d895715be 0xfe017879b0162 0x1b9437485b71579) (w 0x1934058803d007e 0x1e6c152895715be 0x1d6201ec027005e 0xc0c2d0403f805e)))) (q (q (q (w 0x329401f8983151e 0x178c4ab864d0e7a 0xa94013805f03ca 0x2e5c012859f005e) (w 0x257430c81e5119e 0x2fd40c481c7007a 0xbc152895715be 0x15943ea4025804e)) (q (w 0x8fc0b1827d0b92 0x73201ec2a512ae 0x2fd4013803d004a 0x238c012c2a515be) (w 0x160201fc58d15be 0x24b42f48491110a 0x1f642a480fb1582 0xf413e84ab0faa))) (q (q (w 0x3c65387e705c6 0xba41738bc70012 0x238c36980850026 0xfc3b8805f0b1a) (w 0x1c42004c0b1005e 0xf613f8c190282 0xf40048e2512b9 0x255c2c688e30da6)) (q (w 0xfc0178771054a 0x2c40f28aa88013 0x4840be861904fe 0xfc004802f0ee2) (w 0xa944ab802f00be 0x5042b28c6c8013 0x7640ea81d10b92 0x31da004c2a50012))))) (q (q (q (q (w 0x98201ec2e905ca 0x241528c6b054a 0x2534557403f83b2 0x2c44d688c50ea2) (w 0xfc110856b0502 0xa940ec81d50b92 0x19201fc02f00be 0x26f42e489c91a0a)) (q (w 0x163415288e305b2 0x1c8c507818b027a 0xa94004803f005e 0xfc0be85e0807f) (w 0x1802004c02f0012 0xfe06585bd1796 0xfc3c182750bfd 0x16f43bc403f8196))) (q (q (w 0xdc36d40698f06 0x32c3cd881880db 0x5b40d28bfb04b6 0x24152802f0bc2) (w 0x15744dd4075824e 0x291a049c02f11ca 0xa9401782d90eaa 0x2400e4099824e)) (q (w 0x98c68289fa813f 0x2645288121024e 0xa9403a809f0126 0x138c0a34075805e) (w 0x15746318c6b0842 0x1d41528957005e 0x9642e44093872a 0x97a04cc21b00ea)))) (q (q (q (w 0x264140827f1a0a 0x205204cc2a512ae 0x2d4204fc81f0b7a 0x32c1528b4d0b7e) (w 0xbc004879b005e 0x115204cc0990126 0x240473a40af805e 0x3fc46385e902da)) (q (w 0x104c4114131826e 0x7fc20f881b103e 0x1f54058842f016e 0x86c4e489ad1446) (w 0x17c5238177044e 0x32b400482a5005e 0x7f43ea41398132 0xbc3cd41418aca))) (q (q (w 0x20ac0988778828f 0x2401780cb054a 0x645474157828e 0x4140708131109e) (w 0x32b409c80cb054a 0x24017805f0132 0x268c4d54019828e 0x193c45888e08273)) (q (w 0x6409c8303079a 0xbc02f8099195a 0x4c43704019828e 0x2406582a50032) (w 0x117c3bb4019828e 0x17c4c286cb0176 0x64017809902ae 0x4c422d87728263)))))) (q (q (q (q (q (w 0x26140a3805f195a 0xbc00c877f0132 0x2be0bb80ae8033 0x1b62098c3ff1045) (w 0x16e40984139873e 0x13940a981391356 0xbc004805f020a 0x50405b8099195a)) (q (w 0x4c449e85c88263 0xbc3cd801900ea 0x1b6c0428cf88033 0x643cd8c3c8263) (w 0x2ba00cc02f0132 0x2640178a470012 0x1d435d82a50032 0x1dac0ba88548033))) (q (q (w 0x1d606586f10f02 0xe545c185bd1769 0x6c203ec0cb00fa 0x29e46a440998b7a) (w 0x26604c882c815f 0x1f43cb85b30ec1 0x2640ba81b5003e 0x31442d9874680fb)) (q (w 0xe5412c82530273 0x17220a0c01f15f6 0xa9416c8c1502ce 0x7c57d81411946) (w 0xb6418c8b508283 0x25cc4d682a51652 0x7c017807d0282 0x9c5a8414182da)))) (q (q (q (w 0x26b415280191652 0x51e00f802f12e6 0x9fa0a9c07d02da 0x5b439e81e50b56) (w 0x28c0a0801f00fa 0x20ac2d9885080fb 0x6d400e86da8147 0x50400e80368283)) (q (w 0xde03e801f036a 0x125203ec29f0271 0xbc3bc89850b66 0x96c3754141803e) (w 0x1b6a0abcca3003e 0x328c0ab85b304b6 0xdc0a04157803e 0xa8403e403782a6))) (q (q (w 0x1b400f407d803e 0x1de42d9878880db 0x1b20a0c01f005e 0x122c72e4153803a) (w 0x5be590805e82d7 0xbc10585b10419 0x17a0bac21b003e 0x26140ba80271476)) (q (w 0x7940da802f072a 0x9c02f4175803e 0x1a0c309822f010a 0x1cc5e3846b09b6) (w 0x13cc33781470d1a 0x26410d81e518c6 0x1b412c802f00d2 0x5de00f89ad04b6))))) (q (q (q (q (w 0x161c59e8081007d 0x82c37685c911ca 0x96c036817708f6 0x5d44d6806904b2) (w 0x79401b81b5005e 0x28a01fc01f0436 0x4e44e6813710da 0x25cc651814104b2)) (q (w 0x79401b801f0436 0x16e43d2403f807e 0x11740b741758f2e 0x253400f802f1ada) (w 0xa1c01b82710c36 0x26140ba81e5007e 0xbc15282b9072a 0x28a0bac03f003e))) (q (q (w 0x279416081371b96 0x504651828704ce 0x1e5c2d987a682ef 0x15cc04081568313) (w 0x7c03e893d0146 0x50401f81e5006e 0x28c49e813880fb 0x27940bb8137056a)) (q (w 0x5d40a0807d0312 0x87414381e5003e 0x2f1a03ec099007e 0x2eac10580731a9e) (w 0x26b44b982a5056e 0x1f410e801f005e 0x404292403f807e 0x96c0dd806c80e7)))) (q (q (q (w 0x328c0a08137006e 0x94c039407d803e 0x7c01784b71ac6 0x1cc03e80a280e7) (w 0x2da039c1b51946 0x24244c3407d8a8e 0xe5401781270242 0x1f4c2dc87e68147)) (q (w 0xadc1598b5a8203 0xdc40c4137803e 0xe5401789850102 0x74036801f00e6) (w 0x9c00c4073836a 0x2c44ae4141803e 0x7c01782bb00ea 0x1d601f8037036a))) (q (q (w 0x1e5a0abcb351731 0x1bfa0bac7a10b7a 0x25ca0bbc7070b7a 0xdc2e7418980e6) (w 0xe8c2de8c50831b 0x20ac2de884a8363 0x71670384a48377 0x71403985870e91)) (q (w 0xbc0ba860d0376 0x1cc18c847b016e 0x7c0da803f02ae 0x2e5472a8e2e82af) (w 0x3941ce8b3d0062 0x384c0a585890b0e 0x694472847b08c2 0x645cc814112ba))))))) (q (q (q (q (q (q (w 0xc600f8259005e 0x39604080e30411 0x2dc0a5c45d013e 0x7c12d806d004e) (w 0x370404f41a580e6 0x27ec1be842f0836 0x2bc05b41bb91e2 0x69402f80850376)) (q (w 0x6c4036803102ea 0xb6412c825304b6 0x6d400f802f02ae 0x1f62018c073007e) (w 0xc404c4085969e 0x1d607080748063 0x7c017803100d1 0x1d4378403180e6))) (q (q (w 0x7c01882b9005e 0x2be6a7896a80eb 0x5d40f6818d04e1 0xfc01b80af016e) (w 0xa9415b828700e6 0xc603a801f0062 0x62401880731359 0xde1be818e8063)) (q (w 0xfe12982930271 0x2da039c2530361 0x96401f407591e2 0xfe00f83950062) (w 0x1ce00f825900e5 0x52c0ba81850dd9 0x9c03680b700e6 0x1a401881b5003a)))) (q (q (q (w 0xfc4b9801f005e 0x113c50f8176815f 0x5d4017805f00d2 0x14142d480af0032) (w 0x23d42ae80b7056e 0xfc4b9801f0062 0x2ef471b869681c3 0x10bc070809f070a)) (q (w 0x15242ae85a9016e 0x1a415b88f50a0a 0x5d4017805f0062 0x7c4b980af0032) (w 0xfe01f8073007e 0x26140da823702a5 0xd54276816d005e 0x255c64a83b905fe))) (q (q (w 0x21c09b85a90202 0x328c4d684fd003e 0x13f450b8031007e 0xfc4d680311946) (w 0x109420b8d7e810f 0x17f44ae896f0162 0x77445a816b19d6 0x18c64a842f03b6)) (q (w 0xbc4c281b50b52 0x21c4d184fd003e 0x23cc19189f302da 0xc401f8ca3135a) (w 0x2bc15282c6815f 0x26b401881b5003e 0x18ea057c03f1946 0x26b40188ca3074a))))) (q (q (q (q (w 0x386057801f007e 0x384031869b16f9 0x13f404380af08f2 0xc401f89ad1946) (w 0x2d5c4d64031803e 0xfe00f80310196 0x33840808b090209 0x2d6c12881d905b2)) (q (w 0xc4065801f0a16 0x7646ea803f135a 0x26b401880cb003e 0x142c5ad82270b4e) (w 0x3342043c9ad007e 0xc4065802f18ae 0x11b429840af803e 0x5044ae80b70162))) (q (q (w 0x268c2f5816d015e 0xbc5ad821b010e 0x7c0ec80630132 0x142c27980310196) (w 0x7644de89ad007e 0x7c01880cb135a 0x3943918174807f 0x1a401880cb0a52)) (q (w 0x21e00f802f072a 0xdf44808b2711e1 0x5d41048dc10bd2 0x27ec472842f028e) (w 0x20404380b70aba 0xbc0d8806900da 0x96c129839504b2 0x318a043c01f007e)))) (q (q (q (w 0x24b405b812f19a2 0x5d46c380b501c6 0x96c036808103a2 0x32c12c83ef0362) (w 0xfc1ca80690062 0x51a04cc01f005e 0x2be01880cb02fa 0x113c0248a2f016d)) (q (w 0x2bc0ba809902ee 0xfbc0d8825b00da 0xbc0438069013e 0x7c01f839504b2) (w 0x1b61ca807280d3 0x13201fc01f007e 0x13b42d480e706aa 0x60428281b311ba))) (q (q (w 0x1a401f894303a2 0xfe00f80310196 0x13601f8de11359 0xfc034c2b700d9) (w 0x26b2026c04d003e 0x134497864d00c6 0x32c00f803f056e 0x7540d8404d8062)) (q (w 0x32c026806383b2 0xfc15982b70062 0x18c065404d803e 0xfc15982b70062) (w 0xa409b4063803e 0xc40658063135a 0x7c01f82a5009a 0xfe00f803f00d2)))))) (q (q (q (q (q (w 0x2da026c2290a49 0xfc6514063998a 0x1b62a080b680d3 0x32c0ec802f0ca9) (w 0x1a4544801f0062 0x7c01880cb03b2 0x43a039c03f12e6 0x25ca043c1330276)) (q (w 0x114405b403f807e 0x94c33785228133 0x7c01f81d904b2 0x1cc03480310196) (w 0x175a018c5ef003f 0xa1c2f2403f803e 0xfc1418b410f82 0x1184408808f00d3))) (q (q (w 0xa14100878700e7 0x47a01fcc19007e 0x69c5028db900a6 0x1f9c452828319ee) (w 0x204204fc03f1832 0x1ec23081bd01e2 0x306442281a700d2 0x1a63f3803f15e2)) (q (w 0x34943c38c1900e5 0x1a413f8c19108a 0x9fc03580ef013e 0x1f9c01f809f00d2) (w 0x1a600f8994807f 0x7c4d5406b850e 0x17b204fc08100e7 0x2ebc05b40af803e)))) (q (q (q (w 0x38e01380b681c3 0x1e1a072c08f00e5 0x1cc03d808f16b2 0xfc0e384611022) (w 0x32cc02880530cd6 0x21b470181f481cf 0x7c21b8e4281df 0x9c3d786f51bbe)) (q (w 0x7c57640f18f66 0x6ac5fb804a8203 0xba469187f30b4a 0x132013c0270126) (w 0x13e4357404b83b2 0x348a026c01f0872 0xfc434f4093854e 0x7f405b410f803e))) (q (q (w 0x4de2b080b68267 0x2da09cc565016d 0x150c05b413b8a7e 0x51e2a280b68283) (w 0x2da0a5c475016d 0x14a423d4153919e 0x5ae29c80b682af 0x2da0bac01f08d1)) (q (w 0x7c2bf41778aba 0x62600f857a830b 0x16520c6c01f0af9 0x80c05b418f803e) (w 0x6ae10380b6834b 0x11e20d8c205016d 0x14a452441b38a52 0x6f600f8a6c8377))))) (q (q (q (q (w 0x2da0e2ca65016d 0x7c54a41d5949a 0x78e00f863e83bb 0x22720fbc01f1131) (w 0x7c2d641f9803e 0x80600f891a83fb 0x2312101c01f062d 0x7c35e4205803e)) (q (w 0x82600f8734840f 0x2af2105c01f12d1 0x7c5d0420d803e 0x87637b80b6841f) (w 0x2ea2111c8ab016d 0x7c45142258a52 0x8de20280b68453 0x2da11fc01f16a5))) (q (q (w 0x14a455f425f982e 0x98e45f80b684c3 0x2da132cc63016d 0x14a45fd426b9b46) (w 0x9ce5b880b684e3 0x9d600f8d45016d 0x2da13bcd89016d 0x275405b4279963e)) (q (w 0x9f600f8e3c84f7 0x394a142c01f06a5 0x7c325428b803e 0x2ee00f80ba8527) (w 0x22a02dc01f00b5 0x18bc05b408b8a52 0xa7e00f8c348537 0x18a20f7c52903dd)))) (q (q (q (w 0x7c32342a5803e 0xace68c80b68563 0x2da0a1c01f0285 0x186405b42b5867e) (w 0xaee73880b6856f 0x3a215fcd77016d 0x7c0ff40e98a52 0xb0652780b683ff)) (q (w 0x283a163c2e1016d 0x356405b42c98a52 0xb3622b80b68597 0x2da167c977016d) (w 0x7c39342d593ee 0xbc600f860a85c3 0x2da179c01f09ed 0x7c23742f586fe))) (q (q (w 0x77e00f81de85f7 0x7c217ec01f0c89 0x153c05b41f1803e 0xc0629485b485ff) (w 0x2da183c507016d 0x14a4591430989f6 0x7c29480f88617 0x66e0cd80b681f3)) (q (w 0x2da186cba5016d 0x60c05b40498092 0x19e00f80668307 0x265a188c01f111d) (w 0x16405b4315803e 0x35e06b80b680b3 0x3d2068c0d1016d 0x7c11a40f5803e))))))))) (q (q (q (q (q (q (q (q (w 0x1de2948076846b 0x2da0cac5290329 0x4d405b40f381e6 0x7e00f81e0826b) (w 0x4f20d4c1a9016d 0x9405b413d8a52 0x4c62948130804b 0x2da077c0ef016d)) (q (w 0x9c05b40f181e2 0x2de0c387b2804f 0x32fa0c3c6210d31 0x4ac2d485a70a12) (w 0x81c2368db68257 0xc5e3fa87f703c3 0xc6640a83e51045 0xa420c7c28f031d))) (q (q (w 0xc0218ec07b128a 0x1db2180c76d03da 0x24640de431f9556 0xc7c3dd43218f2e) (w 0x11743bb431f8f72 0x1bc41ef81bd086e 0xf7c0de43258ef2 0x1dac0ef86f0864f)) (q (w 0x1c4c3bd843e8657 0x17c0fe88b10ede 0x1de419386f1064a 0xcb63cd8072864b) (w 0x3f2197c9310401 0xd42e180c18182 0xe7c044808d037a 0x7e2198c205129a)))) (q (q (q (w 0xae61ef82b913fa 0x254219dc1e50281 0x11843cd433d8cda 0x61e4358186867f) (w 0xea1a1c14b03e5 0x1f021a2c52303b6 0x6f431083e50d32 0x148c02f81db03ee)) (q (w 0xd140bb842f01c6 0x1fac6f287b2868b 0x180450b8d7a8693 0x16942a48349011e) (w 0x76c0e981a70196 0x76e217850b0456 0x148a1a4c3e50379 0x142c115805f03b6))) (q (q (w 0x76e07181290896 0x2de40a382ad1755 0x51e00982e705d2 0x17c0a385490fd5) (w 0x76c3f387d301c6 0x142c587822b085e 0x69c2938afe828f 0x5dc132844d059a)) (q (w 0x142c09481470092 0x76e1b8803a828f 0xd2e0a381ef0d22 0xd2c1ef81750075) (w 0x7bc0fb865f085e 0x1e2a0f7c21f028e 0x6b4130421f80d2 0x51e0a381ef035b))))) (q (q (q (q (w 0x7be09382ad04e1 0x9c6348839503b5 0x4c21a5c1bd0fa5 0x17c10081bd1262) (w 0xf7c1a58b4707fa 0x237c217845304e2 0x142c094822b04ca 0x1b3a098c2bd028e)) (q (w 0xaf43d9810f003a 0x1f02087cde51856 0x4c408782658eea 0x4c64508206821f) (w 0xc82051c0a3021d 0x36e2087c7a50f26 0x5f42f5417f82fe 0xd8c39442718242))) (q (q (w 0x134c52f8d7d0fba 0xc7a094c50b0252 0xab452180cb15ae 0x4a43ba87ab0f16) (w 0x28a40d9850b0456 0xaf60a384490402 0x9840f78287043d 0x7be22482bd0a16)) (q (w 0x1c0c3dc828d053d 0x13840f7421f96be 0x16942a48300857b 0xa7c0b6828713e6) (w 0xaf43d880b905c2 0x51c224850b0456 0x22a205cc1ef0366 0x169413085490252)))) (q (q (q (w 0x2e437a806b0a16 0x7b41008695043e 0x112405181b303de 0x11cc0d6406b828e) (w 0x16a42d2834500d6 0x8ac2858d01034e 0x8bc00d822c80d7 0x1cac46587188037)) (q (w 0x1dac18a87768147 0x4a625e82ce8173 0x2ee20a3c3e50825 0x152419d41ad8636) (w 0x1ddc22f877283df 0xdc41ef87790d82 0x1a643b6421f8ef2 0x7dc3108395045b))) (q (q (w 0x1de43a9821f0f12 0x9861c28b92843f 0x6f421782b90649 0x1b043c4821f0f0e) (w 0x8b41ef87770ef2 0x1de450681f70c42 0x8b665d86fa843f 0xa7e17b84871459)) (q (w 0x7246dd818102ad 0xae60a78bef039a 0x21617684d10109 0x2a14fc485053d) (w 0xa7c15c400b91f2 0x2b4c11381f4853f 0x20ca0fac1d703a6 0x35ac61242b98c62)))))) (q (q (q (q (q (w 0x78627a81e0857b 0x20a2167c3df1921 0x1ec03942bd857a 0xc0631a886485ef) (w 0xbe617c83350731 0xc6e15e859717dd 0x4218fc2bd115d 0xaf40064011857a)) (q (w 0x1e15e8006801b 0x294a190c2bd15f9 0xaf41fe4325857a 0xcee15e8b08866b) (w 0x2fba1a2c2bd0e21 0xaf4705434b857a 0xd5615e8e3a86a7 0xada1acc2bd1891))) (q (q (w 0xaf43a542b7857a 0xd7e15e893486bb 0x1bea1b0c2bd140d 0xaf41634373857a) (w 0xdde15e864c858f 0x14621bfc2bd0715 0xaf417a4389857a 0xe2e15e888085eb)) (q (w 0x18b21c6c2bd1079 0xaf401c4391857a 0x84615e82108073 0x8b2077c2bd01dd) (w 0xaf40fa422d857a 0x426084852283eb 0x3d2043c0870461 0x1bfc1508797016a)))) (q (q (q (w 0x31440e8894105b2 0xbc129825b04b2 0x94e04f86da8463 0xaf6017877904a2) (w 0x7440e481a106fd 0x3614071805e8343 0x80448081a1025e 0xbc3bc82bd18a2)) (q (w 0x68457180208343 0x31440e88943106a 0x20cc416882f057a 0x95c12941a18462) (w 0x68601787790342 0xb640258c8b0211 0x21a025c1a103b2 0x29ec1068901017e))) (q (q (w 0x20ac13887970402 0x6643bc88270fa2 0x96c36d80811512 0x764017877906ee) (w 0x1bfc5ce8814810f 0x4bc49680b50186 0x89c36d8081175a 0x1e5c6458c5104a2)) (q (w 0x1ac02582d303b2 0x1fba05ac02f0ef2 0x13cc0b6881505f6 0x148c164845d08c2) (w 0x2d435d8009004a 0x1de441687d300d6 0x12c169802f03b2 0x86c586810480d7))))) (q (q (q (q (w 0x20545fb8c51042a 0x12c16987d30432 0x76403589bd106a 0x30c22e8814816b) (w 0x8d4040805f125a 0x12b4128812f0db6 0x1de42928c51175a 0x7644de8087005e)) (q (w 0x17a05fc0b50f2e 0x4163bc845d01ca 0x41440a89b500cd 0x26ec2cb86ff052a) (w 0x20d405a8797017e 0xbc043882d00d6 0x1aec09e802480cf 0x6fc07a402586ee))) (q (q (w 0x137400b83910622 0x97c5fa816d1276 0x37442a485550a96 0x80410188850cfa) (w 0x20cc01288350cb6 0x20bc3e887d306ee 0x20ac133882d00ce 0x12c16982d7005e)) (q (w 0x12c01782d704e2 0x251c19f820c802f 0x1bfc2238103081a 0x6c0f4811b053a) (w 0x1cb41a782eb0bee 0x12340da88270fa2 0xbc3bc82011202 0x13740b682c88037)))) (q (q (q (w 0x6341d484b30036 0x152c2b7802114d6 0x80c33e8201110a 0x94a00dc82f005e) (w 0x1de400d883304b6 0x12fc419401b805e 0x6c14382110042 0x20bc025882d02ae)) (q (w 0x19c32d8835002e 0x5c071816e802f 0xbc3bc8205129a 0x5c03f8008802f) (w 0x1bfa004c067105e 0x20436d88eb15f2 0xb14102894d00e6 0x243cb802f0ef2))) (q (q (w 0x1a1c04c40098096 0x1f2404783ce802f 0xb6c1b287c508c2 0x81432086bf05ba) (w 0xb7416d81e28037 0x94418d40218f8a 0x20fa012c1d904ae 0xe2c673404b8e8a)) (q (w 0x9ec13c8c2d013a 0x19e0a583430316 0xb7c16d832f0791 0x1b4412787e480d7) (w 0x1ae03583e707ca 0x87203fc1d70399 0x1ac3e440818446 0x6c3b787d108c2))))))) (q (q (q (q (q (q (w 0x7d4544401b8042 0x333c06981128043 0x1ae0a68341007a 0x28f2043c2b301b1) (w 0x2c04cc76d011e 0x7ea04ec0e30f5e 0x51403f40b5854e 0x24e04982b680ff)) (q (w 0x1e8205fc0e308c5 0x22941b940d38472 0x3d60c588071866 0x207a081c37b1029) (w 0xcb2081c10313ea 0x41601780e304ba 0x10041da89f50641 0xb340688cc1035a))) (q (q (w 0x38c12e816302ee 0x38c11182ca8213 0x44c08486868227 0x2ec417410981a2) (w 0x79403a411b8dca 0x3741e5822f06fa 0x38c02f879b0c92 0x1de405d86ca80eb)) (q (w 0x17c5f4862100ea 0x2ec367407581c6 0x17c08d80750f66 0x424192824d01c6) (w 0x5dc1ef8cc1059a 0x97408180e301a2 0x38c0404075820a 0xec5bf81028103)))) (q (q (q (w 0x1dd43e140d1820a 0x1d408280d101bb 0x20d405d810281a3 0x38c409825d0dd6) (w 0x1994102407580ea 0x38c2e3805e8177 0xa5c02683e08213 0x1b3c37281bd13a6)) (q (w 0x57408486dd0d8a 0x38c02f8a590a92 0x9344fa801b086a 0x1d412e810501a2) (w 0x136082803b0206 0x17c1f286a901b9 0x1d607182050cca 0x20bc32d8379003d))) (q (q (w 0x1cb441388350f66 0x156200fc01b02ba 0x34600d84330862 0xb1c403836703cd) (w 0x38c16a8c7702e2 0x40e148807281bb 0x42c08882890e65 0x4265908772820b)) (q (w 0x26602f87750131 0x120c107410b81c6 0xdd410187571296 0x134077870109ea) (w 0xf7c4058cab195a 0x102407180bb02ea 0x1b3a05dc01b086a 0x2a44f383e71662))))) (q (q (q (q (w 0x38c01786870352 0xa1c058827481df 0x279c0d28277181e 0x10d40fe862b0d56) (w 0x90c204804d058e 0x1eba088c0e3195a 0x38c07781110d3a 0x1e5a077c02f0812)) (q (w 0x46e1b886ff03be 0x1eb406f80a50549 0x2a40478773005e 0x117c37c879108ba) (w 0x117c08d8beb041a 0x20e0418072814b 0x2534060826f0069 0x37e00d8205037a))) (q (q (w 0x46e63a861d0449 0x119410483a112a5 0x25341b680c104de 0x46c424820501be) (w 0x206c0d9882b0fea 0x11740718461003a 0x1ccc3bf80a700be 0xb2206fc01b106e)) (q (w 0xa8c01780e3071a 0x81c49086b48237 0x5360728782827b 0x5d4354821701a1) (w 0x21ac442865f030a 0x3465578aa90bd2 0x29a20aec01b0b95 0x6c4a941638036)))) (q (q (q (w 0x5c600d85c282df 0xf820c6c01b0509 0x6c00041998036 0xd600d80348003) (w 0x29ea00dc01b0661 0xdaa0d0c1f903de 0xb52011c02b0046 0xbc005402b81c6)) (q (w 0x6b607287788017 0x290a0dacc9b1069 0x332a0dfcb67035e 0x14b411741318262) (w 0x61c07d4185830a 0x61e691809481f7 0x4520e8c18b1765 0x30c39541df857e))) (q (q (w 0x8cc04780a908ba 0x5b417082011202 0x12ac097871903da 0x79e08c811505c6) (w 0x65a0f4c4350525 0x79c3b889c5170e 0x45417282e30232 0x65c14d819083cf)) (q (w 0x4640f381df138a 0x64608a82e505c6 0x46417189c50279 0x2ca20cbc11502da) (w 0xaa41718a2b03a2 0x55426884a683bf 0xc7a0aac18b11e6 0xbec44441e78232)))))) (q (q (q (q (q (w 0xb9417184f303db 0x71c0e0852303df 0x540b681e70956 0x48c0ef81550326) (w 0xbb417182e5032e 0x6440938119022a 0x6446a98267120a 0x643ba871c8383)) (q (w 0x70406c81e788ba 0x22a0e0c1911aa6 0x5b425581c703de 0x4cc0f3872b05c6) (w 0x55400a81930382 0x48c09382a903be 0xb9417182ed0232 0x22e0c88197022a))) (q (q (w 0x12ac0be81650715 0x5561718bb3169e 0x64408a81190116 0x2334100408b832e) (w 0x117425588fb025e 0x24e408a82e30232 0xcdc47d4165832e 0x5cc3f582f107be)) (q (w 0xb8c17387e70a96 0x91427a81ec82e7 0xb8c08c802b02e6 0x54397843505ca) (w 0x12ac256812f038e 0x7440aa8bb3169e 0x454171811902da 0x1cac0cb89390322)))) (q (q (q (w 0x22e045891702ca 0x35a09ec16d0279 0x4b4026826b0032 0x82a071c0e302fa) (w 0x88407187190186 0x1f409d872b03ca 0xb9c08c816d08be 0x4543e3813d022a)) (q (w 0x4b621a81fe81c7 0x4ee08a845f0f8d 0x1acc0f085230fbd 0x1e3c01e817d002a) (w 0x245c09d872b062a 0x18dc07182ef02da 0x4f408a81c30116 0xa0420784d48277))) (q (q (w 0x11b405882af05e6 0x2c6400a80fd0cce 0x1e3c4a68695007a 0x1cac18a82050402) (w 0x22c31b80e302da 0x117c09d8115027a 0xb8c1b581150f8e 0xdc408a87c705ca)) (q (w 0x78a01ec1150fa6 0x69c141408b8606 0x1946b040e3833e 0x1142178e1b03ae) (w 0x19623087ef08ba 0x2c4c09583ed0695 0x1945fa816d062e 0x1be415785a909e6))))) (q (q (q (q (w 0x10bc02284371c36 0x1fbc1df84af0f8e 0x117423080bf02ae 0x943ba8c0a80cb) (w 0x6f426f81010df2 0x11843f783bf095e 0x40419386908203 0x19603284610fde)) (q (w 0x1943ff821911d9 0x19623083bf095e 0xe0c4a880b10969 0x134c4e9818d050e) (w 0x20fa080c1f70d5a 0x40407489f5182a 0x145c3f887ff008a 0x12a022cdc50316))) (q (q (w 0x27cc27e81b31522 0x1940228dc50316 0xefc257845d017e 0x12ba022c4610fde) (w 0x1143c883bf062a 0x1184674404588c2 0x11623080450ff2 0x114065877500b5)) (q (w 0x1dca025c4610fde 0x7436a804b013e 0x1161b88461008a 0x117440a83150f2d) (w 0xbc01d404b808a 0x46c01d405b808a 0x11402580af1342 0x8144a680db08ba)))) (q (q (q (w 0xee022805b0ef2 0x7340e781670711 0x5840b484a8808b 0x16e04782b08097) (w 0x6ea032c0bd0419 0x2a204fc58b0ada 0x9243cb40bd8076 0x32b2065c7b30ef2)) (q (w 0x1b6c1ef803b0b8a 0xec4238c690e02 0x117c63940db8db6 0x90c33782628203) (w 0x27242118272822b 0x1fcc2d28115004e 0x58a08ac2ff0076 0xcc01d86d70d8a))) (q (q (w 0x29cc36e834d0332 0x1b6c21a81ff070a 0x36c102894d0db2 0xa9208dc03b0dae) (w 0x4ae6df828f0cae 0x1b3c08880bb01dd 0x1b6c36c832d005e 0x2ee01d811b01b6)) (q (w 0x2ea06dc45f18e1 0xf9c05e40bb8202 0xec23140ef8176 0x200c04180ba8203) (w 0x272205dc0ef0076 0x452077c569083e 0x200a079c0f302ee 0x4463bc803b01ca)))))))) (q (q (q (q (q (q (w 0x208a08ac0b11391 0x10bc3ad411b82be 0x37209dc3850526 0xdc0d040dd8296) (w 0xaac15b4037840a 0xf2a049c093027b 0x22144808931030a 0x20e04180bc82ab)) (q (w 0x1e9a0abc42f0091 0xdca0afc79503d2 0x58663b8367100e 0x7240a981a704fd) (w 0xd20b1c17d06b6 0x6f435f82610be6 0x190c0b74165840a 0x24c41a8843d071e))) (q (q (w 0x1e5a0b4c201037a 0x2cbc0b8415f82be 0x5c20b7c03502db 0x23445880350182) (w 0x1cc0fe81bd0112 0x1b1436e80bb0db2 0x20c01d86d70db6 0x3f4019808a8177)) (q (w 0x24c41a880570702 0x8040de808d1162 0x2ea019c5f103fa 0x15e04186db01b6) (w 0x25c02283691389 0xe1407f807b027e 0x20e402b801d029e 0x80c3498205129a)))) (q (q (q (w 0x118c05e83190076 0xe414f40838076 0x4fc4a2809716ea 0x3fc03d83c30496) (w 0x20e401d8057003a 0x8144a682030d26 0xec041845f017a 0x2e3ba800a8073)) (q (w 0x20e039808f0e9d 0x2f400581ad0016 0x1ddc0b281ac8117 0x80c3498077011e) (w 0x117c039800b0076 0x123405e808b06c6 0x189457a40398072 0x1dcc010875c8117))) (q (q (w 0xec02f8073011e 0x2c843bc409787be 0x8144a6801d012e 0xe401d800b00be) (w 0x223440a409780ae 0x3ac19e80ec8177 0x8144a680af0162 0xca420840af811e)) (q (w 0x5740b88199006a 0x1de40578781165e 0x22404682910e26 0x1dc03983c3011e) (w 0x7412e809708be 0x81432b803900ae 0x2c02f82030d26 0x8427740978076))))) (q (q (q (q (w 0x74039808f043e 0x2c02f803900ae 0x5943bc40218076 0x1dc039808f0522) (w 0x25c010836308be 0x2c02f82030d26 0x251a005c48d0076 0x5ec18540218bba)) (q (w 0x92c5f6403981ea 0x4ec0af409780ae 0x1e943c5876b011e 0xec02f87951806) (w 0x24c40aa811a815f 0x208c04587b08183 0x2a404784450182 0x73c1b381ea8117))) (q (q (w 0x31a060c1810392 0x281206dcc2f1a86 0x2d2075c9b706ce 0x15445940b58192) (w 0x62c03583530672 0xd0402b8241012e 0x31dc215803880d7 0x6cc5f980398316)) (q (w 0xd7a04bc1b300d6 0x32602b82410496 0x4c172803d09e1 0x15c0ca80550192) (w 0x1dec019403d8682 0x1cc59080a71292 0x28a40828205129a 0x253459087730402)))) (q (q (q (w 0x99c01e8055840a 0x118c6e280bd012e 0x7400581b30076 0xe204bc94700ae) (w 0x15c00e879700d6 0x6b2035c03b08c6 0x37140358267007a 0x118c0d98057003a)) (q (w 0x2c04b803b1006 0xf604b87ef13d6 0x15c120824b0695 0x97412a8bec80d7) (w 0x2c843bf409780ae 0x3d66d2805681db 0x3b6102894d01d9 0xf464281db01e9))) (q (q (w 0x2c0d98057003a 0x2cc40da403d928e 0x1ac0b38cf681eb 0x32207ec0570482) (w 0x13f447988ad06ce 0x15c12087468193 0x3fc0b3806a81ff 0x416404805681ff)) (q (w 0x15c564824f01f9 0x3f605e845f020a 0x904035816718a1 0xf406480ff01fa) (w 0x7400581b3190a 0x9a41ac406b80ae 0x321427e89f3074a 0x15c00e800b0366)))))) (q (q (q (q (q (w 0x2be22f80ae8193 0x2524180808f048d 0x22c62a81dc81fb 0x3f61c280fd0186) (w 0x3f418c808b0eed 0x2f422f803b015e 0x22e064806b007a 0x1db207eca190f11)) (q (w 0x36fc04786591526 0xe1407e8435048e 0x9541e040fd817a 0x22c04b825d01fa) (w 0x321401e845f0192 0x15c00e800b0366 0x16c3bc408b80d6 0x117c04588150f2e))) (q (q (w 0x1ae035803d017a 0x1ac0c58c1502c1 0x15c00e803d190a 0x15a035c00b0366) (w 0x60406d408b8496 0x2541b38372812f 0x25602b82410116 0xc54064c0e50ed5)) (q (w 0x25c04a80bd01b7 0x2c0d9803d00d6 0xec0818057003a 0x1ac04b809508be) (w 0x7400581b3007a 0x2894063409580ae 0x25c04a818b02c2 0x15c00e803d00d6)))) (q (q (q (w 0xca01ec00b0366 0x1e443cc87171806 0x9046b0406b8152 0x25602b808b06e2) (w 0x37c204bc24f00ad 0x26e424b40c78016 0x3a40c740fd8606 0x31c03580fd0f5a)) (q (w 0x6d42798c87025e 0x1ab40548c2b16ce 0xec1008a2903ee 0x7404a81d30202) (w 0x74c07e406b80ae 0x15c127806a812b 0x314417b8c4480d7 0x74c6438520818f))) (q (q (w 0x8a4256812f018e 0x20ac44583030926 0x28a403587ef105a 0x2a401e800b0402) (w 0x15c00e808b0076 0x224046815c80d7 0x594039828b0332 0x3a621a812a818f)) (q (w 0x28a07ec24100ad 0x4622f800d0022 0x3fe2568ccb1781 0x8144a680fd0021) (w 0x74045806b032a 0x195c597410580ae 0x2142063c205018e 0x26443ce80e91856))))) (q (q (q (w 0x15c00e87b91036 0x117c01d80a90016 0x215a074c10500d6 0x12b4098881d1592) (w 0x321c09786a50a4a 0x117c0548c2b16ce 0x253402b801d03a6 0x93c01e803b040a)) (q (w 0x3a402b806b020a 0xa1c14782d081d3 0x7fc0348549085e 0xe1405d86930a5e) (w 0x1e5c44588150406 0x1ac22f80e90f66 0xf401d800b0152 0x15c17b835280d3))) (w 0xd7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,143617366974359995321851920390),(3,98967590600839),(4,128655813894240),(5,1892467),(6,98967590600843),(8,86445833892261000027373702),(10,1053922586415644778),(11,9003065076739386818674),(12,139102583791803),(13,34760307099634528223420450),(14,1425561),(15,76171182126824895854616672),(16,127007418867881),(17,113813010833543),(18,1085473624813707417),(19,5132066197616287397210596090118258),(20,8892384588107202551977),(21,124257364779122),(22,1058448729051619497),(23,1581239),(24,287),(25,284757342565278252218163257378),(26,1747451637511463003),(27,4464625524579582271510),(28,581900130853538704375533658227),(29,215),(30,15772156019),(31,9150517408498885935224),(34,98967791911054),(36,1139547609687761010),(37,127006882013353),(38,136903828775026),(39,117661637206151),(42,614087780616310762661714075735),(43,152),(44,73752518646206061589266546),(45,50033618018359),(47,14362787926),(48,959382729845317782),(49,9298276030114096889970),(50,6107086867),(51,72544220187026724446658674),(52,1085473075796303987),(53,12550856876),(54,134155586650226),(55,8043627195683057139855),(57,22),(58,76169411005167602760425563),(59,1666451723256750181),(60,65289816399338940839149714),(62,124258908258418),(63,1085494515534733454),(64,1099002568523849842),(65,113261912268887),(66,1117024662070820966),(67,8338910191807794069618),(69,1499305),(73,68613440133636077340803186),(74,886437912366103663400115101734),(75,2039991),(76,14362869942),(77,9298280541962477576307),(78,127006478843968),(79,9298280537014675087475),(81,10552519497145010700422),(82,14698365084),(83,1035927976699158551),(84,1753174),(85,103371644007166285533864018),(86,886401642377635721902182555727),(87,614080828481101167308191834170),(89,119859250954267),(90,102816485187731),(91,138551351525472),(92,119859251167286),(94,86),(95,14631420018),(96,1058459723631009958),(98,414381199000289302),(99,156547669277128713343088692070069500657690),(100,102266795909178),(101,864793395251118102),(102,8855279414832968810608),(104,2454453842597533756592273867857946),(105,1080964527627829306),(106,986391134678147211),(107,963877535527428210),(109,102266795941975),(110,8671010166016730062962),(111,8486344547102538645527),(112,842266599142613106),(113,102816216883354),(114,712759),(115,1116995523670302840),(117,1058459724570550445),(118,126456051843159),(119,1139547609620766901),(120,105563586183232),(121,9335174016364054904946),(122,138553162473531),(123,27716173846),(124,8634112117639264075814),(125,4362289174),(126,1499317),(127,59488064558021471891241108182957531174),(128,1786062),(129,119861130215514),(132,1288142755340148814),(133,12886392946),(134,8634112154473641828406),(135,9150566962938932068410),(136,1491040),(137,9335174021863693820018),(138,12550840347),(139,8486322025807008301209),(140,124804368777350),(142,873791246241448070),(143,873793445264703622),(146,8633913992245639692430),(148,9335174024612338540658),(150,4612203985716957077530),(153,102816485367922),(154,581890458266250536891381235826),(155,136905640812658),(156,139104664068210),(158,56523739206624817309761650),(160,134154512908402),(161,571983612963129057768741756954),(163,544997684231807063),(164,1103450635766685788),(165,129208120270962),(166,131953610063959),(169,7158178972145177116786),(171,1139547606533161053),(172,138544908083259),(173,1035927981128999046),(176,71032730763028720015237292),(177,58639802121818136032362610),(180,309519467896989799045954986054),(181,134705409581170),(182,963221926595435623717324079110),(183,57491281283142529971530997808649879558),(186,193520556802136),(187,139104933027954),(188,103371201177185291808202822),(191,932341891634405515),(193,76471716269595242729095282),(195,1058456975187476648),(196,1693419988130267224),(205,623987673341352106646877732890),(206,1022419930287661190),(209,8634008573885799587975),(210,102816619585650),(212,8338910223695779127410),(213,102816350888050),(214,12214599767),(216,100617327632498),(217,15436898419),(219,8486434621845811880075),(220,8892172917275381571719),(222,6510313560),(223,1085474175374975149),(226,1017928977057505394),(234,842273746773524594),(248,563003285842878523),(249,9298240006267967332527),(251,413),(254,432),(256,420),(257,416),(258,428),(262,213014),(266,72844901867723612891709593),(276,517972787932479526),(278,1049437680969285774),(283,846779544618819698),(284,1080966727188471920),(285,69823841746828046554751146),(287,63779392733266),(292,35738087776278),(305,846779546565165170),(306,16644571256),(309,138555109695602),(310,1441288235905450090),(312,8486344547104082747565),(318,436899747497435195),(328,981902378725490711),(332,111829881547431942942285874),(345,124255217016946),(346,58639839069350577887559794),(347,6936818041063652671602),(348,1135043460169924701),(349,9335174026808475754610),(351,107214867447922),(352,842273747041992818),(355,8043744285425212391538),(356,846779546498056307),(358,16376160370),(359,119303521927233),(378,604181540218852525506794217586),(379,151),(380,7896156836882275721362),(382,1585333595798208599),(387,56524034345510701504708722),(388,842273745968218226),(390,1121520566325100658),(393,8523413693231168536710),(394,745531),(396,1117012560395837527),(398,69823509827029160740732951),(405,102266796474422),(409,8486524694388450672815),(410,1121515617918664857),(413,1139532215182966941),(418,98968060395688),(419,1053962173263995018),(420,66526963794007),(425,842273747176202390),(426,8043622688235273388188),(428,98967590625448),(429,842269349196906635),(430,842272097640358027),(432,136900741783705),(451,8892371075659052998829),(453,98967590600871),(506,819754099772031030),(517,1053962173196869770),(521,66528037625944),(616,1117024664621220008),(624,4362559517),(715,869290946961055897),(736,16175169705),(757,8486322025807343861928),(783,80273610948709),(792,9298276025712023183453),(796,932341891634372743),(798,1103511113872875695),(811,3514715),(835,15705358563),(841,3416435),(863,3514711),(917,981864992377716826),(919,80273610948704),(924,2343063),(928,1085497260689260609),(937,131953609941046),(943,1058448728716075162),(1024,9335151504415446753448),(1027,1058448728514699406),(1052,10552654620529410121815),(1078,136905372786861),(1081,1117019159009239136),(1086,10552654622728702066710),(1090,3449209),(1093,1053968764360220768),(1106,102816485294234),(1112,3547423),(1118,131956025860186),(1120,8855419025868775497821),(1121,1080983767806124125),(1124,1288079527045980215),(1125,19193880635),(1154,707150362641645626),(1155,3383643),(1158,1288129555496386647),(1163,1134987379708313724),(1164,981886983817895994),(1173,1292563332980850710),(1180,819735405792378934),(1187,1966286),(1188,1117010367546597430),(1190,3514655),(1203,1062978718233223343),(1217,1085494517078286505),(1221,69520872489724782211874950),(1224,8486484121853924925523),(1229,15503745190),(1235,932347939015483531),(1242,138553096110173),(1253,136355549544560),(1263,963883582505574547),(1265,1288079527045947421),(1272,8486322025257252274310),(1276,13651108582383788974135),(1281,139104060407989),(1288,846779546028187787),(1300,3449191),(1306,9335174030109896728768),(1313,8892204445222357557421),(1322,794689),(1367,157236001693722),(1373,111829881506892948957519927),(1391,873804443132747949),(1394,139104597278893),(1426,1040445325121503367),(1431,1558304301049856011),(1432,8389140539),(1452,842273746773524627),(1458,130304678666394),(1501,1040445325188653191),(1503,108202698242201286385262615),(1512,113813010628679),(1513,139101979648157),(1523,1540279456911474743),(1536,824256600088977543),(1537,1117010367815032890),(1543,102816283992218),(1548,11745444009),(1557,139104395583661),(1576,98967590600800),(1584,136353267253345),(1599,932341341542989959),(1604,37480390175752495265579036),(1668,132502896615595),(1674,13651113095330339184727),(1681,124806650757288),(1689,70729798237268071574225031),(1707,846779546028318867),(1712,927840490828922958),(1722,1035926881885814886),(1737,238050106335258),(1739,120402966142999),(1758,70729761343779924155121798),(1762,132506923163821),(1766,16643784769),(1785,23690174493),(1799,113261778665640),(1806,842259452384034912),(1837,175929444278332),(1853,990912328102002771)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2082629 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x6fc3e380950fb1 0x74c0be81c9025e 0x80451480bd00d6 0x1f3a04ac057003a) (w 0x290c6ab8917025a 0x2d940d7850b0162 0x1ac0e989a70a46 0x25422f804f017a)) (q (w 0x1ae01d8057003a 0x2d640dc835b0e5d 0x15c00e873906a6 0x402e8064812b) (w 0xa64597823f042e 0x1fbc22f8815070a 0x4bc1148303060a 0x253432b8693012a))) (q (q (w 0x20ac44582050406 0x1ac401872d105a 0x2c115806904ce 0x318202ec03d0076) (w 0x17c02b83e506c2 0x39ea032c03b00ba 0x1940de80ab085e 0x17402f8043008e)) (q (w 0xec00582050d7e 0x95400640438202 0x17c1f28c6104ba 0x3602b803b00ba) (w 0x72c0e781d702b5 0x10bc1be842d0082 0x33c00681bd0156 0x740018043014a)))) (q (q (q (w 0x1afc02e805f00ae 0x40401d800b040a 0x1060ad8dbc801b 0x17a014c1d70051) (w 0x1c12a804380aa 0x7400680290082 0xec005805d00ae 0x232418c400d807a)) (q (w 0x17c22f80af1292 0x26c4c540418076 0x25341ef8041146a 0x27c4023800f040a) (w 0x15c00e800b00a2 0x3e02e800d0006 0x11c0078bd102f1 0x74001805113e2))) (q (q (w 0x1afc02e805f00ae 0x117c01d800b040a 0x9540084003801a 0x3e102894d00ae) (w 0x9740078255000d 0x253402e80570082 0x2e2020c00d040a 0x2bc136846d13f2)) (q (w 0x1884007845f007a 0x29c101869303ee 0x81435f8179078e 0x3422f805f00e6) (w 0x17401d80410052 0x15c00e803d0016 0x280c07f851e801f 0x4bc011834706ae))))) (q (q (q (q (w 0xa40078d33000e 0x1cc0de80a7085e 0x3422f80030082 0x15c00e82011452) (w 0x17402f803d0016 0x342408b40038076 0x74001812103a6 0xe02e800b00ae)) (q (w 0x2aec40a8d9700e5 0x1de444582030d26 0xf400580030f2e 0xe01d805d00be) (w 0x2aba006c03b0085 0x17c3bf8d75022a 0x12b404f400f8076 0x4341fa849301de))) (q (q (w 0x17c03983c5011e 0xf7c01d82011452 0x15c006825d001e 0xec2318205129a) (w 0x1c4c0198772801b 0x37c047877b011e 0x2c02b800d00e6 0xc02e805f007a)) (q (w 0x74c138400d8076 0x15c00e800d001f 0x36005800300ba 0x8144a6883900bd) (w 0x2cbc10980008047 0x1c4c3c083f50532 0xa440478089011a 0x8c12e80730786)))) (q (q (q (w 0x99c01d805f00ae 0x80c34982050cae 0x5bc3c0400188be 0x2f9c14880890e26) (w 0xf1c32b86bf00be 0x1cc0de8179060a 0x1dc07680010053 0x3c02f800d08be)) (q (w 0xc02e8057003a 0x80c34982050d7e 0x601e803b0016 0xec02e81ad00bd) (w 0xe4a380018002 0x31a006c37b0471 0x2644424879d0186 0x42019c7331036))) (q (q (w 0x13c102894d0482 0xec00180570116 0x224046816c8023 0x1d0c1c2827d006a) (w 0x300c18c887d10ae 0x15c12780a907ca 0x1dc1028657129a 0xc22f82030d26)) (q (w 0x8fa01ac03b007a 0x2b941c2846d0a92 0x10bc318882310ae 0x1cec00d881e8083) (w 0x1a4c22f8077028e 0x10200dc03b0406 0xd40de801b049e 0x15c05480330022)))))) (q (q (q (q (q (w 0xc22f807706c6 0xf400082030d26 0x74006803b0016 0x20ca001c00100ae) (w 0x8f2006c0ad049e 0x93c43940118e72 0x794008812f01f2 0x1fbc22f88150532)) (q (w 0x20b4415882f001a 0x253402b80031006 0x28a41018693040a 0xec00580010402) (w 0x53402f4003807a 0xdbc084400d8076 0x4102894d001a 0x601d800300be))) (q (q (w 0x162c2568bbf00e5 0x361ef82011452 0x343bb85491a29 0x1a4c01180e5021a) (w 0x117c01d805f0406 0xf401d805f01da 0xa400580030002 0x422f807701da)) (q (w 0x80c34982050d7e 0xc02f803d0016 0x600181110076 0xc4a001c0db00bd) (w 0x15a003c0070716 0xc081400d84a2 0xe01d8001005e 0x312008c02f0ea5)))) (q (q (q (w 0xe14008808f022a 0x401d802f00be 0x400c89b5117a 0x5f416440118076) (w 0x6e000802f0542 0xb22008c01106a9 0x4412882a306b2 0x46000802f00ae)) (q (w 0x383a003c03b000d 0x294128859704ae 0x74000800308be 0xd24073400380ae) (w 0x5840048525045a 0x26d410a812304b2 0xbc02f802503b2 0xec00080190366))) (q (q (w 0x8e02b801d0036 0x7cc00482570021 0x640d984630046 0x2c001801b0076) (w 0x4602b801d0002 0x854004825900a9 0xbc02f81d90072 0x15c00e801b0366)) (q (w 0x2c001801108be 0x117c4a3803b0002 0x23c19540018022 0xe05980a9041a) (w 0xa005c25500ad 0xbf2008c03b01fa 0xec05487a51be6 0x2464379824f0f2e))))) (q (q (q (q (w 0xe1a00dc0570f2a 0x92c163802383a6 0x9600080570076 0xa60008a5501e1) (w 0x50c310807b01ed 0x1bfc417828d1cb6 0x4400d80250052 0x7400080f10166)) (q (w 0x4601d800300ae 0x47a00dc03b021d 0x9ac0bf80630362 0x30ac0e986870346) (w 0xec04582c71b8a 0x51c38540298002 0x2a427087030e0e 0x138437f40338076))) (q (q (w 0x7400d80290066 0x15c07e824f00ae 0x2fc01d80110006 0x34a008c00101e2) (w 0x15c00e879706f6 0x1cc0d8831c8037 0x68c02880a31196 0x401d80c1024a)) (q (w 0x253402b801d029e 0x92c1634033840a 0x6c01d80010066 0x15c00e80fd004a) (w 0x300c20980d28037 0x15c00e879d0f4a 0x7401483150076 0x104c40f402580ae)))) (q (q (q (w 0x9440d88230632 0x3f4014803b0152 0x7400080bf0036 0xda00dc09700ae) (w 0x1dac3d28c03011e 0xc5401d80a90002 0xa441248794804b 0xec01287b10eee)) (q (w 0x1fc1b48982804b 0x9600d80248053 0xce3bf84130f0d 0xd601d80c90151) (w 0xec005886d058d 0x1e2201bc001009a 0xe60f8827d02ae 0x2f4c19d83350251))) (q (q (w 0xf600080570092 0xe6000805b0071 0x2092020c1590f65 0x10401c87b11662) (w 0x2a400582c7007a 0xd402682bf0076 0x4008801b004a 0x5dc15d8016807b)) (q (w 0xe408140178002 0x2c1638017016e 0x940268035007a 0xec05480110036) (w 0x3600680118002 0x44017803b0005 0x165c12b82c68007 0x401d800d0006))))))) (q (q (q (q (q (q (w 0xe0088057003a 0xec1288597058d 0xc1a006c00100ae 0x11411d809100a2) (w 0x6a40d2804f03aa 0x15c01d814f01fa 0xbd440040118002 0xec01582a90272)) (q (w 0x1bc0e540178002 0xd540be81d3055a 0x1c2a00dc029002e 0x25241f288b113c6) (w 0x17c0de81fd0632 0x4401ac9b5004b 0x405f801b0076 0x6e02b801d0006))) (q (q (w 0xec09180170069 0x400180bf0022 0x9201ac057003a 0x2fc008803b1186) (w 0x6c02b801d0006 0x364c32c401b8002 0x17c18c8949082e 0x105c0c488228073)) (q (w 0x197c3318907110a 0x1d0201cc03902ea 0x152401c82b907ca 0xc8c1a382f90282) (w 0x12a428e84ad06d6 0xc3c0298bbb02a2 0x24c50882b50162 0xa9c174809d0296)))) (q (q (q (w 0xac09980b5002e 0xec001801100be 0x405f80290036 0x34200bc057003a) (w 0x1cac49c83e50162 0xfc15b8d570c3e 0xb1c0be82ab164a 0x17c014801706ba)) (q (w 0xc00080bf0022 0x6c01d8057003a 0x1344205836a802f 0xc3c02981510952) (w 0xa9c0428a11056a 0x44033848d0246 0x2c9415a40398002 0x214163817d0556))) (q (q (w 0xe424680010076 0xc3c02586388073 0x1d452a87b0807b 0x266c01e818304ca) (w 0x6c00b8039028a 0x7400080bf0022 0xaa00bc00300ae 0x6e00081230126)) (q (w 0xe602b8255002d 0x3cc0bb80270225 0x66a013c001009a 0x303c13f80b1050e) (w 0x5f4000858b02d6 0xba40b1849d059e 0xb1c0be8b2501e2 0x405f804d0076))))) (q (q (q (q (w 0x93c01c8027136a 0xc00b8057003a 0x1e4030830c807f 0x402b803b0142) (w 0x415980e08083 0x1042c480808087 0xb1c0be8043020e 0x15c00e8001009a)) (q (w 0x2c9401f803b0006 0x2fc01c82c702fa 0xc00e824f0076 0x400b804d00ae) (w 0xb3421a81488073 0x3344828917002a 0xdc0338b25056a 0x9c1ae8267017e))) (q (q (w 0x355c15b817d049e 0xb1c02b801d0556 0xec00180390016 0x2e0008017009a) (w 0xbdc06c8353036d 0x18f43af814100e2 0x49c01581330d0e 0x1a1a00ac00100ae)) (q (w 0xec0d4826301d6 0x36200bc17d0002 0x17ac07181a71aae 0xb1c0be8017036e) (w 0x9e00a80010076 0xec0d4802d0d0d 0x16740a0402d8002 0x54c4b382c300e2)))) (q (q (q (w 0xd9c037811d026a 0x1a1c0c5880700a6 0x48400a800105d2 0xde013802d036e) (w 0x401d80d70239 0x17042ce80628073 0xe40d5823700da 0xb40db81d70c72)) (q (w 0x59c31c403f8002 0x7400080bf023a 0x2f9c019404180ae 0x1afc23288c106fa) (w 0x6ac102802500fa 0x21c01f80d70082 0xb402f81b7006e 0x405f8015004e))) (q (q (w 0xec0018057003a 0x9c05f40158016 0xc02b801d0002 0x400a804d004f) (w 0xa9c19940158016 0xae000802b0266 0x1d4a019c37b1395 0x2c4102894d155e)) (q (w 0x5c15b805f001e 0xac01d82c70556 0x74001800b002a 0x3e00080bf00ae) (w 0x201c029819d0269 0xca01bc2e90d0e 0x13401c863903ae 0x2fc007802d036e)))))) (q (q (q (q (q (w 0x7400080030016 0x60c031403380ae 0xcc00280130356 0x13401681b7006e) (w 0xac00080bf001e 0x74001800b002a 0x4f4163400580ae 0x278a005c0010076)) (q (w 0x443bc86ff0062 0x405f88150006 0x144018057003a 0x2c407d400f8076) (w 0x1de404787b30036 0xc00080bf0022 0xec4018057003a 0x2c92009c00f000a))) (q (q (w 0x2c6288e1d02fa 0xc02b801d0026 0x3c00080bf000a 0x19c0c1801e8027) (w 0x134014803d1066 0x74008800f0026 0x143e9800300ae 0x6b2007c001017e)) (q (w 0x740138011805a 0x200c007800300ae 0x2aba009c03b000a 0x4bc0f2808f1256) (w 0x5c63f827f0ef2 0x2c470e817d0556 0x405f800b18a2 0xc015803b1006)))) (q (q (q (w 0x4c0088057003a 0xc02b801d001e 0x1601d80051006 0x402c81370069) (w 0x9aa005c0050006 0x402b8adf04b6 0x92007c03b0032 0xbc00582c7009a)) (q (w 0x402b801d001e 0xc0028019136a 0x406e400b8076 0x15c12b800c8023) (w 0x440058008801b 0x740018005001a 0x95c013400380ae 0x74002800d0006))) (q (q (w 0x348c003400380ae 0x117c04180a8800b 0x3f4003c0030076 0x1de404780ca8017) (w 0xec05480fd0016 0x15c011801c8017 0xc22f8005128e 0x1e00380058016)) (q (w 0x2a400380050359 0x15c00e80210076 0x1f2002c00308be 0x348c1a28187084e) (w 0x30ac07a40078002 0xdc43d687911ac2 0x117c02b801d128e 0x15c12582410006))))) (q (q (q (w 0x2c6e687b28017 0x5a41b68c888017 0xc0c27081bd0156 0x1dcc3bd876b1292) (w 0x1afc04780a70eda 0x1024000820500e6 0xec001845f0152 0x2a40d6800b000a)) (q (w 0x1604b800b0076 0x1600280010215 0xc1c0e284290581 0xc22005c0010232) (w 0x3004005809113be 0x401d81a501aa 0xc22f8057003a 0x1601d80050132))) (q (q (w 0x18f445284290281 0x62c00180010266 0xfd2000c057003a 0x9442cb825701ca) (w 0xec02f8057003a 0xc0528005005e 0x62c60c80068017 0x1400780030002)) (q (w 0x60058057003a 0x24102894d1219 0x102402b801d0002 0x14017805f0006) (w 0x76 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h6 h7 h8 h15 h16 h24 h31 h55 h59 h61 h79 h92 h95 h112 h119 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2082629 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4114,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1273,(R Z2271 u112 112),Z3540⟩,⟨(R u15 Z518 15),(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3808⟩,⟨(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),Z1746,Z2783,Z3954⟩,⟨Z1053,Z2067,(R (R Z3095 u28 28) u59 59),Z4045⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4130,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1323 82),Z2307,Z3614⟩,⟨(R Z564 u79 79),Z1528,Z2636,Z3858⟩,⟨(R u82 Z906 82),(R (R Z1850 u68 68) u104 104),(R (R Z2907 u119 119) u128 128),Z3993⟩,⟨(R u82 Z1107 82),(R u34 Z2119 34),Z3223,Z4061⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4147,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u92 Z1423 92),Z2343,Z3686⟩,⟨(R u15 Z633 15),Z1551,Z2683,Z3886⟩,⟨Z948,Z1898,(R (R Z2960 u123 123) u125 125),Z4012⟩,⟨Z1156,Z2172,(R u63 Z3274 63),Z4077⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4165,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u92 Z1442 92),(R u127 (R u111 Z2425 111) 127),Z3759⟩,⟨Z671,(R u34 (R u1 Z1669 1) 34),Z2732,Z3934⟩,⟨(R u82 Z997 82),(R Z1955 u104 104),Z2995,Z4029⟩,⟨(R Z1231 u72 72),Z2224,Z3439,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4118,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1282,Z2276,Z3560⟩,⟨(R u15 Z525 15),Z1501,(R u98 (R u82 Z2586 82) 98),Z3826⟩,⟨(R (R (R Z828 u72 72) u79 79) u112 112),Z1780,Z2793,Z3958⟩,⟨Z1063,Z2080,(R u92 Z3113 92),Z4049⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4134 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1332 82),(R u111 Z2315 111),Z3618⟩,⟨(R u92 Z603 92),Z1533,(R (R Z2645 u119 119) u123 123),Z3864⟩,⟨(R u82 Z912 82),Z1860,Z2912,Z3997⟩,⟨(R u82 Z1114 82),(R u34 Z2128 34),(R (R Z3227 u125 125) u128 128),Z4065⟩⟩,⟨⟨⟨Z281,Z4153,Z281,Z281⟩,(R u92 Z1427 92),Z2354,Z3716⟩,⟨Z650,(R (R (R Z1628 u24 24) u28 28) u31 31),Z2693,Z3922⟩,⟨Z952,Z1904,Z2965,Z4017⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2191 u47 47) u59 59),Z3325,Z4081⟩⟩,⟨⟨(R u65 Z443 65),Z1452,(R (R Z2458 u16 16) u47 47),Z3764⟩,⟨Z713,(R u98 (R u65 Z1695 65) 98),(R (R Z2747 u119 119) u125 125),Z3938⟩,⟨(R u82 Z1009 82),(R u111 Z2002 111),Z3003,Z4033⟩,⟨Z1239,Z2233,Z3463,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4122,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1287,(R (R Z2297 u47 47) u61 61),Z3578⟩,⟨Z541,Z1507,Z2604,Z3833⟩,⟨(R u18 (R u1 Z840 1) 18),Z1792,Z2802,Z3982⟩,⟨Z1070,Z2093,Z3196,Z4053⟩⟩,⟨⟨⟨Z194,(R Z4138 u112 112),Z194,Z194⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2330,Z3635⟩,⟨Z618,Z1538,Z2656,Z3875⟩,⟨Z922,Z1872,(R (R Z2934 u59 59) u61 61),Z4003⟩,⟨(R u82 Z1121 82),(R u98 Z2151 98),(R u63 Z3266 63),Z4069⟩⟩,⟨⟨⟨Z342,Z4157,Z342,Z342⟩,(R u92 Z1432 92),Z2374,Z3733⟩,⟨Z654,(R u92 Z1643 92),Z2699,Z3926⟩,⟨Z962,(R u40 (R u34 Z1916 34) 40),Z2972,Z4021⟩,⟨Z1210,(R u111 Z2197 111),Z3333,(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1469 u31 31) u61 61),Z2512,Z3786⟩,⟨Z721,(R u98 Z1732 98),(R (R Z2752 u119 119) u125 125),Z3944⟩,⟨Z1027,(R u40 (R u8 Z2020 8) 40),Z3013,Z4037⟩,⟨Z1256,Z2242,Z3488,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4126,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u18 Z1306 18),(R (R Z2302 u47 47) u61 61),Z3594⟩,⟨Z554,Z1515,(R (R Z2620 u55 55) u59 59),Z3841⟩,⟨(R u82 (R u65 Z866 65) 82),Z1798,(R u40 Z2871 40),Z3986⟩,⟨Z1076,Z2112,(R Z3201 u61 61),Z4057⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4142,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u92 Z1375 92),Z2337,Z3651⟩,⟨Z628,Z1542,Z2679,Z3882⟩,⟨Z936,Z1886,Z2947,Z4008⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R u98 Z2160 98),(R u63 Z3270 63),Z4073⟩⟩,⟨⟨⟨(R (R Z351 u72 72) u79 79),Z4161,(R (R Z351 u72 72) u79 79),(R (R Z351 u72 72) u79 79)⟩,(R u92 Z1438 92),(R Z2378 u112 112),Z3741⟩,⟨(R Z666 u79 79),(R (R Z1656 u95 95) u128 128),(R (R Z2721 u55 55) u61 61),Z3930⟩,⟨Z966,(R u98 Z1938 98),Z2990,(R Z4025 u112 112)⟩,⟨Z1217,(R u111 Z2209 111),Z3341,Z4092⟩⟩,⟨⟨(R Z510 u66 66),Z1478,Z2538,Z3799⟩,⟨(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),(R u98 Z1739 98),Z2767,Z3949⟩,⟨Z1043,(R u40 (R u8 Z2027 8) 40),Z3071,(R Z4041 u112 112)⟩,⟨Z1265,Z2258,Z3525,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4115 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1274,(R Z2272 u112 112),Z3542⟩,⟨(R u15 Z519 15),(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3809⟩,⟨Z815,Z1763,Z2787,Z3955⟩,⟨Z1057,Z2070,(R (R Z3096 u28 28) u59 59),Z4046⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4131,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u92 (R u82 Z1325 82) 92),Z2309,Z3615⟩,⟨Z565,Z1529,(R (R Z2641 u119 119) u123 123),Z3859⟩,⟨(R u82 Z907 82),Z1852,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3994⟩,⟨(R u82 Z1108 82),(R u34 Z2122 34),(R (R Z3224 u125 125) u128 128),Z4062⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4148,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u92 Z1424 92),Z2344,Z3697⟩,⟨(R u15 Z634 15),Z1552,Z2690,Z3918⟩,⟨Z949,Z1900,(R (R Z2961 u123 123) u125 125),Z4013⟩,⟨Z1158,Z2174,Z3317,Z4078⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4166,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u92 Z1444 92),(R (R u111 (R Z2430 u79 79) 111) u112 112),Z3760⟩,⟨(R (R Z695 u6 6) u16 16),(R u98 (R u65 Z1689 65) 98),Z2733,Z3935⟩,⟨(R u92 (R u82 Z998 82) 92),Z1958,Z2997,Z4030⟩,⟨(R Z1234 u72 72),Z2226,Z3456,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4119,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1283,Z2283,Z3572⟩,⟨(R u15 Z529 15),Z1502,(R u98 (R u82 Z2587 82) 98),Z3829⟩,⟨(R u18 (R u1 Z833 1) 18),Z1781,Z2794,Z3959⟩,⟨Z1064,Z2083,(R (R Z3118 u123 123) u128 128),Z4050⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4135 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1341,(R u111 Z2317 111),Z3619⟩,⟨(R u92 Z607 92),Z1534,(R (R Z2646 u119 119) u123 123),Z3866⟩,⟨(R u82 Z914 82),Z1866,Z2921,Z3998⟩,⟨(R u82 Z1115 82),(R u34 Z2131 34),(R Z3229 u128 128),Z4066⟩⟩,⟨⟨⟨Z293,Z4154,Z293,Z293⟩,(R u92 Z1428 92),Z2361,Z3719⟩,⟨Z651,(R (R (R Z1629 u16 16) u28 28) u31 31),Z2695,Z3923⟩,⟨Z953,Z1905,Z2966,Z4018⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2193 u47 47) u59 59),Z3327,Z4082⟩⟩,⟨⟨(R u65 Z446 65),Z1453,Z2488,Z3765⟩,⟨Z718,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R (R Z2748 u119 119) u125 125),Z3939⟩,⟨(R u92 (R u82 Z1011 82) 92),(R (R Z2007 u104 104) u119 119),Z3004,Z4034⟩,⟨Z1247,Z2235,Z3464,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4123,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1288,(R Z2298 u47 47),Z3579⟩,⟨Z546,Z1509,(R (R Z2615 u55 55) u59 59),Z3835⟩,⟨(R u82 (R u65 Z859 65) 82),Z1794,Z2804,Z3983⟩,⟨Z1072,Z2096,(R Z3198 u61 61),Z4054⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4139 u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1367 u31 31) u59 59),Z2331,Z3639⟩,⟨(R u15 Z620 15),Z1539,Z2665,Z3876⟩,⟨Z926,Z1875,(R (R Z2935 u59 59) u61 61),Z4005⟩,⟨Z1126,(R u98 Z2152 98),(R u63 Z3267 63),(R Z4070 u112 112)⟩⟩,⟨⟨⟨Z345,Z4158,Z345,Z345⟩,(R u92 Z1433 92),Z2375,Z3735⟩,⟨Z663,(R u92 Z1644 92),Z2700,Z3927⟩,⟨Z963,(R u40 (R u34 Z1917 34) 40),Z2977,Z4022⟩,⟨Z1212,(R u111 Z2201 111),Z3335,(R Z4086 u112 112)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z1470 u31 31) u61 61),Z2513,Z3787⟩,⟨Z722,(R u98 Z1735 98),Z2753,Z3945⟩,⟨Z1037,(R u40 (R u8 Z2021 8) 40),Z3015,Z4038⟩,⟨Z1260,Z2252,Z3495,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4127,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u92 (R u82 Z1316 82) 92),(R u111 Z2303 111),Z3595⟩,⟨Z558,Z1516,Z2623,Z3848⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1827 98),(R (R Z2881 u24 24) u55 55),Z3987⟩,⟨(R u18 Z1081 18),Z2114,Z3220,Z4058⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4143,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1381,Z2339,Z3661⟩,⟨(R u15 Z630 15),Z1545,Z2680,Z3883⟩,⟨Z937,Z1888,Z2948,Z4009⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R u98 Z2161 98),(R u63 Z3271 63),Z4074⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4162,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u92 Z1439 92),(R Z2379 u112 112),Z3745⟩,⟨(R Z667 u79 79),(R u34 (R u1 Z1663 1) 34),(R (R Z2722 u55 55) u61 61),(R Z3931 u112 112)⟩,⟨Z967,(R u98 Z1948 98),Z2991,Z4026⟩,⟨Z1223,(R u111 Z2214 111),Z3412,Z4093⟩⟩,⟨⟨Z512,Z1479,Z2539,Z3801⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 Z1740 98),Z2776,Z3950⟩,⟨Z1046,(R u40 (R u8 Z2031 8) 40),(R Z3092 u59 59),Z4042⟩,⟨Z1267,Z2259,Z3536,Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4116,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1277,(R Z2274 u112 112),Z3543⟩,⟨Z522,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3816⟩,⟨(R (R (R Z825 u72 72) u79 79) u112 112),Z1766,Z2788,Z3956⟩,⟨Z1058,Z2076,Z3111,Z4047⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4132,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u92 (R u82 Z1328 82) 92),Z2311,Z3616⟩,⟨(R (R Z588 u16 16) u28 28),Z1530,(R (R Z2642 u119 119) u123 123),Z3860⟩,⟨(R u82 Z909 82),Z1854,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3995⟩,⟨(R u82 Z1109 82),(R u34 Z2125 34),(R (R Z3225 u125 125) u128 128),Z4063⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4150,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u92 Z1425 92),Z2345,Z3704⟩,⟨Z637,Z1606,Z2691,Z3920⟩,⟨Z950,Z1901,(R Z2963 u125 125),Z4014⟩,⟨Z1161,Z2179,Z3318,Z4079⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4167,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u92 Z1446 92),(R u40 Z2446 40),Z3762⟩,⟨Z701,(R u98 (R u65 Z1692 65) 98),Z2736,Z3936⟩,⟨(R u82 Z1000 82),(R (R (R Z1984 u7 7) u47 47) u55 55),Z2998,Z4031⟩,⟨Z1235,Z2229,Z3460,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4120,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1285,Z2285,Z3574⟩,⟨(R u15 Z530 15),Z1503,Z2594,Z3830⟩,⟨(R u18 (R u1 Z836 1) 18),Z1789,Z2795,Z3960⟩,⟨Z1065,Z2086,Z3177,Z4051⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4136 u112 112),(R Z139 u68 68),(R Z139 u68 68)⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R Z2327 u125 125),Z3620⟩,⟨(R u92 Z610 92),Z1535,Z2647,Z3873⟩,⟨(R u82 (R Z916 u66 66) 82),Z1867,Z2922,(R Z3999 u112 112)⟩,⟨(R u82 Z1119 82),(R u98 Z2145 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4067⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z4155,(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,(R u92 Z1429 92),Z2363,Z3722⟩,⟨Z652,(R (R (R Z1630 u16 16) u24 24) u31 31),Z2696,Z3924⟩,⟨Z960,(R u40 (R u34 Z1906 34) 40),Z2968,Z4019⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2195 u47 47) u59 59),Z3328,Z4083⟩⟩,⟨⟨(R u65 Z447 65),Z1455,Z2499,Z3773⟩,⟨Z719,(R u98 Z1730 98),(R (R Z2750 u119 119) u125 125),Z3942⟩,⟨Z1023,(R u40 Z2013 40),Z3007,Z4035⟩,⟨Z1248,Z2236,Z3465,Z4104⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4124 u112 112),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1296 18),(R (R Z2299 u47 47) u61 61),Z3589⟩,⟨Z547,Z1510,(R (R Z2616 u55 55) u59 59),Z3837⟩,⟨(R u82 (R u65 Z862 65) 82),Z1795,Z2805,Z3984⟩,⟨Z1074,Z2102,(R Z3199 u61 61),Z4055⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4140 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u92 Z1369 92),Z2332,Z3641⟩,⟨(R u15 Z621 15),Z1540,(R Z2673 u36 36),Z3880⟩,⟨Z934,Z1880,(R (R Z2938 u59 59) u61 61),Z4006⟩,⟨Z1129,(R u98 Z2154 98),(R u63 Z3268 63),Z4071⟩⟩,⟨⟨⟨(R (R Z348 u72 72) u79 79),Z4159,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,(R u92 Z1436 92),(R Z2376 u112 112),Z3738⟩,⟨Z664,Z1646,Z2706,Z3928⟩,⟨Z964,(R u98 Z1936 98),Z2978,Z4023⟩,⟨Z1213,(R u111 Z2203 111),Z3337,Z4089⟩⟩,⟨⟨(R Z484 u2 2),(R (R Z1471 u31 31) u61 61),Z2525,Z3789⟩,⟨Z723,(R u98 Z1736 98),Z2755,Z3946⟩,⟨Z1038,(R u40 Z2025 40),Z3016,Z4039⟩,⟨Z1262,Z2253,Z3496,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4128,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1319 82),(R u111 Z2304 111),Z3596⟩,⟨(R Z559 u79 79),Z1520,Z2624,Z3849⟩,⟨(R u82 Z901 82),(R u98 Z1828 98),Z2898,Z3988⟩,⟨(R u18 Z1094 18),Z2115,Z3221,Z4059⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4144,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1393 u95 95) u123 123),Z2341,Z3670⟩,⟨(R u15 Z631 15),Z1546,Z2681,Z3884⟩,⟨Z938,Z1892,Z2958,Z4010⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R u98 Z2163 98),(R u63 Z3272 63),Z4075⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4163,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u92 Z1440 92),(R u127 (R u111 Z2420 111) 127),Z3756⟩,⟨(R Z668 u79 79),(R u34 (R u1 Z1666 1) 34),(R (R Z2724 u55 55) u61 61),Z3932⟩,⟨Z970,(R u98 Z1949 98),Z2992,Z4027⟩,⟨Z1226,(R Z2220 u123 123),Z3418,Z4094⟩⟩,⟨⟨(R u15 Z513 15),Z1490,(R u34 (R u18 Z2551 18) 34),Z3803⟩,⟨(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47),(R u98 Z1742 98),Z2781,Z3951⟩,⟨Z1051,Z2064,(R (R Z3093 u28 28) u59 59),Z4043⟩,⟨Z1268,Z2265,Z3538,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4117,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1280,(R Z2275 u112 112),Z3559⟩,⟨(R u15 Z524 15),Z1500,(R u98 (R u82 Z2583 82) 98),Z3823⟩,⟨(R (R (R Z827 u72 72) u79 79) u112 112),(R Z1769 u36 36),Z2789,Z3957⟩,⟨Z1059,Z2077,(R u92 Z3112 92),Z4048⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4133 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u92 (R u82 Z1329 82) 92),(R u111 Z2313 111),Z3617⟩,⟨(R u92 Z597 92),Z1532,(R Z2643 u119 119),Z3861⟩,⟨(R u82 Z910 82),Z1855,(R (R Z2911 u104 104) u128 128),Z3996⟩,⟨(R u82 Z1113 82),(R u34 Z2126 34),(R (R Z3226 u125 125) u128 128),Z4064⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4152,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u92 Z1426 92),Z2351,Z3706⟩,⟨Z638,(R (R (R (R Z1627 u16 16) u24 24) u28 28) u31 31),Z2692,Z3921⟩,⟨Z951,Z1903,(R (R Z2964 u123 123) u125 125),Z4016⟩,⟨Z1167,Z2185,Z3323,Z4080⟩⟩,⟨⟨(R u65 Z440 65),Z1447,(R u40 Z2449 40),Z3763⟩,⟨Z712,(R u98 (R u65 Z1694 65) 98),Z2745,Z3937⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u111 Z1999 111),Z3001,Z4032⟩,⟨Z1236,Z2230,Z3462,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4121,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1286,Z2294,Z3575⟩,⟨(R u15 Z531 15),Z1504,Z2598,Z3832⟩,⟨(R u18 (R u1 Z838 1) 18),Z1791,Z2799,Z3981⟩,⟨Z1069,Z2089,Z3194,Z4052⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),(R Z4137 u112 112),(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2329,Z3632⟩,⟨(R Z613 u68 68),Z1536,Z2652,Z3874⟩,⟨Z917,Z1868,(R (R Z2933 u59 59) u61 61),(R Z4000 u112 112)⟩,⟨(R u82 Z1120 82),(R u98 Z2148 98),(R u63 Z3265 63),Z4068⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4156,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,(R u92 Z1430 92),Z2365,Z3724⟩,⟨Z653,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u31 31),Z2697,Z3925⟩,⟨Z961,(R u34 Z1910 34),Z2969,Z4020⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2196 u47 47) u59 59),Z3331,Z4084⟩⟩,⟨⟨(R u65 Z449 65),Z1464,Z2511,Z3774⟩,⟨Z720,(R u98 Z1731 98),(R Z2751 u125 125),Z3943⟩,⟨Z1025,(R u40 Z2019 40),Z3010,Z4036⟩,⟨Z1251,Z2239,Z3467,(R Z4105 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4125,Z88,Z88⟩,(R u18 Z1297 18),(R (R Z2300 u47 47) u61 61),Z3591⟩,⟨Z548,Z1513,(R (R Z2619 u55 55) u59 59),Z3840⟩,⟨(R u82 (R u65 Z864 65) 82),Z1796,Z2859,Z3985⟩,⟨Z1075,Z2106,(R Z3200 u61 61),(R Z4056 u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4141,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u92 Z1370 92),Z2333,Z3642⟩,⟨(R u15 Z622 15),Z1541,Z2678,Z3881⟩,⟨Z935,Z1881,Z2946,Z4007⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),(R u98 Z2157 98),(R u63 Z3269 63),Z4072⟩⟩,⟨⟨⟨(R (R Z350 u72 72) u79 79),Z4160,(R (R Z350 u72 72) u79 79),(R (R Z350 u72 72) u79 79)⟩,(R u92 Z1437 92),(R Z2377 u112 112),Z3739⟩,⟨(R Z665 u79 79),(R u92 Z1649 92),Z2710,Z3929⟩,⟨Z965,(R u98 Z1937 98),Z2989,Z4024⟩,⟨Z1215,(R u111 Z2207 111),Z3339,Z4090⟩⟩,⟨⟨(R Z509 u66 66),(R (R Z1473 u31 31) u61 61),Z2537,Z3791⟩,⟨(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31),(R u98 Z1737 98),Z2757,Z3948⟩,⟨Z1039,(R u40 (R u8 Z2026 8) 40),Z3017,Z4040⟩,⟨Z1264,Z2257,Z3505,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4129,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1322 82),(R u111 Z2306 111),Z3613⟩,⟨(R Z560 u79 79),Z1527,Z2630,Z3854⟩,⟨(R u82 Z902 82),(R u98 Z1839 98),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3992⟩,⟨(R u82 Z1103 82),Z2117,Z3222,Z4060⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4146,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u92 Z1421 92),Z2342,Z3684⟩,⟨(R u15 Z632 15),Z1548,Z2682,Z3885⟩,⟨Z940,Z1894,(R (R Z2959 u123 123) u125 125),Z4011⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2170,(R u63 Z3273 63),Z4076⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4164,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u92 Z1441 92),(R u127 (R u111 Z2422 111) 127),Z3758⟩,⟨(R Z670 u79 79),(R u34 (R u1 Z1668 1) 34),(R (R Z2726 u55 55) u61 61),Z3933⟩,⟨(R u18 Z974 18),(R u98 Z1950 98),Z2994,Z4028⟩,⟨(R Z1229 u72 72),Z2223,Z3434,Z4096⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3806⟩,⟨(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47),(R u98 (R Z1745 u66 66) 98),Z2782,(R Z3952 u112 112)⟩,⟨Z1052,Z2065,(R (R Z3094 u28 28) u59 59),Z4044⟩,⟨Z1271,Z2269,Z3539,Z4113⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
