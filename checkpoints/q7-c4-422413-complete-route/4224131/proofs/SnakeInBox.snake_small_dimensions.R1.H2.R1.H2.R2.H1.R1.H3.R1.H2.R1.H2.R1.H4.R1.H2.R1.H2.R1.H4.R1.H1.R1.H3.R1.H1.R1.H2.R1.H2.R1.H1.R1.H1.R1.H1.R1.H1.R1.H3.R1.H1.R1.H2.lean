import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2577735 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 101167352135830) (lf 63229100089443) (lf 10201096216)) (node (lf 12282159251) (lf 106115557187741) (lf 9298226494919463764140) (lf 105565330604086)) (node (lf 352291) (lf 14564270279) (lf 2072701) (lf 16644685944)) (node (lf 8707709976289488486540) (lf 119311441649815) (lf 3195205) (lf 8707709976289488486540))) (node (node (lf 13355901063) (lf 136901614297269) (lf 1612345848116297766) (lf 105563585773596)) (node (lf 7969822190145161576596) (lf 9298010295745849426076) (lf 1666395641519816786) (lf 119859250413626)) (node (lf 1876149) (lf 8634058124478159274122) (lf 1056893) (lf 133055537627226)) (node (lf 864788446912544936) (lf 136903762043093) (lf 3375457) (lf 864788446912544936))) (node (node (lf 13892706443) (lf 9150449853405299277976) (lf 136904835915945) (lf 12886237248)) (node (lf 14698111115) (lf 581699) (lf 112434528969722038816768052) (lf 126456722931776)) (node (lf 1384489) (lf 63228026183699) (lf 3260709) (lf 16108044394)) (node (lf 102816619585683) (lf 121510733373595) (lf 3285391) (lf 102816619585683))) (node (node (lf 14161240211) (lf 1548349) (lf 15906726059) (lf 16643981347)) (node (lf 8117414155484147122316) (lf 1876173) (lf 66528306077785) (lf 15704342595)) (node (lf 102816082649227) (lf 14564368595) (lf 3359035) (lf 102816082649227)) (node (lf 16443187381) (lf 139103053766861) (lf 3219847) (lf 16443187381)))) (node (node (node (lf 1597575) (lf 1515577) (lf 8929278099347788546210) (lf 119856968712216)) (node (lf 14429642887) (lf 103916399599773) (lf 1974447) (lf 117659958689846)) (node (lf 1400995) (lf 1663051) (lf 14020102025498287898684) (lf 15369683030)) (node (lf 20267261994) (lf 972895731106496662) (lf 3162439) (lf 20267261994))) (node (node (lf 11476770955) (lf 101717107875993) (lf 15638257863) (lf 10469810204)) (node (lf 32437539397643) (lf 1441222253865304120) (lf 134706483716275) (lf 128655343566906)) (node (lf 56628540153895) (lf 15906611405) (lf 1056833) (lf 15705350250)) (node (lf 1466419) (lf 136903762043033) (lf 3514795) (lf 1466419))) (node (node (lf 927837190347636870) (lf 1414163272302936090) (lf 136904835670185) (lf 1687715)) (node (lf 8043618171440365453450) (lf 1630403) (lf 136905641320661) (lf 136352327729216)) (node (lf 12416589993) (lf 133605361361107) (lf 3408175) (lf 16644964472)) (node (lf 6863008549520194945170) (lf 120960977551514) (lf 3424627) (lf 6863008549520194945170))) (node (node (lf 954862087519248530) (lf 68723839311931) (lf 15772442795) (lf 11677491246)) (node (lf 10403111055) (lf 1468229558381068294) (lf 13872528070710125068344) (lf 16241279043)) (node (lf 8633859947400709554314) (lf 16443449557) (lf 3506491) (lf 8633859947400709554314)) (node (lf 1499191) (lf 139103053652125) (lf 3359103) (lf 1499191)))) (node (node (node (lf 1335443) (lf 66524816023607) (lf 1876195) (lf 16107372568)) (node (lf 1253401) (lf 139101174472885) (lf 1892559) (lf 16107618358)) (node (lf 1384611) (lf 129207314784459) (lf 139104127525053) (lf 133055269191766)) (node (lf 96218744414351) (lf 5973401685) (lf 3408215) (lf 96218744414351))) (node (node (lf 11476885643) (lf 136902151184565) (lf 127008828350631) (lf 16107405340)) (node (lf 12550643867) (lf 106115557171361) (lf 134156727763122) (lf 138550948364346)) (node (lf 100616656707719) (lf 13893198023) (lf 3449251) (lf 16643981413)) (node (lf 63225878470707) (lf 977398781112287384) (lf 3457383) (lf 63225878470707))) (node (node (lf 5570256915) (lf 103916399583387) (lf 1925227) (lf 14631067738)) (node (lf 121506840682651) (lf 178127595274306) (lf 139104933028053) (lf 14362001475)) (node (lf 1400875) (lf 133605361344659) (lf 3326259) (lf 138555109113976)) (node (lf 4094107701) (lf 6241869909) (lf 3277173) (lf 4094107701))) (node (node (lf 100615582834835) (lf 68723839311925) (lf 68726792478765) (lf 119858445107246)) (node (lf 10738647182) (lf 118210990497927) (lf 136905641107641) (lf 16913031292)) (node (lf 12684992683) (lf 16443416725) (lf 3375425) (lf 12684992683)) (node (lf 1396146674501730326) (lf 1135028616763637916) (lf 3473791) (lf 1396146674501730326)))) (node (node (node (lf 10134610055) (lf 66524816023593) (lf 1892455) (lf 10469269532)) (node (lf 119309428007063) (lf 139100905906333) (lf 16175177905) (lf 12482797626)) (node (lf 1482921) (lf 129206509461643) (lf 139104060407996) (lf 15369715802)) (node (lf 106114751783085) (lf 8120901717) (lf 3359067) (lf 106114751783085))) (node (node (lf 95118293049483) (lf 136902151184537) (lf 66527500754985) (lf 11678277678)) (node (lf 120409073885339) (lf 106115490054304) (lf 2007157) (lf 117660629778496)) (node (lf 127005875298439) (lf 113813011087502) (lf 3383707) (lf 16108011622)) (node (lf 100617462112403) (lf 12765570287955625000986) (lf 3391851) (lf 100617462112403))) (node (node (lf 10403111059) (lf 103366643826842) (lf 1630362445917274154) (lf 15704809578)) (node (lf 121508719763613) (lf 1679561) (lf 9150688575524852891828) (lf 1597541)) (node (lf 58827831894059) (lf 8929206034056095482002) (lf 3473719) (lf 58827831894059)) (node (lf 12685058227) (lf 6241820701) (lf 3424633) (lf 12685058227))) (node (node (lf 14429659287) (lf 68723570810909) (lf 139104396091597) (lf 16107552814)) (node (lf 12953329817) (lf 8486466157489772093634) (lf 136905573990584) (lf 15436726374)) (node (lf 15906250925) (lf 12617996333166656897046) (lf 3506497) (lf 15906250925)) (node (lf 101717107859607) (lf 6376087639) (lf 10939990040) (lf 101717107859607))))) (node (node (node (node (lf 1138823) (lf 828762948696850582) (lf 133606435250403) (lf 13087473688)) (node (lf 14429642899) (lf 139101174472891) (lf 1974507) (lf 12214362166)) (node (lf 417827) (lf 15638012103) (lf 68727329366077) (lf 16913121404)) (node (lf 1433647) (lf 118211661586583) (lf 3260741) (lf 1433647))) (node (node (lf 13356032135) (lf 106115288719529) (lf 1612345298024710182) (lf 13087506460)) (node (lf 972878684850667668) (lf 9298023808193998979228) (lf 1666395641519816754) (lf 12483076154)) (node (lf 1026919682631073954) (lf 14832738507) (lf 8658067521) (lf 136354072559706)) (node (lf 1080961229026328744) (lf 119311441764505) (lf 3408225) (lf 1080961229026328744))) (node (node (lf 11745222791) (lf 1531963) (lf 128108608430249) (lf 1597475)) (node (lf 14698373275) (lf 614467) (lf 112434676543674628493180980) (lf 128655746220096)) (node (lf 11879653543) (lf 102158438020455122562727954) (lf 3309861) (lf 136355146301546)) (node (lf 133603213631667) (lf 120410684874907) (lf 3482023) (lf 133603213631667))) (node (node (lf 14161436819) (lf 35738222026805) (lf 130307900334251) (lf 16644333688)) (node (lf 10805797015) (lf 1876181) (lf 66528305946681) (lf 15705071722)) (node (lf 129205167055019) (lf 14832804051) (lf 3391803) (lf 129205167055019)) (node (lf 12685058197) (lf 121510733389981) (lf 3375485) (lf 12685058197)))) (node (node (node (lf 1204363) (lf 35737953558581) (lf 827491) (lf 15369175064)) (node (lf 14429905047) (lf 139100906021037) (lf 1925351) (lf 119858981978166)) (node (lf 1466531) (lf 1486246156182241290) (lf 139104664527069) (lf 126458199326806)) (node (lf 20267261990) (lf 118761685827734) (lf 3162443) (lf 20267261990))) (node (node (lf 10403045515) (lf 136901614297257) (lf 15638257831) (lf 15369207836)) (node (lf 50031738724379) (lf 175930450911292) (lf 134706483585203) (lf 16107651130)) (node (lf 30239724199943) (lf 14832738445) (lf 3162371) (lf 1966181)) (node (lf 32439284441139) (lf 136903762026649) (lf 3539297) (lf 32439284441139))) (node (node (lf 1204243) (lf 1414162721943142426) (lf 8855486620552901755048) (lf 14362001443)) (node (lf 1286173) (lf 1663171) (lf 136905641320629) (lf 138551351017536)) (node (lf 15637815465) (lf 133605361377491) (lf 3440943) (lf 16913399932)) (node (lf 8929061901273753084066) (lf 990912328639266970) (lf 3473779) (lf 8929061901273753084066))) (node (node (lf 1237015) (lf 33539064438813) (lf 129207851638955) (lf 13087653934)) (node (lf 87971266216078) (lf 118211393167559) (lf 13872528070709319761976) (lf 16241942642)) (node (lf 8633913991695749628042) (lf 14564368533) (lf 3522875) (lf 8633913991695749628042)) (node (lf 31339772796967) (lf 1135028616763703500) (lf 3383707) (lf 31339772796967)))) (node (node (node (lf 1597587) (lf 66524279136281) (lf 1908965) (lf 133051108442136)) (node (lf 3825410071) (lf 106115557073053) (lf 1892527) (lf 136351656640566)) (node (lf 1417379) (lf 120410282221707) (lf 139104597410012) (lf 136353804124246)) (node (lf 11745452199) (lf 8120901719) (lf 3424599) (lf 11745452199))) (node (node (lf 13624369291) (lf 136901614280857) (lf 15503777959) (lf 133051376877596)) (node (lf 14698127515) (lf 106115557105825) (lf 1099011914909499570) (lf 12885450816)) (node (lf 127005875314855) (lf 113813078204559) (lf 3482023) (lf 16644874360)) (node (lf 92484965266054652776169490) (lf 1117012018828214424) (lf 3539303) (lf 92484965266054652776169490))) (node (node (lf 10403094675) (lf 102816351084699) (lf 59930565173323) (lf 1335397)) (node (lf 121506572230805) (lf 1646787) (lf 139104933028021) (lf 14362894422)) (node (lf 32438747504683) (lf 8043744303020015894674) (lf 3359031) (lf 32438747504683)) (node (lf 7852204085) (lf 8389369947) (lf 3309941) (lf 7852204085))) (node (node (lf 118207768879251) (lf 35738221912093) (lf 139104396091627) (lf 15369355310)) (node (lf 10335993998) (lf 127008023109831) (lf 136904835801273) (lf 14362984534)) (node (lf 11611234445) (lf 1761367) (lf 3408193) (lf 11611234445)) (node (lf 1396146124410372118) (lf 1135028616360984732) (lf 3506559) (lf 1396146124410372118)))) (node (node (node (lf 11208351879) (lf 66524816023577) (lf 57731273482311) (lf 10940022812)) (node (lf 119309428072601) (lf 7084401006900703232156) (lf 16175145137) (lf 13087752250)) (node (lf 1876137) (lf 129207314768011) (lf 1056863) (lf 126458467762266)) (node (lf 106114751783081) (lf 5973385241) (lf 3391835) (lf 106114751783081))) (node (node (lf 112160656171146) (lf 136901614182553) (lf 1621361843598295080) (lf 12215148598)) (node (lf 12550627475) (lf 106115489988768) (lf 68727597867123) (lf 119859653066816)) (node (lf 6715398561535624495238) (lf 1728595) (lf 3375389) (lf 133056342933606)) (node (lf 133602945179827) (lf 12765570287955624935450) (lf 3441003) (lf 133602945179827))) (node (node (lf 12013723795) (lf 103366643761306) (lf 1630361895557480490) (lf 1966115)) (node (lf 121508719730837) (lf 1745097) (lf 9298262528114529304756) (lf 1876163)) (node (lf 58827026554891) (lf 5973385299) (lf 3506487) (lf 58827026554891)) (node (lf 12148170901) (lf 8389369885) (lf 3449251) (lf 12148170901))) (node (node (lf 100615582834823) (lf 95509714816837451367415836) (lf 139104396091565) (lf 133052584837166)) (node (lf 106113677893785) (lf 7896134315035445444742) (lf 1121530463204868280) (lf 15705161834)) (node (lf 12684992653) (lf 12617996333166656798742) (lf 3522881) (lf 12684992653)) (node (lf 100617327796375) (lf 761945) (lf 100065759117336) (lf 100617327796375))))) (node (node (node (node (lf 1204359) (lf 101167352037526) (lf 8634112179769926238370) (lf 13825671192)) (node (lf 118209782145171) (lf 103916399665309) (lf 1974503) (lf 13087719478)) (node (lf 811043) (lf 15638143177) (lf 14020102025498824900700) (lf 119861129461846)) (node (lf 166029410254886) (lf 118761685926086) (lf 3293509) (lf 166029410254886))) (node (node (lf 891803995751956615) (lf 106115288719513) (lf 15638257891) (lf 13825703964)) (node (lf 972878685320454294) (lf 1581121) (lf 1666395641519685682) (lf 15369453626)) (node (lf 1368103) (lf 15906480331) (lf 1056889) (lf 138553095848026)) (node (lf 1080969475564880044) (lf 136903762043081) (lf 3440993) (lf 1080969475564880044))) (node (node (lf 13892706439) (lf 1414163272303001642) (lf 136905372803273) (lf 1335363)) (node (lf 120409073868947) (lf 680003) (lf 112434676557187076642734132) (lf 16107700288)) (node (lf 12416524455) (lf 120410953392339) (lf 3326245) (lf 138554169589866)) (node (lf 133602945163411) (lf 120960977617098) (lf 3359091) (lf 133602945163411))) (node (node (lf 954848893111279762) (lf 35738222026797) (lf 130307900137643) (lf 16912769148)) (node (lf 10805797007) (lf 1026937276964864194) (lf 13872528070710125199448) (lf 1966147)) (node (lf 129205167022219) (lf 16443416787) (lf 3440955) (lf 129205167022219)) (node (lf 16443220149) (lf 139103053766813) (lf 3391869) (lf 16443220149)))) (node (node (node (lf 1335435) (lf 35737953558569) (lf 860261) (lf 126454038577176)) (node (lf 118209782145159) (lf 139100906021021) (lf 1925327) (lf 15369420854)) (node (lf 1859747) (lf 120410416455883) (lf 139104664527037) (lf 128657222615126)) (node (lf 166029410254886) (lf 118211594469526) (lf 3277139) (lf 166029410254886))) (node (node (lf 11476787339) (lf 136901614297241) (lf 15504007367) (lf 126454307012636)) (node (lf 10537361555) (lf 175930450911288) (lf 134156727894226) (lf 133053390143546)) (node (lf 56628540203047) (lf 15906480269) (lf 3350935) (lf 1966309)) (node (lf 63225878454323) (lf 136903761928345) (lf 3408231) (lf 63225878454323))) (node (node (lf 3422740499) (lf 103916399648939) (lf 9150634525732254580904) (lf 14362632278)) (node (lf 1279072875734867994) (lf 1728707) (lf 139104664576213) (lf 1687619)) (node (lf 15637881001) (lf 120410953375891) (lf 3457327) (lf 136355683172466)) (node (lf 8929043885775664726162) (lf 120410617757850) (lf 3506547) (lf 8929043885775664726162))) (node (node (lf 47832447000599) (lf 68723570860061) (lf 1062978719843958954) (lf 13825851438)) (node (lf 10738679958) (lf 113812943986823) (lf 136905641238745) (lf 16643981379)) (node (lf 1417261) (lf 16443482325) (lf 3277117) (lf 1417261)) (node (lf 1396146674501828646) (lf 995415378645057692) (lf 3408255) (lf 1396146674501828646)))) (node (node (node (lf 873787397950750854) (lf 35737953542169) (lf 1941733) (lf 136349643374616)) (node (lf 101715631349911) (lf 139101174472877) (lf 1695919) (lf 138550679928886)) (node (lf 1482915) (lf 129207314800843) (lf 139104597409980) (lf 138552827412566)) (node (lf 11745452175) (lf 5973401625) (lf 3490135) (lf 11745452175))) (node (node (lf 13624500363) (lf 106115288604825) (lf 1044962122311188646) (lf 136349911810076)) (node (lf 102814874558603) (lf 106115288670369) (lf 1099011914909499570) (lf 13087801408)) (node (lf 100617059360903) (lf 13893197967) (lf 3514795) (lf 16913309820)) (node (lf 92487031319405306755432466) (lf 1794139) (lf 3211625) (lf 92487031319405306755432466))) (node (node (lf 12013707411) (lf 846779546229620890) (lf 1630362445917470794) (lf 1876131)) (node (lf 121508719730843) (lf 1679555) (lf 139104664330421) (lf 14630469699)) (node (lf 58827026571307) (lf 8929188018558074372242) (lf 3408183) (lf 58827026571307)) (node (lf 7852236853) (lf 6241869853) (lf 3375481) (lf 7852236853))) (node (node (lf 10268893319) (lf 68723839311917) (lf 139104127639757) (lf 126455514972206)) (node (lf 10805813401) (lf 118211393151111) (lf 136905574121688) (lf 14631419994)) (node (lf 15906218155) (lf 47834326425623) (lf 3440961) (lf 15906218155)) (node (lf 101717107957927) (lf 778331) (lf 3539327) (lf 101717107957927)))) (node (node (node (lf 13355835527) (lf 94298575369917379513745432) (lf 57731273482279) (lf 100066027552796)) (node (lf 828750302635278484) (lf 9298023808194401697948) (lf 132506990739632) (lf 13825949754)) (node (lf 1482925) (lf 8634004080183119200394) (lf 25636634718) (lf 128657491050586)) (node (lf 132504104607917) (lf 8120901657) (lf 3490139) (lf 132504104607917))) (node (node (lf 112161730035853) (lf 7084382990303170461848) (lf 136905372803303) (lf 12482723875)) (node (lf 14698111123) (lf 106115221553312) (lf 66528306159669) (lf 12885729344)) (node (lf 8486285992611741450374) (lf 63228026200147) (lf 3178789) (lf 136354877866086)) (node (lf 102816485367955) (lf 121510733439179) (lf 3457387) (lf 102816485367955))) (node (node (lf 14161207443) (lf 846779546229620890) (lf 15906726115) (lf 1966243)) (node (lf 6936696433977169445004) (lf 1876169) (lf 9298276040562678857908) (lf 15435874371)) (node (lf 102815948431499) (lf 7852433491) (lf 3522871) (lf 102815948431499)) (node (lf 16443154611) (lf 139103053766869) (lf 3506553) (lf 16443154611))) (node (node (lf 118207768879239) (lf 106115557187765) (lf 9298240007368016167116) (lf 136351119769646)) (node (lf 105563922071704) (lf 8486430125394151096454) (lf 136904768684216) (lf 1966286)) (node (lf 15906349229) (lf 12617996332616565440534) (lf 3547567) (lf 15906349229)) (node (lf 828762948696850582) (lf 1585337443887579224) (lf 102264782405656) (lf 828762948696850582))))) (node (node (node (node (lf 1335431) (lf 100617260679318) (lf 8929260084949279064226) (lf 117657945423896)) (node (lf 12282159239) (lf 139100906021045) (lf 1974479) (lf 13825916982)) (node (lf 1368227) (lf 127557845983430) (lf 14020102025498824769596) (lf 14362124374)) (node (lf 166029410254886) (lf 118761685926038) (lf 3342661) (lf 166029410254886))) (node (node (lf 9597722763) (lf 136902151184567) (lf 128108608643271) (lf 119857237147676)) (node (lf 1269787) (lf 1441222253865304120) (lf 1666395090623021106) (lf 126456320278586)) (node (lf 30239724216359) (lf 13758980237) (lf 8658034753) (lf 15436914790)) (node (lf 1080969475564880040) (lf 119311441666201) (lf 3490145) (lf 1080969475564880040))) (node (node (lf 13892968591) (lf 1414163272303001626) (lf 136905372803241) (lf 1597603)) (node (lf 120409073868939) (lf 811075) (lf 139104933028083) (lf 133053792796736)) (node (lf 15637749927) (lf 133605092925651) (lf 3359023) (lf 16242311282)) (node (lf 133603213598867) (lf 120960977617050) (lf 3391859) (lf 133603213598867))) (node (node (lf 954862087250813074) (lf 35738222026781) (lf 15772442827) (lf 105564793733166)) (node (lf 10805764239) (lf 1630279) (lf 13872528070710125199416) (lf 1966275)) (node (lf 8633913991695816810658) (lf 14832836821) (lf 3473723) (lf 8633913991695816810658)) (node (lf 9002857885867424759956) (lf 139103053717661) (lf 3416479) (lf 9002857885867424759956)))) (node (node (node (lf 1597579) (lf 35737953558553) (lf 958565) (lf 128653061865496)) (node (lf 7896026202252887867526) (lf 106115557138589) (lf 1925295) (lf 128655075131446)) (node (lf 10773348927599370633250) (lf 113813212455051) (lf 139104664395965) (lf 16107880534)) (node (lf 97318524510375) (lf 1777753) (lf 3359063) (lf 97318524510375))) (node (node (lf 13624270987) (lf 106115288703129) (lf 15504007335) (lf 128653330300956)) (node (lf 10537361547) (lf 1441222253865304120) (lf 134156727894194) (lf 136351925076026)) (node (lf 100617059377319) (lf 1062970472097464460) (lf 3416479) (lf 16242221170)) (node (lf 32439284424723) (lf 1117012018962530504) (lf 3424615) (lf 32439284424723))) (node (node (lf 5570224147) (lf 103916399648923) (lf 9150666052578913616040) (lf 14630469667)) (node (lf 88521223397525) (lf 1859779) (lf 139104664576181) (lf 1687747)) (node (lf 1044936280432255142) (lf 133605092909203) (lf 3522863) (lf 138554706460786)) (node (lf 8929061900174174208146) (lf 1810525) (lf 3539315) (lf 8929061900174174208146))) (node (node (lf 10268893331) (lf 35738221977629) (lf 1941613) (lf 117659421818926)) (node (lf 10738679950) (lf 127008023060679) (lf 136905641238713) (lf 16644595832)) (node (lf 11879686315) (lf 14832803989) (lf 3350935) (lf 11879686315)) (node (lf 1396146674501828630) (lf 1135028616763703452) (lf 3441023) (lf 1396146674501828630)))) (node (node (node (lf 4764917767) (lf 66524816023605) (lf 2007269) (lf 138548666662936)) (node (lf 119307817394327) (lf 139101174472861) (lf 1080992568866095278) (lf 105565599039546)) (node (lf 1417385) (lf 120410416439435) (lf 139104597278908) (lf 14630559834)) (node (lf 792729753094504590) (lf 66526426882073) (lf 3211609) (lf 792729753094504590))) (node (node (lf 7453250302387237781643) (lf 136902151184553) (lf 1908841) (lf 138548935098396)) (node (lf 120407060603019) (lf 106115490054320) (lf 133605831098546) (lf 13825998912)) (node (lf 127005875364007) (lf 13893165199) (lf 3547567) (lf 128658296356966)) (node (lf 102816619602099) (lf 12765570287955625001034) (lf 3342697) (lf 102816619602099))) (node (node (lf 14161191059) (lf 103366643826858) (lf 1630362445917470762) (lf 15436374118)) (node (lf 121506840682645) (lf 1745091) (lf 9298276040563618513076) (lf 14631329882)) (node (lf 32438747488267) (lf 8929206032956583854226) (lf 3424567) (lf 32438747488267)) (node (lf 12416622771) (lf 8389369941) (lf 3408249) (lf 12416622771))) (node (node (lf 12282175639) (lf 68723839311901) (lf 139104127639725) (lf 128654538260526)) (node (lf 12953329821) (lf 127008023044231) (lf 136905574121656) (lf 1876174)) (node (lf 12685025453) (lf 12617996333166656897094) (lf 3473729) (lf 12685025453)) (node (lf 101717107957911) (lf 778327) (lf 85772107743256) (lf 101717107957911)))) (node (node (node (lf 11208417415) (lf 106115288719541) (lf 1612345848116297798) (lf 102265050841116)) (node (lf 972865490711134356) (lf 9298023808194401632412) (lf 1990771) (lf 117660227125306)) (node (lf 1876141) (lf 8634058123378647646346) (lf 8658067577) (lf 16107913306)) (node (lf 132504104607913) (lf 12691900403601495457816) (lf 3318163) (lf 132504104607913))) (node (node (lf 11745222795) (lf 9150418326558640242840) (lf 136904835915977) (lf 12483584058)) (node (lf 12550627467) (lf 1597507) (lf 68727329415221) (lf 15369502784)) (node (lf 8486322024707295297670) (lf 63228026216531) (lf 3195173) (lf 138553901154406)) (node (lf 133603213615283) (lf 121510733439131) (lf 3539307) (lf 133603213615283))) (node (node (lf 12013756563) (lf 102816283967642) (lf 15906726091) (lf 16241680498)) (node (lf 8117414157133615939724) (lf 1745101) (lf 2039929) (lf 15436636262)) (node (lf 129205167038635) (lf 7852466261) (lf 3326265) (lf 129205167038635)) (node (lf 12685090997) (lf 121510733455517) (lf 3187075) (lf 12685090997))) (node (node (lf 118209782161559) (lf 106115557187757) (lf 8855504637150434525356) (lf 102266795671606)) (node (lf 1335331) (lf 8486466154191170060422) (lf 1121530463204868280) (lf 16242032754)) (node (lf 15906218125) (lf 119311441748119) (lf 3178821) (lf 15906218125)) (node (lf 101167352135846) (lf 1859683) (lf 105563317338136) (lf 101167352135846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x152a3a9c34b0709 0x1d5e2d787558bb6 0x15c23acc39d0c19 0xe74308475b8bd6) (w 0x14dc2bd475d8e92 0x1d663ac873c8af7 0x15d43afc5db0bb1 0xe9e1d382e48ec3)) (q (w 0x17643b1c5db0b49 0x14e42f4851c8bb3 0x1d9e2f585e88ecb 0x15823b4c51d0b42) (w 0x14cc2d845618bd6 0x1db60a282008ed7 0x14743b3c7670ba9 0x1dc63ad85468edf))) (q (q (w 0x61a3b9c2090401 0x70c12b4775825a 0x1c7c1ea86308eef 0x14e42a381888ef3) (w 0x1dee2f9851c8a8f 0x62a3bec2670c61 0x494103477f825a 0xfd41fb87048f03)) (q (w 0x1ce409986908e0b 0x1e160ac81888f07 0x1e1e08581c70029 0x7b23c4c08b01e5) (w 0x78426e478b8422 0x10ce219838a8f1b 0x14523c7c1d70391 0x15c23c8c17102ea)))) (q (q (q (w 0xea427e47938ac2 0x1e5e26384b08f2b 0x3c23ccc22f0245 0x1e4076479b80f2) (w 0x1dc03c86888f3b 0x11c077479f81da 0x1b4c32680148f43 0x169e2d485a68f47)) (q (w 0x67c15e47a58af2 0x14c629885568f4f 0x1ea62f285e70ae5 0x16842ccc5eb0b31) (w 0x14d629a85688f57 0x16722b4c5e70ac5 0x194400a45358a6a 0x1e7438246518dae))) (q (q (w 0x199437880148f3b 0x1ad432080148de3 0x1a6c31f80148f5b 0x1ebe0bb82a08c7f) (w 0x1514168852d0b0d 0x17be2f7851c8f63 0xa5428c81790575 0x1e6611a87988f67)) (q (w 0xf223dac3170d6d 0xe9a3dbc3e1061a 0x11c37a43a38746 0x10437a43a78ce2) (w 0x14cc2a647b98ca2 0x15dc3dec18b0f77 0x1bcc02080148aef 0x1efe1fb86d30c9a))))) (q (q (q (q (w 0x199a3e0c3f70d71 0x52333c6b7092a 0x30400a46558caa 0xb341e247c3817a) (w 0x17ac2a947c58596 0x1d863b084e88f8f 0x7c43e4c7c70ae1 0x105420b85128f97)) (q (w 0x1f3e2ed85928f9b 0x522c7c5eb0b1d 0x17c23e8c6850c76 0x153628e854d0b86) (w 0x14dc2a747d38316 0xb923eac18b0a9f 0xe4c34947d787c2 0x179c2f247d98d12))) (q (q (w 0x1f760a381228fb7 0x1936384864d0245 0x95a2bfc57f05a1 0x1452384c1090216) (w 0x1e643efc415082e 0x199409147098e12 0x14b42a246658e6a 0xfc077452d821e)) (q (w 0x1e6603780ec8a8b 0x131c27c47e18176 0xadc0b782568fc7 0x132c3ee47e584fe) (w 0x41c27c84fd082e 0x1f9e20b84ae8fbb 0x97a3f4c28304b1 0x1e9415547eb805a)))) (q (q (q (w 0x1fbe1fb869e8fdb 0x1eb23f8c34d070d 0x1adc1a687f38082 0x42c10347f58d76) (w 0x2ec32847f7820e 0x1ada3fcc0c3017e 0xb341c647f38fe6 0x2ec00a47fb8592)) (q (w 0x1f2c15747fd817e 0x1f2e02380f2855f 0x12ba3ffc5690aa9 0x2f40764801898e) (w 0x166e2f3859a9007 0x13d22c8c3b90b22 0x14943644805898e 0x149434948078a52))) (q (q (w 0x155e3aa85569013 0x202e0f887558316 0xaea406c20909f1 0x204614a880f833a) (w 0x78c1b780db00d1 0xbfe16482fe81b7 0x1c6a409c3170789 0x18da39dc73b067e)) (q (w 0x17a240ac26904ce 0x17a628e82ab0eb6 0x19ac00a475b84ee 0x1fdc00a48178c72) (w 0x34c03447f78ff6 0x5240cc05306de 0x1a2324c6cf0c92 0x149439e481b83b6)))))) (q (q (q (q (q (w 0x104420b84ac903b 0x4f6083813c903f 0x1d222f9c5a90be5 0x6dc12b48218a4a) (w 0x105c27b482384fa 0x12ec27448258826 0x20a60ac8248904f 0x47411f482b84da)) (q (w 0x15dc156482d822e 0xcec1e6482f8a36 0x4b441748318612 0x17262ed85c8905f) (w 0x20d625188338aca 0x171241bc51b0559 0x3d407645c58bd6 0x14dc2e745eb80f2))) (q (q (w 0x6860a481a09073 0xe9a41dc2f50049 0xe9e1fa86bb105e 0xaa241ec0450029) (w 0x1c6a3d4c5070f52 0x5241fc68b025a 0x1202420c0890106 0x77c12c4481882a)) (q (w 0x1f6c2eb484383ae 0xaa43c982468baf 0x6342ab81ec8f27 0x155e2ab818c908b) (w 0x211e0d881591089 0x96412f817102d1 0x10402287fd1093 0x14f42ef852a9097)))) (q (q (q (w 0x56c000c10f0002 0xe74274415582aa 0x14ae2f385c682b7 0x212a29ec1590319) (w 0x15240c6484b8382 0x14bc2a4818a909b 0x3e430245c78b8e 0x1dc4155484f8d6e)) (q (w 0x5bc15b48518312 0x214e0b5816904fe 0x21322d6c5690b59 0x924297c5630a5e) (w 0x21560ac812d109b 0x7ca42bc4bb0949 0x1eec0c347ff8ffe 0x14e42b8883690b3))) (q (q (w 0x179c2a445398aa6 0x3641f945538ac6 0x20de13482aa8ac7 0x216e10782110c29) (w 0x67c150c2a1056d 0x217e08b811910bb 0x19f635781590cf9 0x1bd2430c0c3078d)) (q (w 0x4b40f8486387ea 0x219e0d8824a90cb 0x141a29bc5370ad5 0x83c303456b8976) (w 0x84c0ad48698f82 0x21ae03580f282b7 0x101e0868411080d 0x3c2436c5610bc5))))) (q (q (q (q (w 0x14cc2ac486f808a 0x21c61fb86f28a67 0x1e4a439c4b90a25 0x145a3c9c51b04ce) (w 0x1bba43ac4b904c2 0x1f5a43bc6b50422 0x21e61e287d787ba 0x2f41e6805d01d9)) (q (w 0x21f61b484d890f7 0x1f2615487c903dd 0x145a43fc12d108d 0x171c253488183ba) (w 0x128423788728b8f 0x220e1df825a90e7 0xf3c442c4b90a2d 0x222606283c6910f))) (q (q (w 0x159c2dec5c30b79 0x14ce29985b08b87 0x16b621185ad10cd 0x16c6200812d02b2) (w 0x16e2445c1b1048d 0x22362aa85b98bce 0x170e12485c308ad 0xada447c36506a9)) (q (w 0x100422d48918446 0x225629b82449127 0x20f2183c333060d 0x1a1431d86870082) (w 0x20f6061825e8c77 0x218c02283f50f71 0x225e1fa86a08f73 0x1c7244cc3f50e35)))) (q (q (q (w 0xdb428c489b87ea 0xb2c16683cc913b 0x844109884e913f 0x177c2c5484f8e02) (w 0x11402388168b17 0x212608488489143 0xa0c28b48a384be 0x229e10986c8914b)) (q (w 0x22a624a8491027d 0x22ae022801f01e5 0x5403083310719 0x1ad419a80f30066) (w 0x1adc3e0808b0c82 0x1aec1e180f2915b 0x1aec1e188aa915f 0x8c1c686b707ea))) (q (q (w 0x22ae3e088ad003e 0x1adc011801b0672 0x22c61a583cc915b 0xf322d7c5db0b5d) (w 0xed43e180f30fea 0x22b445586410d6a 0x4f22edc7c10116 0xfd435d476d8eda)) (q (w 0xe322edc5db0feb 0xb92455c01f0046 0x8c19c48ad86ce 0x20e425348b38036) (w 0x20e60f984010aba 0x1fce35b80450fe5 0x1ada45ac0230715 0x190445448b79166))))))) (q (q (q (q (q (q (w 0x22de2ed86b7116e 0xe1a198c3310d6d 0x22a435b48b98602 0x2f407945db8bb6) (w 0x176e32085da9153 0x1ed61fa87b50d75 0x6c45b83f5115d 0x1f042ed88ab003e)) (q (w 0xc7c01287c28bb7 0xcc2ed86410d6a 0x1841c686b8915f 0x22de35d80c907f2) (w 0x22dc35b830d115d 0x1fd2198c3310066 0xa6a457c6b7062a 0x22bc19848b782ee))) (q (q (w 0x22ee17a838c8663 0xc8245ec0b30fe9 0x22fe01986b50186 0xfe435c883b0ff9) (w 0xcc445f80c30d76 0x190435a88af117a 0x7c2198c0f30bb6 0xcd419845db8aae)) (q (w 0x1ff60d482068663 0xfd435d834d0fe5 0x22be08b82409077 0x1ada45ec323078d) (w 0x1fcc19c43318662 0x1f041c6834d0d6e 0x136a45fc7f50662 0x230627a84fd03c2)))) (q (q (q (w 0x692461c39709d1 0xf320d2c1a7022e 0xbd43e180f31076 0x1aec19886b50c82) (w 0x1f0445f86b707ea 0xcc61c18338834f 0x1ad442087b50082 0xf340d386b70c82)) (q (w 0x1ad442087b50182 0x97a0d3c1a70c82 0x21cc22a46418352 0x1ed625c84f488ab) (w 0x1fd241dc1d70479 0x53422541a7834e 0x13f23fac4f509f2 0x69c3e048418296))) (q (q (w 0x1f060a2813c834f 0x17c439c76d040d 0x180c2fc8014917f 0xaf40ef82ba8bf3) (w 0x180e08c811d0346 0x2316249848f0809 0x6ae0d581af0001 0x6be28781e509b9)) (q (w 0x8fa088c1110029 0x231e15d82b90292 0x13da464c1c3040d 0x154c43348cb886e) (w 0x233e0e1825e919b 0x43a468c27f04b5 0x155c0f947b18f62 0xa8a469c12d0aaf))))) (q (q (q (q (w 0x101246ac50f03ca 0xc0417d44058822 0x1fb63f683fc85f7 0xfbe1f782df07e1) (w 0xc461f083110791 0x13e21f8c36d0959 0xe3246bc4f5029a 0x22f41e648b99172)) (q (w 0x23660e184b6917b 0x13a246dc1b90401 0x12ec3b3c51d0ece 0x237e3b483fc91bb) (w 0xedc470c59b0bd9 0xfd429083d30a3a 0xf14019831c91c7 0x12ac26c48e5878e))) (q (q (w 0x1d8415448e783ba 0x30c12c47618a4e 0x11ae235825e91d3 0xab2475c0fb0571) (w 0x79412b48ed8436 0xbcc1c648ef83ba 0xee43d583fc91e3 0x23ce0e184ae8f57)) (q (w 0x164e2c9876307f9 0xb423b1c165119d 0xf3c46f45878b0e 0x23de0a1813c91eb) (w 0x165247cc2970571 0xff22f9c51d0be6 0x23ee2f285e70b46 0x237a47ec5ed0a39)))) (q (q (q (w 0xf4c46f48ff87b6 0x240e14088ea9203 0x14742f285e70bd9 0x179e02080f28bcb) (w 0x16522f6c44709ed 0x14dc2fa45958b52 0x241e28e824b120b 0x18e631c866b0f85)) (q (w 0x17d42aec57d0ab9 0xe1a2bec51d03de 0x91a335c3850042 0x1d404f47c384da) (w 0x242e0cf82b69213 0x243633582fd0709 0x7fc100801f0279 0x24460a48204921f))) (q (q (w 0x244e2d287cf06f1 0x12ba48ac22303fd 0x96248bc4cb0376 0x10f427a491983ca) (w 0x247611382049237 0x80248fc4c70a25 0x51c225492189e2 0xe3403f83b29247)) (q (w 0x16141684925870a 0x12dc0ee84dc8b0b 0x17c428e4927895a 0x24a61d584f88be3) (w 0xf122cec5a90b39 0x31c1e645a986ce 0x91c482851c9257 0x147447083b8920b)))))) (q (q (q (q (q (w 0x2c4140825891c3 0x24be0a682b6925b 0x3c2498c2f30709 0xab2499c0ed0056) (w 0x7c0ff4935841e 0x89c27c49378402 0x101e16784069273 0x101240dc0551035)) (q (w 0x42c0e74405821a 0x4ee083813a839f 0xd4a09fc107027d 0x105c26c4353859a) (w 0x136e20b84da89b3 0xbe2204c10d0811 0x42c0e642f98592 0xd5e1668356839b))) (q (q (w 0x5a20b3c10902cd 0xb341aa41698212 0xd66166835886ab 0x135a17ec2c905f9) (w 0x42c0e544d7882e 0x72608581c88397 0x13723c6c4170f19 0x4240b544dd882e)) (q (w 0xc7e165831e82d7 0xc7223fc41508fd 0xb2c190431d8596 0x112e209844a8643) (w 0x11f2227c413089d 0x104c226447d882a 0x1e3e085878e889b 0x223a450c0411141)))) (q (q (q (w 0x105c43e488f859a 0x231608688c490fb 0x239a17dc2c905f5 0xdb40d748e7882e) (w 0x130e20784c2835f 0x10ea185c2c30615 0x103c262443b881a 0x130620784c0898b)) (q (w 0x6ca0dac1030369 0xb141a141b38206 0xba616082e88687 0x214a0adc52502b5) (w 0x4040aa48538212 0x1fb629487ec82ab 0x1eaa480c3f51201 0x148c3ad47ab87ea))) (q (q (w 0x212e008884a8eb7 0x43a29fc53f021d 0x150c08745418a82 0x150e2c082d0821f) (w 0x1472168c58305a1 0x177c2c4451d8bea 0x14fe2f0853e8b03 0x15022a1c5e10a85)) (q (w 0x170416845418b82 0x160e2cf858485a3 0x157a2a8c56f0aa1 0x41c00a455f8ade) (w 0x45608a8014820f 0x52086c10d0029 0x42400a40ff81fe 0x42e08580148213))))) (q (q (q (q (w 0x52089c1130029 0x194c00a456f8c8a 0x162632b80148b0b 0x522cfc65f0029) (w 0x186c00a45c18cba 0x178633180148bbf 0x48a00ac6590029 0x340914007800e)) (q (w 0x460088122801b 0x1952091c6470245 0xb3c20245f58db6 0x10262088408880b) (w 0x239a30dc4111189 0x105c0d7464586ca 0x436167810c835f 0x15ba07fc64301fd))) (q (q (w 0x1b642c242bf857e 0x48e36d81228adf 0x167a2c2c6df0b11 0x1b9c2e045898dd6) (w 0x170631185de8b3f 0x522efc6ef0bc1 0xa0c38440158dc6 0x188e29089008bc3)) (q (w 0x1f0a321c0471095 0x7dc3c746478156 0x195603184ae8ca7 0x195e00680070215) (w 0x1956256865506a5 0x1ec232cc2670551 0x21c47b465d8872 0x5a232fc20103fe)))) (q (q (q (w 0x17443946638062 0x5c40b446d9800a 0x2c03088a28db7 0x1f0e3b285708e13) (w 0x12da1f8c36307e1 0x11fa425c4af06ca 0x962462c51702fa 0x9d429648e78162)) (q (w 0x240602e835284eb 0x9fc49dc02d02d1 0x24f6077825904be 0xaaa3e1c7c30559) (w 0x1c40b493f8ae2 0x12c24a0c00d0022 0x9224a1c1a90676 0x802436c50910da))) (q (q (w 0x14624a2c1c50102 0xc9428c49478506 0x70c42488ce9293 0x252e1a7838c9093) (w 0x14124a6c2f70719 0x1f6c1db84a108a6 0x25461b28516929f 0x12824a9c06d06f1)) (q (w 0x21c07849558972 0xae40bb81a292af 0x98415c4959857a 0x67413f82ba92b7) (w 0x2316462851292bb 0xe1a4afc4d10a25 0x12e427c49618676 0x88c0d149638412)))))))) (q (q (q (q (q (q (q (w 0x1b6603186d892cb 0x9624b3c1e509b1 0xe324b4c0a70352 0x259c28c496b803a) (w 0x19cc4a049678a26 0x250603c83868ce7 0x25b61f383e905c9 0xe2c1c2805d06ad)) (q (w 0x25c603c838a92df 0x74e27581d30985 0x130e26683470959 0x12ba0e9c1d309c9) (w 0x13c1a14973899e 0xc72027c37706f6 0xd944b34343864a 0x2344a649758a26))) (q (q (w 0x23ee47d8506929b 0x25de15487a507f9 0x5a240dc81b0145 0x96a4bcc25f0516) (w 0x244c1fe497b8506 0x25f613387ec9227 0xe2a4bfc3db07f9 0x7640e6498185ee)) (q (w 0x8024c1c25f04b6 0x1794283498580be 0x17a24c4c26d130f 0x11bc24e498b84d2) (w 0x263e0318708931b 0x5bc331499186aa 0xcec252499384b2 0x11e44b349958352)))) (q (q (q (w 0x266618e83c8932f 0x23941aa800b00c2 0x26760e181fe9337 0x21d63b388750551) (w 0xf7e1f183df05c9 0xada4cfc2f10715 0x11e428949a1844e 0xcec18484549347)) (q (w 0x73a22ac3c70792 0x2696103820503ae 0xab24d3c0870272 0xe8417249a98412) (w 0xeac17249ab874a 0x8e415e49ad875a 0xb6c22288c0935f 0x26c626d84f89183))) (q (q (w 0x4ea4d9c23909f9 0x10d400f814503f2 0x88427b41f98716 0x7e427e49b589a6) (w 0x11dc145851883f3 0x134c1438516936f 0x96c02f81cc9373 0x122c20349bb84ae)) (q (w 0x17bc2e484a0880f 0x81a4dfc401137b 0x88427c49c18382 0x27160f284da9387) (w 0x11044e3c22b09f9 0x248649084ae9393 0x247a4e1c4cb1385 0x5f428b49cb8fae))))) (q (q (q (q (w 0xca419283c4939b 0x27461f0891e939f 0x273e1a589cf1355 0x12c24e9c1c304b1) (w 0x27424eac4cb037e 0x96a4e7c9ab139e 0xa341f649d18186 0x275e263891f0a2a)) (q (w 0x247a4ecc47b0a29 0xd243eb82e508f2 0x276e13f82b68693 0x112a4eec1c3121d) (w 0x13443fa49df8296 0x162c18549e185b6 0x10f409e430b8afe 0x11dc28a458b888e))) (q (q (w 0x254e1ca895293c7 0xb924f2c4870cf1 0x19b24afc7d712be 0xf7c1e449e593ca) (w 0xddc00b82e893cf 0x6a4100401786f2 0x17662ec83fc85d3 0x95a4f4c2db07d9)) (q (w 0xb9c20f49eb8506 0x27be11382b893db 0x13062c185d30981 0x27c63bd859d0775) (w 0x7560ea835f0981 0x13061a78085070d 0x27ce1a384c90959 0x75628481d50a09)))) (q (q (q (w 0x722282c34f070d 0x3dc15d49f583b2 0x27e603b820093ef 0x174a4fdc1c704bd) (w 0xd841ab45d38b06 0xe2c02e893093fb 0x16447849ff85e6 0x16542e64a0180c2)) (q (w 0x265e16f89968b9b 0xde2501c2df08fd 0xe8c4b84a05867e 0x281e19f837692e3) (w 0x922504c08101d9 0x9842f44a0b8a6a 0x283e0d481fe941b 0x6ce0d985510b0d))) (q (q (w 0x13e2275c76f09d5 0x14dc124476f89a6 0x284e11b84fc9423 0x256250ac1790a29) (w 0x136a50bc2bd0296 0x286e27b8a1986d2 0x68a47dc3db11f5 0xee250ec119023a)) (q (w 0x1740834a1f8156 0x2240794a21803e 0x289617a838a9447 0x96a4bec3d512f9) (w 0xccc1e64a2782c2 0x1a4a199c34d071a 0x99c1554a298436 0x28b613685089457)))))) (q (q (q (q (q (w 0x25da517c16504bd 0xaa24bbc39d0436 0xf3210ac263042a 0x76412f42638186) (w 0x343e84a3184b6 0x96a519c68d0022 0xf543d54a358172 0x28ce0038a32946f)) (q (w 0x28e61b483610959 0xd4a51dc28d04b5 0xcfc2c84a3d86c2 0xd844804591940e) (w 0x28fe0df82569203 0x290605f80bb0fa1 0x28ca0e9c5d303a5 0x8d415e45d38d1a))) (q (q (w 0xa3c11782b88d1b 0x290e0e382589467 0x1462147c28f0571 0x132c2574a4582f2) (w 0x741c54a47837e 0x121c3434a4981e2 0x96c02f82569497 0x293e2a78188949b)) (q (w 0x294611782350ba5 0xf841e683070639 0x69a183c3c70fae 0x294e13082830556) (w 0x16ec28b85c912a9 0x1f5c1e3495584c2 0x295e092818a94ab 0x29662dc852b08a9)))) (q (q (q (w 0xe2a52dc1dd0399 0x42a52ec3851442 0xf1a52fc05b0032 0x16c02f838706ce) (w 0x14ce299842294c3 0x16ca417c20f105d 0x16ce09684230faa 0x1f22454c0831151)) (q (w 0x7ba3e4c51b041e 0x97a29cc20f0a72 0x27f41c54a6383f6 0x299e02d810a94cb) (w 0x12dc25681dd0391 0x29ae04d80fc94d3 0x146c133820f055d 0x2240608648855f))) (q (q (w 0x218c45480f101de 0x20c4014a6d90e2 0x29be18082fc9007 0x12da538c38d070e) (w 0x77425b4a738696 0x12da53ac34b095a 0x29de1a58a750392 0x13c4178809b0765)) (q (w 0x12b41c6838706d2 0x81c10281cf0696 0x122437e4a798112 0x30405e864894f7) (w 0x213c4134a7d90c6 0xe74413c51b0e02 0x125453d4a7f8e02 0x100429981f29503))))) (q (q (q (q (w 0x22404186508a67 0x2a1624888629507 0xe1c543c0610f71 0x1e43ce83a901e2) (w 0x83c10886090e46 0xabc313479d8e0a 0x1fe430480af0d42 0x3bc03580791506)) (q (w 0xabe15283a701e2 0x22415743a785ea 0x3b4543838c855f 0x1e741d382af01e2) (w 0x19c43828863025a 0xabe54288991502 0x3b43dc8045117d 0x218c540808b01e2))) (q (q (w 0xe321d3ca850e0a 0x3b4030879d866e 0x218c02087b91506 0x82440548bf8e0a) (w 0x19c409680f100d6 0x1c740ac884c9017 0x202c15c8261091a 0x22405387f90d42)) (q (w 0x69c45f80f101de 0xe9c345812d055e 0x2a043388a851132 0xabe1fa870510c6) (w 0xbd445d83610715 0x1c160228956874f 0x1a1a405c15910b1 0x21360d481b1040e)))) (q (q (q (w 0x1bfc2b88561048e 0x99c1c6834b1456 0x73242cc01b003a 0x22fe12d825f04fa) (w 0x6242a9c5530489 0x73a515c15912af 0x2a161038205043e 0xae2466c8cd0311)) (q (w 0xaec24181a30292 0x98413687030f66 0x1ffc4334a879502 0x211c31f47ff8362) (w 0x256449e812d0412 0x42c2c480150b0a 0x123424384910222 0x3b400c80411142))) (q (q (w 0x24f624286fc908f 0x19b40ac88d30df2 0x1d540f94a899502 0x1bec24586f9025a) (w 0x22fc34e81b11512 0x19b432486ff005a 0x22c4045863b108e 0x2a041e6805d0f7e)) (q (w 0x6403582af113e 0x20c324475581da 0x1d5419a802f0de6 0x1d561fb80ed0032) (w 0x91c09687bd0acd 0x19b42458a870df2 0x56446645679502 0x18ec0d885670df6))))))) (q (q (q (q (q (q (w 0xefc1a58a850dfe 0x189400d801d071a 0x1bcc3368a7d0d3a 0x30c05383f71502) (w 0x3a415780bd0166 0x23342c445678eaa 0x5453b863b02b2 0x18fc3df810d0fee)) (q (w 0x159c4508045091a 0x30c06080bd01d2 0x159e1578755014e 0x17040ac826710a1) (w 0x1d5606180b30c7e 0x22c2fc882f0c75 0x16143aa80ed00f2 0x146c45087bf002a))) (q (q (w 0x21ec0228041055e 0xabc2468491066a 0x3b23aac567034e 0x97c34e47bd8106) (w 0x14e437f81a90362 0x1814017802d1162 0x22c03c86490c76 0x69c076806b0032)) (q (w 0x1d5437988030ace 0x189229cc2af07ee 0x3a453e869d10b2 0x14e405380c30166) (w 0x159c0d387550de6 0x14e61fb82af0a36 0x159e30380830bf1 0x176a31dc53901e1)))) (q (q (q (w 0x30c09687ef02b2 0x1244077870d0e16 0x21c429c82af091a 0x176e1fb8a810cde) (w 0x1fbc38688550e15 0x30c130848d0922 0x21a407782b9014e 0x21c429c82af0412)) (q (w 0x176c1fb8a810cde 0x3ba2edc06b00ea 0x176c34447558182 0xabc3aa87a3010e) (w 0x176e31d853907ee 0x29dc0ac87ff0b11 0x29c061812d0c7e 0x124407780150b0a))) (q (q (w 0x205c3e8810d091a 0x224045806b0eaa 0x2a0431d85db14da 0x3ba2edc539055e) (w 0xabc29c85db017a 0x56420085ac855f 0x14e6096848d002a 0xe342e4833b094d)) (q (w 0x14e443382e70aca 0x542c281590802 0x1f440d8848d0922 0x1fdc53b85890fee) (w 0x2f431c810d0c7e 0x14e605380c30182 0x5142d6c1cf0401 0x176e4d2813d0232))))) (q (q (q (q (w 0x18e61fa84870e3d 0x2a0415780e30a72 0x145419483ec8a73 0x20cc250463b8a2e) (w 0x100425047558492 0x98425c87548f7f 0xce23aac5190a26 0x22ec31c87ef8786)) (q (w 0xabc071853905ea 0x7cc0a886408a73 0x20943994641830e 0xc5c19883cc8fff) (w 0x205e29584a49007 0x7b2417c3f50ce1 0x77428a48338362 0x21561fa868a908f))) (q (q (w 0x61a417ca81105d 0xfd439047718ee2 0xb1c205800090b3 0x121c401859e8003) (w 0x18e429c80830112 0xe2a205c53901e6 0x3f229cc3050606 0x120c202463987ca)) (q (w 0x29dc37f4803890a 0x21ee24186fa90d3 0x89c1d984670b51 0xbc404d8405034e) (w 0xe1c4a68a790f26 0x6ec0d48209071a 0x269410382050696 0x9b443642f1855e)))) (q (q (q (w 0x1c0a233c51b07b6 0x119c22b85c312aa 0x1c0c297882a88cf 0x1004233846f0eaa) (w 0x1bf424186fb02b2 0xcec1df834b0dfe 0x49409c88ab0df2 0x29c540866d05e2)) (q (w 0x1894061869d14fa 0x102c43180f30166 0x119e24286f885e3 0x15942e484a70802) (w 0x2a04336815910ce 0xd2c37f887b0362 0x21a2297c8630676 0x120c37d84050b62))) (q (q (w 0xe3417382f70df2 0x2a0433688630a5e 0xbc437e86870d3a 0x29c53e88630186) (w 0x218c454840b01e6 0xbbc3a942f18816 0xdb427482e5071e 0x7bc0d484b10972)) (q (w 0x1b3c28d8701109e 0x22c343806b0dee 0x102c43188bd078e 0x14be15782f101c6) (w 0xdb4258878f09f5 0x1d4c21382ef05ca 0x15743af852f1356 0x101422d85bf0b76)))))) (q (q (q (q (q (w 0x1bdc3678a7707fe 0xc2445e83c70116 0x2a0433681590486 0x38c1e6831b0df6) (w 0x20c0448649055e 0x14be205886305e2 0x15a4122826d0c61 0xdb440681ef0aaa)) (q (w 0xb941ef8703090a 0x1ac43182ef14aa 0x19b40ac82af01c6 0x1a1c37f81b11502) (w 0x26ac1c282f10116 0xf7e20586cf0dee 0xf7c37c812d0a65 0x1b3c4d5838505ce))) (q (q (w 0x1ac37b8a810cda 0x22c34386ff0362 0x1c0a1efc40b05e2 0x218c1578a5514fe) (w 0x1c0a299c6f70d9e 0x13a441384b90a2a 0x14cc1778385071e 0x11bc20082610df2)) (q (w 0x175422c845b048a 0x15543e385bd0ad2 0x1c0442781ef0ab2 0x14bc37f81b107be) (w 0x2a04336851b02b2 0x1814045868700d6 0xc2445e83c700f2 0x38c1e6831b0df6)))) (q (q (q (w 0x20c0448649055e 0xbbe205886305e2 0xfc43a9842d0809 0x69c14183f306ce) (w 0x98406c81cd0f92 0x97c12d81a903b2 0xc6c01a82ef0d3a 0x218c1e683c7117a)) (q (w 0x1a1c15780e300d6 0x20c04486490116 0x102c17880790c0a 0x155425d881685df) (w 0x213c28a81ef0e06 0x121421f847f0e02 0x1a1c03582af086a 0xbc41c1833b0116))) (q (q (w 0xb941a584090dfe 0x218c17783450dee 0x20e21efc40b0d9e 0x13e4227452f825a) (w 0x10d41ef848505b2 0x1bec204852f0df2 0x77409d825b02ca 0x46408e81d903ae)) (q (w 0x19b436781a9039a 0xabc071806b1502 0x224324808b0d0e 0xe0c1bf833b0106) (w 0xbbc1a586ff05e2 0x1c0a09dc40b10c6 0xaa40d382830ad6 0x15543e387db0ae2))))) (q (q (q (q (w 0x321efc2610a36 0x110e3eb82870886 0x12ec2b585d709cd 0x10d421b84430e06) (w 0x213c1ef81f1024a 0x218c157851b0e02 0xf3c13086f70d9e 0x77c158823c8887)) (q (w 0x2712273c4f911ae 0x219437c45338a1e 0x1c04427844307be 0xf3c540866d055e) (w 0x10241e4853309ce 0x9640b2803502ba 0x1ac367813b04be 0x1a1c15780e300f2))) (q (q (w 0x20c04486490116 0xd14178838306fe 0x218c177834b0dfe 0xa5401e413b8816) (w 0x544381803707c2 0x15a43ed82450ad6 0x1c0442781ef0aaa 0xf3c1de853309ce)) (q (w 0x69c07b88630a36 0x1bfc0d882610f92 0xf7e15786050d0e 0x129442784b909cd) (w 0x159429885c903de 0xc6c37d8159048a 0xabc13083df0792 0xcec540866d10c6)))) (q (q (q (w 0xf7e34386ff0362 0x1c0a0fcc43f03f1 0x1294237850312ce 0x15a42958459048a) (w 0x7bc2ac85550b7a 0x14bc37c81f9109e 0xb9437d840902b2 0xf2418483130636)) (q (w 0x1bdc540866d0d9e 0x192415780e300d6 0xdfc19d80830112 0x1a740d883450706) (w 0xbbc1a586ff0276 0xbc4045868710c6 0x5fc01b41f98816 0x14bc233417f82ea))) (q (q (w 0x2a0433686fb08fe 0x129425d870307c2 0x213c0f785550a56 0x1a740d8833b00d6) (w 0x1c0404586870276 0xef40bf834b0dfe 0x192443182ef03f2 0x38c041840b0112)) (q (w 0xda221c2af05e2 0x5fc2218461007a 0xdfc1a283df0a2a 0x38c04180890c92) (w 0xf8425c83bd00f2 0x129425d870307ca 0x213c0f785550a56 0x6c419d806b055e))))))))) (q (q (q (q (q (q (q (q (w 0x22c343813b0d3a 0xd2c37f870105e2 0x7e4205886305de 0x110e13487c8807b) (w 0x17240f789630949 0x9b431244598a62 0xcac01b8151048a 0x110c0d380f707e6)) (q (w 0x1be2195c2af0e06 0x82409684fd087e 0x2a0433681ef03e6 0x8c449a81a68887) (w 0x235c28a817f001a 0x14ac25284b909f2 0xcac3eb84430aaa 0xf422c85750aca))) (q (q (w 0x6c41ef81f9077a 0xd1437f813b0d3a 0xbbc19d837f0696 0x1bdc36788630a36) (w 0x1a1c15780e300d6 0x20c04486490116 0x102c17880790c0a 0x69c07b8624807b)) (q (w 0x4ee157826904da 0x4ec5408a2b0cd9 0x213400d887282ff 0x39c540817f0352) (w 0x154a0bfc2af007a 0x5fc34387750362 0x2a0433681590276 0x20c4253413b8df2)))) (q (q (q (w 0x15242dc852b08b6 0x158a0bfc4010eea 0xd344448a61117a 0x97c12d81d9039a) (w 0x394343817f02a2 0x2a0433682af007a 0x29ba0fcc8630dfe 0xbbe1c68387003a)) (q (w 0x9fc15885ed0019 0xbf41c583a901fa 0x15ac16c87010dfa 0xf241e780d907e6) (w 0x39428d8649005e 0x39c17783450dee 0x4ec34e803d055e 0xbc613088630e06))) (q (q (w 0x82415882a9034d 0x2714178801b040a 0x96c0e081b704c2 0xd14072851b04be) (w 0x4ec34e81f910c6 0x178c2e7857b0e06 0xbbc19d84a70b8a 0x100401e82af01ce)) (q (w 0x1c02178c6ff0df2 0xaa42b581a7044e 0x12720d3c2090a36 0x140c274870109e6) (w 0x8241e7838f034e 0x8141e486fd0716 0x5bc0928309003a 0x116c22b864902ea))))) (q (q (q (q (w 0x5440168169031a 0x16f42ea85e305e2 0x172c2e2857b0a9e 0x146c0fc84a70b9e) (w 0xcec540866d01ca 0xabc07382ef069a 0x1be42008451007a 0x1c0c37f813b0d3a)) (q (w 0xb436d41a790c6 0x69c0d4825f04b2 0x2a0437f813b0d3a 0x1c0c157803d01ca) (w 0x120c37e413b88a2 0x4ec0fcc6fb034f 0x39c43182ef0696 0x269209dc2af007a))) (q (q (w 0x632178c5db0036 0x21fc0fc432b8aa6 0x1a1c33686f9109e 0x1bfc540834d05e2) (w 0xabc07382ef0696 0xf7e34e8863007a 0x26ac25285390f69 0x1554188852b05ca)) (q (w 0x39443f81ed0df6 0xd1419d86f70ff6 0x6c433686f9025a 0x2a041a682f10d0e) (w 0x39c177834b0dfe 0x1a74431803d055e 0x13f2205c13b07be 0x1fec17289ab0a72)))) (q (q (q (w 0x5fe0ac817e8887 0x82422183110df6 0x1a1c0d883df0816 0x19b4072869d05e2) (w 0xd1437c86f71502 0xbbc1a586ff069a 0x4ec01e82af01ce 0x15cc52943df90c6)) (q (w 0xf8423c8a590a32 0xabc43180e50a36 0xf24299825a8817 0x74324802f005a) (w 0x26ac29c838b09ea 0x1bdc3fd80e505ca 0xbbc1a5834d068a 0x218c01e82af01ce))) (q (q (w 0x1004205444387be 0x110c18886fb092e 0x1bfc37c80e51502 0xabc07382ef0696) (w 0xf7c431813b007a 0xf844cb84968817 0xd2c54080e50622 0xf415780e705de)) (q (w 0xc4620588630276 0xc744b886390791 0x1fec0728003003a 0x1bdc157803d01ce) (w 0x110e18888630276 0x12741d181a10145 0x36c288828b01fa 0xb41e4825b07ca)))))) (q (q (q (q (q (w 0x2a042218649005e 0x120c1ef834d01ca 0xc4417285390dfa 0x218c17783450dee) (w 0xabc01e80e70ff6 0x19143c840db8276 0x96c12c802d02d2 0x1bf424180db0506)) (q (w 0xbbc09d83df0816 0xf407380e51502 0x36e37e8485055e 0x225c09681b10b8d) (w 0x21cc384840110aa 0x22641a7806310b2 0x2a0441787b91136 0xe3419d8491008a))) (q (q (w 0xf407380db066e 0x6c40bf413b855e 0x5fc12f863e82ff 0x22843e880150b0a) (w 0x16243fb810b0212 0xcd409d88b10666 0x1fec072848d0922 0x11402082af01ce)) (q (w 0xe1a01ec03d01b6 0x131c25640db8766 0x2cc1f283c88277 0x21c04087a282ff) (w 0xabe4bc82588343 0x24ac1aa83630791 0xc005808e8623 0xcd60d080f2811f)))) (q (q (q (w 0x61c1228125141d 0x299a1d1c54f0a6e 0xf7e10281ff010e 0x1c3a205c36306a9) (w 0x21c4243803d07ee 0x158449f403d807a 0x254452a4443848a 0xf7644f82db07ba)) (q (w 0xa8608b81430541 0x7fc043813d0232 0xda427b44598402 0x564200845688cf) (w 0x1ff2281c71d09cf 0x100438e451b824a 0x154e18182fe8a5f 0x128a17fc30105fd))) (q (q (w 0x131c47945558802 0x11b412681c88ab3 0x144c28a832303b2 0x934236447588ea) (w 0x158e2898515077a 0xf222b2c5111105 0x11842b28517049e 0x13dc3c7856308be)) (q (w 0xb944d583050caa 0x12b40318475059a 0x117e51c84c7095e 0x10540e4856313ad) (w 0x11d451c845f0242 0x131c25784ad00c6 0x11dc145851488bf 0x1e3c0eb84130cae))))) (q (q (q (q (w 0x117c27c88d709ea 0x12bc25682cd00c6 0xbe4012445f898e 0x11d62a6818685f3) (w 0x8f22a6c12d0fa5 0x225428e456380f2 0x3400385888acb 0x66432b45738e5e)) (q (w 0x1c31f419b8336 0x1eaa2bac6a5001a 0x442ba45a9867e 0x16c605f825a8aeb) (w 0x16ee1df836306ad 0x170e28a836d09b1 0x212c3c645c78a32 0x10c3d645cb895e))) (q (q (w 0x175e24386b68b9f 0x17b603780bb01e5 0x3c22e7c03f0b9d 0x1b6e4a086398136) (w 0x1eb22ecc5d909d1 0x2822384c0bb017e 0x1b123aac20700be 0x77c12b47938906)) (q (w 0x11dc2e189b68f57 0xa2c4dd45c38516 0x1ee61b183528f6b 0xf3445e80470639) (w 0x1f4e44e84d88f93 0x5a4194848908fd 0x1ff63c885170a2a 0x5d423f848902d1)))) (q (q (q (w 0x1ff416f836d0a32 0x20364e685128ffb 0x3ca413c645077e 0x75c3d540438086) (w 0x135e3e984d68f57 0x18de1e983d50c6d 0x1b6a3e9c94d05dd 0x18e452e46db80ee)) (q (w 0x42410380230036 0x1fec01880bb04a6 0x186c257482b80ee 0x18d41ce85f6905f) (w 0x1c8c1ce86089063 0x213629c844c9073 0x213e35584870d39 0x1ef242ac3d50c3d))) (q (q (w 0xd3c5384859815a 0x1ef605d87bc90c7 0x2196455802314c9 0xc761e688bd0639) (w 0x22a2021c0890085 0x10c084834d0f92 0x58c0b080c3113e 0x1f2604587f68087)) (q (w 0x1a433c135040d 0x1bf2434c231046e 0x18c12f486d892a 0x7453287d290e3) (w 0x2fc06187f7008a 0x220e277849c8fa7 0x3ca44ac1cd04b1 0x226653388978092))))))) (q (q (q (q (q (q (w 0xb6416f835701b5 0x2256421889481b7 0x1c9244dc4690809 0x189e31b862707b6) (w 0x2fc077802d04b5 0x227624181688c6f 0x22ae0778a5f04b1 0x2812466c4c70a29)) (q (w 0x18dc45545938b26 0x24ae13e82b89157 0xaf249ac32908fd 0x24d428b493f846e) (w 0xc1449149358a2a 0x13f24a0c4f709f2 0x136c1b482db1246 0xa3451a494d9282))) (q (q (w 0x255614182b692a3 0x11324b1c4450939 0x129a226c49d090a 0x14a446f49678b92) (w 0x52424e4971807a 0x26de11b895492f3 0xf1a4e2c20f0f85 0x26ac51e49cd8172)) (q (w 0x534182844e93af 0x5642a3414d89e6 0x151e0ac8456889f 0xa7614e811d053d) (w 0x1d4214fc22713b5 0x7fa51ac5210a4a 0x12442254a53844e 0x14a44e24a59890e)))) (q (q (q (w 0x27c605589f0938b 0xf7a52fc22709f9 0xe5430a4a61820e 0xe743034a6d8726) (w 0x1d5604087548c0f 0x12ac537c063039d 0x3040834a7983ba 0x181c3894a7d817a)) (q (w 0xe54379460794da 0x1fdc3d14a6d8c0a 0xe14181890c94ff 0x7fc02d81ce950b) (w 0x1dc0524a87840a 0x28142e684a69513 0x2ec53f45cd867e 0x2a2e0458789017e))) (q (q (w 0x21a400680110029 0x21a611b82310e52 0x2a361c784fd0c0d 0xb8c20983b109e9) (w 0x299a547c2dd082e 0x2a4612c825b02c2 0x2a4e1e783c70c4d 0x1f4254ac2810571)) (q (w 0x102254bc06f00ea 0xb3c30d4409859e 0x28861668a208c37 0x14ca480c37f1201) (w 0x1842dd453386da 0x248e20989228b77 0x29420d0c08b0341 0x3ec5194a51844a))))) (q (q (q (q (w 0x2a5e03b8a969467 0x195a41bc523106d 0x147c2b546578022 0x28161fc8a048ad7) (w 0x2302433c08d10cd 0x1e2419a48c185ba 0x60828000866b 0x170a082c2cd13ad)) (q (w 0x14a415445c3823a 0x190e009864293af 0x249a472c7c511c9 0xb8c4f0481f903e) (w 0x269e00289a6924f 0xd22185c2c30615 0xb8c1ee4349859a 0x2506412894087bb))) (q (q (w 0x1ea246ec51f11b9 0x14944bb47a98a46 0x23ee29088fa92ef 0x266a32ec40d0cb9) (w 0x149c476499b8f8a 0x195e091865693c3 0x281a4a9c3f712a5 0xfd44be4a0787f2)) (q (w 0x16461fc859092fb 0x17a24c5c5231315 0x5d423f4a9984ce 0xcc1e0831e9537) (w 0x15d635285748783 0x2a7642584dd095d 0xf1a4b5c01912d5 0x2ac2d44a9f879e)))) (q (q (q (w 0x10042104aa187aa 0x2a9641682b69547 0x2a9e24484870cd9 0x236a554c21f056d) (w 0x18c53848db8102 0x73c002813c9557 0x2abe17e838a955b 0x2822558c0190409)) (q (w 0x4dc4a04ab3815a 0x2ad64368678826f 0x4255bc0810211 0x261450448db91b6) (w 0x1dc07649858102 0x23e607b88f89573 0x2a1a55dc42f095d 0x3dc1474abd8286))) (q (q (w 0x2afe24d84f6851f 0x2b061ef8135020d 0x177a14dc29b0a2d 0x1ccc003800d0022) (w 0x1e8c0d087fa9587 0x12ec38a4ac58012 0xd941c34ac78e22 0xa7e0ce829e9593)) (q (w 0x962565c05904b1 0x4744118acd8cc6 0x67c4484acf84fa 0x2b4603f82009123) (w 0x1462569c1c30b95 0x4cc2024ad588f6 0x135c4ec4ad7953a 0x50c4ce4ad988f6)))))) (q (q (q (q (q (w 0x12ec39a4adb93ba 0x15ca399c7330e5e 0x442ef86f10976 0x1cce3998007001a) (w 0xee23e803b0301 0x1c00680110219 0x6dc32b44118822 0x2b7600881068e6b)) (q (w 0x276a56fc123001a 0xd9426d4ae18332 0x1d2c25d874695c7 0x208c0c782b695cb) (w 0x15042b6418f84fa 0x208e03084b68adb 0x7f2573c34b0959 0xa2439a4ae98262))) (q (q (w 0x11b2575c25f04b6 0x7c1004407880e 0x802576c1c3133a 0x7e00f81310e6a) (w 0x2bbe32285bb0a2d 0xe343fd83011159 0x1ddc2e148ad870e 0x28122e1c27f02be)) (q (w 0xefc1a94397872e 0x171c50184d895e3 0xd9c27c4a03926a 0x6c5584af389a2) (w 0xbb617683389563 0x136e0e181b709b5 0x171a57ac05904bd 0x80257bca0302f2)))) (q (q (q (w 0xcec54f4af9810a 0x8140998734953f 0x93415b4afb8402 0x147c2f2856a95fb) (w 0x179650d8a5e8ad7 0xe4c46f4aff888e 0x13dc50c84fc9603 0x2c1611b84411607)) (q (w 0x1042583c23709ed 0x2c1e27b8b070462 0x2c26110822b0821 0x962585c46102d1) (w 0x24644794b0d850e 0xc401a88b09233 0x2c4611e84f8961f 0x159e1b980890acd))) (q (q (w 0x2c4e04080870bf1 0x17e2153c577054d 0x1c305800d0022 0x263c25845778c16) (w 0x3400380148c17 0x422394c7290022 0x2a7258ac011000e 0x2c5e11382230822)) (q (w 0x4400680070c91 0x4b43434b198dee 0x153c3c24b1b8df2 0x2c7e3dd8784963b) (w 0x176c04b808b0761 0x13dc2698b189643 0xadc0ce849b090e 0x564195490b9216))))) (q (q (q (q (w 0x1ca4591c12d0657 0x121424186730b0a 0x15d413081b10912 0x195c40085730506) (w 0x4400680070822 0xa4414a84df0ffe 0x7fc2e94b259216 0x440038107164a)) (q (w 0x137c3ff800d0cae 0x242c14882950246 0x13dc286849c964b 0x2c940cf890b088e) (w 0x2c9626384f69217 0x4b42a3888d03d9 0x19ce2448672911b 0x242c11b823108f6))) (q (q (w 0x6c4200888c964f 0x22344f58574911b 0x42459384850b0a 0x1c39488010b12) (w 0x48c00686570022 0x11cc23d85d30822 0x8c4104841508de 0x22364858237044e)) (q (w 0x21a643f848310d1 0x20042b989eb0aea 0x82408581090b0a 0x48c20882270ba6) (w 0x2c9e4858231046e 0x1e3c40088690ae5 0x174c104824310d3 0x8c411b8411044e)))) (q (q (q (w 0xa0c28a4b299216 0x1c9c59486a51657 0x8c45938007082e 0x1a96446890b046e) (w 0x1c9c59588690ae9 0x824352800d082e 0x104411385d3111a 0x1a964858231046e)) (q (w 0x21fc1f68ae70e5d 0xa5c24187290a26 0x104411385d30412 0xb8c1d8872705c2) (w 0x8e416e841309ea 0x4420b8b2b0aea 0x8c411b888d0d4a 0x4420b85151216))) (q (q (w 0x8dc118888d0d4a 0x8c433984851216 0x14522e9c90b046e 0xa540ce890b1106) (w 0x237a2e9c88d0ba6 0xf42fe8525073a 0x17041ea86508ce7 0x4400385848d4b)) (q (w 0xae2434c727001a 0x442b9487f8522 0x220e58e851c8ae7 0x1cf2446c12d08e9) (w 0xf1a349c693025a 0x242e1a588bd115a 0x2c7618183050ea5 0x25ca593c12d1089)))))))) (q (q (q (q (q (q (q (w 0x57c3bb4b29837e 0x2cbe0408ac0965b 0x2cc620b841309e9 0x1e14347812d0e6d) (w 0x8443e14b338316 0xb3416b881e966b 0x5743bb4b37859e 0x8ec58c4b3984fe)) (q (w 0x70c2584b3b8466 0x186c2348168967b 0x22be08e88ae967f 0x275a1ddca0b0775) (w 0x9c413a4a0b8436 0x22ae45580ec84eb 0x8125a0c3d70b0d 0x127c5434b4380f6))) (q (q (w 0x13602681b4968b 0x13da0dac73503fd 0x148c2214b47887a 0x284428e444384d2) (w 0x284601e898a8a47 0xd4a5a4c03d0ec9 0x13e25a5c4b71096 0x2cd25a6c4cb0462)) (q (w 0x78c04e4b358a4e 0x14a454c409d83be 0x2a661ea8a1e83c7 0x22021aec35d0989) (w 0xf42f444c583b2 0xaa45a48570969f 0x2d4e263851696a3 0x1c3a5aac1b11209)))) (q (q (q (w 0x3e43464b578912 0x10ee21d84208d1b 0x6aa5acc46f0a8d 0x54c0ab812b024e) (w 0x6ae0ac856482a7 0xd7425345658352 0x100c22f435d8946 0x2c1e2208b068807)) (q (w 0x145a5adc0630391 0x102421a4b5d899a 0x172c1004b5f8916 0x2d8e52b820496c3) (w 0x2d9607980a71209 0xe7e2a18597073d 0x9a4155844f0ae1 0x564122444f8a52))) (q (q (w 0x25040ee894c8a87 0x7840ef85148b2f 0x2da620084a696cf 0x277a5b5c0710f45) (w 0x277e3f18b25060a 0x134c225830509f1 0x6ec4b949b5936a 0x1a7c294888292e7)) (q (w 0x16e422d4b6d807a 0x1c3a5b7c40111fa 0x2d5c3374b718906 0x1ae45b8870d16da) (w 0x7640ef81fe96af 0x1b2c31186ba96db 0x2dce1c9870096e3 0x38205ac0b515d5))))) (q (q (q (q (w 0x2dcc1fe4b7582e6 0x97c0b882a296e7 0x1540514b7784b2 0xb04162837c80ab) (w 0x2dee173833896f3 0xab21c8c3910b0d 0x15b413d4b7d841a 0x15b613b862484f7)) (q (w 0x2dfe31283db0e05 0x5bc4684b7396e6 0x2e0e39a8b8193b6 0x1bd25c2c36d09b5) (w 0x237a5c3c3fd07a6 0xc141d84b8994da 0x2e2e27c84f706ce 0x164a5c6c3b109f9))) (q (q (w 0xf4c4c3459387a6 0x216c51485fa930f 0x216c45385fe9453 0x48c0068b1490b7) (w 0x2c5620a8514914f 0x2e3e269823309f1 0x14625c8c4c70ca9 0x2e4e4b682e508f2)) (q (w 0x15ca566cacd04ad 0xa2c56a45738e5e 0xd423283428e5f 0x1d2c1e9871e8687) (w 0x18c413b874a972b 0x9be137852c972f 0x189256ac29915a9 0x2a1a5ccc6f50156)))) (q (q (q (w 0x10342724b9b8266 0x9940874b9d881e 0x17a42c182170432 0x812087c3d1055a) (w 0x62c15681250412 0x10f621e84fc842f 0x2d2a2c1c52d0721 0x1cd44874b9f821a)) (q (w 0x3439a8b0c9743 0x31c06286489747 0x2e9e0a38a86974b 0xbf233ec67d0e85) (w 0xa2c5964ba98006 0x81409284749757 0x15ec2a78216975b 0x2ebe0df8258842f))) (q (q (w 0x2ec634382110e01 0x3400380110b81 0x1c008859e9767 0x1b943d84bb5801a) (w 0x1c723d8c65b0e56 0x195a5dbc74507a6 0x132c27b4bb98516 0x12a625484f68997)) (q (w 0xae25ddc3d50c41 0xfb428c4bbd81f2 0x2f060b788a6977f 0x195a551c12d1545) (w 0xa0c3ef8a03033e 0x2f1614a8ad89787 0x1d0a5e3c1511375 0x2f263a287410ba6)))))) (q (q (q (q (q (w 0x10425e5c3930ecd 0x2b0a5e6c2950522 0x24d25e7c2950522 0x2d2a5e8c11d0522) (w 0x7942574bd38cae 0x1c0c47f862497ab 0x2f66290870297af 0x1bea5edc5210e95)) (q (w 0x5643a04bdd8f0a 0xe3c1c44bdf8d56 0x1fc40d8ad097c3 0x2f8e273862c9037) (w 0x8125f2c3d51601 0x67415b4be7812e 0x442088bd297d3 0x34003865097a7))) (q (q (w 0x1cb45da4beb8022 0x18141ce8700976b 0x1c6638c8bea97db 0xff25f5c39d0d5d) (w 0x8843b74bef97da 0x2fc645389ea8edf 0x1d425f9c7df0e6a 0x17f25fac617073a)) (q (w 0xf4c3814beb97d6 0xf6c3184bf787fa 0xc7c1764bf98e96 0xf4c5fa4bfb85b2) (w 0xe5438a4bfd97de 0x2ff45fb4bff8c2e 0x52c4ce85e497fb 0x300611181190286)))) (q (q (q (w 0x141a601c8dd0ae5 0x301638a8713158e 0x37406f836f00cd 0x243c48b865681bb) (w 0x195a06fc4851006 0x124439c49178ffe 0x302632b8800980f 0x2d4c4068291179a)) (q (w 0xc1452c4c0b898e 0xec2606cb250fc6 0x2c943f18a390892 0x236423488488893) (w 0x2c36c805913f6 0xec45e68a389093 0x1f8c5c5830516a6 0x2f124fdc4c7164a))) (q (q (w 0x9fc5964bc5823a 0x304600c88c8981f 0x1d2c38f85930e8d 0x304e0d18aa88b27) (w 0x8141c6802314e1 0x305e21784b6982b 0x10942544c1994a6 0x297c21487528953)) (q (w 0x7ec1c084349837 0x12a45738c1b09da 0x7fa254c34b1832 0x28e440f44ed982e) (w 0xb6c1b4890c903f 0xdb44724c178f1a 0xc823c6c78d05be 0x814197813d0006))))) (q (q (q (q (w 0x5f41bf810507de 0xadc49c829302f6 0x37c487819d14f2 0xd3c1138825090a) (w 0x24042158a5e81bf 0x416113820114a6 0x13dc1bf842b0409 0x125c0828a791272)) (q (w 0x2e1a06fc22701be 0x4165fe87251072 0x12bc08e81e51825 0x12140ff842f153a) (w 0x87c32b8b1682f7 0xcbe1b484b28643 0x172a5c3cb9507f9 0xb7c1d94b95880a))) (q (q (w 0x46456b891497fb 0x2b5e10f8b16922b 0x2b4c58bc42f0809 0x70c10088c9044e) (w 0x214046810c9827 0x19946018ac29833 0x306e24686fc9807 0xe746014c1d8906)) (q (w 0x23743a34c1f9586 0x5643a24c218e96 0x8c2ed4c238d62 0x2e6a4d2c6d9134a) (w 0x1da40824b9b8232 0x209414f8ba08ed3 0x6dc5674ba1844e 0x309421585e4984b)))) (q (q (q (w 0x1bf2613c48b044e 0x53421a4c298922 0x57453f82f71302 0x96412d81c103ea) (w 0x26066108748829b 0x112c16d83051361 0x89c48781b70bca 0x88c08c8afe9363)) (q (w 0xbce179838a95ff 0x12725f4c29517d1 0x21ca615c47b033a 0x30ac616c657000e) (w 0x174c426880312e6 0x1c56e4c2b890a 0x220256ec00d0246 0x12a448048818522))) (q (q (w 0x10944fd8205095a 0x2c943f184410856 0x130c1d9442b898e 0xe1c1c68301085a) (w 0x285650a89348953 0x131c3f189010959 0x278e14a89e2985f 0xe1c1c683010765)) (q (w 0x30ce26389409863 0xecc16c831f1165 0xbd600182f514ba 0x29763fd820710e6) (w 0x278a440c881039d 0x11de14a847709ae 0x4f44878005039d 0x13e42698a87028e))))))) (q (q (q (q (q (q (w 0x215435044d794be 0x21f456484d890ab 0x88c576810890fb 0x236445382cd0db2) (w 0x125c607846912e6 0x70c12c80310fbe 0x1cd252fc2830eee 0x255410082050286)) (q (w 0x30b2564c2830fbe 0x2e9c24e4c0f8446 0x30d657f8ba0974f 0x30de596840515a5) (w 0x30e6008810714a5 0x340918657000e 0xbea61dca330526 0x68a1c0c0210702))) (q (q (w 0x30ec47541a382f2 0x7944d048eb904a 0x76c0514c3b943a 0x30fe2428c28987b) (w 0x3ec475814b135d 0x2a1a620ca330bca 0x4f2621c825129a 0x2ab45434c458046)) (q (w 0x2b942aa4aad921e 0x26ba623c7470e82 0x1f8c4ef8c3317ce 0x1f5c6054be7844a) (w 0xea42568655059a 0x110421f84250756 0x2c943f184c717ce 0x100422a43ab844a)))) (q (q (q (w 0x13b40068a2097cf 0x122c3ff87e5184a 0x267409981c30402 0x1ffe243870089db) (w 0x122c0e1891502f5 0x2a7459c841082f7 0x2cdc48a8acf020e 0x28860e1848b133a)) (q (w 0x1d942d08b730de5 0x18ae3158bb2959f 0x1c3a5d9cbf911bd 0xe4c47d4bf98726) (w 0x302e18a86fc91f7 0x15d43948565121d 0xaf41308293033e 0x60c07b828f0572))) (q (q (w 0x30541a580de8acb 0x2dfc5c440df8116 0x120c2b2848701be 0xcd206fc4850306) (w 0x4f40018ab10192 0x22c60a82050696 0x2b3c19ac94506e6 0x15940c180df090e)) (q (w 0x217206fc483090a 0x11640dd80df022e 0x60c24184850aca 0xb2c18b8a6081bf) (w 0xaf40cf8aac8acb 0x2afa42ec0f7051e 0x2ab40ec82b703ba 0x60c42e845910be))))) (q (q (q (q (w 0x2fd41ed883090bf 0x16845eb8bef07b7 0x2e262438abf8eca 0x37c0c1885d10be) (w 0x220c39440df890a 0x30a242ec19f0aea 0xe54387485f81be 0x37c60d48838c22)) (q (w 0x1aac5ef83a297af 0xae41308bd70a3a 0x1a7a1d1c0df01ee 0x18c234fc5fd072a) (w 0x26243184c4991fe 0x1a7c27c84b907f6 0x1a7e5d9838f17fe 0x29e445d82a10279))) (q (q (w 0x1a7c04582051282 0x11640dd80df0dfa 0xa8642f81830746 0x11d234fc6071765) (w 0x14d432349899846 0xcec1a588391532 0x31241c78831070e 0x81409289890d56)) (q (w 0x37c150869f0116 0x60c1d184590352 0x2562150cbd710be 0x76415b4989957a) (w 0x11666218459143a 0x116455ec75d1765 0x179461d84f688b3 0xe8c42f84588bcb)))) (q (q (q (w 0x37e0c180df0542 0x3c40578ab114c1 0x10437e42a181da 0x22c3fd82a08747) (w 0x4e41ef42a19566 0x50c4d7445994c2 0x27bc4d787af11d6 0xb4c16b80a5075e)) (q (w 0x2ac453081bb0fee 0xac4a28201040a 0x3e403b80ed01e2 0xb5c1d780a08377) (w 0xa840e781db05a6 0xac1008ab114c2 0x2acc03b80ed01e2 0x1eba0edc0f91882))) (q (q (w 0x76c15c82bd013a 0x37c03b80f90376 0x4340fb85ca813b 0x2cc311865081bf) (w 0x1bc41ce80df01da 0x89c11285f90bbe 0x37e07b8ab3013a 0x9c06e829315ad)) (q (w 0x2bc07680ef03ee 0x3dc5598225043e 0x89c11287688377 0x3dc07680b310de) (w 0x2740dd80df010e 0x120c2428b9481bf 0x181c5d9809d044e 0x37c113808b03ee)))))) (q (q (q (q (q (w 0xcba0ddc09d044a 0x76e1c68c310862 0x1bc42e0839d11fd 0x81c0e285f90bbe) (w 0x89c0c18485027a 0x27411280df0446 0x89c34f42a18376 0xcbe04e822501be)) (q (w 0x130410381db10e5 0xcbc3fb81c5069e 0x89c11281830542 0x2b3a0edc1bb013a) (w 0x37c11382a1890e 0x28b4381432f813a 0x10c62d187db0c4a 0x2b9c1a58487182d))) (q (q (w 0x10c22e5c483080a 0x21340828431931a 0xad411284870c4e 0x12142e581bb0446) (w 0x89c0ed800f065e 0x1aba3b4c0df013a 0x172c31387690ce6 0x37c113832f090a)) (q (w 0x76c007809d044a 0x2412339cc29065f 0x2ecc5fa883104da 0x125c0208789014e) (w 0x6a4355869f1836 0xcbc339813d040e 0x89c0c181bb03b6 0x27411280df0446)))) (q (q (q (w 0x414218869c8377 0x2b3c2e5884d0c4e 0x1e320edc009090e 0xcbe1a58ae71176) (w 0x3cc218c045092d 0x306c202832f0192 0x21c61f81db0d3e 0xad40dd8003000a)) (q (w 0x88c11382250306 0x1fda0ddc0df013a 0x76e01580491402 0xcbe002813d0ea9) (w 0x3b4078802b0191 0xa8404587fb0b96 0x30fc19780df044e 0x60c04e82230376))) (q (q (w 0x19ce1a5896a8b97 0x3c401580c90fee 0x172c34f808b01da 0x37c0dd8c3f065e) (w 0x88c11382250306 0x44c19040df813a 0x17d41118227166e 0x177c46e86f08377)) (q (w 0x3dc5c443218b12 0x27411382250b97 0x89c11280f7157a 0xa4c40745f5813a) (w 0x3b40ed80f08eab 0xa4c60147698116 0x2bc077802701ba 0x2ecc149cab30642))))) (q (q (q (q (w 0x269c3b48607090a 0x89410f82090306 0x37c04e8223044e 0xe743b343218bea) (w 0x1d542bb8ac30e66 0x88c112821f0412 0x27411380df0bea 0xa8604e82270542)) (q (w 0x22c19782f101e1 0x21c43786fc8ed3 0x181c150869f0526 0x60c2fa83210ed2) (w 0x89c112821f0412 0x27606f809d0446 0xb6406fc4810939 0x111c3ee82938762))) (q (q (w 0x2e8414f8a5315b6 0x212c0458077044e 0x30944018c13153a 0xa7e0e184850906) (w 0x172c150c4851869 0x60c04e829f01f2 0xf0619183c08643 0x2c4a240c0790acd)) (q (w 0x3c562456780ee 0x17d61b98a8a8b97 0x2f123c6c3f51531 0x47423b47af8ba6) (w 0x203e02d8aca88ef 0x2462418c1191609 0x174c57f484d836e 0x23ae08e8ad890bf)))) (q (q (q (w 0x54a305c1c70c15 0x227c4f341538206 0x261e29089869233 0x165a4a6c8251299) (w 0xfdc5b94597904a 0x74e5ce81d287ef 0x172a3cdc0f90f35 0x87c0c745cb8026)) (q (w 0xfe61fc85cc831f 0xc421fac3f5130d 0x23ec32645cd805e 0x199456187330c56) (w 0x984140827d033e 0x23ee4ae82b9057a 0x9524bfc97f0c55 0x640fb80270212))) (q (q (w 0x2acc07780ed01ba 0x169c4bf80b10502 0x1ccc30384e90bba 0x294409186651586) (w 0x23ec1048223043e 0x60c14f82a103d2 0x9e04e832112ba 0x1ef407687d301e1)) (q (w 0xc84013808b01bb 0x9e04e8183053e 0xd414fc339092d 0xb4c1808a610ec6) (w 0x13b44a084c90762 0x267457684df0fba 0x70c12c827f04be 0x5ec44d8a9c8543)))))))))) (q (q (q (q (w 0x96412f827d0542 0x8044a280e701c6 0x304a0bdc1c301f2 0xac4596825901c6) (w 0x5ee0e1817b15ae 0x6d64188c270369 0x227c2b2831114c1 0x220c2c9870e8543)) (q (w 0x20460d84970542 0x51c102806b010e 0x17945c081b51362 0x9c0bd80f9151e) (w 0x1bf20dac183013a 0x9c6144321804e 0x177624683208b27 0x141a399c087156d))) (q (q (w 0x1ce23dec74915ca 0x6a43e9c749188e 0x1f6c3de826104b2 0x2e1c2d085a30b8a) (w 0xc823eec74b0c4e 0x164c2ee87dd0542 0x5ec0da80f90c0e 0x27401380f70306)) (q (w 0x2662150c081010e 0xc741aa836305be 0x97c08580450643 0x214e44f85cd10a6) (w 0x1400586430091 0x1f7415080f310a6 0x9c0bd80f70bba 0x6d43038183013a)))) (q (q (q (w 0x1f4a0dac59301f2 0x181c1fe85a10b8a 0x80410281a90b2e 0x189c071817b01f2) (w 0x9c07b809d0186 0x9c61481b50306 0x12342cb8ace8543 0xa842458201040a)) (q (w 0x5ec07b81b501c6 0x5ee0c1809d004e 0x3e430380f71765 0x5ee0bd8027044e) (w 0xb043748a070da1 0x1c3c57288c2836b 0x1a7a150c6110e92 0x256c3de4593804e))) (q (q (w 0x168c3ed80270e96 0x168e3138027170e 0x1dc2d1838f0149 0x17922c9c17b0b26) (w 0x3422c45a3942e 0x1ccc085825e8b8b 0x3b450480190b9a 0x1776061889f01de)) (q (w 0x2a540c185a30b25 0x2740bd85dd004e 0x2fc3b189148b27 0x2cdc5108a6113ba) (w 0x168e4a28aed0386 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,29922832695026112912244742),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053922586415644778),(11,103375185313605698009620562),(15,68915671629080378624761991),(19,76171218835660507997519919),(29,41875550224947326936498484848213852298),(30,95),(33,986406528444915883),(38,11289920815357093109783),(39,6937420966373282454330931436748870),(42,7969822200590522040467),(71,963870386017198219),(78,76169447916704234488971311),(90,68915671624569631903293579),(109,614091407541384104182428123282),(110,8929192508411927068822),(111,76171219020335035855536300),(127,80273610948643),(130,871585959134110393705593569374),(131,873790146729820294),(132,873792345753075846),(133,873796743799586950),(134,124804368777350),(135,435582699761152970349983420983574945816610),(136,873791246241448070),(137,873793445264703622),(138,873797843311214726),(145,107214464712872),(155,75264635363083714307678375),(157,1139547611231699154),(158,1035923583082487942),(159,1035927981531652230),(166,2676403882285761788635163749018296844914180182),(169,247607957310063223079140941863),(170,2170465435547780508135207559380998),(173,1693419988129865753),(179,1053944579064430763),(180,1053937981860438154),(181,1053944579064422538),(189,623986464452448500912977854511),(191,139102919409821),(199,7121285486199667286183),(205,564559297937638673671957897362),(208,100615448510550),(209,1080994214576505000),(210,131954281685166),(211,1925326),(213,38689574254271261716135983),(215,136355885326525),(217,247613397734519418390846005266),(218,12618662935181008764995),(221,623995229164649726269585440902),(228,837769598330101906),(229,1089973376620331187),(230,1089971177462849682),(231,1089973376486105234),(233,7626502961104250170341420817875010),(234,63140926257734053179022700758793134146),(237,571993284664942015856612860038),(241,51681409064989),(252,1687658),(266,11806492703664504217625),(267,15975704609036243050543),(305,120410617757883),(311,1012665177679282903948303024157),(314,123617277192009961460531234),(317,2515266397298923014271456770277404),(327,106115221594269),(329,41875570507365394138988525701561680024),(333,626471412470831097305934168220),(334,1135012671898730652),(335,72544183289043224811126926),(336,7626810007715158032282968411603000),(339,4722659249834531610662),(343,76473192009122789901680778),(351,80273610948675),(360,220458792943682),(372,101167351906355),(374,932356187030143111),(375,8486470663288824971407),(376,599232499111764944048062873743),(377,1040450275608486038),(378,41210814492986491264479147739202125959),(380,569517103203583678677785886855),(381,977398780709625990),(382,1035941177416278150),(383,1035947225669755014),(387,344404639948950028715977774041953482170506),(389,477436541720420362),(392,599229175598864247485581377675),(398,8634062630277010899082),(399,1053962173263995018),(400,599233709255209296722970951818),(405,3947873480190435123238),(407,8486326528306989760659),(408,7933050325029493072014),(409,66196621656182437750923407),(410,40379965858552142959091877301313667228),(417,130305953980587),(420,626472924476876542457144828104),(425,981902380739747986),(426,1089988771796639890),(427,1089990970819895442),(428,1089990970954113170),(430,921139219441970303187357696050),(448,119310837670039),(456,1837523629521952834),(459,103367622207080622914215958),(463,36271464338121268625162264),(465,16107298955),(467,968391031765778567),(469,626472924476872038855772397721),(477,232760536037143348928926007322),(480,128657693171867),(493,9298275991629310173273),(494,1139531116543705242),(495,873799495061913738),(503,138553297944732),(504,133605831188693),(506,68727262109756),(507,106394770402106484743733335),(508,34760233285634986286137366),(513,9335174031210683621558),(514,15705358563),(515,1090000867967975594),(516,16242262243),(517,1089992620221554834),(520,124806650757288),(533,626472924476831487217068597400),(536,8855491124148904779911),(537,1040450275608158358),(541,108816532174561988472799270),(542,1121528813870317752),(545,562985691509047338),(548,626472924476808980763803721880),(549,1080992019110232232),(550,9150670557825929183400),(551,563008781655957551),(554,7505387898412236316570225952514146),(556,8523269561548874596490),(559,9335174031210683580598),(563,1121523865128444088),(565,8670992143371883397274),(570,576512432504389670),(571,9335169527061300125869),(574,1135039063399416012),(575,1080994218401956012),(576,118207634554904),(596,626472622245376595656147402902),(608,1094493471136735379),(609,1139544311555875029),(610,139102986346675),(613,1121529913448792245),(619,42041886285921773965133092213197562030),(620,1117027414004367540),(621,9298262511619103187123),(622,1135043461982617780),(627,109412029912708484048576559),(629,4722911475605470642232),(630,601708681680063045185370964088),(641,7342811698350990658017191619158063),(642,1094493471136465043),(653,100615380688935),(654,28992077918),(657,4722789854223926640666),(661,3416435),(662,15089887040847405711394),(663,8634058074443668545626),(664,3449143),(665,134706416558269),(666,2842939),(667,3547451),(668,128107534688406),(670,1360145915297783846),(671,14499591230488700059682),(672,14794739135668052885538),(673,11585037196439035723823),(674,96218006110347),(675,13355929156955920621615),(678,576517383460937775),(679,3547439),(680,3350835),(681,1049465171377447046),(682,13651113095330943262770),(683,2029367053930761338902),(684,9335174031210079281335),(686,3547447),(687,3350841),(688,3383611),(689,64986847187276621310918807),(690,66196326490279354777616518),(691,100615448510488),(692,3416379),(693,4612231017210527318076),(694,927827293534429245),(695,80273610948709),(697,1089970077414260850),(698,837768498281513018),(699,810742502202212376),(701,3547457),(702,4722789852024635015190),(703,213311967363138),(704,3187015),(705,247614909666593215470085931042),(706,1035908187906162790),(707,224307083640898),(708,1089951383434608754),(709,9187564044322335940742),(711,3383639),(712,34760011924706101771681818),(713,5111766447783887692245816574722095),(714,3514711),(715,623997044361407791257462661287),(716,3383643),(717,3416411),(718,3514715),(719,131951194357894),(721,623996742166634682925601710254),(723,3514721),(724,38689869393186286190911514),(726,73146875104243433853862034),(727,3449191),(728,103366643761291),(729,463924642386993199),(732,3416427),(733,133055739748507),(734,3481963),(736,702641815480746012),(737,76473708734137883092770989),(738,4685801177741141478723508535361682),(739,9335169527061367193780),(740,3449203),(741,13087727702),(742,599229175598796675348692066443),(743,864787345521631296),(745,139104932995265),(747,16174809152),(748,38690090862203211298308152),(749,599232499111764944048062873734),(750,8929210537654112149664),(751,1116972981198831736),(752,9334921798841869369497),(755,113809789468811),(756,70375052943420),(757,118208037339289),(758,102814606057614),(759,28186771550),(760,28455207006),(761,23019389022),(762,968376736503939206),(764,684627416971264024),(769,1080970025589129376),(771,136353804386393),(773,9003105611335123452051),(781,1859759),(785,8389353560),(787,138553096110173),(789,810742502202245148),(795,103366643679371),(796,977382834233852046),(797,9335151499467107565724),(799,837749804301860922),(800,767614105156092543089858887702),(802,136355885244595),(803,11585118278274758623261),(804,113259496685702),(806,963869287847886934),(808,981864992377716826),(809,837771247530205330),(810,9003105606939157643476),(811,1026919683100868776),(812,11806492703664504242205),(814,299613227610234528381664591906),(815,8486331036855090684078),(817,1053937981860438171),(818,1135006073687965820),(819,12885426222),(821,118761685926023),(825,1094495120403849351),(830,9150639005139001606187),(838,106114684625049),(841,9150620988537844391975),(850,8043483057952845250653),(876,1035943925054292115),(877,7933045809333962743950),(888,1134987379708313724),(898,113811735707783),(900,864793943195304000),(908,981883686357368922),(916,1053941280395296874),(919,1139543211641364653),(921,873798944500670602),(922,8412557571359201657000),(925,8929260079443331440723),(937,1094495120471548102),(938,1085473624679514269),(939,2941231),(940,1117019161626460249),(941,68725785501725),(942,136355549216857),(943,3449209),(944,4464634531777360658488),(945,8966176068551893532811),(946,27717009502),(947,4722911482202540408888),(948,599232500181689616071512096928),(949,3481959),(950,69519986937908557633470598),(951,1139547609419407541),(952,176474770718758),(953,100617260548153),(954,1360143716006092842),(955,1094478076094898346),(956,131956026343517),(957,28723642462),(958,1080949676838461499),(959,166033168457775),(960,100617260548135),(961,1080956830509482038),(962,166033436925999),(963,8965991420966902775942),(964,118209782169742),(965,11437526296992653131814),(966,1558295504352665629),(967,837771247731761298),(968,139104596893867),(969,15772155968),(970,1121523864993988761),(971,1139547611231568050),(972,87971266240659),(973,118210453250190),(974,968389382498336911),(975,720660613042978870),(976,113811198836890),(977,963850593868234838),(978,2892097),(979,1085473625417785504),(980,4612208486566060326968),(981,102816753819818),(982,864771402066083904),(983,1139543762806513837),(984,1080910093547307048),(985,1139531664957218976),(986,76473487157030168680571050),(987,1139531116141191322),(988,995415378779332754),(989,3481903),(991,13651113095330943262802),(992,1035929630799093894),(993,70375052943416),(994,14765744323),(995,3383607),(996,968374534997622918),(997,113811198787734),(998,16980418780),(999,3449175),(1000,819735405792378934),(1002,29058523174),(1003,9335079443522806939842),(1004,1117010367546597430),(1005,3416445),(1007,16980418748),(1008,102815075868819),(1009,1139547611231617208),(1010,869297544769192109),(1011,133606032556210),(1012,1139516821147631770),(1013,842270997189091467),(1014,423388948413816892),(1015,8080624277618901082254),(1016,986407080079573139),(1017,105562915332160),(1018,75264635363109006095352008),(1019,7932924192900087103622),(1020,102814740168794),(1021,14430003350),(1022,9335106460720444039306),(1023,16644972664),(1024,1139547611231699122),(1025,1974499),(1026,1139547611231748312),(1027,16644571265),(1028,136351656714294),(1029,1914088669464354854),(1030,139104597278893),(1031,103366643605651),(1032,1139543209829310624),(1033,990912328639307915),(1034,1134992872366907451),(1035,1878064824006098994),(1036,121508115734677),(1037,65289927314005958895829145),(1038,136354877939814),(1039,9298276039463033053394),(1040,16644964481),(1041,1094498966211616915),(1042,16711983288),(1043,76473708662090184122540187),(1044,11585037196439035699226),(1045,64986662719836433367130265),(1046,1116994424628682904),(1047,1099011912761753775),(1048,9298280542513239957673),(1049,11437499272096421175334),(1050,1418697662014439474),(1051,175930249584699),(1052,1117012564556595289),(1053,7084382990303103352984),(1054,120409074057386),(1055,8486484158686758821927),(1056,1121515066820534441),(1057,102816753819802),(1058,2066283061725920313382),(1059,1139540460714762419),(1060,73450729886136376067547283),(1061,133605831123122),(1062,8966135536155247419546),(1063,1523770),(1064,576496490458243114),(1066,981886983817895994),(1067,13651153631026661179442),(1068,118208238690451),(1069,1116998270905163831),(1070,40047739934768922018500355951505948719),(1071,9187568552321285021865),(1072,120960977617083),(1073,73450730012249808406995078),(1074,73148055835466941607329927),(1075,968374537145409671),(1076,1035926881885814886),(1077,10335928343),(1078,1966255),(1079,113810192121991),(1080,950362337122140307),(1081,8486326530506415587462),(1082,6490997537324055928356931486883896),(1083,1116999922856960055),(1084,76472970792326687528386754),(1085,16174923882),(1086,9150688575523980214422),(1087,1139516820946329760),(1088,76473487305655004100452498),(1089,131955757875289),(1090,139102986403957),(1091,139100838338653),(1092,990912328639144083),(1093,11585073225236054728730),(1094,4722830405312002252842),(1095,1103514963975757970),(1096,1085473625686335657),(1097,13355960682153647882282),(1098,73146948904731627220058258),(1099,7600842269375960531078),(1100,62266837853094002950226054),(1102,1085463179252031626),(1103,14698438810),(1104,113809252540462),(1105,8633918497494601515146),(1106,1139544860908855483),(1107,1026919682631098536),(1108,120410952851598),(1109,873801694353555610),(1110,8412710711340798935190),(1111,1116998273120706712),(1112,1094495120404332698),(1113,113813010833543),(1114,972895728220422279),(1115,7084401006900703273116),(1116,118211594494102),(1117,968389382498336903),(1118,120410617782426),(1119,73147133372170714242826386),(1120,9298280542513911234761),(1122,9335151511563212128460),(1123,74960522106096258303393944),(1124,1094477526070509718),(1125,136905573728361),(1126,1139547611231781052),(1127,1094477526070542490),(1128,869297544030929050),(1129,3800277004654618165270),(1130,9039899997201130422428),(1131,136905573990569),(1132,1094498968359362743),(1133,8412544060559849750675),(1134,4612231017210527285304),(1135,70375053164632),(1136,4722789871818260496410),(1137,68725584314442),(1138,8634067138824709456076),(1139,103366643826845),(1140,120409141239986),(1141,9335169527061702738093),(1142,1441222257623441433),(1143,134702725243050),(1144,1040449725517127830),(1145,1099011914909311159),(1146,121504625573976),(1147,1035925232752582790),(1148,139101174431901),(1150,27918336094),(1151,576529478089113629),(1152,119861331779735),(1153,869297544769020057),(1154,4722789854223926706202),(1155,4722789853673566847002),(1156,972865490711117959),(1157,8966144560948835467414),(1158,69521204589670402503540930),(1159,8486331036855090659496),(1160,824256049930616982),(1161,38689094629933541055152150),(1163,6789212565475876470904),(1164,8412701696994047139994),(1165,1121530463808970968),(1166,1121502422369616022),(1167,1139547611231781084),(1168,75264598406563314047271062),(1169,1080992019110232231),(1170,74961333870937287085834423),(1171,9335174029561080512725),(1172,1121530461929537689),(1173,869297544769216672),(1174,106115422896285),(1175,1049444828667314345),(1176,1040450275608510671),(1177,10738647179),(1178,9335151511563211866284),(1179,101167352135815),(1180,1121530462130938039),(1181,1053937981860438159),(1182,1892558),(1183,1121502421899878560),(1184,9187577558973266985127),(1185,134156726722611),(1186,133603012305043),(1187,1139540462862344379),(1188,1139531665762771132),(1189,1094492920239800467),(1190,623997044361407791257462669479),(1191,4650209049288385189583074884517069763633700946),(1192,1139531114798727325),(1193,1540278906819895321),(1194,1139516821147680944),(1195,270248416591077418),(1196,8855306451275415355552),(1198,1085473625619144864),(1199,626472924218563573681246240962),(1200,118761685434451),(1201,1121528814205739184),(1202,72542670453356750626472108),(1203,1896078671618916402),(1204,103366642786331),(1205,118211594018951),(1206,9335079443521531822237),(1207,8929206035155875692742),(1208,6174736449),(1209,1139544311555612853),(1210,9335169527061367455955),(1211,4464535454784581763097),(1212,1085497268139139241),(1213,1139516821147566234),(1214,409875948964896797),(1216,76171477310785255472037944),(1217,8929066404872709161106),(1218,101167351988371),(1220,40214015128699658560236854106324844704),(1221,68725785501755),(1223,1053958323832209555),(1224,73148646126798443791212718),(1225,70729097265498520244568235),(1226,1666447872617250931),(1227,9335169527061703000269),(1229,599233709292125307270466224332),(1230,1094477526137757862),(1231,972895730502123655),(1232,1121502422705299632),(1233,1139544862318362829),(1234,599232500034174211926862971030),(1235,1089998115900416135),(1236,175934276632641),(1237,9187505488733838868674),(1238,9187505488733100589209),(1239,1121502421899804825),(1241,1121523865061171353),(1242,626472924366146514227314466984),(1243,9335174003719671251113),(1244,1139547609687875765),(1245,8929070911221921120426),(1246,4722888963654916227154),(1247,38689906390266022139248722),(1248,842273746773524627),(1249,1121529912375042229),(1250,51681409032217),(1251,1121523865061089449),(1252,1121523315305275561),(1253,626472924476854024459007885506),(1254,990912328639144093),(1255,626472924476817990714052501698),(1256,120409141239978),(1257,1094478076094898330),(1258,1121529911972421813),(1259,175926223011896),(1260,1139544862318100653),(1261,869297544769175725),(1263,76473745663680668939780273),(1264,175929981149209),(1265,1139544861915488429),(1266,1425454),(1268,995415378108162204),(1269,1139516821147631786),(1270,1612398074985767010),(1271,1121502422705299616),(1272,38689094629935189449990173),(1273,1121529913046393045),(1274,851282596369686674),(1275,106115489988765),(1276,101167352135833),(1277,626472924476754926023403176088),(1278,1089990971155439762),(1279,1040450275608486035),(1280,1040449725315375251),(1281,626472622208523650349258932396),(1282,12618090910408166268950),(1284,100616052621459),(1285,1441218405574606873),(1286,103912439529537),(1287,101167352037427),(1288,8389140539),(1289,1121523865061171369),(1290,9335151511563211866289),(1292,1135041812513890484),(1293,76171514204269013099806900),(1294,131953543487662),(1295,104575551798932480008347677),(1297,118207835914375),(1298,972895730904776839),(1299,846779546028163211),(1300,1116992773347090489),(1301,481918149437308975),(1303,1058448728715903115),(1304,102816485294234),(1305,106115020071065),(1306,16913465473),(1307,4722776358819750715418),(1308,133605831155925),(1309,1139513521471725722),(1310,981904030141407378),(1311,1094478076094881962),(1312,842273196279382070),(1313,1094478076094660755),(1314,1139531664621707437),(1315,1121529913046163637),(1316,972895727750660231),(1317,16174727222),(1318,103366643761299),(1319,29058523178),(1322,76472970792326687394119834),(1323,20268245039),(1324,128106997809320),(1325,1103514961828012178),(1326,2765610947132962244440455793507223114286825622),(1327,5132051341127000919071551087108270),(1328,7158165463545855164550),(1329,6899906535768877908119),(1330,73148055835491134084399250),(1331,873796744135131270),(1332,8966135548799832473746),(1333,977386684672123036),(1334,117661569843289),(1335,1089987120784113843),(1336,8486470663288824971398),(1337,1094498968963571890),(1338,1094498968963571893),(1339,73450582456316567458594962),(1340,134704335896755),(1341,1687727),(1342,986394982230483078),(1343,6752183951195412414550),(1344,175),(1345,981902926401323098),(1346,70428415467721786926940354),(1347,8929061902373466046630),(1348,972878686864015513),(1350,1044952773643403353),(1352,58639839069350577686372486),(1353,1135022565288525917),(1355,84122774093878),(1357,1080994218401956011),(1358,9298276039463032750258),(1359,120406858768467),(1360,38689869388681037228761117),(1361,108203104088588605979025455),(1362,74960522106096258035064984),(1363,1974318),(1364,869298094457921712),(1365,69521167655632812249342086),(1366,599232499111769452597506064552),(1367,69521204589668203077222534),(1368,101167351849095),(1370,1966126),(1372,100616052621465),(1373,1099011915244781735),(1375,76171477148609493290975326),(1376,7158165463547801387146),(1377,1116991675178483832),(1379,9298249001915302977622),(1380,76471679376112044857458838),(1382,8633923006042299809964),(1384,968375087236792473),(1385,76171477315281164759933111),(1386,1139543211641249949),(1387,76171292622637906039029932),(1389,73450729886136926427553966),(1390,1026919682631073959),(1391,8412526040113757872262),(1392,869297544769167533),(1393,1135041812513841332),(1394,1135040163111444597),(1395,1099011914909573335),(1396,6789226075724801294471),(1397,68915671624569631903293594),(1398,1094477526137757831),(1399,76473708765672976156090523),(1400,8154424767462272884882),(1401,1139547609755197624),(1402,842270998262898835),(1403,626472622208523650349258932401),(1404,968375087236792467),(1405,69823878640316744065187990),(1406,7121285486749288890539),(1408,576527279065890903),(1409,9298280542513306992820),(1411,75264635322574957832405161),(1412,1121521114201645228),(1413,1067448780742549642),(1414,1139513522210095258),(1415,1094495120404078731),(1416,616567892008974100318041473176),(1418,139104597352636),(1419,15705333927),(1420,113261778665640),(1421,1035941176207073319),(1422,1094502817254269129),(1423,233653402034223),(1424,329431550886155079986116081461324260982918),(1425,32342565974218931517669423),(1426,1139547611231748280),(1427,3800281511003225972778),(1428,1139544311555645621),(1429,1139544861982597307),(1430,8966176069101918019757),(1431,7158165463547801428106),(1432,16711983320),(1433,11142887389289425362991),(1434,66526762246199),(1435,138555110088899),(1436,8965986917367544127627),(1437,1121509569329463449),(1438,1099011913835569335),(1439,124806113878154),(1440,1837537374155546690),(1441,828762947891437703),(1442,6863017558368784269427),(1443,1121530463808970936),(1444,3383424),(1445,8966135553199758000274),(1446,1121529912375124149),(1447,8590467132),(1448,70373106745400),(1449,1139547611231649980),(1450,38689869402176441069002778),(1451,117660630597718),(1452,13356510121307851415599),(1453,950361788171845811),(1454,1139544311153205436),(1455,1089998668676251814),(1456,76171477315281164491440278),(1457,1360188254817796143),(1458,45339957687377960941084722),(1459,139104060121269),(1460,13651108587333000773682),(1461,64684283546847403920375894),(1462,103916131229862),(1463,38689869460746878073782314),(1464,1135026965750415424),(1466,66497856833793073716871316),(1467,76169411027718040785748122),(1468,1540282755446235158),(1469,113813010628679),(1470,1441222253865263145),(1471,138552290803805),(1472,869297544769151130),(1473,564558995484840857727816499354),(1474,9298262516566905512115),(1475,106394770366084282915209304),(1477,9187577548526832779416),(1478,75264192524147749270519960),(1479,1139547609419391129),(1480,76473745663672971553325268),(1481,626470506071704371203474423965),(1483,1135039057962213437),(1484,981897978933895195),(1485,8929264565456276480169),(1486,1693423836756484184),(1487,73450287285873046319087750),(1488,616566985831122729758635704488),(1489,626466575550026989830371754123),(1490,986401580642427014),(1491,4908939882516126170709226281107625),(1492,1035941177416278155),(1493,9335147005211651268781),(1494,55617339886214238890745898),(1495,1094478076094881946),(1496,1117005969499889721),(1498,131953476337832),(1499,1135035763588415581),(1500,76472970657206052846985384),(1501,864776896603971648),(1502,106115490054297),(1503,76473265935729366899589276),(1504,1026919682966642856),(1505,42041866003513378390705030607846908076),(1507,8929070911221921120299),(1508,1053948423999258730),(1509,4722911482202540400696),(1510,1139535513248047272),(1511,9335169500120178032760),(1512,9335151511563211907253),(1513,73450656238788712510881960),(1514,1094498966950027442),(1516,16913121409),(1517,16913399937),(1518,1360215744151248943),(1519,1080992565912002603),(1520,968389381894357081),(1521,7342801776092326170950437161000988),(1522,4722911470107711168541),(1523,7505387898412236316570225952514151),(1524,1139543209829400749),(1525,1116994972370542650),(1526,136353267515481),(1527,106394622638973022024482908),(1528,626466575771405937512113602728),(1529,626455997486016870419141066920),(1531,106394770212912415279636568),(1532,131955757621337),(1533,70730204160227577399689351),(1534,1117012018358452376),(1535,1135024764043100249),(1536,76171513983567890065268905),(1538,7707939646129764596837884078243900),(1539,16107823206),(1540,626472924476817994559859818664),(1541,131957167710411),(1542,9335174031208804188328),(1543,4665518767835295246884051543752854),(1544,8965959893569615552647),(1546,69521167673662056447795350),(1548,1022435325195247754),(1549,1966315),(1550,235),(1551,5111781311526360184714158991147033),(1552,76171255940783750760824888),(1553,9298212957725321977899),(1554,8633945524040772264110),(1556,1966311),(1557,42041764588987667476736490867946487958),(1558,569521333595312034896233693334),(1559,76473745663672971553079447),(1560,9150553451042148909206),(1561,76473745663680668939780263),(1563,5111781311830436386093232746324141),(1564,338959124386399942990484963506260068614278),(1566,7969822201691778523286),(1567,231),(1570,1035937327380496551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577735,get4 s2577735 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577735 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x137c2768adb0579 0x2740c185930b46 0x1d7c15044ed82f6 0x181c1048b870b4a) (w 0x13b41128227004e 0xa8604e817b0bba 0x9fc3bb816f0575 0x13b415081c315ae)) (q (w 0x41a0bdc09d02f6 0x8040e08ab10746 0xdcc2e5808b040a 0x21942fa42a18f12) (w 0x13b604580e50186 0x81410081c10542 0x10c43fb42a18116 0x24ec01681c1029a))) (q (q (w 0x22c1b9825b04b2 0x60c204814d8f12 0xec60f85768863 0x13b406d820704a6) (w 0x10c406180bf0176 0x82407c80f70116 0x89c15a821f0446 0x123455f403b8562)) (q (w 0x3e415082270076 0x5ec013809d01ee 0x25ac00e8a64804f 0x27401380dc8077) (w 0x6ea013c17b0116 0x30dc12c81390176 0x2b5c113827f1672 0x9c0e188c90402)))) (q (q (q (w 0x9e04e817b0116 0x6dc5e184610b8d 0xa0c4bd825902de 0x2f0c12b409d804e) (w 0x30942e3817902d2 0x1de446f40db8506 0x36c2e18ac881bb 0x60c04e80e3017e)) (q (w 0x2efa04ec02712aa 0x59401a8a9b079a 0xec416982d907be 0x13dc27e888f09a2) (w 0x229c0e081430296 0x1f7c4bd82591702 0x255407c80f70506 0x22cc24b417b8ba6))) (q (q (w 0xc8c0858459080e 0x146457983ed05aa 0x814100817902de 0x30c05f80bb1592) (w 0x174c50e817b01c6 0xa0c0c18955013a 0x229a04ec0f7004e 0x16a42c4417b82ea)) (q (w 0x29c3fc86a50f46 0x11ec06e41bb817e 0x5ec12b89d10e6a 0x87c11385c70c0e) (w 0x3dc07c809d0446 0x27601382830fbe 0x170c150c65717e1 0x27bc06d8223043e))))) (q (q (q (q (w 0x27431b82b90576 0x9c0c182830fbe 0x36e50e8af6813b 0x15d2203c0ab146d) (w 0x19342b9862b1542 0x77448744318e32 0x2f8c31744598a2a 0x140c39045778c66)) (q (w 0x140e2bb83d50e36 0x1214218849908b1 0x145a2bbc18301b6 0x11622c9c4d911ea) (w 0xf742c984990306 0x2fa4242819f0aee 0x181c07b818301b6 0x27401382b701f2))) (q (q (w 0xf3c26c851688b3 0x3741eec8df07ba 0x11642418a1d0b27 0x3dc0138183056e) (w 0x25d222cc0f90c0e 0xf1c37e87b708fe 0x168e06e88df079e 0x16e45d3846f0a05)) (q (w 0x181c46f88fd10aa 0x2f9c3854503890a 0x176c03583790e1a 0x2a1c36c86ff0262) (w 0xf1c19d8485090e 0xf3c3e785c90b72 0x140c46f85ef11fa 0xa542d182b30306)))) (q (q (q (w 0x3e430384590522 0x1696013809d01ee 0x3400384010b09 0x16e43e684550022) (w 0x17bc47e83cf0b92 0x15cc394848511be 0x2742d185a50862 0xa4407c860701ee)) (q (w 0x11560138459052a 0x237c1e78c0b0791 0x10c222cc48301ba 0xac42c988eb07ba) (w 0x116422a8223043e 0x181c07b809d004e 0x2ba408843dd81f2 0x2f41e787c5039e))) (q (q (w 0x46406e88df0182 0x2204248890e88ab 0x237c05e83cf0dfa 0x9c0c1845501ba) (w 0x3e430380f7013a 0x1d3222cc3dd01c6 0x2f2c3a085470802 0x1aac39c84b908de)) (q (w 0x124428b85190e1e 0x23f41e785b90dfa 0x181c04e802711be 0x1164158820901f2) (w 0x164c23b8bb48b27 0x9c22c8223043e 0x140c05e85ac88b3 0x3e407b8119033e)))))) (q (q (q (q (q (w 0x116424183dd01c6 0x15dc5544503813a 0x181c07b84310522 0x2fa404e848301f2) (w 0x10c6281802708b2 0x4f41e787cd000d 0x15de0e781fd11be 0x265c26a84871335)) (q (w 0xa4446f83cf0a2e 0x10c405e84850aee 0xf7407180f90c0e 0x2fa404e81830906) (w 0xf76281802708b2 0x2b0c32688851795 0xac446f83cf11d6 0xf741048223043e))) (q (q (w 0x9c07c860708b2 0x9c47c80dc87bb 0xac02980c88863 0x1dc07680f10142) (w 0x274218838f0c0e 0x28601388f907ba 0xf3c04387c50221 0x237c06080bd08aa)) (q (w 0xa5447c809d0b46 0x9c05083dd0572 0x2861ee818312b2 0x10c61c78a890c0d) (w 0x2ed2050c3dd0142 0x237c1e784558f66 0x88c10f82250c0e 0x2861ee80270142)))) (q (q (q (w 0x60c15e809d1311 0x9c1ee82b90522 0x88c10f8bb488b3 0x9c050847708b2) (w 0xaf4148885c8143 0x161222cc2b917d2 0x34003846f09ce 0x12143e685130022)) (q (w 0x237c25c85b9079e 0x15cc3948bcb11fa 0x8242ba8ac30c9a 0x894303821f0446) (w 0xf74050848308b2 0x2844088027013a 0x1592008c02707ba 0x29f41e483c70db2))) (q (q (w 0x143c169849701ba 0x13441c789a10762 0x250426b81430262 0x23e408c8b9b150e) (w 0x2862e980f9044e 0x37609188db0b89 0x28455685d31851 0x441138183013a)) (q (w 0x287455440a1804e 0x306c05043dd8522 0x442e9818307ba 0x37455640a1804e) (w 0xa4414a8a870286 0x89c41289ef057a 0x60c04e80110142 0x11a458b4011804e))))) (q (q (q (q (w 0x30c05d82071696 0x70c3bb825901c6 0xdc530409d8506 0xcb407380e3010e) (w 0x11fc10282d5064a 0x251415b85190286 0x6ac3a04037822e 0x21c2b283c88143)) (q (w 0x6a41008b4b01c6 0xf3c01b82610142 0x45c0b3894511be 0x1aac0c18497080a) (w 0x4404e80f90c0e 0xada01bcc29004e 0x28432b8261148a 0x1aac46f83cf0f9a))) (q (q (w 0x2740c1890f0352 0x3e430380270022 0x1d2201bcc29006e 0x1d7c28b84b909d2) (w 0x181c46f85ef079e 0x9c01b82090562 0x1434257403781f2 0x7e40d581a9093a)) (q (w 0x146206ec2610566 0x37437d841b16b2 0xb4421b858d009e 0x1bcc37c86cd03a6) (w 0xf541ec8701173a 0x17542ca85b9079e 0x1dec47e88df0c4a 0x1a7424f85010eca)))) (q (q (q (w 0x3dc24284871006 0x181c0138011013a 0xf7401b404f81f2 0x30740138183009e) (w 0x13e22e8404806f 0x27ec5c58449123e 0xdc113842b098e 0xde013801101f2)) (q (w 0x18dc04ec16f02d1 0x37614187770576 0x9840a18a0f0141 0x115411182b9057a) (w 0x1aac1ee88df079e 0x9c008803701ba 0x89421841d38306 0x87c43f41f98c0e))) (q (q (w 0xdc0fc81d285a3 0x11641118b1883a7 0x374243881105a2 0x9c0088183006e) (w 0xcb624c82ba83f3 0x74e60e81f903a5 0xaf41d5842b13bd 0x74c11385d3104a)) (q (w 0x460138011006e 0xca40a685bb1159 0x171c2048517056e 0xf74045887d01b6) (w 0x125a01bc2830fbe 0x2ec3fb813905ea 0x96401887fd0186 0xdc0e188c90eee))))))) (q (q (q (q (q (q (w 0xdcc2e5808b0506 0xba4050403781f2 0xf3c28b82610562 0x22c43e88df0d56) (w 0x9c008803707ba 0x23c444c40a18306 0x73c005805f00c6 0x36c219820681b7)) (q (w 0xe2c1c389a5134e 0x172c04580a1071e 0x4401b83dd06e6 0x2d92050c183004e) (w 0x81417a87f70082 0x12ac31d82610562 0xd2c1a78a5d0352 0x1aac24b84c31862))) (q (q (w 0xdcc2e5808b080a 0x60c01b80f901ee 0x30a401380110142 0x2866078ac8806f) (w 0x36e14187df0b86 0x28201bcc1b006d 0x23aa050c2830fbe 0x121405081171856)) (q (w 0x120c14187df184a 0x8045378c148143 0xac458a8c2c829b 0x53643e814d0446) (w 0x2aa41008499108d 0x1ebc0a6821f0522 0x18ba0a6c0a1090e 0x6ae0d589050156)))) (q (q (q (w 0x1a740d5832b0e39 0x12ac092863b04c2 0x130c10082050352 0x18ea0d5c34b080a) (w 0x88c1588c2b082e 0x121c618834b0356 0x3dc202814d0986 0xdc050848301f2)) (q (w 0x60c01380110116 0x2e0201bc037090a 0x80456481c109da 0x22620a6c08b040a) (w 0x17c03187890f3a 0x5340e780050016 0x89c10083730b96 0x5362e983dd0116))) (q (q (w 0x8140a6842b1865 0x3e401b82270ba6 0x4404580270306 0xaec0bc8964806f) (w 0xb4414185c70572 0xbc41118984829b 0x6ae04580f10ed2 0x5340d589a703b5)) (q (w 0x53604580ed01e2 0x22c06e848b01b5 0x2ac43fb40db85a2 0x3b4078802b130a) (w 0x68c15d40dd8116 0x32425582970a2a 0x25ac00d834b040e 0x3b4078802b0fee))))) (q (q (q (q (w 0xae06e82230116 0xac1a784a9065d 0x88c045814d01b6 0x1da2015c0dd044a) (w 0x36e06e8223090a 0x2b9c28a80d507d9 0x105c17084150f9a 0x104406d8c2b0986)) (q (w 0xb4401588110142 0x374111808b01da 0x4401b80dd044e 0x1732008c183004e) (w 0x14ac4a740278016 0xb34256402b8b36 0x28620083f8806f 0x30e206ac33b1399))) (q (q (w 0x48c48b8007001a 0x209426f827d1802 0x1b4206dc177044e 0x1e143a2412396f2) (w 0xaec0b78bf2829b 0x6ae16882830eee 0x74e31680ab0e35 0x1c520edc1c10215)) (q (w 0x4455a41f98726 0x87c0088aa6843f 0xb2416b8924843f 0xb460a18958844b) (w 0x11d2170c75d1301 0x250c50f42e9883a 0xbc62b08599048e 0x241a17ac38f12c1)))) (q (q (q (w 0x2fe43a4432f82b2 0x129c28d84228757 0xe1c1c5833b05ce 0x10ae0e08af8883b) (w 0x89616982cd0449 0x21425883691861 0x10c61a784c1038a 0x17e2219c0850fe1)) (q (w 0xf22224c7ad0436 0x184222ac3170182 0x260422cc6c50436 0x6ea22ec607043e) (w 0x1f2c37e41bb8162 0x26740c988ee88ef 0x186c4178ad3153a 0x2a720c9cb370386))) (q (q (w 0x70c3b18405109a 0x70c3b688c88953 0x167c05f84a88983 0x11740c984c11092) (w 0xc6c18b849688bb 0x18441348a0a89ab 0x15c4362874b0d56 0x87c22e84d78eca)) (q (w 0xb8622c82e088bb 0x11660e0808510e5 0x21ca170c21f05c1 0xb840e181930116) (w 0x87c26b42e188ba 0xe8c07942e185c2 0x2d0413a85e88747 0x308410cc21911be)))))) (q (q (q (q (q (w 0x196c372872b0e96 0x21ca13ac21f0d8a 0x117603f8387132a 0x1b2c36386b90976) (w 0x139e03f8a7e89af 0x135e1c9838f09ad 0x2b943a3845d0755 0xe3c17088fd0a56)) (q (w 0xcec4df445d84ea 0x123c03f83870e82 0x1ce457287470756 0xb8413a838f08ba) (w 0x4345698a6084eb 0x1dc260445d966e 0x64e17082750326 0x1ab2101c2090405))) (q (q (w 0x138c25d82a904d2 0x1d2c4c586aa84eb 0x64e0c9821f0d8a 0xf22170c76d1381) (w 0xd44798b4b0a1e 0x1d8c12c825f080a 0x96c1458ba28a07 0x140e0e185028a37)) (q (w 0x146e28d815d1745 0x3f2281c00b0a05 0x3cc076802d1476 0x15ce05888aa8acb) (w 0x96c12c81c10211 0x146c114881a8aef 0x164e03f8b6a8b1b 0x275a2d1c5f3072d)))) (q (q (q (w 0x96c3b282610ae2 0x168c38f8311006a 0x2c38785030e8e 0x1594035808b0436) (w 0x87c36281930c22 0x159403b83a28acb 0xf2423285128747 0x1d841e787790972)) (q (w 0xaaa2b2c21b12ee 0x1c40fe81250ee2 0x229c2b286110452 0x984146828b02a2) (w 0xabc12f8b0d0756 0x4c0e084590aee 0x64c4f283a30b3e 0x64e396821f0d8a))) (q (q (w 0xe8e05f80bb0b3d 0xf3c48941938326 0x15961e683c90676 0xe3c1c9838716ad) (w 0x2f40d087f68b47 0x196c08788de8b4b 0x1d942b8872b0dca 0x78c318410f8e3e)) (q (w 0x1d743cf80f503c7 0x2d5a2d4c1e90726 0x1e2403585ad86f2 0xf1c017833b01e6) (w 0x237c08783cf0792 0x1aac10f86c50b52 0x43e0c9877b0b2a 0x1aac36280af03c5))))) (q (q (q (q (w 0x43e0c9821f021e 0x282407a88ed0c21 0x237c19d85a283c7 0x78c31887790f1a) (w 0x15c435586c50102 0x1c7c3bd859d0eca 0x1d045ef8b6e83c7 0xd443a386fd091a)) (q (w 0xf3c1e483c70612 0xd342d145a991be 0xe4c3ae83ab0b26 0x167c10f81e30b52) (w 0x2f4056877883c7 0x1842d188df0b27 0x43c2cf81e300b2 0x1ce40c9821f13ca))) (q (q (w 0x64e1a384b0821f 0x17e20f1c0851381 0x70412f44e789ce 0x45404882408b53) (w 0x8942738a610222 0x2eec35d422586e6 0x170e146857689cf 0x96a087c86d021d)) (q (w 0x99432e45c5941a 0x86c505821509d6 0x1d2210ac7650ae2 0xfc3c4410f821e) (w 0x237c17a83b884cb 0x12a217ac77b0b3a 0x2fc2ef44eb8a06 0x1dc07e45dd8176)))) (q (q (q (w 0x87c02080ef01e6 0x237c1c986f28bcb 0x121c31245e58bca 0x1dc30445f387aa) (w 0x1bd402089e101e6 0x17942f987650ae2 0xdc61b880e08bcb 0x9640ee84d90052)) (q (w 0xf3c146851704b6 0x1d942d088df17ee 0x136607a8ab88053 0x181c0148487021d) (w 0x13ac2eb85e509b2 0x1f0a014c10f043e 0x136401486090436 0x43c10f85d70bca))) (q (q (w 0xb6c1b08aae8053 0x130417784eb86ae 0x1e24132808b0082 0x1882014c0290016) (w 0x6ca132c6b917ca 0x9c401584a30682 0x23f460281f9158e 0x1d942f185ef0b92)) (q (w 0xae38887070da2 0x9c61ce84d70bfd 0xb8604081c105c1 0x1c34015c4010055) (w 0x237c1c983990e16 0x2c043d143418c4e 0xe4c38844d78d4a 0xabc313834111be)))))))) (q (q (q (q (q (q (q (w 0x7a413284d70382 0x116411242658486 0x1b2c13886228683 0x129c25e81b289af) (w 0x100419f804b137a 0x1c543a7873f0de2 0x6d45ce83d1176e 0x1dec2ca88df0c46)) (q (w 0x6ce2f785c90ebe 0x1c4438683d30055 0xe4c1cc81f90e16 0x87c0f484d70366) (w 0x2da2015c5ef0b92 0x6a42c281b3867e 0x4c36986e30dd6 0x99401585c3055e))) (q (q (w 0x172410f83410486 0x43c24180290bde 0x6d61ea862c8057 0xae08784890055) (w 0x97c0b884891139 0x43c01581c304b2 0x86446e402b8052 0x194424482e083f3)) (q (w 0xa608780290056 0x29c2015c08b0bb5 0x120c087421989d6 0x121c5ee869c84cb) (w 0x43c4f2851d0a9e 0x99408784890052 0x71436c84b68053 0x1eb407f821485c3)))) (q (q (q (w 0x1ac04085670246 0x89210ac77b0b2a 0x283428c439985c2 0x564200845708de) (w 0x237c38e85b9079e 0x7e4392848311fa 0x1c6c32787170daa 0x2a9c1c987210d42)) (q (w 0x43c10f86bb16ae 0x13941748546897b 0x145c28c84b908de 0x1d942ea839304c2) (w 0xba60ac88fd0b72 0x1c94241871d0bd2 0x1a8446f83cf1316 0x1aec5ab8aa70726))) (q (q (w 0x15c443a44d78e36 0x5645d644eb8eca 0x18242a3c07f0412 0x120c38e84eb0436) (w 0x237c1e7898b0e4a 0x1f0a2e1c21f0d76 0x1aec241871d0a8e 0x170c41c810f043e)) (q (w 0x43c26b86a113ca 0x120c3614547843e 0xd400583108b87 0x179644f89d10aee) (w 0x3522f4ca270aed 0x237c4de8621079e 0x1b04361840111fe 0xc4206ac21f0d8e))))) (q (q (q (q (w 0x120c06a462b8636 0x1b1c25d8029021e 0x26fc36140d5843e 0xe1c19d84830d82) (w 0xe7435c85ff00fe 0x12ec06a838f0726 0x43c10f86c70d96 0x1c440fc871481ab)) (q (w 0x48e1bc81230c96 0x18aa2e2c0350b89 0x7e42c4462b8016 0x3fe2b780ff057e) (w 0x17a215fca0d0bc9 0xb43c44633941a 0xafc325c25b0c87 0xd04506802901aa))) (q (q (w 0x354014821f057e 0x16bc2e4841c8c9b 0x18cc326441d8802 0x35606a8029113e) (w 0x17242dc8be70d85 0x17bc47e8483079e 0x18ce36086c711be 0x1714326c10b055d)) (q (w 0xf3c1e383c9131e 0x354319889f11be 0x120c10f810f0052 0x10742f7464f821e) (w 0x1ae42ff85c300fe 0x10761c786c10d8e 0x10040d48ad10c1d 0x82427189bd094a)))) (q (q (q (w 0x15c432582610552 0x170e2f785c90eca 0x170c393858d0eb1 0xcec1b183e50dfe) (w 0xe741c783cd0792 0xd042e284870906 0xe4c1ce841d057e 0x354014821f0c9e)) (q (w 0x3560878489021e 0xc6c5ab834d0891 0x87436183770122 0x26f40d684010836) (w 0x161c19d855f10ae 0xf5c21c83c70792 0x237446f84e5079e 0x175425d86bd0d66))) (q (q (w 0x1dec2ca86970eca 0x7a413885ef0b92 0x17bc2e486c70d96 0x1ac2ed41ad8d82) (w 0x2e743bd85950246 0x1e2419d87650baa 0xa40d6800b005e 0x7e2091c21f01aa)) (q (w 0x1d120fcc8570206 0x8760fc8c2316de 0x9c635388370e7d 0x874356898b0e9d) (w 0x2d5c1bb82c104e2 0x17243bd85950ae2 0x1d942ea8b9d0bde 0x3fe07f86f0843b)))))) (q (q (q (q (q (w 0xc24091821d069a 0xf3c1e383c90676 0x3540d689e511be 0x1bfa091c029043e) (w 0xddc38182c103f2 0xf1c1e4833b062a 0x16542e483cf173a 0x1dec2f788df0baa)) (q (w 0x3fa0fccb570eca 0xf1c1e4834d0636 0x6b409181f911ea 0x3fe10f802901aa) (w 0x1a9c35687bf0d51 0x48e13a850704d2 0x26f41c584e113d9 0x1d1430b840100fe))) (q (q (w 0xf3c091873f0e9e 0xe3c1e683c90676 0x16bc3b285e30ae2 0x1aa2091c5ef0b92) (w 0x7e625084011316 0x9c210ec98b0d59 0x15c413a821d03f2 0x7e62f785c90eca)) (q (w 0x1d3c61188930e89 0x9a45f542718e7e 0x168c1e7807f0ad6 0x8740fc833b078e) (w 0x16e4091830904e2 0xe4c5ab839d11fa 0x262c3784123843e 0x120c09141f98c7e)))) (q (q (q (w 0x3540d689e501fe 0x122410f810f0052 0x262c34e40ff821e 0x2f9c3074123862e) (w 0x16b20d6c60d0c26 0x176a10ec06b00fe 0x86c0d6821d0db2 0xf3c1e384eb0676)) (q (w 0x1654014863311be 0x16e42f785c90ef6 0x43c07f848311fa 0xaa07fc21f01aa) (w 0xe4c5ab838f0866 0xa406a821f01fe 0x1172015c10f0912 0x7e43d640d58952))) (q (q (w 0x1c0c09186b681ff 0x42c5b04123862e 0xde40358123021a 0x2d5c44f877b0b2a) (w 0x2d5c1c9821f01aa 0xcec1a8834b01aa 0xac10f83c70792 0x6bc59e41238052)) (q (w 0x70c06a825906a2 0x6b6045838681ab 0xe3c1c98b570696 0xac06a81f991be) (w 0x87c09183cf0052 0xabc587850281ab 0x48e0e188cf0906 0x14742a78b6313c9))))) (q (q (q (q (w 0xc5c35b84eb0412 0x2d5c1bc806b0792 0x48c1a5877b0b2a 0x8761e3833b043e) (w 0x41c085820309d5 0xde4035821d0f5a 0x2d5c3bd83930b2a 0xf1c19d83510696)) (q (w 0xac06a8123113e 0x80e10f810f0052 0x48c10183cf03f1 0xa401580d5021e) (w 0xa60878489043e 0x2d5c015c0c10b49 0x8940dd40d58726 0x2ec014821f017e))) (q (q (w 0x8943d141238052 0xa410f80bf0377 0xa405d81230726 0x12f2091c0290186) (w 0x7e6091810f0be6 0x7e404584870431 0x19220fcc10f11be 0xa40fc80af090e)) (q (w 0x12242ed41f9821e 0x7e41c98b570116 0x7e610f8123021e 0x164101c48910e5) (w 0xa408781f900be 0x82453e81fc83f3 0x241415487c50352 0x99c1e78571042a)))) (q (q (q (w 0x170446f876507b2 0x2cc31f87ad0b0a 0x148a0fec0a70182 0x18fc2c2815905d2) (w 0x7f40144215802a 0x2f4091821f03f2 0xaa0fec1f90052 0x7f4014802b86e6)) (q (w 0xa410f80d503f2 0x89206ac1f90246 0x212c0308353017e 0xa410f81c311b2) (w 0x189a091c40501aa 0x18ba0fcc6f1015e 0x6a40578855065e 0x7e410a8b4b03fb))) (q (q (w 0xf3c0538623080a 0x279426b88df07aa 0x2f2a0fccb570726 0x18425984b90ee6) (w 0x10140fc805f00b2 0x43c10f848916ae 0x7e609180d50052 0x22c1cc81fd10e5)) (q (w 0x279420280a7043e 0x29c04582f507aa 0x3542a381f90052 0x48e08784890246) (w 0xa20fcc05f1045 0x3fa0fec1230186 0x209c14d40ff8182 0xde403582030c8a))))))) (q (q (q (q (q (q (w 0xcc05b83c50676 0x237c3e783cf042a 0x25cc1c980a70bde 0x43c014812301fe) (w 0x2d5c20280d5043e 0xac10f81fd13ca 0x354202812303f2 0x99408784890052)) (q (w 0xa43ff810e8053 0x179432189d081ab 0x216042890a81ff 0x22ea091cad315d9) (w 0x7f600283a706ae 0xce201dc0050075 0x3042f342038082 0x8660b0825e842b))) (q (q (w 0x12da0c9c4cd0325 0xaba10ec1c5069e 0x31c18842658382 0xc4c1e242718016) (w 0xb34164838484eb 0xd3401787f68537 0xac53880f30792 0x1dc120402b8116)) (q (w 0x41c0858a61040e 0x252a157c1150222 0xafe204810d1832 0x1faa13ac27511c9) (w 0xba62fa81c3017e 0x1e2a17ac31704e1 0x20c2824311825a 0xcbe03a886e8637)))) (q (q (q (w 0x12ba124cb990491 0xd0627c88d71076 0x48408d823d1049 0xb340098a688243) (w 0x15c0334399859e 0xe9e42d868080af 0xe2a1e2c51f0e95 0x1d221ebc01d0032)) (q (w 0xf5c17e43d98a3e 0x106e04587890716 0x107601e8bed11bd 0x299a147c231051d) (w 0xb6c1f544338112 0x284435b443985b2 0x2bc1eb80488893 0x3d403c80ed01e2))) (q (q (w 0x107651a841c88bb 0x2c64250c19f127d 0x1d5422e841d051e 0xf3c224848901ee) (w 0x2232147c70307de 0x111c4e3441d807a 0xa3e14786fc8893 0xbf617e80d11491)) (q (w 0x194a22ec34f0391 0xbf41c544a980b6 0x1fd217ec08b0836 0x109c25644b39662) (w 0x8c422e44bb89ea 0x24e427c84ad095e 0x8dc420893e88bb 0x12ee25d8384897b))))) (q (q (q (q (w 0x237a1e2c3c50ea1 0xe3c47a44d7807a 0xf4147852109c3 0x139629084d6851f) (w 0x29a2147c28f0e05 0x13ae18d83870116 0x141624e88b70a29 0x22c0648ba90715)) (q (w 0x20e446f40c98836 0x153c5ee441b807a 0x279401e88070a3a 0x1e34312451f8912) (w 0x23f42cd85478dea 0x147e28f86fc8abf 0xe1c534805b096d 0x168e16c89e88b1b))) (q (q (w 0x267a28fc1a70a3d 0xf42af45a5811a 0x22c214838a8abf 0xe2c0ef85628853) (w 0x20040c984270c76 0x13d43f184290f1e 0x10a618d84c711ae 0x1014064878f095d)) (q (w 0x1f8c263831b0852 0x90c147851f0b46 0x12bc1a786528853 0x10fc29c8405150a) (w 0x1f8c121842912da 0x147c26384f51662 0x120c2594429851e 0x158e24584c70b46)))) (q (q (q (w 0x1bf22d6c5290d89 0x158c4b685c1888a 0x131c27a8b310852 0x722214c28f0a3e) (w 0x130c31d82910192 0x1014256834f095e 0xa3c2148243090a 0x10b427540c98b46)) (q (w 0x32437e44eb870a 0xa5c07b832c8193 0xa3c21482970a2a 0x28544fb432d8192) (w 0x10a419680c9052e 0x149438040c9851e 0x1134497849c865b 0x158e2928ac28a3f))) (q (q (w 0x157c28f819f033a 0x200c2c6833b0b46 0x32426781af0a16 0x142e1218429051e) (w 0x1636448808b1855 0x105c21484890a16 0x142e14780c9035e 0x157a275c4eb1219)) (q (w 0x90c41084eb0676 0x27a275c5a30a16 0x231c03c80ed01a6 0x149433e409f81ee) (w 0x6bc04f842881a7 0x32414784eb099e 0x2084244858c899f 0x105c0d784cf043e)))))) (q (q (q (q (q (w 0xf414784290192 0xcec410855e8193 0x120c2d1848b121a 0x180c04f44cf8192) (w 0x133c241829701ee 0x3241478429091e 0x87c2418820813f 0xf421480c9013e)) (q (w 0xb941b18384813f 0x1014194843f084e 0x10445e689e3119a 0x13d446b845d0462) (w 0x27c26387e31662 0x27e14782430852 0x18ba064c9710d6d 0x1b121c2c6c312fa))) (q (q (w 0x138404f44278efa 0x135a214c32d007a 0x149420d443f9042 0x122419a441b8e46) (w 0x14140e484f3088e 0x200425681d9069e 0x18ec1218485080a 0xfb4194828f098e)) (q (w 0xcd604f842906ce 0x5642d585370491 0xf42d683fc8493 0x926124838488bb) (w 0x1014256833b0a8d 0x166412489e50926 0xe3c19a845d0b42 0x131c1b3863b04c2)))) (q (q (q (w 0xf3c147809f0852 0xbc605582f08493 0x1bf219ac03d07f9 0xa3c12483858ba6) (w 0x25b2124c6f50852 0xe9414782490dee 0xbc2124c09f0852 0x1fb431042f1807a)) (q (w 0x120c22e85a105e2 0xf413084c7071e 0xf3c31d86f5070a 0x10a414784c706ce) (w 0x1afa124c249013e 0x1f7c13082970fda 0x10a41d2824912da 0xf3c147809f071e))) (q (q (w 0xb5c1f5409f807a 0x172c1cc424985aa 0x27e1b98243013e 0x1302147c56d0e05) (w 0xf12178c8c9116a 0xba453f438587b2 0x322174c3730116 0x2cd434340c997da)) (q (w 0xf1635b803d0e02 0x23221ecc7871145 0x3221f5c139011a 0xf3c34e80b10bd6) (w 0x1a72064c3ef013e 0x271430243fd813e 0x10a601e86b70d0e 0xff41f780b10bd6))))) (q (q (q (q (w 0x70c045892088bb 0xff421c845d05fa 0xfbc24284050192 0xbf605885ea8193) (w 0x10e614080f70ae5 0x3241f7809f0d3a 0xfbe0a8825c8193 0x70c584813303fd)) (q (w 0x32606486fc88bb 0x2cd2267c0fb047d 0x1b1434884e1807a 0xd9c48644eb8e92) (w 0xdb459e44f386c6 0x4b4348450586c6 0x69c064450b8e72 0x275446b8b108193))) (q (q (w 0x1f0a2a3c36306da 0x1dfc39c455f807a 0x67c0ce82a08adb 0x2ca41f683290a3e) (w 0x1f7c20284f3092e 0x24f428fc0c90506 0x168c1fe83c514f6 0x166601e88e08b1b)) (q (w 0xf1421c81a70b19 0x5244ef458d87fa 0x151e1b385468b57 0x195c22389791649) (w 0x170e24284051002 0x171614582871769 0xa1c14585c30df9 0x4842a3863b0a22)))) (q (q (q (w 0x3242c684c707fa 0x20045dc863a8243 0x131c1fe840509e6 0x151e2d180c90b1a) (w 0xa2c2e1c4111811 0x151c25d83630c76 0x2cc43f188d70466 0x131c1fe81210752)) (q (w 0x4860d380c90b1a 0x18ec25983630975 0x1f7c19489ab0b46 0x4842e982831656) (w 0x3242c684c707fa 0x26ac2e084f48243 0x1f7c4b684c707d2 0xff42c68121051a))) (q (q (w 0x20ac45741218192 0xc4112816915da 0x23cc0d789d30eee 0x8962448803043a) (w 0xc64e980310eed 0x4841fe83eb05d1 0x6bc01881ba8467 0x101424b88f310ce)) (q (w 0x8940e183730466 0x29c20ddc12107fa 0x1c410e82bf085a 0x140058431069e) (w 0xeca038c1210376 0xbc4100801b0c72 0x70c04588c90982 0x14142d1848b091e))))))))) (q (q (q (q (q (q (q (q (w 0x1c609083fd00e2 0x1c414680b113a5 0x1c6064812107fa 0xf43578525043d) (w 0x6ee04f812100e2 0x121424485a30a3d 0x4840dd821f1042 0x6aa10ec03d00e2)) (q (w 0x2084448821d01a2 0x4840e18259043e 0x32403881bb0506 0x122c52f41ab807a) (w 0x70c4f581630906 0x32403881bb0356 0x117420840718242 0x43401882870516))) (q (q (w 0x2cf41a7855907d6 0x24041004163898e 0x10145d58b090fc6 0x15640e18b3d02c6) (w 0x48403883fd098e 0x1ac5f040718192 0x149c01e857d0ece 0x1f4416486b510ee)) (q (w 0x24007801311b2 0x12b425c84b70352 0x32637782cf059a 0xfb41d980991205) (w 0xb5c169829b0ff6 0x12b426380c905aa 0xb3c166869b0492 0x1762038c09f00e2)))) (q (q (q (w 0xf41bb4099807a 0x32601e83b8813f 0xdea090c03d076d 0xf41be4163807a) (w 0x6ee01e83788357 0x1fb210ec03d0eb5 0xf42be4225807a 0x92601e87668467)) (q (w 0x17ba15fc03d0a39 0xf447e42c9807a 0xbc601e877a85d3 0x5a1bbc03d0be1) (w 0xf44f84017807a 0xdee01e8a1e86f3 0x27121bec03d1379 0xf42b543b7807a))) (q (q (w 0xeee01e83ba8773 0x11d21f4c03d16dd 0xf42a643eb807a 0x10c601e852287fb) (w 0x2d5222ec03d17dd 0xf40084475807a 0x41601e81048023 0x87a25dc03d11fd)) (q (w 0xf4014421f807a 0x43e01e810e8053 0x352282c03d0ac9 0x174c3a7403d807a) (w 0x284a06ac5210e8e 0x8dc50d851d888e 0x147e2e98119088e 0xf2201bc2cf006d))))) (q (q (q (q (w 0x132446b45238186 0xeee05583ba8a4f 0x26ea1bdc53506f5 0x151e4aa82830462) (w 0x161a01dc0190075 0xbec21a454d8736 0x289217dc4411392 0x298c0cb4435811a)) (q (w 0x112a2acc161018e 0x2e4575444b8a72 0xc0c49182048173 0xea4116838b09fa) (w 0x159605f8a2e8607 0x3b22b5c261169d 0x3543a6457d81f2 0x2bb427640d58a4a))) (q (q (w 0x161e50286ba89db 0xf222c6c1c115e9 0x140c5a582a301b2 0xa8e4e981c3080a) (w 0x97c0e085cd0215 0x140e06185e502e2 0xbea2e0c48f0639 0x12341e045cb8266)) (q (w 0x13b410243c18672 0x1f8a276c0890176 0x16622eccc2f139e 0x6244f245db867e) (w 0x16b624385ac8bdf 0x1ada2f8c7ab1375 0x9c2294c5ad0a52 0xe9a2d6c169006a)))) (q (q (q (w 0x109420243a79452 0x246c54284f4884b 0x59e2d681668be7 0x19fa2d6c0bf0a35) (w 0x17d659986a707fa 0x2e422ffc2090abd 0x272c038880307e2 0x111458c847b123e)) (q (w 0x1bdc36788051386 0x2ac41446038892 0xa6414586250d3a 0x6b4379460f84c2) (w 0x2c620d6c33b067e 0x13e428a82210c1e 0x14dc0d6837d0972 0x11143eb41ad857e))) (q (q (w 0x243a1bec4f50a26 0x12e425181a90bfe 0x17240d686f506fa 0x1bec33684010592) (w 0x1bdc36784830912 0x180c37f84490df2 0xdf64d484f8835b 0x1dbc58c847b0359)) (q (w 0x14a424286b70892 0x172416441ad890e 0xe2437945138946 0x8cc173806b06ea) (w 0x13e421b8209083e 0xcec16485af09ea 0x6c425184a70972 0x1a1c16485c90df2)))))) (q (q (q (q (q (w 0x14a42438485035a 0x14345e3845686eb 0x15ac28c438988de 0x1a7417485b90712) (w 0x6b429484d306ea 0xe2624386ff0d6e 0x26ec33681510839 0x134c1c4850f0912)) (q (w 0x6b434385290df2 0x1bfc1ba869d090a 0x2d242b8837d090e 0xdd629484870d6e) (w 0x18c4ec828b0391 0x12b42578b8f1676 0x6b43f184c70682 0x10041ba41ad890e))) (q (q (w 0x114420281ad0dfe 0x21ec24284870df2 0x2ec435b41ad890e 0x6ae2ca81aa8393) (w 0xab21a0c81705d1 0xf32156c2a50a52 0xf4c19a4375862a 0xe2611884ca86fb)) (q (w 0x149a20fc5bd06ed 0x157432044519472 0x18c0e644cb8a9e 0x149e52782be8a1b) (w 0x5bc0bc88cd0be1 0x16e629485fe8ad7 0x16f608e84d31269 0x180e14388ef0a29)))) (q (q (q (w 0x922307c1eb0875 0x286421e46138426 0xff4385443d968e 0x1c3c344866f090a) (w 0x11cc33146339502 0x11ce5b387ab1086 0x1c542e985250e25 0x18cc294870f0a42)) (q (w 0x12dc0fc8af08c67 0x1841a9463984b2 0xafa320c363077e 0x2f5456646438faa) (w 0x6fc08e84831006 0xae40a48bc08c97 0x124c087464f8576 0x1b9c1d185e88ca7))) (q (q (w 0x171609785c5026a 0x1cd45da81df0401 0x1d2a32ec12f0e5a 0x198e3628631043a) (w 0x171432e827f0512 0x4d437385e88b8b 0x171609a83a30b8a 0x5dc5da465d840a)) (q (w 0x1a26410821e8cdb 0x157a2e2c5c5123a 0x1714362869f8a52 0x8622e2c65d0412) (w 0x204043859f0746 0x8662e281f70b8a 0xe1610f82830709 0xe1429480870ca5))))) (q (q (q (q (w 0x16c456043858b8a 0x1714373858d070a 0x58439943858432 0xe162e286e7070a) (w 0x8642e286e7165d 0x25340f281368ca7 0x7ec09782550a36 0xe1410c85c50e5a)) (q (w 0x124c00183a3119e 0x1c7a09bc65302c2 0x223c29983f904ea 0x52c27e84f7071e) (w 0x100412d8177176a 0x6a40db8741092a 0x4dc0ff848f032e 0x233c24987470e72))) (q (q (w 0x22c1d1803f0e1e 0xe1410c85c500d6 0x194c0b0800b0006 0x86620f845a826f) (w 0x95635782110d2d 0xba21c2c1250c85 0x2c7c1bb441f8ad2 0x27bc06d82bc88b7)) (q (w 0xff44f240db844e 0x3144c7831c8b8b 0x210c32746438016 0xa3412d80f711f2) (w 0x2c412d46538162 0xcc1ef465d851a 0x193a350c25b1376 0x239a356c2b903ae)))) (q (q (q (w 0x5942d846bd851a 0x1b561b3863a8b63 0xfe236cc20f03e1 0x100428943f9872a) (w 0x1b8e42f8ba08a27 0xf321fcc1a907f1 0x10041fc86d70ff2 0x12442468585002a)) (q (w 0x70c2c4806b0d9e 0x70408582cb059a 0x1bca1fcc1a10ace 0x1bfc37d86f90366) (w 0x2e145c545898dea 0xd541b084f88daf 0x2a7c0dd435595c6 0x1ba616487cf09ae))) (q (q (w 0x66e0cd8afd032d 0x161e36385870d71 0x21c1fc46eb969e 0x1c842aa871c87f3) (w 0x15562aa862e8e0f 0xdc65c2837109b5 0xec436b836b01c1 0x1dc04582890072)) (q (w 0x195c22283f9017e 0x20940e18b03088e 0x135a1b5c1b703ee 0x2fc26dc5291526) (w 0x122437181c106aa 0x6dc21e83f90116 0xdac1c781c303ee 0x19d4050867086d7))))))) (q (q (q (q (q (q (w 0x19be33d866f0cee 0x2d242f1850717fd 0x189c12d826109b6 0x3c07e80ef0a06) (w 0x1dc0e08355017e 0x1b8c294808b0006 0x195c1fc815d0912 0x10f44128b03088e)) (q (w 0x13e425c81c3036e 0xdc221ec1f706d6 0x13e421e82890072 0x2c0c223865706d6) (w 0x7dc41281b70386 0x162201cc3f9017e 0x218429482c90b92 0x121c1c08b5f0906))) (q (q (w 0x22c12d865d11aa 0x149c337436b8ba6 0x9340b284850bca 0xe3c447836b02a2) (w 0x111c224852909ee 0xe42d685d3022e 0x2094244808b017e 0x1ac0e081c30352)) (q (w 0xfe400181fb03ee 0x96c01a83388073 0x1f3c2c38b4f04c2 0x2fc02085290592) (w 0x28439c436b871e 0x35438787410e3e 0x1ac0d4836b0022 0xbfc1c781c30072)))) (q (q (q (w 0x28604583f90006 0x3564bd8bdb0021 0x98406a85290dd5 0x6dc19c80350d42) (w 0xe405f8041001e 0x19bc05084fd0aa6 0x70c03581fb092a 0xfe400181f70352)) (q (w 0x14a417842ff8116 0x52c4aa8bda86d7 0xdac5c089170022 0x28427e82ff0b2a) (w 0x6dc0d484df0cde 0x125405f81f700d6 0x70c045803907f2 0xbfe03b88828143))) (q (q (w 0x1244050808b0072 0x2fc0fb8b828143 0x66c24b437187f2 0x6dc0e080db01ce) (w 0xe400781fb03ee 0xfe400183710b96 0x36e04581c30812 0x36c1418a91092d)) (q (w 0x172c05f8039001e 0x10241fc800306e2 0x135a06dc08b0386 0x2d453686270a52) (w 0xbec2d6865702ba 0x1dc0458003092e 0xe405080db0812 0x70c0db81fb07f2))))) (q (q (q (q (w 0x2c0c32e80fc816b 0x66e0bb86570296 0xfc2a281970bd2 0x70c06d80b502c2) (w 0xc0fd81f7036e 0xfe405f8077001e 0xec427d403f8142 0xb7420b82e30826)) (q (w 0x1dc04581f7007e 0x129419f8706807f 0x14a45a786c48143 0x19e205ac5b104c2) (w 0x59424780b501aa 0xfe405f8039007e 0x7dc41280da807f 0x22c17a80bf0c56))) (q (q (w 0x2d61fc803f0386 0x16b41aa86d710c1 0x70441284d505f6 0xc0fd81f7036e) (w 0x18ac20480770072 0x22c17a8271017e 0xe61fc803f0386 0x209401c819b0ab1)) (q (w 0x9342e680ef016a 0x1dc05f803f0bca 0x6dc0e081c30116 0xe61fc800303ee) (w 0x27f427c836506ad 0x8ac2238b02807f 0x81457d8596816b 0x70c32b822b016a)))) (q (q (q (w 0x26205ac039036e 0xd6c18540998a4a 0xcb42e98bd881ab 0x51442188a681b7) (w 0xe54036816282c3 0x1e8402c80f082cb 0x22cc1024059808e 0xd415180ee832f)) (q (w 0x251c55883c08337 0x50c0bc88f7188a 0x131c50a41f79702 0x9c616882bc83f7) (w 0x21b4151c01113c9 0x176422883b085a3 0xdc08d848d080a 0x25c1828441098e))) (q (q (w 0x2c940a587e3057a 0x88c08c8205150e 0xce418483ba812f 0x1154180871f0ef2) (w 0x1aac5308b2101ce 0x39e04086310dce 0x8040d488350a85 0x13443a3840101ce)) (q (w 0x98414b84b90a1e 0x250461989c717be 0x1e0c4f28271056e 0x4c40a18133028e) (w 0x12343a08097025e 0x88c0f486fd0d56 0xb4441082d117b6 0xa544ef89a0812f)))))) (q (q (q (q (q (w 0x2f6c1ee8bb5155a 0xb4437e84950922 0x25e3448227012e 0x39e2488c0d1559) (w 0x87a08dc487012d 0x36c0084133946a 0x122404b89e50236 0x25e09b8011812e)) (q (w 0xe410281f71591 0x268437e84910cbe 0x25c10f8821044e 0xa8a04bc0110506) (w 0x2b7a08dc09717b6 0x7fc0978135031e 0x209408d8ae1016a 0x4404b8133044e))) (q (q (w 0x25e01c82048023 0x87c008848701b5 0x18e41df80708023 0xa2c23d851913a6) (w 0x2d60e1884b11b2 0x1ddc0ba8bc10939 0x2a7425784ef0dee 0x243c3258803016a)) (q (w 0x121424481c3022e 0x2dfc3d4411b890e 0x1c0c08d82610512 0x45c4878209016a) (w 0x121c35b8489090a 0x200c25784b90022 0x1ba437940b58386 0x24041bf8a8d174a)))) (q (q (q (w 0x804223844900d6 0x282c104870115da 0x14a45a485710552 0x2c642418acd04c2) (w 0x2364244864b016a 0x1adc04881c31006 0x27e208dc4870022 0x2c6408d86050452)) (q (w 0x1224243864b016a 0x8446440b58386 0x6c608411b8046 0x16340b8880e825f) (w 0x58420887e68267 0x5140e188cf02e2 0xb3446c413783be 0x203c0a3c109021a))) (q (q (w 0x2cfc46c41618eee 0x2c2c6805d0266 0x81c09b89d28267 0x130209bc1c30402) (w 0x4dc0fc861b085e 0x70c0028133040e 0x1ddc13082a68267 0x101424684690d6e)) (q (w 0x14a430d842f13ca 0x80410481250022 0xa7a0b8c1c3040e 0xe2c5a583c308da) (w 0xa2c0be812309e2 0x236409b813304a2 0x1c09c812f0236 0x51425781e1082e))))) (q (q (q (q (w 0x48e0e182070402 0x70c46c87ef1695 0x90208dc12f0236 0x46c21a84f11056) (w 0x48c3bb8b2d092e 0x4dc0998139000e 0x78420b8207028a 0x46e0e18201095e)) (q (w 0x46c083c0bf020d 0x4dc09980b50022 0x5c446c82cd040e 0x4d4083411b8386) (w 0x5c446c82cd0236 0x4cc0e18207026e 0x21c0458b9e820f 0xa245bb80bf0186))) (q (q (w 0x70c008811d0516 0x2aec09e411b8266 0x7945b68037105e 0xb40cd41238232) (w 0x4be46781c30aca 0x51a09ac0b51851 0x2e7a097c8cf025e 0x4d409780bf0186)) (q (w 0x44043808b0246 0x41c08d81330386 0xc404381608237 0x1aea083c1070236) (w 0x1b0435c86c70366 0x144c363411b8d86 0x48e29486c30d82 0x4be11689ad0145)))) (q (q (q (w 0x11fc099c11d0f69 0xe4c19a41359536 0x25e04b81fe828b 0x16920a3c04501e5) (w 0x25a0b0c2e51356 0x5ea0b8c1310456 0x174c0d6417b882a 0x66e244864a831f)) (q (w 0x116206dc0db0a51 0x14841be41ad800a 0xa629280288387 0x9920f2c81304e9) (w 0xa6c48641f78016 0x87e16d84f283ff 0x11ca111c063070d 0x5dc2b54227823a))) (q (q (w 0x4d609a847c8453 0x3fa128c5210975 0xb4c09740ff817e 0xa9429482aa825f) (w 0xa626f802884cb 0x88a10fc2d7043d 0x13b406e422380b6 0x9c611089b481bb)) (q (w 0x4ba013c0c7004d 0x1fc181412f80f6 0x8d4117800680ff 0x229432084b0845f) (w 0x26213ac28304b2 0x33c03440998726 0xa5e2068420819f 0x193a14dc4b91149)))))))) (q (q (q (q (q (q (w 0x44a07dca3301f6 0xa7e49d802d07ae 0xa82151c5a30899 0x812150c2830fbe) (w 0x2dfc26b42a5870a 0x14ac050873a854f 0x86c35740a18682 0x71c25b421b8bfa)) (q (w 0x50c48842ab869e 0x95612a867e857b 0x1a4436282110e91 0x2d4c0be891e85a3) (w 0x187c13b86b085a7 0x102c1e64277902a 0x4431942d78792 0x16c02a42dd96ae))) (q (q (w 0x8b406780a480ab 0x1e5a067c12f00f6 0x222a030c06100be 0x131c46b42e38a6a) (w 0x182410786ba85eb 0xc0617a85c285f7 0xaa629482d10551 0x1c7c3a081b30e71)) (q (w 0x85a0d9c70f0e8e 0x279410bc0110a52 0x25a41a04303892a 0x218a185c33f0bb6) (w 0xf5437a434f800a 0x23021aac4d70c4a 0x6fc3274357893e 0x24aa0dfc25904b6)))) (q (q (q (w 0x77c2e1435b8462 0x2d4c3f182f51662 0xdc61f38b5c83bf 0xdf635484010d4d) (w 0x96c1df80d10c75 0x20041b180630f1e 0x1d1c16984c70276 0x13c11e882d0576)) (q (w 0x5d423d8117023a 0xfb2027c17d02f2 0x145c2568363077e 0xe060ac877482fb) (w 0x1b0434085290b89 0xeee0058982870b 0x1eb444b887111e1 0x127c01d83850776))) (q (q (w 0x2aaa1c2c0f3076a 0x1f2c2e7825f0926 0xed424f803b070a 0x124444b438581e6) (w 0x279420e86c10777 0xe140a8802d032a 0x127c29486810076 0x1f020cac0f3076a)) (q (w 0x10ac0f181910776 0xec35a802d0212 0x3cc1da849f032a 0x1e242d487f28323) (w 0x5841f180e0832b 0x29ac1b088af00ce 0xa7c4b58ab10136 0x6dc12681730f5a))))) (q (q (q (q (w 0x10c451893b0382 0x65401681910d76 0x4dc07686c70f26 0x1ad435f808b0f12) (w 0x19e16981de8087 0x28fa070c27d175d 0x16ac4db413784fa 0x131c13a81370cae)) (q (w 0x5ce1168b4282c3 0x1a5a0c8c7850d85 0x656361852908b6 0x77e00886670022) (w 0x77a13ac087028d 0x30c13a41df891a 0x440ef87ad04eb 0x21c3c0818a853f))) (q (q (w 0x124414f811b0352 0xafc174854f0a56 0x1eb429489e5020e 0x1254008848d03be) (w 0xce4010819683bf 0x77c008869e8043 0xa7e1048003000a 0xba21b0c00317f5)) (q (w 0x640cb40a18142 0x14ac0d940218042 0x44294849105d2 0x24da0cbc275020e) (w 0x123414f81970352 0x35c0524197890e 0x1ec17283f3025e 0x29600489ad045a)))) (q (q (q (w 0x60414e80f50e09 0xc0b58011034a 0x12341938325032e 0x39c4128add0042) (w 0x4e4243894103ba 0x5cc098807b0402 0x35e1168495032e 0xc7c06780a5078d)) (q (w 0x8406b89ad05ca 0x774073894d0992 0x804412894114f2 0x4e4098848d090e) (w 0x2403d822d02e6 0x12540cb8003000a 0x1ee05982768043 0x1ec20f82470d55))) (q (q (w 0xe544b8407b814e 0x1ec1e383cf0c22 0x29e40ee836101ce 0x14a427e84f914b2) (w 0xc00281df0022 0x121c246819705ba 0x243c0d48ab10042 0xf1a052c491092a)) (q (w 0x13dc18f8a7900f6 0x6a4001830505da 0xec452c846680f7 0xf3c16c807a8167) (w 0x13dc0ee80e709ae 0x2941c780b3060a 0x442948ab1121e 0x65c001800503be)))))) (q (q (q (q (q (w 0x121c248848d092a 0x77c00885b90042 0x1d2a010c003000a 0x8ac1ef407b8886) (w 0xc00480210262 0x4429482a48043 0x14a42ff8021011a 0x8624a89e50022)) (q (w 0x44052c4870d89 0x14845e440218042 0xe2a059c5290a4a 0x207c33540cf988a) (w 0x39e03c857c81af 0xb6c1d0834703fd 0x4c607b8858825f 0x35209cc1530311))) (q (q (w 0x1bfa06ac15702b2 0x14620a9c747090e 0x8b410041578686 0x5ce1e784d682d7) (w 0x10e00887090085 0x1c20c0c4870c09 0x27fc0d641a5890e 0xdcc1eb8a7f0092)) (q (w 0x9d61e8857e8367 0x184213bca7302a5 0xa7629286150ba6 0x229214fc5210c2e) (w 0x1ce2152c6410956 0x1b414f42dd91a6 0xc1c050869105ba 0x444f280f30922)))) (q (q (q (w 0x4c40786fd02a6 0x18cc3f488950352 0x12e43d7815d02a2 0x8e427884ef0fbe) (w 0x5bc15b811d0b8e 0x251c1b689910506 0x4cc0af879102ea 0x1bf216eca810022)) (q (w 0x164438f42ed8f5e 0x592182c29d072a 0xbc4304868b0b2a 0xf0417383050616) (w 0x29c17680e50186 0x1ebc319815305ba 0xf3c3ef864f0972 0x171c11c8791128e))) (q (q (w 0x5bc15b811d02ea 0x59614180110266 0x1e440b784c71549 0x231a0b7c2830022) (w 0x4415c82bb0452 0x2a92114c11d0506 0x444a38b530346 0x1e1a16ec1170506)) (q (w 0xebc1f682d51212 0x95c28a85a3099a 0x8e40bc88190186 0xaec31b81bf0c9e) (w 0x3e432987b30572 0x59408e82830fbe 0xf3c303843e837f 0x2fa40bc82dd119a))))) (q (q (w 0x5940df8a8112aa 0x10bc01241798506 0x394071810d085a 0x10144688a4d017e) (w 0xa9409d84c713c6 0x234408b811d047e 0x5bc12b822902f2 0x441418165037e)) (w 0x4b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,29922832695026112912244742),(3,1026919682631073927),(6,1026919682631073931),(8,1581239),(10,1053922586415644778),(11,12619041175976855396434),(15,68915671629080378624761991),(16,136903090692231),(18,1139528366422450349),(19,8929210537654111821963),(20,126456119214201),(21,69521352181640139468365958),(24,1094478076094898315),(27,16376553667),(28,1121499123834839191),(29,1089990971020664967),(30,1117019163707097216),(31,9187568539678109270162),(33,968376736503873600),(38,11289920815357093109783),(39,626469297219550125782184689778),(42,972878686595522707),(43,954879131560116373),(44,113811198836883),(48,1139547611231117459),(51,1139547611231650008),(56,1094496220117393614),(61,9298239912798270668842),(63,9187559539076192723097),(66,73450656243292862095245459),(71,963870386017198219),(75,1121499123901980838),(76,544999332760969272),(78,1053939631262097546),(79,1540279456911474758),(80,4908922549543367785345734207529010),(82,13893107776),(89,15704531050),(90,133606837543095),(92,68916852234211894783967389),(100,1558296054712647706),(103,69521204589650608743833750),(105,9150639005139001679915),(106,30226429384650854385442859),(107,76171477315281166639186055),(109,16174923905),(110,7932942225992777425031),(111,76171219020335035855536300),(112,1094480824873951386),(115,118210453258393),(125,8412584595705207955609),(127,73148092607368896418242694),(130,106394770402113085169139840),(131,16308986039),(132,873792345753075846),(133,873796743799586950),(134,124804368777350),(135,9150666050926625734784),(136,873791246241448070),(137,873793445264703622),(138,873797843311214726),(141,7505090787060779112545626662371378),(144,1558296054712647754),(145,73148646198845036336513074),(151,9187573049875075080398),(152,118210453282963),(153,9335142475223409205418),(154,73148867591322213893497014),(155,1094480824873951402),(156,747746009309096012116107059239),(157,1139547611231699154),(158,1035923583082487942),(159,1035927981531652230),(162,1585337445699518551),(163,113809789468807),(166,11142968456277848973359),(169,1982578),(170,2170465435547780508135207559380998),(171,9335043406478376927403),(173,1693419988129865753),(176,344407132474578344959339436282059079123114),(177,1540279456911376406),(179,73148646149317538956542123),(180,1053937981860438154),(181,1121496924475826326),(183,76473524077542662173188248),(184,1121499123834757255),(185,14832107608),(189,130304208887976),(190,626471413319534456980045529243),(191,139102919409821),(192,16174481432),(199,139104932995288),(200,11142887368390785589295),(201,1139544310817661106),(202,1053947878403735599),(203,963884132261617799),(205,133606837543093),(208,100615448510550),(209,1080994214576505000),(210,1094507215435022551),(211,1925326),(213,1932092074401251350),(214,8486470650642897944723),(215,136355885326525),(217,534855083633995103041322344586),(218,1035913683048046683),(221,1540279456911474710),(225,193522435842136),(228,1117005970171936825),(229,1089973376620331187),(230,1089971177462849682),(231,1089973376486105234),(233,8486484144393913065499),(234,63140926257734053179022700758793134146),(237,7158178974346951868550),(239,7896138809285666750528),(241,968376736504135827),(242,1053963273782313099),(251,76473192009125538680750227),(252,133605830647955),(253,76473745663680669208248497),(254,8929206034605582499975),(255,8486475169637500305608),(257,113813011087499),(266,120410416005259),(267,1950159254032228399),(268,576519582752784426),(269,9150422813657874776121),(270,8389140509),(271,1035949424760234190),(273,118761685672083),(274,50583440990268),(275,9335137971623983227054),(279,8412584594056007590023),(281,576491542320398358),(292,576527280542253112),(296,8389328925),(298,9150449853955188408377),(305,120410617757883),(306,21475369020),(311,1012665177679282903948303024157),(312,76473745650164369345388712),(314,1747451637243011138),(315,1017933926738837618),(317,2515266397298923014271456770277404),(327,1135020366264541245),(329,41875570507365394138988525701561680024),(331,1612345298226266150),(333,1139531664957333621),(334,1139516818798419992),(335,106113073684504),(336,9334921798841533825192),(337,614091105974039015924878868636),(339,1135020366265057368),(340,96723216235200369813626940),(341,1094498968694907027),(342,21475369016),(343,74960559017599351705911430),(350,100617193595030),(351,3539072),(356,3440768),(360,1117024661869609017),(361,1139547611231649965),(363,8929210537655118545042),(368,8966153571994233585811),(369,12802558334100885135386),(372,3408000),(375,8486470663288824971407),(376,3506304),(377,1040450275608486038),(378,1139547611231617193),(380,569517103203583678677785886855),(381,8043645190834743615543),(382,118210050629785),(383,1080981570595250265),(384,76473745663674070930456748),(385,1950172450387050561),(392,93696215596106098189680687),(397,133605160050835),(398,8634062630277010899082),(399,1053962173263995018),(400,599233709255209296722970951818),(405,3947873480190435123238),(406,16644685953),(407,113810192146567),(408,7933050325029493072014),(409,66196621656182437750923407),(410,193522637176920),(416,576524531696025650),(420,626472924476876542457144828104),(423,8966153565948462940307),(425,981902380739747986),(426,981897978934460504),(427,9298280541962477576307),(428,1089990970954113170),(429,1121502422638174368),(430,921139219441970303187357696050),(437,3506368),(440,1139544310683238557),(442,1058466323049865370),(443,3473536),(444,4722780864068108902429),(445,11621863147636018077725),(446,8634112156672665083962),(448,11142315362309506523183),(452,1121529913448865973),(456,1837523629521952834),(459,103367622207080622914215958),(460,133603750527158),(463,36271464338121268625162264),(465,131953945960582),(467,1116998272919207993),(469,136355549724761),(475,4362526745),(476,563016481593065532),(482,136353267843254),(491,118761685377159),(492,601709588411321238805166506118),(493,9298275991629310173273),(500,4722884455657577725994),(501,70371898638374),(503,846779546229489707),(504,133605831188693),(506,68727262109756),(507,106394770402106484743733335),(510,70375656841263),(513,9335174031210683621558),(514,15705358563),(515,4722776358819750961181),(520,124806650757288),(525,1117012564556611674),(526,576517380843626538),(530,15705383139),(531,1080969474154668091),(532,113262584053912),(533,968376736571383955),(536,576493741612023834),(537,968380584526274698),(540,106665581437085),(541,108816532174561988472799270),(548,1121528812863414441),(549,8855486620552029077654),(551,563008781655957551),(554,120960977592459),(557,70375925309487),(558,12987624833859011477596),(559,9335174031210683580598),(565,8670992143371883397274),(570,4722884429816101527578),(571,131953140646038),(575,1080994218401956012),(576,118207634554904),(592,1121528811319795872),(596,102266997989527),(601,9187577558973267247304),(606,1121515067424448672),(609,1139544311555875029),(610,139102986346675),(613,130873119749151757873496086),(615,614076596982460083579682824349),(619,8590688344),(620,100615851294873),(622,1135043461982617780),(624,8120705079),(626,8389361752),(627,981890282352779328),(629,136355549544630),(642,66196141802131443239542806),(645,1080990366620311591),(646,1089987120515678387),(653,76472970648196653763477643),(654,1121528812863496361),(655,1121529364297031849),(657,120960977551547),(660,1572993),(661,3416435),(662,15089887040847405711394),(663,8634058074443668545626),(664,3449143),(665,134706416558269),(667,3547451),(668,128107534688406),(670,1360145915297783846),(671,14499591230488700059682),(672,14794739135668052885538),(675,626472924439766858985140256938),(678,1837523629521780761),(679,3547439),(680,3350835),(682,916146356987535491015058538524),(683,2029367053930761338902),(686,3547447),(687,8590467128),(688,3383611),(689,1116991675178483841),(690,129205167079563),(691,100615448510488),(692,3416379),(694,1360219044296712239),(695,80273610948709),(697,873801694353555613),(698,837768498281513018),(699,58639839069354975732777094),(701,3547457),(702,106113208098966),(704,3187015),(705,247614909666593215470085931042),(706,1035908187906162790),(708,916148777717380262761917431858),(709,9187564044322335940742),(711,3383639),(713,131951798411357),(714,3514711),(716,576511335945879578),(717,3416411),(718,3514715),(719,131951194357894),(721,121510666248348),(723,3514721),(726,9335079424828693086347),(727,3449191),(729,463924642386993199),(733,133055739748507),(734,9335174029561348718773),(736,8080619773467974385802),(739,9335169527061367193780),(740,3449203),(745,139104932995265),(747,16174809152),(748,5132066197314093011453614564507799),(749,4722884447410435317786),(750,1116995522328051832),(751,1116972981198831736),(752,9334921798841869369497),(755,113809789468811),(757,118208037339289),(758,102814606057614),(759,20268302378),(760,8929070911222122463402),(761,616567892931419408538531381442),(762,91282533493061179851931695),(764,684627416971264024),(769,1139540460647653546),(771,136353804386393),(773,9003105611335123452051),(775,7302553858654304744000000899833896),(777,4722911482202137485337),(785,8389353560),(787,138553096110173),(793,14362787926),(795,103366643679371),(797,9335151499467107565724),(799,837749804301860922),(801,8634062628076712738963),(802,136355885244595),(803,11585118278274758623261),(804,113259496685702),(806,5132029044302060292531397067882630),(807,8412584595705812050080),(808,981864992377716826),(809,1139536063003844765),(810,9003105606939157643476),(812,11806492703664504242205),(814,139100771664029),(817,138554572800156),(818,1135006073687965820),(821,118761685926023),(822,1080967826498789544),(825,1094495120403849351),(830,9150639005139001606187),(838,106114684625049),(841,9150620988537844391975),(847,12885434424),(850,8043483057952845250653),(854,8412584595705744941216),(862,139100771729565),(874,76473561097148644541825180),(876,11437274089914821189654),(877,7933045809333962743950),(884,8080367529002049134614),(888,1134987379708313724),(900,864793943195304000),(919,1139543211641364653),(937,1094495120471548102),(939,2941231),(942,136355549216857),(943,3449209),(949,3481959),(951,1139547609419407541),(954,1360143716006092842),(956,131956026343517),(962,166033436925999),(963,8965991420966902775942),(964,118209782169742),(966,1558295504352665629),(967,837771247731761298),(968,139104596893867),(970,1121523864993988761),(971,1139547611231568050),(972,87971266240659),(973,118210453250190),(977,963850593868234838),(978,2892097),(979,1085473625417785504),(981,102816753819818),(983,1139543762806513837),(984,1080910093547307048),(988,995415378779332754),(989,3481903),(995,3383607),(996,968374534997622918),(997,113811198787734),(999,3449175),(1000,819735405792378934),(1003,9335079443522806939842),(1004,1117010367546597430),(1005,3416445),(1007,16980418748),(1008,102815075868819),(1009,1139547611231617208),(1010,869297544769192109),(1012,1139516821147631770),(1020,102814740168794),(1021,14430003350),(1023,16644972664),(1024,1139547611231699122),(1025,1974499),(1026,1139547611231748312),(1028,136351656714294),(1029,1914088669464354854),(1030,139104597278893),(1031,103366643605651),(1032,1139543209829310624),(1038,136354877939814),(1040,16644964481),(1048,9298280542513239957673),(1049,11437499272096421175334),(1054,120409074057386),(1055,8486484158686758821927),(1058,2066283061725920313382),(1061,133605831123122),(1063,1523770),(1064,576496490458243114),(1072,120960977617083),(1076,1035926881885814886),(1077,10335928343),(1081,8486326530506415587462),(1083,1116999922856960055),(1084,76472970792326687528386754),(1086,9150688575523980214422),(1089,131955757875289),(1091,139100838338653),(1092,990912328639144083),(1093,11585073225236054728730),(1099,7600842269375960531078),(1100,62266837853094002950226054),(1103,14698438810),(1104,113809252540462),(1105,8633918497494601515146),(1106,1139544860908855483),(1107,1026919682631098536),(1108,120410952851598),(1110,8412710711340798935190),(1111,1116998273120706712),(1112,1094495120404332698),(1116,118211594494102),(1118,120410617782426),(1119,73147133372170714242826386),(1122,9335151511563212128460),(1123,74960522106096258303393944),(1125,136905573728361),(1126,1139547611231781052),(1128,869297544030929050),(1131,136905573990569),(1137,68725584314442),(1138,8634067138824709456076),(1140,120409141239986),(1141,9335169527061702738093),(1148,139101174431901),(1152,119861331779735),(1157,8966144560948835467414),(1164,8412701696994047139994),(1171,9335174029561080512725),(1172,1121530461929537689),(1174,106115422896285),(1176,1040450275608510671),(1177,10738647179),(1178,9335151511563211866284),(1182,1892558),(1183,1121502421899878560),(1187,1139540462862344379),(1188,1139531665762771132),(1192,1139531114798727325),(1193,1540278906819895321),(1194,1139516821147680944),(1195,270248416591077418),(1198,1085473625619144864),(1199,626472924218563573681246240962),(1201,1121528814205739184),(1203,1896078671618916402),(1207,8929206035155875692742),(1213,1139516821147566234),(1217,8929066404872709161106),(1223,1053958323832209555),(1225,70729097265498520244568235),(1233,1139544862318362829),(1237,9187505488733838868674),(1238,9187505488733100589209),(1239,1121502421899804825),(1241,1121523865061171353),(1243,9335174003719671251113),(1244,1139547609687875765),(1245,8929070911221921120426),(1255,626472924476817990714052501698),(1256,120409141239978),(1259,175926223011896),(1260,1139544862318100653),(1261,869297544769175725),(1266,1425454),(1269,1139516821147631786),(1273,1121529913046393045),(1274,851282596369686674),(1275,106115489988765),(1278,1089990971155439762),(1280,1040449725315375251),(1281,626472622208523650349258932396),(1282,12618090910408166268950),(1284,100616052621459),(1288,8389140539),(1290,9335151511563211866289),(1292,1135041812513890484),(1294,131953543487662),(1297,118207835914375),(1301,481918149437308975),(1304,102816485294234),(1306,16913465473),(1308,133605831155925),(1310,981904030141407378),(1312,842273196279382070),(1313,1094478076094660755),(1315,1121529913046163637),(1317,16174727222),(1318,103366643761299),(1322,76472970792326687394119834),(1323,20268245039),(1325,1103514961828012178),(1329,6899906535768877908119),(1331,873796744135131270),(1332,8966135548799832473746),(1334,117661569843289),(1338,1094498968963571893),(1339,73450582456316567458594962),(1344,175),(1345,981902926401323098),(1355,84122774093878),(1358,9298276039463032750258),(1361,108203104088588605979025455),(1363,1974318),(1368,101167351849095),(1370,1966126),(1382,8633923006042299809964),(1386,1139543211641249949),(1395,1099011914909573335),(1399,76473708765672976156090523),(1409,9298280542513306992820),(1411,75264635322574957832405161),(1413,1067448780742549642),(1415,1094495120404078731),(1420,113261778665640),(1421,1035941176207073319),(1422,1094502817254269129),(1425,32342565974218931517669423),(1426,1139547611231748280),(1427,3800281511003225972778),(1429,1139544861982597307),(1442,6863017558368784269427),(1443,1121530463808970936),(1444,3383424),(1446,1121529912375124149),(1447,8590467132),(1448,70373106745400),(1449,1139547611231649980),(1453,950361788171845811),(1459,139104060121269),(1464,1135026965750415424),(1466,66497856833793073716871316),(1467,76169411027718040785748122),(1469,113813010628679),(1470,1441222253865263145),(1478,75264192524147749270519960),(1479,1139547609419391129),(1480,76473745663672971553325268),(1481,626470506071704371203474423965),(1483,1135039057962213437),(1498,131953476337832),(1502,106115490054297),(1504,1026919682966642856),(1511,9335169500120178032760),(1512,9335151511563211907253),(1513,73450656238788712510881960),(1516,16913121409),(1517,16913399937),(1519,1080992565912002603),(1524,1139543209829400749),(1534,1117012018358452376),(1539,16107823206),(1549,1966315),(1550,235),(1553,9298212957725321977899),(1556,1966311),(1560,9150553451042148909206),(1566,7969822201691778523286),(1567,231)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577735 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x100c22f846302c1 0x4426388cd126a 0x174c01282830fbe 0x75c0d1895482c3) (w 0x14c03241658232 0x8c40f3405386de 0x52c1b384fe80cb 0xa8431d89b70292)) (q (w 0x964474805300ca 0x14e14187df0ca6 0x119427f82630da9 0x14344db81490296) (w 0x194c00882a11376 0xa0c49a8b2b0fbe 0x2cac02981650ba6 0xdd444c40538ba6))) (q (q (w 0x1942d18b8c80cb 0x14009800b02d2 0xdb452d850d04a6 0x123417c810882cb) (w 0xfb42d1848b05aa 0x159405d80e501c6 0x59412c8acd11d2 0x26dc0a4814b0286)) (q (w 0xdb415089bb0c9e 0x44329805309a6 0x9454082830fbe 0x1184566405382c2) (w 0x26ec4a38a81004a 0x58400880531372 0x2c58541438506 0x26e44dd814314b6)))) (q (q (q (w 0x58402988a5128e 0x9454082830022 0x50e50e895480a7 0x2d9c3d584611269) (w 0x231c113816183c2 0x2a0414180110572 0x5820b2c053004a 0x2a040a180250506)) (q (w 0x39402083d88287 0xb541928339008a 0x251c2468a0308fe 0x5cc0128a810506) (w 0x14c0a188210c0e 0x1de419a404582ca 0xb9c0b1858f0b42 0x14c4108607008a))) (q (q (w 0x1f7c32980110c66 0xc5c0b440458506 0x30c4e88505062a 0x181c0128283008a) (w 0x18cc0298a811042 0x18c1ba40458022 0x8540a381690216 0x30c47489d1113e)) (q (w 0x1844036869081cb 0x4431980450287 0xf5426b40458dfa 0x1814072860902c3) (w 0x181c01285f7053a 0x194c0358a8100a6 0x1a2a0b1c2830fbe 0x9434380e502c2))))) (q (q (q (q (w 0xa0c3ef86530c3a 0x1b44048a810022 0x18cc029860702c6 0x1ffa072c01100d6) (w 0xf3c14d41618426 0xcb4380833509d2 0x1f1c2d385d5090e 0x4b40b081f10ab6)) (q (w 0x14c303804513ca 0x1be2029c0e51502 0x11402980e5890e 0x11452580450302) (w 0x11602284850022 0xa8456682530c05 0xa0c0cf84830932 0x1142f08bbc80a7))) (q (q (w 0x2f7a012c283004a 0x1164f280d30ba6 0x14a402285211845 0x148433240458306) (w 0x174c250835b01a7 0xa820b0c52912ba 0xae415d87ab0292 0x25740b08a350506)) (q (w 0x7ec4dd41498a52 0x208414185bd0576 0x44022814917b6 0x20120a4c1510a52) (w 0x3444d5817d084a 0x23345a980370652 0x16f43ef89bb098e 0x2084141802512f6)))) (q (q (q (w 0x346294801117b6 0x58e022814902a2 0x1cfa0b2c4010875 0x9f406941738a42) (w 0x58c0ce805282f3 0x54451a897b0306 0x30c2029c529008a 0x1c426188a50c8a)) (q (w 0x25542f884871006 0x25ec4e880e300a6 0x3e4141802513d6 0x5240a88011146a) (w 0x116294804502c6 0x53a029c2ef01e5 0x12ac0298089027e 0x34c158844709ee))) (q (q (w 0x174c00888d104b6 0x14a42438137090a 0x174c2438bd880a7 0x116022852902c6) (w 0x14a451888d101a5 0x13dc1b48292826f 0x4dc15884470a3a 0x14a42e9825b11a2)) (q (w 0x14a413f8178826f 0x52614f8528827f 0x53e3ba87571545 0x14a400885210d29) (w 0x53e465814e82c7 0x53c0a9849b0711 0x7745a3817302c6 0x67c51a80d30462)))))) (q (q (q (q (q (w 0x522069c529033a 0x14c40f680f90126 0x174c40481870a96 0x24e29482b90022) (w 0x53e09684851039 0x174c40481a90126 0x4402280b301a6 0x174c2b181d70a52)) (q (w 0x67402280b301a6 0x155a049c529033e 0x174c4048093029e 0x11400880b301a6) (w 0x2f6c049c5290352 0x53e50e81ca81a7 0x26ec52d800b0139 0x14a40088a150b7a))) (q (q (w 0x20840fd814f03f6 0x24c0c185290022 0x1d4c0d2409381a6 0x1214593881c813b) (w 0x174c29480111012 0xadc10481a9008a 0xe1a069c0930a52 0x7bc03686331356)) (q (w 0xffc22b85bf0aba 0x12a43c780630276 0xca4237817b01a2 0x2d4c46687df006e) (w 0x75c10481a9098e 0x8dc00886910166 0x14a441082390292 0x1e44278838681a3)))) (q (q (q (w 0x942a382a1101e 0x3440e581cd0a1a 0x440698821046e 0xadc0eb82bb008a) (w 0x5ca068c0930a52 0x58c422812d090a 0x14a415b820917b6 0x34404981a9008a)) (q (w 0x34629286ae8127 0x1042069c5210d61 0x131c09d8405160e 0xa544fa81cb00c6) (w 0x444108bdb0506 0x20720a7c1d90a52 0x202406884851646 0x6a400882830ba6))) (q (q (w 0x34a068c52904c2 0x34e13081a90656 0x1a3428f8053026d 0x93c09f8161033e) (w 0x5cc09680d3049a 0x34451a8163090a 0x14a404980b3029e 0x12dc0a940538306)) (q (w 0x2fa426788108127 0x174c008811d022e 0x3461418acc8167 0x18ea069c48701b5) (w 0x64c26387970696 0x20cc0a181530c66 0x44348882103e2 0x30a428540db8a52))))) (q (q (q (q (w 0x6242a5853101b6 0x441048053008a 0x208429482b70472 0x3dc06986ab01a6) (w 0xe1a06dc5290576 0x13c42dd80e381c6 0x5d43c8816f0a32 0x944f587e9159a)) (q (w 0xaec410823901b6 0x14c0c18529056e 0x264c4f540db81a6 0xe3419b86fc826f) (w 0x1ac036886b0c66 0x4fe29480110d22 0x18c4054826b0001 0x4ac10481d111f2))) (q (q (w 0x14c40f981ef024e 0x4406986910a96 0x15a4122824b0a52 0x602281890a92) (w 0x14a42be813f0291 0x144000806b014e 0x92c25184a50676 0x7ec0a986ab0362)) (q (w 0x12e400888210d22 0x14ac2b480d3142a 0x4dc02281890a92 0x14a40c1805301b6) (w 0x2f6a000c0d317b6 0x1094592405181a6 0x6c44ab40a99002 0x2ed411b80a902a6)))) (q (q (q (w 0x11400886910d56 0xa0c13080d300a6 0x40288291052a 0x606988210a52) (w 0x158429d40458906 0x54a028c0cd048e 0x11437e40538f2e 0x2ad4000c001091a)) (q (w 0x2a654e8152808b 0x112066c4af02a5 0x600089e50912 0x34e1308045969e) (w 0x8ca06dc34f02a5 0x135a093c00100d6 0x41ce8613110e 0x4fe1a58152826f))) (q (q (w 0x54a0a4c49f039d 0x12d40a9414f8962 0x58e3c3815282c3 0xcd20b7c49f0399) (w 0x131c0a941738002 0x5e624f835882eb 0x54a0bdc35102a5 0x4284417d8956)) (q (w 0x61e00085068303 0x54a0c9c4c902a5 0x7140a9419f838e 0x69645881528347) (w 0x8ca0dfc00109ad 0x127c4b741c58002 0x72e2618152838f 0x9220e6c0011691))))))) (q (q (q (q (q (q (w 0x415f41cf8002 0x75e00082c883a3 0xbc20f0c00105d1 0x41bb41e78002) (w 0x84e1f8815283f7 0x54a113c84b02a5 0x40ea422993e6 0x8ce4e7815283ab)) (q (w 0x54a11fc34902a5 0x28e40a942478caa 0x92e00088508493 0x54a126ca7702a5) (w 0x291c0a9425394ea 0xa4624f88be84d7 0xde2149c49f0a65 0x290c0a9429b8002))) (q (q (w 0xa7e4008152853b 0x23aa150cae702a5 0x23340a942a5893e 0xaee24f85c68563) (w 0x20c215fc49f15dd 0x29a40a942c9893e 0xb76587815285ab 0x54a174c90b02a5)) (q (w 0x127c50c42ed8c16 0xbc658e815285df 0x54a17ccb5302a5 0x41f443058fc6) (w 0xc2e00083ea860f 0x10c2193c00107f9 0x45be43298002 0xcb600083f68657)))) (q (q (q (w 0x26ea19ac00108b9 0x423a4337893e 0xd1e24f887c8687 0x1eba1a4c001080d) (w 0x4082434b893e 0x9e24f8026820b 0x54a1a7c0010abd 0x408742e185c2)) (q (w 0xd460008504821f 0x7f201dc49f0075 0x401e41fd893e 0x2160428152807b) (w 0x54a07fc49f01fd 0x1c40a941f983f2 0xd66000841c80e3 0x1662018c03102a5))) (q (q (w 0xe640a943618002 0xc6e18d815286d3 0x147a1b6c3d902a5 0x42ed436f893e) (w 0x59e24f816686ef 0x54a190c49f0641 0x127c2f8437997a6 0xe2600085f4870b)) (q (w 0x54a1cccb9102a5 0xdc0a9413b8276 0xe764028152806f 0x54a1d7c5d902a5) (w 0x127c52d43b1969a 0xefe00086588777 0x54a10cc0010431 0x40a2419b8336))))) (q (q (q (q (w 0xf0600086e8828b 0x54a09ac49f0269 0x2d40a94107820e 0x46e24f811a816b) (w 0xfa1e8c49f1605 0x127c2c4403f893e 0x48e24f812287b3 0x27f21eec49f1305)) (q (w 0x415343df893e 0xd060008340854f 0xb5a099c49f0265 0xb4c0a942d7893e) (w 0x186030815285a7 0x54a1aac00106a9 0x45a843018602 0xbd617a815287cf))) (q (q (w 0x54a155c2ab02a5 0x3840a9437186e2 0x127c00080a081c3 0x19e03381528143) (w 0x54a06bc0d702a5 0x19cc0a9412f825e 0x6000845a87d3 0x1aaa04ec09d02a5)) (q (w 0x7d402a4153884e 0xf9a02ac76f0292 0x4fc18e4149841e 0xfae3e487d083eb) (w 0x18d21bdc37b0c8d 0x46413843ed8f1a 0x1a9c551867e84e3 0x6c409143f18d52)))) (q (q (q (w 0x54410c41238d02 0xfe616c8bfc87ef 0x28141fec7cf03ad 0x994195826e8807) (w 0x198431a86c90722 0x15c41c986ed0e62 0x6fa137c1cd037e 0x18cc3ff83918726)) (q (w 0x2742203c3cf03d2 0x12740d782d51782 0xbc4150827700b6 0x200c203813f115a) (w 0x45c08e81e90fae 0x6be1f0847b023e 0xb3c0f482630499 0x6bc1658013059a))) (q (q (w 0x58414589f485e3 0x4c16682cf13b2 0x9443b809882c3 0x18cc0b084b906d2) (w 0xf3c0d786ef05e2 0x7e41e3409983d2 0x84435b416185aa 0x7a43198393039e)) (q (w 0x1a4c29e86ae835f 0x7442a781e90e86 0x4fc24489e5035e 0x121c241880302c2) (w 0x1cbc40684b9052a 0x11ec04c851903d2 0x258c4af4099890a 0xac41f0803702ee)))))) (q (q (q (q (q (w 0x47c04c82d302ea 0xe3c0b9409988f6 0x7342d083cf031e 0xf2c053834282c3) (w 0x63e16682cb0d36 0x1294053833b14a9 0x27941f881b10686 0x7a421b84450912)) (q (w 0x17242d784b9023e 0x1214241818f03ae 0x11ec28c8261101a 0x127404c81610e5e) (w 0x11ec0b0851902ee 0x1a5c12a83e682ef 0x1b0c1888736831f 0x6c41228a2b0cfa))) (q (q (w 0x7442ae8537031e 0x7a4244848313ca 0xa9414582610696 0x266242809902ee) (w 0x5de08e828b0575 0xa920b0c16115a9 0x2720c7c1610532 0xe3c319807105d6)) (q (w 0x1ad45c981bf028a 0x7342d08371023e 0x11ec0c78519079e 0x13840f480990532) (w 0x82c1c0827a813b 0x153c13282ad0656 0x1d0c39e81d10af6 0x27439886610d92)))) (q (q (q (w 0x5b4280848913ca 0x120c24281610196 0xa8c28c409d8166 0x6742e9847b022e) (w 0x2ce04e8099052a 0xd72065c3ed0e45 0x14b42e885b70c1e 0x45e105820d0a82)) (q (w 0x1404351863d069e 0x75c2e485af02da 0x45c0f58296823f 0x12e425181030d3e) (w 0x140408f828b0a2a 0x17242d7847b02da 0xc2a081c0b303ae 0x4b4099811f82a2))) (q (q (w 0x40c1be848913ca 0x175c24184df03d2 0xf9c34b41038166 0xa940bb825504c2) (w 0x40c072413388f6 0x39605981e90266 0x18b436082670685 0x14bc08b410383a6)) (q (w 0x2ac08087170906 0xefc44582450422 0x6c40b6850104ce 0x16bc0e885370af6) (w 0x39408181d70b92 0x40604c809d0166 0x120c28a84b90245 0x1aec055834304c2))))) (q (q (q (q (w 0x2cc23d81e90202 0x18ba080c0e50132 0x120c2aa41238802 0x4ce23d85150972) (w 0x120c1088123022d 0x18a4099826107ce 0x40c08086190c42 0x6c40eb85af0b92)) (q (w 0x2740b6850101ca 0x39624280990166 0x40605980450bad 0x121c038826f0c65) (w 0x98428c82b1079e 0x27405980e50202 0x7a40b6847b0132 0x2ac13380508133))) (q (q (w 0x4ac0aa40518362 0x7e402d82e8813b 0x5a02dc24d04ee 0x17240eb4017867e) (w 0x1aac1a486308157 0x54c171878c8167 0x39635586310d22 0x2792080c33f12a5)) (q (w 0x8444eb41038926 0x1a2c17d81f0822f 0x1a5436c86168247 0x4ce3ed81e08257) (w 0x45e08b87a50289 0x1bda0a2c49513c9 0x2340fe4155890e 0x5560aa872c811b)))) (q (q (q (w 0x17e40d0839506a1 0x1ac1ac8a970fa2 0x58645080410032 0x5640b0849110d1) (w 0x97c2ba848d002a 0x42408981150222 0x6402088a114ce 0x5861de805d059a)) (q (w 0x5ba0bbc1ab03cd 0xf744518169023a 0x7cc1c98692831f 0x16542ae81bb0fb2) (w 0x89c0f381d10352 0x123425989e5080a 0xb6c31984950922 0x75c0d88966833b))) (q (q (w 0x542c2863f0802 0x12ca0d5c7d10343 0xd9425941af82ea 0x174480835305b6) (w 0xf3c44181be8363 0x124408781b108aa 0x167c045808700ee 0x6c6243808700ba)) (q (w 0x73e19d806b02ed 0x74e044805d0b3d 0x174166803f075d 0x4ac36541f982aa) (w 0x8241d388e303f2 0xcec03581f10246 0x7e434a41238a16 0xd3c4718209074e)))))))) (q (q (q (q (q (q (q (w 0xcec09186810d16 0x10140a281d70a62 0xc5c18c84910362 0x48e243830903a6) (w 0x18cc1e083950c21 0xc7c1e1848700d6 0x23e0d88123011e 0x4ae16f830d06a5)) (q (w 0x48c095848d011d 0x220c0dd408f80ba 0x18cc24381e70b2a 0x48e0d8833b00d6) (w 0x12543e888a30341 0xc5c1e184910866 0x17419d82cd027e 0x2f3a0d0c0890362))) (q (q (w 0x1d7c28c806702b6 0x12e447181d70de2 0x2a0c0668323064a 0x1f44088810d063e) (w 0xcec16684330902 0x22418481b100ba 0x1aba0e9c1a106fe 0x56c30840cb8196)) (q (w 0x48438f40cb8196 0x12e406580670c4e 0x167420280cd04be 0x32e0eb875f03ce) (w 0x20fc09681b50241 0x167406581a903e6 0x1a440eb853103ce 0x168c248849513ca)))) (q (q (q (w 0xd407782e501ee 0x74c0208033061e 0xcec166806b090e 0xe0c0e383090362) (w 0x23c09181a106fe 0x48420d40cb82aa 0x121c46284b30c4e 0x3dc24881e70b3a)) (q (w 0xc7c020803301de 0xb6c16f836506c6 0xc2419d81a10196 0x1234091837f011e) (w 0x44408a8378811f 0xc5418c81790226 0x1e403a805d059a 0x1c8a065c155011e))) (q (q (w 0xe4c1fd812109f2 0xdac2ca859d0376 0x3e404a86330612 0x6c419d806b01de) (w 0x1041a983651202 0x1e4095831f0066 0xce065805d011e 0x279441e87850c7d)) (q (w 0x7442a78109092a 0x32c1668a67002a 0x17403a8033062e 0xce1988015811e) (w 0xcc3198b7b02ed 0x540d8833b00d6 0xce00a83c902c2 0xcc07480150671))))) (q (q (q (q (w 0xe0c0bb86328067 0xcec035803305ce 0xb9c0e740338362 0x23e0d883830c66) (w 0x25602e84870b3d 0xc0411e804f1655 0x5d418282f504d6 0x23c101404f82aa)) (q (w 0xd940ce40cb802a 0x254044848706a6 0x17419d806b0196 0x25601989010362) (w 0x3a4020818f0355 0xcec248848d0672 0x5404784950362 0xcc04a81790112))) (q (q (w 0x3ec12d401580ba 0x1e52019c1550502 0x8d43d34041888e 0x2560aa82e4811f) (w 0x32065c1550fad 0x554003400d82aa 0x3a60aa89aa800f 0x8fa07dc1550465)) (q (w 0x5544d6411182aa 0x4560aa88788227 0x7a090c15514a9 0x554174401f82aa) (w 0x4ae0aa88a68247 0x146a0adc1551231 0x554042416182aa 0x5de0aa8378810b)))) (q (q (q (w 0x16b205cc1550171 0x554327417982aa 0x6760aa8bc0831f 0x1ab20d0c155045d) (w 0x55402d41ab82aa 0x88400f809680b7 0x56410c401f823a 0x1a6416382c313ca)) (q (w 0x24c400a82f282ab 0x6c61a786b282b3 0x1b7424485b30cd1 0x1b9416382c1090a) (w 0x2ae05584a6836b 0xb1416083fd013d 0x6ee24486e4813f 0x5520e3c48d0d99))) (q (q (w 0x6ec0da8683016a 0x3a205ac1c70dc2 0x5560ba80671346 0x2aa05ac0b50dc9) (w 0x6a405a82c5058e 0x180403b816b0157 0x27c1c983950dda 0x6c204fc1b50d06)) (q (w 0x8240da86830022 0x1b4404580ab0402 0x27e0da8683013e 0x552055c3f311c9) (w 0x5c400340b580e2 0x6c60618a2282ab 0x92a0dac4c502dd 0x51a0ddc15104c2)))))) (q (q (q (q (q (w 0xd9c61841c78112 0x188c3a541cf870e 0x1444b41d39106 0x15c415441f98016) (w 0x7241a74203839a 0x1a4427087488393 0x7e00f8154841b 0xa74526840107ed)) (q (w 0x50c441835082ab 0xc9c39c421186e6 0x6a428581ec844f 0x9fc247825713ca) (w 0x167a0afc15f0d22 0xf9a062c0c5018e 0x48a117c6c502a6 0xf02119c0bd0106))) (q (q (w 0x1c3c05e81431106 0x6a403d42358466 0x8641ff80930276 0x1f2c3a089e517be) (w 0x1b1437e86ab06ea 0xf34184806f0afa 0x1ee0bd80bd046a 0x4ce25c8133030d)) (q (w 0x2f41e383cf0721 0x8cc3a4870f02f6 0x9a4099407b80f6 0x440d186c5029e) (w 0x4ce355874b02f6 0x14c0a7c3ab037d 0x2141e383cf0266 0x5ec03d81a3017a)))) (q (q (q (w 0x58c235809280f7 0xf3403d8013000a 0x21600580bd02f6 0x24c20284931145) (w 0x4c0028163010a 0x2c05e817b00f6 0x2c05e85c080f7 0x4c002889900c6)) (q (w 0x512042c0bd0016 0x1d0439c830717be 0xf34184807b06ea 0x21424880bd00c6) (w 0x142c2da8164810b 0x12fc164853f0e72 0x6040c3874908e2 0x50419b82610772))) (q (q (w 0x1cac32d8bb502d2 0x1d2c4f281cd0bc6 0x24e0fd876b0e82 0x24c13f8155180d) (w 0xdd43a0807b0016 0x4d459587cb017a 0x14005801314ce 0x70444483cf117a)) (q (w 0x2140de83cd0612 0x1ec03180bd06ea 0x4ce05e87ca8127 0x4c002800b14ce) (w 0x62c105809c826b 0x1cac1a7832b0312 0x1eec0e685710d8a 0x4d44f2809f03f6))))) (q (q (q (q (w 0x12c1ba87410126 0x18c04281c10d22 0x1eec2f7404b817a 0x4c032408583f6) (w 0x18c005831d000a 0x12c18e848f017a 0x12e05e80630016 0x19602e87cb131d)) (q (w 0x4ca049c0010e81 0x34c474409d80ba 0x15f4108406380c6 0xc5403186c50022) (w 0x1c3c02e80bd00ca 0x24c4f2405d869a 0x174355809d091a 0x18e40581fa80bb))) (q (q (w 0xdd44f28bdf0109 0x19624a80bd00ba 0x2744149804b1145 0x124439c830702a2) (w 0xc2444487410016 0xdd424a8065079a 0x1bf403d80bd00ba 0x1761db86c48097)) (q (w 0x160a032c06f08ed 0xcac0b9820b04e6 0x15c42d082ad04ca 0x73404f872b0cb6) (w 0x1e6407a86310ef2 0x1bc2be86c50096 0x54a03dc70f0d22 0x3d413280490bda)))) (q (q (q (w 0x276362800b000a 0x15c404e804901d5 0x15f40058005039a 0x89a04ec06500de) (w 0x1a444f2806f05e6 0x5cc2f58778817b 0xb4415685790b4e 0x27405e838f0752)) (q (w 0x1b14025807b00ca 0x54a032c06f0afa 0xe3c04d82250856 0x1ee02587790d8a) (w 0x1ec179807f021d 0xdec3a5407b800a 0x2d1419f86ab00aa 0x6a40d181db0372))) (q (q (w 0x4c002816b045a 0x156025871f0016 0x894130857702a5 0x2c00980050756) (w 0x1fe02587790d8a 0x76c1c7833f0165 0x1fc0b580550346 0x4c002807b0e1e)) (q (w 0x1bc2be871f0016 0x13643bc86311412 0x15637e804b00ca 0xe8c0568011045d) (w 0x17c1008209000a 0x15202fc06f00aa 0x12345ef40658b26 0x1aac13680a70652))))))) (q (q (q (q (q (q (w 0x3540df406f93ca 0x279414d835906c2 0x1ce4395879b008e 0xe3c028831a808f) (w 0x18c402586ab0e3e 0x894362870f0d22 0x1c7c02386c502a6 0x141d186ab014e)) (q (w 0x2b403286310096 0x1a4438780551402 0xcfc072404780be 0x1d2c24a806e80a3) (w 0x45c3a4805100c2 0x29c38f86c502a6 0x18c402580050746 0x19405680470d22))) (q (q (w 0x53a028c05500be 0x1bc3a5837700c2 0xdcc02880f900b2 0xe8c053871f008e) (w 0x2b4318804b000a 0x11e37e806500aa 0xab2028c77902e5 0x8241a74055841e)) (q (w 0x153c2b6814480bf 0xc0c362406183a2 0x74403086910022 0x15430840618922) (w 0x7bc09c81f080ab 0x15742a786910e56 0x74a032c09f03a2 0x2794032820911f2)))) (q (q (q (w 0x15436280f700b2 0x12c38f81cd0ae2 0x1ac04086910106 0x14202cc04700c2) (w 0x11c02c80659106 0x18404181cd0b42 0x7e202cc6fd0096 0x1aac54080830176)) (q (w 0x88c451406180b2 0x4c4028838f091a 0x7342d0806100ba 0x12c02386110016) (w 0x1643558a810176 0x9841f7818c80c3 0x4940e883e70a9e 0x10ac0f180430412))) (q (q (w 0x279403086910382 0x1aac05d80051502 0x1af43bc406180b2 0x1be31181bf0e96) (w 0x1aac025871f0382 0x11c030888300b2 0x100c0b1806e80f7 0x1c3c441807b0286)) (q (w 0x2c009800500c2 0x1aac023804b0e3e 0x174348404780b2 0x17604f81d480b3) (w 0xe7a030c09f0a99 0x27c13a406f813e 0x1de411286c480f7 0x1fe130828d0506))))) (q (q (q (q (w 0x1fc17c83cf037d 0x1fe31183b50e96 0x12f44d7866d0571 0xc9c603409d8472) (w 0x52c5da819913ca 0xfd204fc0110d22 0x27c056c2b704c2 0x13e43a584b90dfa)) (q (w 0xec44d98239060a 0x1d2a04fc07f071e 0xbd411b84b9015a 0x1340f840ad91ae) (w 0x1363d8812903da 0x13413c89f70c61 0x1cac1fa80610aa2 0x15741cd80110d22))) (q (q (w 0x49c29c404d83a2 0x33425984f50352 0x13c3a5804d0972 0x7442ae815f080a) (w 0x4434882430e72 0x220c308820902da 0x276c11c827f00fe 0x2b45da404d9852)) (q (w 0x1fa026c3b1009a 0x3c2026c04d071e 0x8241d183d7024e 0x96c12b82b90352) (w 0x2ed40ce888304fe 0x4434884bd013a 0x220a027c38f0762 0x67412d809f01c6)))) (q (q (q (w 0x2ed43f2817d0566 0x13e41d884fd0296 0x1fc1c7804f056a 0x132c0e8404d809a) (w 0x279400886910a16 0x1ac1d18c291502 0x1860628122809f 0x1343bc875d037d)) (q (w 0x1c7c373843901ce 0x13e1d1804f00c2 0x1c7c026875d00a1 0x79c2d386e70872) (w 0xcbc37e40518186 0x146027805101f2 0x71c1aa406181ce 0x1b9c026875d0872))) (q (q (w 0x184027871f00a2 0x1340448122809b 0x6c2026c04f00a2 0xc5c37e404f87d2) (w 0x13c062859f079a 0x1842025c04b027e 0x114c02e404f80b2 0x6bc3a583d311c6)) (q (w 0x1d0410684df00fe 0x16bc2858423091a 0x7840eb89e50fb6 0xbac0838739092a) (w 0x1c7c362872b02b2 0x1bf4173804d0096 0x1461c3838b0676 0xe3c03f810709d5)))))) (q (q (q (q (q (w 0x134025871f00a2 0x12c03c804e8097 0x12e025808b009a 0xc2026c0110521) (w 0x44157403181fe 0x85400a83cc809f 0xf1a028c3170182 0xaac02d4059827e)) (q (w 0x17610b81d080b7 0x24b414081ab04b5 0xbd422540618162 0x544042407f873a) (w 0x4243678495010b 0x27e1d48b8e813b 0x2a2056c31302b5 0xe32054c10d0216))) (q (q (w 0x252059c38b07be 0x19a05ec7fb1172 0x1cc06d40c18752 0x1d0424386fa80e7) (w 0x34e0638160818b 0x1ea030c0f700c1 0x6fc2ca80170b02 0x100c37a401783ce)) (q (w 0xd3a036c68700da 0x28443a5407b8436 0x1c406040d58d56 0x2b605b80ac8183) (w 0x2de1a283a103fd 0x17ca06dc3a506ad 0x38e09f817501f6 0x24a2072c1c30de9)))) (q (q (q (w 0xe244f240eb8326 0x3fe19386a681f7 0x3ea08bc12d0e71 0x7442a78011092a) (w 0x1bf407dc491091a 0x18a093c4830247 0x2794008869d1636 0x48c06284850912)) (q (w 0x4ea031c0fb024e 0xcd2062c29f16b6 0x1c9207dc2a707b6 0xa9a080c6170202) (w 0x169c07d412394da 0x60c024412783ce 0x4a60c181688093 0x4f2096c183092d))) (q (q (w 0x60c43941318306 0x4d60c1858a8267 0xb8209cc18305d9 0x60c0d6413d8306) (w 0x50e0c1864c8283 0xdb20a7c1831145 0x60c0b341538306 0x5660c181f682ab)) (q (w 0x190a0adc1831599 0x60c067415f8306 0x3460c180d0819f 0x27920b0c1830365) (w 0x60c04241659502 0x59e2228094810b 0x13f20b4c0630d89 0x44e08980eb02ce))))) (q (q (q (q (w 0x3a41ab80b70129 0x5e1c98016812b 0x1d0205bc0ff1569 0xe0439c40e9983a) (w 0x7442a780b701d2 0x65205bc103156a 0x24c05b40e980c6 0x16f2049c6ab183a)) (q (w 0x2de14f80c503b2 0x532062c2d1069d 0x3fe0e88a110a9e 0x24a081c0630321) (w 0x38c05a414d954e 0x5340f48388816b 0x38e60e81d10a9e 0x24e07184850125))) (q (q (w 0x1a5a071c01500fd 0x177a03dc06300f6 0x2042b38651072e 0x1a3a0a6c06b010e) (w 0x514049867f0002 0x3a40a24167891a 0x1dc10b40e9891a 0x7442a7878500f6)) (q (w 0x12340b380e90e82 0x249a03dc487028a 0x1ee403340e98492 0x5ec0294067947a) (w 0x42c06640538346 0x840288053021a 0xe6201bc175006e 0x2d1201bc03701d2)))) (q (q (q (w 0x24c348405394ae 0x7442a78102819b 0x82402940e9828a 0x153c0668271069e) (w 0x3a403d814503a2 0x3a2029c6ab091a 0x1aac246814501fe 0x2dc34a405380a6)) (q (w 0x1a0433f868f089e 0x1ec0a2809300c6 0x2de246840500a6 0x24cc1d480af01f9) (w 0x22c1f5807f0bce 0x24c0318037027a 0xde03d8021028a 0x2dc01b80d502d1))) (q (q (w 0x1244029848d080a 0x14e37e8037890e 0xf241a6802f07d5 0x85a031c0cb0242) (w 0x2a9c029407b8116 0x104067820480ff 0x14a049c22d0752 0x442740538906)) (q (w 0xdc03f80530df6 0xde033813a8003 0x2029c1b70001 0xa1c000406784fa) (w 0x2be142800080ff 0x205bc1630001 0x30c00040c7818e 0x2fe05f80008187))))))))) (q (q (q (q (q (q (q (w 0x2066c24f0001 0x2ec00040b18162 0x33e12d80008177 0x206ac25d0001) (w 0xa3400040e984b2 0x40e12f800081ff 0x2086c2830001 0x67c000412184fe)) (q (w 0x5160ae8000827b 0x20aec28b0001 0x1f8400041638512 0x5a63fc800082cf) (w 0x20b5c7e50001 0x2574000416d91a2 0x5ee520800082e7 0x20c0c9470001))) (q (q (w 0x134000418384d6 0x6264bd8000809b 0x20c6c9d10001 0x255400041918c6e) (w 0x65638480008327 0x20ccc5ed0001 0x27ac000419d92a2 0x4e609c8000833f)) (q (w 0x2013c0270001 0x50c00041418282 0x68e2ee80008287 0x20d5cb770001) (w 0xbf400041ad8ae6 0x1860308000835f 0x20a7c14f0001 0xe14000415382a6)))) (q (q (q (w 0x6ce19b80008363 0x20dbc8610001 0x148c00040b98172 0x37606e80008373) (w 0x20acc1590001 0x1974000417982f2 0x56e0ad8000837b 0x20afc15f0001)) (q (w 0x98c000419b8336 0x41e08380008383 0x20b8c1710001 0xe40004097812e) (w 0x74e1ee80008073 0x20eac6bd0001 0x38400041d98556 0x65e0cb800081c3))) (q (q (w 0x2012c0250001 0xd6c00040438086 0x7be41e800083c7 0x2018c0310001) (w 0x58400040d181a2 0xce019800082c3 0x20edc1db0001 0x298c000401f803e)) (q (w 0x12e025800083ef 0x55a000c0d30001 0x34e07f817f07ca 0x16c12980d70151) (w 0x252408a405b827e 0x2a645c80bd0196 0x16c26e821303c9 0x16e12982a1027e))))) (q (q (q (q (w 0x1922065c3d506ed 0x189206bc0bb017e 0xf02065c6f50196 0x67207fc63314da) (w 0xe5403640d381a6 0x4aa08ac60500db 0x2be05c80af02c6 0x612095c0870c91)) (q (w 0x55e0fd87bb0a16 0x1020bfc2ef09ed 0x7745e840418476 0x33a068c11d01a2) (w 0x214026411d810a 0x1fc2de418582be 0x4c408c83d080ff 0x53a08cc097026a))) (q (q (w 0x4c60b2805103b6 0xae209ac14502a9 0x4240e9406780ce 0x3b400c8048833b) (w 0xbdc059401981de 0x79604281d283bb 0x3a60f781bb01d1 0x1a1c0808a6d01c9)) (q (w 0x39631985a70b2a 0x55a080c2610239 0x4760b281d302a2 0x27604e810b01a9) (w 0x3560238c290239 0x6fc19e83b700dd 0x15bc352836106ee 0x29c0bd8169032a)))) (q (q (q (w 0x30c05d80b1017e 0x55e04481fc823b 0x6ee35d84e706ed 0xc2c05081eb0d21) (w 0x6cc3c881510972 0x1141a7826102b6 0x1fc248816f0376 0x2ec05880a7091a)) (q (w 0x137c08e81570c66 0x1bf406a80c302ca 0x1fe06a80b10cc6 0x179c3e484910281) (w 0x28601081650116 0x1dc01c81d500c9 0x50c0f385e70b4e 0x59424681590262))) (q (q (w 0x1bf403f80a10042 0x356246813080cb 0x1c7c2f382ff0385 0x169c023859f0e96) (w 0x8406a80a103ce 0x11e03f86fd00ca 0x1a943e483770f45 0x30c05880bb02d2)) (q (w 0x8402380a7017e 0x662010c6fd00fe 0x22a2023c00b0092 0x40410140658666) (w 0x1fe362802102ca 0x652050c1c90d89 0x3560d1817b09c2 0x3140dd81570c65)))))) (q (q (q (q (q (w 0x30c05880a101aa 0x1fe010807f014e 0x59402881db01d1 0x43c20c80168143) (w 0x1cac3a4871f0e1e 0x1bf405081d100f6 0x1fc01081650d8a 0x21c0a386fc802f)) (q (w 0x65a00bc07f002e 0x2ec02786fd011a 0x1fc00b80bf0186 0xf8c04a40178042) (w 0x1892010c48501a6 0x7940b2404f843a 0x1fe02480f280f7 0x3fa041c00b0106))) (q (q (w 0x1fc0b2408d80d6 0x20c023808d0016 0xf62005c16500f6 0x45203fc1d70b92) (w 0x11c04186330016 0x5a005c16500f6 0x1403d408d8906 0xcb2005c00b00f7)) (q (w 0x127204ac10509b2 0x18c15e85110a72 0x7a404587890056 0xf04389402b890a) (w 0xe430380298052 0x3cc0f7806b00ee 0x574015802702aa 0x57c0a180310002)))) (q (q (q (w 0x2ac2000c48502ca 0x3b40b080fd0136 0xc043832101e6 0x2c00b80d30002) (w 0x60b2808d02be 0x103c1af84e300dd 0x2441a083e7054e 0xcec06c81a901fa)) (q (w 0xf340dc81ef04c2 0x3b4017802d0062 0x22c3c4804307d6 0xae0af81e906e6) (w 0xe430384850051 0x3cc0f7806b00ee 0xc8416b8027006a 0x2e2013c15f0056))) (q (q (w 0x7c01080af16ea 0xaf406f401f82e2 0xecc12088af0a72 0x3f402b801f07f2) (w 0xd140298ab10136 0x53c07980ed02c2 0xc043831d0642 0x5940af8001004e)) (q (w 0x6046800b002e 0x7e092811f03ed 0x3cc01681bd06a9 0x8ac1c78097003e) (w 0x50c01e81790892 0x7e242816502b2 0x6a400e80b300fd 0xc043814f01e6))))) (q (q (q (q (w 0x5940ac8485003e 0x10c045805c8007 0x40a00fc00b02ca 0xe4095800d028a) (w 0xd3c08d40218102 0x172401081330352 0x824110822b03ae 0xc0b284850232)) (q (w 0x5c005808d0002 0x121401e401f803e 0x7e00b800b003e 0x8604b805f0d6d) (w 0x79c2d380950de5 0x7400d80b30042 0x7c002808701e6 0x2c04680010006))) (q (q (w 0x600b8487002e 0x5940288a67029d 0x1624380168007 0x22405d80c303b9) (w 0x6e24280168017 0x18ea00ec3270c19 0x56c1dd81b5043e 0x26400e814904c2)) (q (w 0x10404f8006803f 0x7b200fc099003e 0x56c09b81a90d26 0xe9c00e83e704c2) (w 0x30f200ec1d10aba 0xe3c0ad81b30362 0x74132835504c2 0x30c0e8857b0162)))) (q (q (q (w 0x26405f81290112 0x1adc06b80bb003e 0x7606180b10d0e 0x1adc00e804f0e05) (w 0x32c319401d8162 0x594046801b003a 0x30c05880a7002e 0x1b6c0e7401d8002)) (q (w 0xec1a382bf0a2e 0x81c02980cd01ba 0xfac06180b30046 0x22c05d81e9017e) (w 0x7c04980fc803f 0x3c4058801702ca 0x2fc1f580c30076 0x5e04580bb03d2))) (q (q (w 0x5c35b828f07cd 0x2fc1f580dd0412 0x7a400080bb0162 0x1bca00bc01b003a) (w 0x2c405380170196 0x600280010186 0x78c06781210019 0x8dc0a5817e800b)) (q (w 0xb4002893f097a 0x62200bc0ef03c6 0x59200dc165010a 0xe3c272401d830a) (w 0x8c401f870303fe 0x189c042816d001a 0x74324801701ee 0x1bf400d80db06de))))))) (q (q (q (q (q (q (w 0x594000893d034e 0x169c03080fa802f 0x6c00b800103ce 0x594041800101ce) (w 0x13409a819c802f 0x1200dc01102ca 0xcb407784a1005a 0x1b430280f90066)) (q (w 0x9400d86fd0c92 0x5c31981cd0b42 0x1600081a70022 0x14023815f01c9) (w 0x69c00b802503ce 0x1ec000801102ca 0x35c002c0010022 0x153c58d818a802f))) (q (q (w 0x594005801103a2 0x2e00b80050002 0x5cc00381a100cd 0x6e07c86fd011e) (w 0x6c1bb806d0c11 0x2c01286330c4e 0x29c06180b1002e 0x160008011000a)) (q (w 0xc0a780650215 0xe0e3816500a2 0x7442a7850b0315 0x59424884870017) (w 0x600280010022 0x3ba002c0f9065d 0xbc055818d01b2 0x1640fa88bd006a)))) (q (q (q (w 0x5e061813f034a 0x30c0c682dd03e9 0x71403580bc8037 0x56c23c81a902fa) (w 0x2640e585190a2e 0x12a00ec00102ca 0x4083401f8002 0x188c38f40218852)) (q (w 0x82011c8830e96 0x121c02a4027814a 0x8401381cd0ae2 0x424381070d22) (w 0x5ac0ad40218042 0x7cc0f881a90412 0x184091402782ca 0xae0108029804a))) (q (q (w 0x4340ba82a10c75 0xc00b402d8452 0x21aa001c0010186 0x514013809d07ae) (w 0x2c6c58c812102da 0x6fc298838f0a3a 0x7640c1801103ae 0xb411480030c4e)) (q (w 0x840968061080a 0x30740b28c3f0002 0xcec06486f4802f 0x35c2cd838f0cd6) (w 0x5c05381e1037e 0xb411480030c4e 0x18460e8c3f080a 0x7a001c0010042))))) (q (q (q (q (w 0xa4001c003090e 0x45c0f940178042 0x53c0a381a900d6 0x14c4061805102a6) (w 0x59460e8c3f03ae 0x8c0008017090e 0xc0128017090e 0x43402d40038042)) (q (w 0x5e00880010036 0x7424c82090325 0x49c00dc10d0302 0x18437e801700e2) (w 0xc61f84050042 0x12a00bc001183a 0x5e0008017090e 0x5418b814702a5))) (q (q (w 0x6dc0dc80c30056 0x181c0df83cf0c4e 0x30740018017004a 0x84000806102ca) (w 0x4525804a8007 0x5600180210022 0x18cc34a839504a1 0x18742fd8015004a)) (q (w 0x8400880610006 0xeb4222839c8007 0xc000813b0222 0xea407180c0802b) (w 0xa7c09d813d006e 0x51a00bc0030002 0x76028815300ea 0x7200fc0f50359)))) (q (q (q (w 0xc00081650186 0x306c202812d002e 0x5e2758c3f02ca 0x9845cb801f0005) (w 0x5e00b86c5008a 0x560008015006d 0x5200ec483002d 0x59405a81750272)) (q (w 0x17c05140158002 0x4bc03980690d6e 0xc03c81af0752 0x30fc20280010306) (w 0xe3c153401f803a 0x6ac45e817d09f2 0xa3c0c340218186 0x3ac31382470972))) (q (q (w 0x8243ed81130042 0xc35b834f03c2 0x7c38180010306 0x5c00e8405002a) (w 0x1145b8401f987e 0x13f416c838f015a 0x3411d84470226 0x6b400c826102c6)) (q (w 0x5400f80b101ea 0x5c00180010306 0x30fc00e840502ca 0x41c00b8487078a) (w 0xb740c440158002 0x540128001018e 0x2a403e80b6802f 0xc09f801704ee)))))) (q (q (q (q (w 0x9400081cb021a 0x6c3434017802a 0x1014096801700e2 0x440b2893d034e) (w 0x5e00a8001004a 0x63c0c880b7033d 0x121c06880f9000a 0x5940868017091a)) (q (w 0x1600a80030002 0x406380e10019 0x2dc0f7400d802a 0x1d40b380010212) (w 0x5407c80c301da 0x122006c00d0006 0x1e6c05f819b000e 0x23c000816501ce))) (q (q (w 0x5400180f902e6 0x40f18176800f 0x169c1964001802a 0x18cc030800503ce) (w 0x3400380010022 0x3e437e808f02e6 0x592000c0150006 0x540088c3f0016)) (q (w 0x24000c001090e 0x1616680008007 0x2003c00f0001 0xb2c00040098026) (w 0x3619386de8017 0x32007c6cf0001 0x3c36983eb0922 0x1c00480030002)))) (q (q (w 0x25c0a682048007 0x41c0ef82ad0412 0x30fc36f83270d0a 0x16541b9818b024a) (w 0x7442a7857b03ce 0x3c00581c10006 0x140048001000e 0x2ca)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h31 h48 h55 h59 h61 h79 h95 h111 h112 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u39 := (R u48 (R u40 (R u8 Z2020 8) 40) 48)
  have u38 := (R u48 (R u40 (R u8 Z2026 8) 40) 48)
  have u56 := (R u48 (R u40 (R u8 Z2031 8) 40) 48)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2577735 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1390 u95 95) u123 123),Z2499,Z3926⟩,⟨(R u79 Z550 79),Z1529,Z2804,Z4035⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1827 98),Z3177,(R Z4112 u39 39)⟩,⟨Z1126,Z2205,Z3633,Z1126⟩⟩,⟨⟨(R u65 Z129 65),Z1424,(R (R Z2616 u55 55) u59 59),Z3946⟩,⟨Z614,Z1551,(R (R Z2933 u59 59) u61 61),Z4055⟩,⟨(R u82 Z914 82),Z1904,(R u63 (R u48 Z3267 48) 63),Z4130⟩,⟨(R Z1229 u72 72),Z2252,Z3758,(R Z1229 u72 72)⟩⟩,⟨⟨(R u79 Z341 79),Z1446,Z2682,Z3988⟩,⟨(R u79 Z659 79),(R u34 (R u1 Z1663 1) 34),Z2989,Z4073⟩,⟨Z970,Z2083,Z3493,(R Z4158 u56 56)⟩,⟨Z1273,Z2311,Z3823,Z1273⟩⟩,⟨⟨(R u65 Z450 65),Z1500,(R u119 Z2730 119),Z4013⟩,⟨Z722,(R u98 Z1740 98),Z3085,Z4093⟩,⟨Z1063,(R u98 Z2145 98),Z3589,Z1063⟩,⟨(R u82 Z1329 82),Z2363,Z3868,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1394,Z2539,Z3930⟩,⟨(R u79 Z556 79),Z1534,(R u127 (R u119 Z2841 119) 127),Z4039⟩,⟨(R u82 (R u65 Z862 65) 82),Z1852,(R Z3201 u61 61),Z4117⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R Z2220 u123 123),Z3642,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z226 65),Z1428,(R u119 Z2626 119),Z3953⟩,⟨Z626,(R (R Z1629 u16 16) u31 31),Z2947,Z4060⟩,⟨Z926,(R u98 Z1948 98),(R u63 (R u48 Z3274 48) 63),Z4144⟩,⟨Z1235,Z2259,Z3763,Z1235⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z1471 u31 31) u61 61),Z2693,(R Z3994 u39 39)⟩,⟨Z669,(R u98 (R u65 Z1689 65) 98),Z2994,Z4077⟩,⟨(R u82 Z1007 82),Z2096,Z3538,(R Z4163 u56 56)⟩,⟨Z1282,(R (R Z2326 u111 111) u125 125),Z3837,Z1282⟩⟩,⟨⟨(R Z510 u66 66),Z1504,(R u119 Z2739 119),Z4020⟩,⟨(R u79 Z761 79),(R (R Z1769 u36 36) u39 39),(R Z3094 u59 59),Z4097⟩,⟨Z1072,(R u98 Z2157 98),Z3595,Z1072⟩,⟨Z1341,Z2375,Z3880,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1401,(R u98 (R u82 Z2577 82) 98),(R Z3936 u56 56)⟩,⟨Z565,Z1539,(R u127 (R u119 Z2849 119) 127),(R Z4046 u56 56)⟩,⟨(R u82 Z901 82),Z1886,Z3223,Z4121⟩,⟨Z1167,(R u48 Z2224 48),Z3718,Z1167⟩⟩,⟨⟨(R u65 Z237 65),Z1433,Z2636,(R Z3957 u56 56)⟩,⟨(R u79 Z647 79),Z1644,(R (R Z2961 u123 123) u125 125),Z4064⟩,⟨Z951,(R u119 Z1996 119),Z3333,Z4149⟩,⟨Z1248,(R Z2271 u112 112),Z3789,Z1248⟩⟩,⟨⟨(R u1 Z424 1),Z1481,Z2700,Z3998⟩,⟨Z701,(R (R (R u34 (R Z1729 u2 2) 34) u36 36) u38 38),Z3003,Z4081⟩,⟨Z1023,Z2109,Z3561,Z4167⟩,⟨(R u18 Z1299 18),(R u48 Z2330 48),Z3847,(R u18 Z1299 18)⟩⟩,⟨⟨Z541,Z1513,Z2762,Z4024⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z1781,Z3113,Z4102⟩,⟨(R u82 Z1107 82),(R u98 Z2163 98),Z3614,(R u82 Z1107 82)⟩,⟨(R (R Z1366 u31 31) u59 59),(R Z2379 u112 112),Z3884,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1412,Z2594,Z3941⟩,⟨Z601,Z1546,(R u119 Z2889 119),Z4051⟩,⟨(R u82 Z907 82),Z1894,(R (R Z3227 u125 125) u128 128),Z4126⟩,⟨Z1210,(R u48 Z2235 48),Z3733,Z1210⟩⟩,⟨⟨Z281,Z1439,Z2656,Z3982⟩,⟨Z654,(R (R Z1655 u95 95) u128 128),Z2965,Z4068⟩,⟨Z963,(R (R Z2006 u104 104) u111 111),Z3341,(R Z4154 u56 56)⟩,⟨Z1264,(R Z2299 u61 61),Z3803,Z1264⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1496 u95 95) u125 125),(R (R Z2724 u55 55) u61 61),Z4008⟩,⟨Z713,(R u98 Z1735 98),Z3015,Z4089⟩,⟨Z1038,Z2116,Z3577,Z1038⟩,⟨(R u82 Z1319 82),(R u48 Z2342 48),Z3860,(R u82 Z1319 82)⟩⟩,⟨⟨(R u79 Z545 79),Z1519,Z2793,(R Z4030 u56 56)⟩,⟨(R u79 Z809 79),Z1793,(R (R Z3120 u123 123) u128 128),(R Z4108 u39 39)⟩,⟨(R u82 Z1115 82),(R Z2193 u59 59),Z3618,(R u82 Z1115 82)⟩,⟨Z1375,(R u63 Z2394 63),Z3921,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1391 u123 123),Z2525,Z3927⟩,⟨(R u79 Z551 79),Z1530,(R u127 (R u119 Z2834 119) 127),Z4036⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1828 98),Z3195,(R Z4113 u39 39)⟩,⟨Z1129,Z2211,Z3637,Z1129⟩⟩,⟨⟨(R u65 Z130 65),Z1425,(R (R Z2620 u55 55) u59 59),Z3948⟩,⟨(R Z615 u68 68),Z1552,(R (R Z2934 u59 59) u61 61),Z4057⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1936 98),(R u63 Z3268 63),Z4131⟩,⟨(R Z1231 u72 72),Z2253,Z3759,(R Z1231 u72 72)⟩⟩,⟨⟨(R u79 Z343 79),Z1447,Z2683,Z3990⟩,⟨(R u79 Z660 79),(R u34 (R u1 Z1666 1) 34),Z2990,Z4074⟩,⟨(R u82 Z997 82),Z2089,Z3495,Z4160⟩,⟨Z1274,Z2320,Z3830,Z1274⟩⟩,⟨⟨(R u65 Z452 65),Z1501,Z2733,Z4014⟩,⟨(R u79 Z751 79),(R u98 Z1742 98),Z3087,Z4094⟩,⟨Z1064,(R u98 Z2148 98),Z3591,Z1064⟩,⟨(R u82 Z1331 82),Z2364,Z3873,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1395,(R u34 (R u18 Z2551 18) 34),Z3933⟩,⟨(R u79 Z557 79),Z1535,(R u127 (R u119 Z2843 119) 127),Z4040⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1875 u38 38) u39 39),Z3220,Z4118⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R (R Z2221 u111 111) u123 123),Z3661,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z231 65),Z1429,(R u119 Z2627 119),Z3954⟩,⟨Z628,(R (R (R Z1630 u16 16) u24 24) u31 31),Z2948,(R Z4061 u56 56)⟩,⟨Z934,(R u98 Z1949 98),Z3317,(R Z4145 u56 56)⟩,⟨Z1236,Z2265,Z3764,Z1236⟩⟩,⟨⟨Z406,(R (R Z1473 u31 31) u61 61),Z2696,Z3995⟩,⟨Z671,(R u98 (R u65 Z1692 65) 98),Z2995,Z4078⟩,⟨(R u82 Z1009 82),Z2102,Z3539,(R Z4164 u56 56)⟩,⟨Z1283,(R Z2327 u125 125),Z3839,Z1283⟩⟩,⟨⟨Z512,Z1508,Z2745,Z4021⟩,⟨(R (R u79 Z772 79) u111 111),Z1777,(R Z3096 u59 59),Z4098⟩,⟨Z1075,(R u98 Z2158 98),Z3596,Z1075⟩,⟨Z1343,(R Z2376 u112 112),Z3881,Z1343⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1404,(R u98 (R u82 Z2583 82) 98),Z3937⟩,⟨(R u4 Z573 4),Z1540,(R u127 (R u119 Z2850 119) 127),Z4048⟩,⟨(R u82 Z902 82),Z1887,(R (R Z3224 u125 125) u128 128),Z4122⟩,⟨(R u119 Z1168 119),(R u48 Z2229 48),Z3719,(R u119 Z1168 119)⟩⟩,⟨⟨(R u65 Z238 65),Z1436,(R u119 Z2639 119),Z3958⟩,⟨(R u79 Z648 79),Z1646,(R Z2962 u123 123),Z4065⟩,⟨Z952,Z1997,Z3335,Z4150⟩,⟨Z1256,(R Z2275 u112 112),Z3792,Z1256⟩⟩,⟨⟨(R u65 Z437 65),Z1490,Z2706,Z4003⟩,⟨Z704,(R u98 Z1730 98),Z3004,Z4082⟩,⟨Z1025,Z2112,Z3572,Z1025⟩,⟨(R u18 Z1303 18),(R u48 Z2332 48),Z3848,(R u18 Z1303 18)⟩⟩,⟨⟨Z542,Z1514,Z2781,Z4027⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1789,Z3117,(R Z4103 u39 39)⟩,⟨(R u82 Z1108 82),Z2170,Z3615,(R u82 Z1108 82)⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z2381 u112 112),Z3885,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1413,Z2597,Z3942⟩,⟨Z610,Z1547,(R u119 Z2892 119),Z4052⟩,⟨(R u82 Z909 82),Z1898,(R u63 Z3235 63),Z4127⟩,⟨Z1213,(R u48 Z2236 48),Z3735,Z1213⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),Z1440,(R (R Z2673 u36 36) u56 56),Z3984⟩,⟨(R u79 Z656 79),(R (R Z1656 u95 95) u128 128),Z2966,Z4069⟩,⟨Z964,Z2064,Z3451,Z4155⟩,⟨Z1265,(R Z2300 u61 61),Z3805,Z1265⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1497 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),(R Z4009 u56 56)⟩,⟨Z716,(R u98 Z1736 98),Z3016,Z4090⟩,⟨Z1039,(R u34 Z2119 34),Z3578,Z1039⟩,⟨(R u82 Z1322 82),(R u48 Z2345 48),Z3861,(R u82 Z1322 82)⟩⟩,⟨⟨Z546,Z1525,Z2794,Z4031⟩,⟨Z815,Z1794,(R Z3121 u123 123),(R Z4109 u39 39)⟩,⟨(R u82 Z1119 82),(R Z2195 u59 59),Z3619,(R u82 Z1119 82)⟩,⟨Z1381,(R u48 (R u40 Z2446 40) 48),Z3923,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1392 u95 95) u123 123),Z2537,(R Z3928 u39 39)⟩,⟨Z554,Z1532,(R u127 (R u119 Z2837 119) 127),Z4037⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1839 98),(R Z3198 u61 61),Z4114⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),(R (R Z2217 u111 111) u123 123),Z3639,(R (R (R Z1150 u7 7) u24 24) u31 31)⟩⟩,⟨⟨(R Z139 u68 68),Z1426,(R u119 Z2621 119),(R Z3949 u39 39)⟩,⟨(R Z616 u68 68),Z1606,(R (R Z2935 u59 59) u61 61),Z4058⟩,⟨Z917,(R u98 Z1937 98),(R u63 (R u48 Z3270 48) 63),Z4132⟩,⟨(R Z1232 u72 72),Z2257,Z3760,(R Z1232 u72 72)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z1469 u31 31) u61 61),Z2690,Z3991⟩,⟨Z663,(R u34 (R u1 Z1668 1) 34),Z2991,(R Z4075 u56 56)⟩,⟨(R u82 Z998 82),Z2091,Z3496,Z4161⟩,⟨Z1277,(R (R Z2323 u111 111) u125 125),Z3833,Z1277⟩⟩,⟨⟨(R Z507 u66 66),Z1502,Z2736,Z4016⟩,⟨(R u79 Z752 79),(R u98 (R Z1745 u66 66) 98),(R Z3092 u59 59),(R Z4095 u56 56)⟩,⟨Z1069,(R u98 Z2151 98),Z3593,Z1069⟩,⟨(R u82 Z1332 82),Z2365,Z3874,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1399,(R u34 (R u18 Z2557 18) 34),Z3934⟩,⟨Z558,Z1536,(R u127 (R u119 Z2846 119) 127),Z4043⟩,⟨(R u82 (R u65 Z866 65) 82),Z1880,Z3221,Z4119⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R (R Z2222 u111 111) u123 123),Z3703,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z232 65),Z1430,(R u119 Z2632 119),Z3955⟩,⟨(R u79 Z645 79),(R (R (R Z1631 u16 16) u24 24) u31 31),(R (R Z2959 u123 123) u125 125),Z4062⟩,⟨Z935,(R u98 Z1950 98),Z3328,(R Z4146 u56 56)⟩,⟨Z1242,Z2269,Z3786,Z1242⟩⟩,⟨⟨(R u1 Z420 1),Z1478,Z2697,Z3996⟩,⟨(R (R Z695 u6 6) u16 16),(R u98 (R u65 Z1694 65) 98),Z2997,(R Z4079 u39 39)⟩,⟨(R u82 Z1011 82),Z2103,Z3540,Z4165⟩,⟨Z1285,(R (R Z2328 u111 111) u125 125),Z3840,Z1285⟩⟩,⟨⟨Z522,Z1510,(R Z2751 u125 125),(R Z4022 u39 39)⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1779,Z3111,Z4099⟩,⟨Z1076,(R u98 Z2160 98),Z3602,Z1076⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2377 u112 112),Z3882,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1406,(R u98 (R u82 Z2586 82) 98),Z3938⟩,⟨Z597,Z1541,(R u127 (R u119 Z2852 119) 127),Z4049⟩,⟨(R u82 Z903 82),Z1892,(R (R Z3225 u125 125) u128 128),Z4123⟩,⟨(R u119 Z1171 119),(R u48 Z2230 48),Z3722,(R u119 Z1171 119)⟩⟩,⟨⟨(R u65 Z239 65),Z1437,(R Z2644 u123 123),Z3959⟩,⟨Z652,Z1649,(R Z2963 u125 125),Z4066⟩,⟨Z960,(R u119 Z2000 119),Z3337,Z4152⟩,⟨Z1260,Z2276,Z3794,Z1260⟩⟩,⟨⟨(R u65 Z440 65),(R Z1494 u95 95),(R (R Z2721 u55 55) u61 61),Z4004⟩,⟨Z707,(R u98 Z1731 98),Z3010,Z4083⟩,⟨Z1027,Z2114,Z3574,Z1027⟩,⟨(R u18 Z1306 18),(R u48 Z2333 48),Z3858,(R u18 Z1306 18)⟩⟩,⟨⟨(R u79 Z543 79),Z1515,Z2787,Z4028⟩,⟨(R u79 Z804 79),Z1790,(R (R Z3118 u123 123) u128 128),(R Z4104 u39 39)⟩,⟨(R u82 Z1109 82),Z2185,Z3616,(R u82 Z1109 82)⟩,⟨Z1369,(R u63 (R u48 Z2385 48) 63),Z3886,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1415,Z2598,Z3944⟩,⟨(R Z612 u68 68),Z1549,(R (R Z2911 u104 104) u128 128),(R Z4053 u39 39)⟩,⟨(R u82 Z910 82),Z1901,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4128⟩,⟨Z1223,(R u48 Z2242 48),Z3739,Z1223⟩⟩,⟨⟨(R (R Z299 u66 66) u72 72),Z1441,Z2678,Z3985⟩,⟨(R u79 Z657 79),(R (R Z1657 u95 95) u128 128),Z2969,Z4071⟩,⟨Z966,Z2070,Z3488,Z4156⟩,⟨Z1267,Z2307,Z3806,Z1267⟩⟩,⟨⟨(R u65 Z447 65),(R Z1498 u125 125),(R u119 Z2727 119),(R Z4010 u56 56)⟩,⟨Z718,(R u98 Z1737 98),Z3017,Z4091⟩,⟨Z1057,(R u34 Z2125 34),Z3579,Z1057⟩,⟨(R u82 Z1323 82),Z2361,Z3863,(R u82 Z1323 82)⟩⟩,⟨⟨Z547,Z1527,Z2800,Z4032⟩,⟨(R (R Z829 u72 72) u112 112),Z1795,(R (R Z3122 u123 123) u128 128),(R (R Z4110 u39 39) u56 56)⟩,⟨(R u82 Z1120 82),(R Z2196 u59 59),Z3620,(R u82 Z1120 82)⟩,⟨(R Z1388 u95 95),(R u48 (R Z2458 u16 16) 48),Z3924,(R Z1388 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1393 u95 95) u123 123),Z2538,Z3929⟩,⟨(R u79 Z555 79),Z1533,(R u127 (R u119 Z2840 119) 127),(R Z4038 u39 39)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1850 u68 68) u104 104),(R Z3200 u61 61),Z4116⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R (R Z2219 u111 111) u123 123),Z3641,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z221 65),Z1427,Z2623,Z3951⟩,⟨Z618,(R (R Z1628 u24 24) u31 31),(R (R Z2938 u59 59) u61 61),Z4059⟩,⟨Z922,(R u98 Z1938 98),(R u63 Z3271 63),Z4142⟩,⟨(R Z1233 u72 72),Z2258,Z3762,(R Z1233 u72 72)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z1470 u31 31) u61 61),Z2691,Z3992⟩,⟨Z664,(R u34 (R u1 Z1669 1) 34),Z2992,Z4076⟩,⟨(R u82 Z1000 82),Z2093,Z3536,(R Z4162 u56 56)⟩,⟨Z1280,(R (R Z2325 u111 111) u125 125),Z3835,Z1280⟩⟩,⟨⟨(R Z509 u66 66),Z1503,(R u119 Z2738 119),Z4019⟩,⟨(R u79 Z755 79),Z1746,(R Z3093 u59 59),(R Z4096 u56 56)⟩,⟨Z1071,(R u98 Z2154 98),Z3594,Z1071⟩,⟨Z1337,Z2374,Z3875,Z1337⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1400,(R u34 (R u18 Z2561 18) 34),Z3935⟩,⟨Z562,Z1538,(R u127 (R u119 Z2847 119) 127),Z4045⟩,⟨(R u18 (R Z900 u2 2) 18),Z1882,Z3222,(R Z4120 u56 56)⟩,⟨Z1156,Z2223,Z3716,Z1156⟩⟩,⟨⟨(R u65 Z233 65),Z1432,(R u119 Z2633 119),Z3956⟩,⟨(R u79 Z646 79),(R (R Z1632 u16 16) u24 24),(R (R Z2960 u123 123) u125 125),Z4063⟩,⟨Z948,(R Z1955 u104 104),Z3331,Z4148⟩,⟨Z1247,(R Z2270 u112 112),Z3787,Z1247⟩⟩,⟨⟨(R u1 Z421 1),Z1479,Z2699,Z3997⟩,⟨Z698,(R u98 (R u65 Z1695 65) 98),Z2998,(R Z4080 u39 39)⟩,⟨(R Z1021 u68 68),Z2106,Z3543,Z4166⟩,⟨Z1286,Z2329,Z3841,Z1286⟩⟩,⟨⟨(R u79 Z539 79),Z1512,Z2753,Z4023⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1780,Z3112,Z4100⟩,⟨(R u82 Z1103 82),(R u98 Z2161 98),Z3613,(R u82 Z1103 82)⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z2378 u112 112),Z3883,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1407,(R u98 (R u82 Z2587 82) 98),Z3939⟩,⟨Z598,Z1542,(R u119 Z2855 119),Z4050⟩,⟨(R u82 Z906 82),Z1893,(R (R Z3226 u125 125) u128 128),Z4125⟩,⟨(R Z1176 u95 95),Z2233,Z3726,(R Z1176 u95 95)⟩⟩,⟨⟨Z244,Z1438,Z2647,Z3960⟩,⟨Z653,(R (R Z1654 u95 95) u128 128),(R (R Z2964 u123 123) u125 125),(R Z4067 u39 39)⟩,⟨Z961,(R u119 Z2003 119),Z3339,Z4153⟩,⟨Z1262,(R Z2297 u61 61),Z3800,Z1262⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z1495 u95 95) u125 125),(R (R Z2722 u55 55) u61 61),Z4006⟩,⟨Z710,(R u98 Z1732 98),Z3013,Z4084⟩,⟨Z1037,Z2115,Z3575,Z1037⟩,⟨(R u82 Z1316 82),(R u48 Z2341 48),Z3859,(R u82 Z1316 82)⟩⟩,⟨⟨(R u79 Z544 79),Z1516,Z2788,Z4029⟩,⟨(R u79 Z806 79),Z1792,(R (R Z3119 u123 123) u128 128),(R Z4107 u39 39)⟩,⟨(R u82 Z1113 82),(R Z2191 u59 59),Z3617,(R u82 Z1113 82)⟩,⟨Z1370,(R u63 (R u48 Z2388 48) 63),Z3918,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1421,(R (R Z2615 u55 55) u59 59),Z3945⟩,⟨(R Z613 u68 68),Z1550,Z2912,Z4054⟩,⟨(R u82 Z912 82),Z1903,(R u63 Z3265 63),(R Z4129 u56 56)⟩,⟨Z1226,(R Z2247 u36 36),Z3756,Z1226⟩⟩,⟨⟨(R u79 Z340 79),Z1444,Z2681,Z3986⟩,⟨(R u79 Z658 79),Z1659,Z2972,Z4072⟩,⟨Z969,Z2076,Z3489,Z4157⟩,⟨Z1268,Z2309,Z3809,Z1268⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z1499 u95 95) u125 125),(R u119 Z2729 119),Z4012⟩,⟨Z721,(R u98 Z1739 98),Z3071,Z4092⟩,⟨Z1058,(R u34 Z2131 34),Z3587,Z1058⟩,⟨(R u82 Z1325 82),Z2362,Z3866,(R u82 Z1325 82)⟩⟩,⟨⟨Z548,Z1528,Z2802,Z4034⟩,⟨Z830,Z1796,(R Z3123 u128 128),(R Z4111 u39 39)⟩,⟨(R u82 Z1121 82),Z2200,Z3632,(R u82 Z1121 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2488,Z3925,(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
