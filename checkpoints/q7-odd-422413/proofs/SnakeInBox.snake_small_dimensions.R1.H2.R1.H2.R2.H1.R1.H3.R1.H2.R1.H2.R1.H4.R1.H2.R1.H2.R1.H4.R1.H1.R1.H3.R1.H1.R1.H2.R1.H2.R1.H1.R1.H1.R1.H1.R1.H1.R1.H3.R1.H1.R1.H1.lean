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
private def s2572502 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 106115288719541) (lf 1080992019110232232) (lf 1277980)) (node (lf 14429905047) (lf 1441222253865304120) (lf 134156727894194) (lf 1966192)) (node (lf 56628540203047) (lf 647245) (lf 8658067577) (lf 56628540203047)) (node (lf 132504104607913) (lf 121510733439131) (lf 3514795) (lf 132504104607913))) (node (node (lf 10403045515) (lf 9150418326558640242840) (lf 15772442795) (lf 113261912113206)) (node (lf 50031738707987) (lf 14228750536) (lf 136905641320661) (lf 50031738707987)) (node (lf 12416524455) (lf 981902380739747986) (lf 3383707) (lf 12416524455)) (node (lf 133603213631667) (lf 139103053766813) (lf 3244397) (lf 133603213631667))) (node (node (lf 5570256915) (lf 102816283967642) (lf 139104396091565) (lf 113262583201856)) (node (lf 88521223397525) (lf 15638012103) (lf 13872528070710125199416) (lf 88521223397525)) (node (lf 129205167055019) (lf 12617996333166656897046) (lf 3359035) (lf 129205167055019)) (node (lf 16443187381) (lf 133606435250403) (lf 3252619) (lf 16443187381))) (node (node (lf 47832447000599) (lf 139100906021045) (lf 1657395039200706664) (lf 133054732320846)) (node (lf 10738647182) (lf 1053955576194228362) (lf 68727329366077) (lf 10738647182)) (node (lf 15906349229) (lf 136903762043081) (lf 3440975) (lf 15906349229)) (node (lf 101167352037526) (lf 15504007335) (lf 3441023) (lf 101167352037526)))) (node (node (node (lf 9799024774) (lf 106115288719513) (lf 59930565173291) (lf 105564793733166)) (node (lf 101715631349911) (lf 106115557171377) (lf 133605831098546) (lf 128658296356966)) (node (lf 127005875314855) (lf 63227757764691) (lf 8658034753) (lf 127005875314855)) (node (lf 1080969475564880040) (lf 990912328639266970) (lf 3424615) (lf 1080969475564880040))) (node (node (lf 13624369291) (lf 1414163272303001642) (lf 62129722712109) (lf 128655075131446)) (node (lf 12550643867) (lf 56630687883271) (lf 139104933028053) (lf 12550643867)) (node (lf 15637881001) (lf 1744981) (lf 3326245) (lf 15637881001)) (node (lf 1089973376620331187) (lf 995415378645057692) (lf 3441009) (lf 1089973376620331187))) (node (node (lf 12013723795) (lf 35738222026781) (lf 1974507) (lf 126456722931776)) (node (lf 121506840682645) (lf 58829174317131) (lf 136905641238745) (lf 121506840682645)) (node (lf 1053937981860438154) (lf 119311441748119) (lf 3506491) (lf 1053937981860438154)) (node (lf 1499191) (lf 1892455) (lf 3449251) (lf 1499191))) (node (node (lf 100615582834835) (lf 106115557138589) (lf 132506990739632) (lf 126458199326806)) (node (lf 12953329817) (lf 14832738507) (lf 14020102025498287898684) (lf 12953329817)) (node (lf 166029410254886) (lf 136903761928345) (lf 3408215) (lf 166029410254886)) (node (lf 31339772813337) (lf 66527500754985) (lf 95667712540696) (lf 31339772813337)))) (node (node (node (lf 13355835527) (lf 136901614297241) (lf 1630362445917274154) (lf 1425454)) (node (lf 972865490711134356) (lf 106115490054320) (lf 66528306159669) (lf 131957099724906)) (node (lf 1035927981531660455) (lf 120410953392339) (lf 3293443) (lf 1035927981531660455)) (node (lf 63225878454323) (lf 1810525) (lf 3211625) (lf 63225878454323))) (node (node (lf 112160656171146) (lf 103916399648939) (lf 68727060930605) (lf 113262180548666)) (node (lf 14698111123) (lf 127008023109831) (lf 1135041812513849524) (lf 14698111123)) (node (lf 58827026571307) (lf 16443416787) (lf 3457327) (lf 58827026571307)) (node (lf 4094107701) (lf 6376087639) (lf 3359091) (lf 4094107701))) (node (node (lf 14161436819) (lf 68723570860061) (lf 1925351) (lf 136352327729216)) (node (lf 8117414157133615939724) (lf 120410416455883) (lf 136905574121688) (lf 8117414157133615939724)) (node (lf 7315365933) (lf 118761685926038) (lf 3408193) (lf 7315365933)) (node (lf 1396146124410372118) (lf 1612345848116297766) (lf 3219847) (lf 1396146124410372118))) (node (node (lf 14429659287) (lf 139101174472861) (lf 1666395641519816786) (lf 1785946)) (node (lf 1482921) (lf 14832738445) (lf 139104664395965) (lf 1482921)) (node (lf 97318524510375) (lf 1794139) (lf 3539287) (lf 97318524510375)) (node (lf 31339772715033) (lf 136905372803303) (lf 126454038577176) (lf 31339772715033)))) (node (node (node (lf 891803995751956615) (lf 106115288604825) (lf 15906726059) (lf 133052584837166)) (node (lf 50029725442067) (lf 21743960140) (lf 68727597867061) (lf 136355548954736)) (node (lf 3825541159) (lf 120410953375891) (lf 3449251) (lf 3825541159)) (node (lf 102816619602099) (lf 139103053766869) (lf 3441003) (lf 102816619602099))) (node (node (lf 11745222791) (lf 103366643826858) (lf 139104127639757) (lf 128655343566906)) (node (lf 120409073868947) (lf 963883583378350214) (lf 70926621122649) (lf 120409073868947)) (node (lf 102816082665643) (lf 14832803989) (lf 3424567) (lf 102816082665643)) (node (lf 12685058227) (lf 1859683) (lf 3506547) (lf 12685058227))) (node (node (lf 1237015) (lf 106115557187757) (lf 1892527) (lf 1687630)) (node (lf 10805764239) (lf 129207314800843) (lf 136904768684216) (lf 10805764239)) (node (lf 15906218155) (lf 1777753) (lf 3547567) (lf 15906218155)) (node (lf 100617327796375) (lf 128108608643271) (lf 3539325) (lf 100617327796375))) (node (node (lf 14429642899) (lf 9298010295745849426076) (lf 134706483716307) (lf 133055537627226)) (node (lf 30239724216359) (lf 113813078204559) (lf 139104597278908) (lf 30239724216359)) (node (lf 106114751783085) (lf 12765570287955624935450) (lf 3490139) (lf 106114751783085)) (node (lf 66524279119897) (lf 136905372803273) (lf 105563585773596) (lf 66524279119897))))) (node (node (node (node (lf 1138823) (lf 101717107974297) (lf 1117020816129196200) (lf 126454307012636)) (node (lf 118209782145159) (lf 175930450911292) (lf 134156727763122) (lf 1982578)) (node (lf 56628003266567) (lf 925775) (lf 8658067569) (lf 56628003266567)) (node (lf 864788446912544936) (lf 121510733373595) (lf 3162467) (lf 864788446912544936))) (node (node (lf 11476787339) (lf 9150449853405299277976) (lf 1062978719843958954) (lf 119858981978166)) (node (lf 50031738707979) (lf 1630279) (lf 136905641320629) (lf 50031738707979)) (node (lf 15637749927) (lf 1089988771796639890) (lf 3178789) (lf 15637749927)) (node (lf 133602945163411) (lf 139103053717661) (lf 3342701) (lf 133602945163411))) (node (node (lf 10403094675) (lf 1548349) (lf 1080994218401956012) (lf 117660629778496)) (node (lf 103914654638235) (lf 15638143177) (lf 13872528070710125068344) (lf 103914654638235)) (node (lf 129205167022219) (lf 12617996333166656798742) (lf 3391803) (lf 129205167022219)) (node (lf 12685058197) (lf 15705358563) (lf 3375481) (lf 12685058197))) (node (node (lf 47832446984211) (lf 103916399599773) (lf 16175177961) (lf 138552290541646)) (node (lf 10335993998) (lf 1053962173263995018) (lf 14020102025498824900700) (lf 10335993998)) (node (lf 15906218125) (lf 119311441666201) (lf 3457359) (lf 15906218125)) (node (lf 100617260679318) (lf 1044962122311188646) (lf 3473791) (lf 100617260679318)))) (node (node (node (lf 1105927) (lf 136902151184567) (lf 59930564976683) (lf 113261375242286)) (node (lf 119307817394327) (lf 106115557171361) (lf 2007157) (lf 131956831289446)) (node (lf 100617059360903) (lf 63228026216531) (lf 8657969217) (lf 100617059360903)) (node (lf 1466419) (lf 120960977617050) (lf 3457383) (lf 1466419))) (node (node (lf 13624500363) (lf 1414163272303001626) (lf 68726792478797) (lf 131953610063926)) (node (lf 14698127515) (lf 118211393167559) (lf 139104933028021) (lf 14698127515)) (node (lf 1044936280432255142) (lf 7852433491) (lf 3359023) (lf 1044936280432255142)) (node (lf 1089971177462849682) (lf 1135028616763703452) (lf 3457393) (lf 1089971177462849682))) (node (node (lf 14161207443) (lf 68723839311931) (lf 1974503) (lf 128655746220096)) (node (lf 121508719763613) (lf 58829979639883) (lf 136905641238713) (lf 121508719763613)) (node (lf 1053944579064422538) (lf 119311441649815) (lf 3522875) (lf 1053944579064422538)) (node (lf 1396146674501828646) (lf 57731273482279) (lf 3473785) (lf 1396146674501828646))) (node (node (lf 118207768879251) (lf 139101174472885) (lf 1990771) (lf 128657222615126)) (node (lf 105563922071704) (lf 15906480331) (lf 14020088509751603462204) (lf 105563922071704)) (node (lf 20267261994) (lf 1117012018962530504) (lf 3424599) (lf 20267261994)) (node (lf 35737953558569) (lf 66528037642281) (lf 102264782405656) (lf 35737953558569)))) (node (node (node (lf 11208417415) (lf 106115288703129) (lf 1630361895557480490) (lf 126455514972206)) (node (lf 972878684850667668) (lf 106115490054304) (lf 68727329415253) (lf 136355146301546)) (node (lf 1035923583082487942) (lf 133605092925651) (lf 3326211) (lf 1035923583082487942)) (node (lf 32439284424723) (lf 68725718605853) (lf 3342697) (lf 32439284424723))) (node (node (lf 112161730035853) (lf 103916399648923) (lf 13429788191944845393964) (lf 117660227125306)) (node (lf 12550627467) (lf 118211393151111) (lf 1135043461982617780) (lf 12550627467)) (node (lf 32438747488267) (lf 14832836821) (lf 3522863) (lf 32438747488267)) (node (lf 7852204085) (lf 6376087631) (lf 3391859) (lf 7852204085))) (node (node (lf 954848893111279762) (lf 68723839311901) (lf 1925327) (lf 138551351017536)) (node (lf 8117414155484147122316) (lf 113813212455051) (lf 136905574121656) (lf 8117414155484147122316)) (node (lf 11879686315) (lf 972895731106496662) (lf 3440961) (lf 11879686315)) (node (lf 101717107957927) (lf 1612345848116068390) (lf 3375485) (lf 101717107957927))) (node (node (lf 100615582834823) (lf 7084401006900703232156) (lf 1666395641519816754) (lf 126458467762266)) (node (lf 1482925) (lf 1695823) (lf 139104127525053) (lf 1482925)) (node (lf 11879702671) (lf 50033349713947) (lf 3359067) (lf 11879702671)) (node (lf 66524279136297) (lf 136904835915977) (lf 128653061865496) (lf 66524279136297)))) (node (node (node (lf 5033385995) (lf 136902151184553) (lf 130307900334251) (lf 136351119769646)) (node (lf 32437539397643) (lf 1679561) (lf 13724936101522781667380) (lf 138554572243056)) (node (lf 7046766631) (lf 133605092909203) (lf 3482023) (lf 7046766631)) (node (lf 133602945179827) (lf 121510733455517) (lf 3457387) (lf 133602945179827))) (node (node (lf 13892706439) (lf 103366643826842) (lf 139104127639725) (lf 131953878499386)) (node (lf 120409073868939) (lf 1035941177416278150) (lf 66528306077785) (lf 120409073868939)) (node (lf 102815948431499) (lf 16443416725) (lf 3473719) (lf 102815948431499)) (node (lf 12148170901) (lf 63229100089443) (lf 3539315) (lf 12148170901))) (node (node (lf 47830433718291) (lf 106115557187741) (lf 1695919) (lf 126457662455886)) (node (lf 10403111055) (lf 120410416439435) (lf 1121530463204868280) (lf 10403111055)) (node (lf 12685025453) (lf 66526426882073) (lf 3195205) (lf 12685025453)) (node (lf 828762948696850582) (lf 15638257863) (lf 3359103) (lf 828762948696850582))) (node (node (lf 118209782145171) (lf 9298023808193998979228) (lf 134706483716275) (lf 138553095848026)) (node (lf 56628003282983) (lf 13893197967) (lf 139104060407996) (lf 56628003282983)) (node (lf 106114751783081) (lf 12765561280206010400794) (lf 3539291) (lf 106114751783081)) (node (lf 66524816023593) (lf 136905372803241) (lf 113260167282716) (lf 66524816023593))))) (node (node (node (node (lf 1204359) (lf 136901614297269) (lf 1117024664621220008) (lf 128653330300956)) (node (lf 7896026202252887867526) (lf 175930450911288) (lf 1099011914909499570) (lf 2031736)) (node (lf 100617059377319) (lf 925773) (lf 8658067521) (lf 100617059377319)) (node (lf 1080961229026328744) (lf 120410684874907) (lf 3342691) (lf 1080961229026328744))) (node (node (lf 13624270987) (lf 1531963) (lf 1941613) (lf 1490998)) (node (lf 10537361555) (lf 56630687948871) (lf 139104664576213) (lf 10537361555)) (node (lf 12416589993) (lf 1089990970819895442) (lf 3227941) (lf 12416589993)) (node (lf 133603213598867) (lf 139103053652125) (lf 3375473) (lf 133603213598867))) (node (node (lf 14161191059) (lf 35738222026805) (lf 1135037413930401964) (lf 119859653066816)) (node (lf 121506840682651) (lf 127557845983430) (lf 13872496542763149099064) (lf 121506840682651)) (node (lf 837765199746654346) (lf 12617996332616565440534) (lf 3440955) (lf 837765199746654346)) (node (lf 16443220149) (lf 16242229475) (lf 3408249) (lf 16443220149))) (node (node (lf 47832446984199) (lf 139100906021037) (lf 16175177905) (lf 119861129461846)) (node (lf 10805813401) (lf 1679437) (lf 14020102025498824900668) (lf 10805813401)) (node (lf 8707709976289488486540) (lf 136903762043033) (lf 3293523) (lf 8707709976289488486540)) (node (lf 1515577) (lf 1908841) (lf 3506559) (lf 1515577)))) (node (node (node (lf 10134610055) (lf 101717107875993) (lf 1630362445917470794) (lf 117659421818926)) (node (lf 119309428072601) (lf 106115557105825) (lf 68727597867123) (lf 133056342933606)) (node (lf 127005875298439) (lf 63228026183699) (lf 3162371) (lf 127005875298439)) (node (lf 32439284441139) (lf 120960977551514) (lf 3506535) (lf 32439284441139))) (node (node (lf 7453250302387237781643) (lf 1414163272302936090) (lf 68726792478765) (lf 138550679928886)) (node (lf 120409073885339) (lf 127008023060679) (lf 1135043461982863540) (lf 120409073885339)) (node (lf 1400875) (lf 14564368595) (lf 3408175) (lf 1400875)) (node (lf 1089973376486105234) (lf 1135028616763637916) (lf 3482023) (lf 1089973376486105234))) (node (node (lf 12013756563) (lf 33539064504349) (lf 1974479) (lf 131954281152576)) (node (lf 121508719730837) (lf 50033081278475) (lf 136905641107641) (lf 121508719730837)) (node (lf 1417261) (lf 118211661586583) (lf 3350935) (lf 1417261)) (node (lf 1396146674501828630) (lf 56631493189671) (lf 3539321) (lf 1396146674501828630))) (node (node (lf 10268893319) (lf 106115557073053) (lf 64329148555315) (lf 131955757547606)) (node (lf 160532187676712) (lf 13758980237) (lf 139104664527069) (lf 160532187676712)) (node (lf 20267261990) (lf 977398781112287384) (lf 3473751) (lf 20267261990)) (node (lf 35737953558553) (lf 1621361843598311464) (lf 113259898847256) (lf 35737953558553)))) (node (node (node (lf 13355901063) (lf 136902151184565) (lf 15906726115) (lf 128654538260526)) (node (lf 972878685320454294) (lf 106115489988768) (lf 68727329415221) (lf 138554169589866)) (node (lf 1035927981531652230) (lf 133605361361107) (lf 3350935) (lf 1035927981531652230)) (node (lf 63225878470707) (lf 68725718556701) (lf 3359083) (lf 63225878470707))) (node (node (lf 11745222795) (lf 103916399583387) (lf 13429788193594314162220) (lf 1523770)) (node (lf 14698111115) (lf 127008023044231) (lf 2039929) (lf 14698111115)) (node (lf 58827831894059) (lf 16443449557) (lf 3359031) (lf 58827831894059)) (node (lf 7852236853) (lf 6376054863) (lf 3424627) (lf 7852236853))) (node (node (lf 954862087250813074) (lf 68723570745373) (lf 1925295) (lf 117661569302606)) (node (lf 10805797015) (lf 129207314784459) (lf 136905573990584) (lf 10805797015)) (node (lf 12684992683) (lf 118761685827734) (lf 3473729) (lf 12684992683)) (node (lf 101717107957911) (lf 1612345298024710182) (lf 3391869) (lf 101717107957911))) (node (node (lf 118209782161559) (lf 9298023808194401697948) (lf 1666395641519685682) (lf 128657491050586)) (node (lf 12081004712) (lf 52232104534087) (lf 139104597410012) (lf 12081004712)) (node (lf 11745452199) (lf 12765570287955625001034) (lf 3391835) (lf 11745452199)) (node (lf 66524279136281) (lf 136904835915945) (lf 131951596797976) (lf 66524279136281)))) (node (node (node (lf 9597722763) (lf 136902151184537) (lf 130307900137643) (lf 102266795671606)) (node (lf 50029725442059) (lf 1745097) (lf 13724936103172250435636) (lf 138555109113976)) (node (lf 7046897705) (lf 133605361344659) (lf 3514795) (lf 7046897705)) (node (lf 133603213615283) (lf 139103053766861) (lf 3506539) (lf 133603213615283))) (node (node (lf 927837190347636870) (lf 103366643761306) (lf 130307900154029) (lf 136351925076026)) (node (lf 8043618171440365453450) (lf 1035945575462789254) (lf 70926621024345) (lf 8043618171440365453450)) (node (lf 129205167038635) (lf 1761367) (lf 3506487) (lf 129205167038635)) (node (lf 16443154611) (lf 194620672491619) (lf 3309941) (lf 16443154611))) (node (node (lf 30238247673863) (lf 139101174472891) (lf 1080992568866095278) (lf 128656685744206)) (node (lf 10738679958) (lf 129206509461643) (lf 2072701) (lf 10738679958)) (node (lf 15906250925) (lf 136903762043093) (lf 3293509) (lf 15906250925)) (node (lf 101167352135846) (lf 15638257831) (lf 3383707) (lf 101167352135846))) (node (node (lf 12282159239) (lf 1581121) (lf 134706483585203) (lf 1884262)) (node (lf 56628540153895) (lf 13893165199) (lf 1056863) (lf 56628540153895)) (node (lf 132504104607919) (lf 12765570287405265141786) (lf 3318163) (lf 132504104607919)) (node (lf 66524816023577) (lf 132506789159081) (lf 117658213859356) (lf 66524816023577))))) (node (node (node (node (lf 1204363) (lf 106115288719529) (lf 1925227) (lf 131951865233436)) (node (lf 3825410071) (lf 1441222253865304120) (lf 1099011914909499570) (lf 2064508)) (node (lf 100616656707719) (lf 1728595) (lf 8658034801) (lf 100616656707719)) (node (lf 1080969475564880044) (lf 120960977617098) (lf 3408231) (lf 1080969475564880044))) (node (node (lf 11476885643) (lf 33539064422427) (lf 68727060930667) (lf 126456051843126)) (node (lf 10537361547) (lf 56630151012359) (lf 139104664576181) (lf 10537361547)) (node (lf 15637815465) (lf 1089990970954113170) (lf 3309861) (lf 15637815465)) (node (lf 837769598330101906) (lf 1135028616763703500) (lf 3408241) (lf 837769598330101906))) (node (node (lf 10403111059) (lf 35738222026797) (lf 1135039063399170220) (lf 1572928)) (node (lf 121506572230805) (lf 1663051) (lf 13872528070709319761976) (lf 121506572230805)) (node (lf 1053944579064430763) (lf 119311441748167) (lf 3473723) (lf 1053944579064430763)) (node (lf 9002857885867424759956) (lf 16242262243) (lf 3424633) (lf 9002857885867424759956))) (node (node (lf 10268893331) (lf 139100906021021) (lf 16175145137) (lf 1753174)) (node (lf 12953329821) (lf 893005) (lf 14020102025498824769596) (lf 12953329821)) (node (lf 1433647) (lf 136903762026649) (lf 3359063) (lf 1433647)) (node (lf 35737953558581) (lf 66528037642343) (lf 3539327) (lf 35737953558581)))) (node (node (node (lf 11208351879) (lf 136901614297257) (lf 1630362445917470762) (lf 119858445107246)) (node (lf 828750302635278484) (lf 106115288670369) (lf 66528306159701) (lf 138553901154406)) (node (lf 819750800968704134) (lf 12470512453668838203410) (lf 3187075) (lf 819750800968704134)) (node (lf 63225610018867) (lf 120410617757850) (lf 3539303) (lf 63225610018867))) (node (node (lf 95118293049483) (lf 1414162721943142426) (lf 68727060930637) (lf 105565599039546)) (node (lf 12550627475) (lf 118210990497927) (lf 1117027414004367540) (lf 12550627475)) (node (lf 32438747504683) (lf 14832804051) (lf 3440943) (lf 32438747504683)) (node (lf 1482805) (lf 1135028616360984732) (lf 3539313) (lf 1482805))) (node (node (lf 14161240211) (lf 33539064438813) (lf 1974447) (lf 133053792796736)) (node (lf 6936696433977169445004) (lf 58829979607051) (lf 136904835801273) (lf 6936696433977169445004)) (node (lf 7315234859) (lf 118761685926086) (lf 3375425) (lf 7315234859)) (node (lf 1396146674501730326) (lf 1612345848116297798) (lf 3187075) (lf 1396146674501730326))) (node (node (lf 12282175639) (lf 139101174472877) (lf 63228563054643) (lf 138552827412566)) (node (lf 1417385) (lf 15906611405) (lf 139104664527037) (lf 1417385)) (node (lf 166029410254886) (lf 1117012018828214424) (lf 3490135) (lf 166029410254886)) (node (lf 66524816023607) (lf 1621361844068098088) (lf 1245208) (lf 66524816023607)))) (node (node (node (lf 13356032135) (lf 136901614280857) (lf 15906726091) (lf 131953073193006)) (node (lf 1269787) (lf 106115221553312) (lf 68727597867093) (lf 133057014022256)) (node (lf 1384489) (lf 133605361377491) (lf 3416479) (lf 1384489)) (node (lf 63225878437907) (lf 68725718491165) (lf 3391851) (lf 63225878437907))) (node (node (lf 13892706443) (lf 102816351084699) (lf 139104396091627) (lf 126456320278586)) (node (lf 14698373275) (lf 1035945575865450695) (lf 70926621122665) (lf 14698373275)) (node (lf 58827026554891) (lf 16443482325) (lf 3408183) (lf 58827026554891)) (node (lf 12416622771) (lf 1576312102422495310) (lf 3473779) (lf 12416622771))) (node (node (lf 954862087519248530) (lf 106115557187765) (lf 1892559) (lf 119860592590926)) (node (lf 10805797007) (lf 120410282221707) (lf 1121530463204868280) (lf 10805797007)) (node (lf 11611234445) (lf 118211594469526) (lf 3522881) (lf 11611234445)) (node (lf 101717107859607) (lf 15638257891) (lf 3416479) (lf 101717107859607))) (node (node (lf 12282159251) (lf 9298023808194401632412) (lf 1666395090623021106) (lf 131956025983066)) (node (lf 1368103) (lf 1504253957890457670) (lf 139104597409980) (lf 1368103)) (node (lf 792729753094504590) (lf 12765570287955625000986) (lf 3473755) (lf 792729753094504590)) (node (lf 66524816023605) (lf 128108608430249) (lf 100066027552796) (lf 66524816023605)))) (node (node (node (lf 13624254603) (lf 7084382990303170461848) (lf 15772442827) (lf 105565330604086)) (node (lf 50031738724379) (lf 1745101) (lf 139104933028083) (lf 50031738724379)) (node (lf 11879653543) (lf 1089990970954121427) (lf 3547567) (lf 11879653543)) (node (lf 102816619585683) (lf 121510733389981) (lf 3539307) (lf 102816619585683))) (node (node (lf 3422773267) (lf 846779546229620890) (lf 139104396091597) (lf 138550948364346)) (node (lf 51131384569883) (lf 14564270279) (lf 13872528070710125199448) (lf 51131384569883)) (node (lf 102816082649227) (lf 12617996333166656897094) (lf 3522871) (lf 102816082649227)) (node (lf 12685090997) (lf 194621209395299) (lf 3342709) (lf 12685090997))) (node (node (lf 47830433718279) (lf 103916399665309) (lf 1974385) (lf 131955220676686)) (node (lf 10738679950) (lf 129207314768011) (lf 70926889492541) (lf 10738679950)) (node (lf 12684992653) (lf 119311441764505) (lf 3342661) (lf 12684992653)) (node (lf 101167352135830) (lf 15504007367) (lf 3408255) (lf 101167352135830))) (node (node (lf 14429642887) (lf 1441222253865304120) (lf 134156727894226) (lf 1917034)) (node (lf 30239724199943) (lf 113813011087502) (lf 25636634718) (lf 30239724199943)) (node (lf 132504104607917) (lf 121510733439179) (lf 3342687) (lf 132504104607917)) (node (lf 66524279021593) (lf 136904835670185) (lf 119857237147676) (lf 66524279021593))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ba34fc317069d 0x1a8e2c486a18b92 0x1a9633e83e70d09 0x155a353c5dd0a9d) (w 0x17242e345578a3e 0x16a2355c5530d53 0xa822d4c5c70b92 0x177429545c786c6)) (q (w 0x1abe0b585c30d5b 0x13fa358c3e7097d 0x170a359c5210bb6 0x17742ed46b58bba) (w 0x1ae62ee85408d6f 0xf5435dc51b0b15 0x1afe09081de8d7b 0x13fc35bc6b70b85))) (q (q (w 0x14aa361c6b10d83 0x1ad429a46c58d4e 0x14942e085a08d6b 0x4040b444338866) (w 0x16860d082388a4b 0x14ae290852b02d5 0x5b22e0c5e509fd 0x3dc0f146c78202)) (q (w 0x199c1d886708d93 0x1b3609a816a8d97 0x38a367c1a50011 0x92c13f46d18102) (w 0x1b560e084b28da7 0x16a626385a908c1 0x13da36bc1b7034d 0x153a36cc15502b2)))) (q (q (q (w 0xd9426c46db8d72 0x1b7e24f84828dbb 0x1342370c21301e9 0x1c407046e387f2) (w 0x158e2d685628dcb 0x14e2373c181052d 0x17742b946e98a32 0x147628e85488ae7)) (q (w 0x15e2375c5d70a85 0x1414343451d8a3a 0x1bbe0ad82788ddb 0x14a414c85150abd) (w 0x17862f084fe8abf 0x9bc27d815d0529 0x1bce10c86e08de3 0x1bd61ce82d10719))) (q (q (w 0x14c21afc35f0b8d 0x1bde0b685c78a36 0xdc32c46f98aaa 0xed433346fb8012) (w 0x174a37fc6fb0dfb 0xb6c01647018d5a 0x1822381c6590012 0x22304c64108b6)) (q (w 0x1c1e0588705816a 0x130a384c5dd0a69 0x1c242a7470b8d56 0x15aa387c1cf0e1b) (w 0x17742b347118b92 0x178a389c5c30acf 0x14c627f85310b5a 0x1bc047471582da))))) (q (q (q (q (w 0x147c29947178412 0xa5238cc16d0a67 0xe74150471b82f2 0x1c7e2eb85d48e3b) (w 0x1a12390c12301e9 0x1c8e312864703de 0x14a2392c17901e9 0x37a28ac0ed0a2a)) (q (w 0x127c26a4529806a 0x1c960bd87248e4f 0x96414881530471 0x136425187208e53) (w 0x3a438b472189aa 0x1cae12e823a8e2f 0x22396c0230481 0xa1a397c0b3015e))) (q (q (w 0x5f414842878e1e 0x10ce21980ec8e63 0x15d2399c49f0901 0x140432847358bae) (w 0x127c26847378a0a 0x141c28586508e73 0x1cee28086848ca3 0x1a1239ec5070d09)) (q (w 0x15b239fc6470a12 0x1a8429c47418d76 0x1d0e0f284d48d43 0x9bc3a2c17f0529) (w 0xce406680568e8f 0xb6c1c340cd8386 0x1a3418586728e93 0xa0c35385da8d1b)))) (q (q (q (w 0x1d2e12986a789fe 0x180e31b82490c05 0x1d3630282530d29 0x10c19c80c700ad) (w 0x1d461dd867e8e9f 0x1a022f2c5810bc9 0x66411c473d8e7a 0x146c2d5475384ae)) (q (w 0x1a1c1c986708b57 0x123426147558c02 0x16562ee85948eaf 0x1d6612881350459) (w 0x1d6e07780f30441 0x1d7627e86f90509 0x1d7e1638307071d 0x16d23aec1010eb9))) (q (q (w 0x13f414247618b92 0x16c62ee85b08ec7 0x1d9603880e501b9 0x60a3b3c51f0b75) (w 0x4840884183824a 0x188c08086728223 0x1da618882a08ce7 0x16cc3b5c5d70a6d)) (q (w 0x6dc0df823a8edb 0x171638f85c48edf 0x1dc614086db0455 0x1dce0b786a10395) (w 0x1dca350c6a102dd 0x5223bac195026a 0x8ec120877782aa 0x19641d986708ef3)))))) (q (q (q (q (q (w 0x148c2e7850c8ef7 0x4dc3bec0ed0002 0xec37d41378262 0x1e062eb85b28eff) (w 0x170a3c1c6b50395 0x4d40b747858b62 0x11cc3b681d08f0f 0x16cc2eb85868f13)) (q (w 0x1e36296816e8f17 0x16cc28b852d02d9 0x5ac36282828f1f 0x143c28680008f23) (w 0x143e37585868a1b 0x161e2a185170f19 0x1c7c2d3478d845a 0x73c35a84c68b4f))) (q (q (w 0x14842a787628d6b 0x175c29647638a6a 0xeba3cac5430f27 0x92c14147978196) (w 0x1e6e06580ea8f33 0xa0436dc6db0459 0xa423cec4fd0496 0x3c40c0879f84f2)) (q (w 0x2dc1c547a181de 0x1e9608081ce8f47 0x152a3d3c195045d 0x1234273451f8a3e) (w 0x1ea602c80e28a97 0xf523d5c03b0dfd 0x1ae42e947ad8202 0x1ec601d80e08f5f)))) (q (q (q (w 0x18d23d9c51b0a75 0x1ed60c581950482 0x1c8c0fa80e90bdd 0x11d23dbc6850392) (w 0x1a023dcc1cb0eda 0x7bc14247bb8606 0x1efe1f384c68f7b 0x1dc23e0c48b09e9)) (q (w 0x11823b8c4fd0492 0xe6438e47c38d4a 0x19623e2c3870e3b 0xcd425747c78dfa) (w 0xa0438681cc8f93 0x1dd608087748e1b 0x16ca3e5c1bd09f1 0x1e3c23b47cd8f26))) (q (q (w 0x11c421287c08f9f 0x1f461c0823c8f83 0x166a3e9c0b90715 0x1f562a385ad8b5a) (w 0x4d43d387d78826 0x13d23ecc6830c6a 0x162a3edc4fb038a 0x143c3d347b38f66)) (q (w 0xeec080813507aa 0x1f7609a84108a1f 0x10443eac7d50459 0x1f862eb85968fbf) (w 0xa423f1c3310645 0xeec3ec47e5840e 0x1f9e21284fa8fb3 0x16d62da85c90b31))))) (q (q (q (q (w 0x8a23f4c471081a 0x1e4c2cb47eb8a3e 0x1fb605b82408f27 0x1dec3f7c2f30efd) (w 0x1fce08081ca8fe3 0x13ea3fac0af0c69 0x14b40b547f7866e 0x17ba2d9c5b30a2e)) (q (w 0x97427c47f980c2 0x1efe27e87be8ff7 0x38a3fec42709d1 0xf523ffc03b0026) (w 0x165c2c4841305ea 0x14b429785170a32 0xbd61dd813502de 0xe3a2cbc3030c99))) (q (q (w 0x17242c44801862e 0x1afe35f81128b13 0x200e009801706ad 0xf52402c3330541) (w 0x5c17f48078776 0x1d9c23b4809801e 0x1d9e0e883bb0a7e 0x38a405c01706a9)) (q (w 0x1024230480d8162 0xd5a204c16907a2 0x1a840e7480f8566 0x15d63b585749023) (w 0xe2a3b5c0ef0445 0x1e1423a481385d2 0xa823c2c48d0986 0x7042584815865e)))) (q (q (q (w 0x103a40bc4d109b2 0x166c23081690796 0x145c28d85a50a5a 0x15042a185470a42) (w 0x13f41288427045a 0x1c642e64517826a 0x150e1ad84c28a83 0x61e0c480ef030d)) (q (w 0x9020c4c34d05fd 0x1f04206459b8316 0x20663d981ce8f83 0xf9440dc48b09a1) (w 0x16942e9846109c6 0x162c20444e389fa 0x146428d85a50a5e 0x14d429c853b0a42))) (q (q (w 0x13f40fa83e7039e 0xb4c17f44098202 0x1354094840085a7 0x15043df451989a2) (w 0x148635f81e28a37 0x14d614b81bf0529 0x14e607880f3030a 0x1b5c0d381b90525)) (q (w 0x116422a83c28a83 0x6340c9877c8b17 0x13c40e284b2831b 0x5ce0b98294903b) (w 0xa5414981250441 0x20861818676903f 0x1e9a411c1a103c5 0x68412048258f2a))))))) (q (q (q (q (q (q (w 0x20a61038292904f 0x3b2415c2590479 0x56c149455f8abe 0xcd427a482d852e) (w 0x1a8635081d0905f 0xe4c27448318202 0x9ea419c4fd084e 0xae241ac4f1038a)) (q (w 0xa7c1d642b9857e 0xc0c30b43ab8756 0xb541c643ad8c16 0xcdc23f460b873a) (w 0x20e618a838b106f 0x20ee268812909a9 0x1222409c813071d 0x1adc261483d8342))) (q (q (w 0x20fe24686b789fe 0xdd4420c7350bbd 0xa4170484389fe 0xa02422c38b070e) (w 0x12ba423c50504a6 0xa02424c1bd08fa 0x1112385c5090e16 0x2dc11d484b85de)) (q (w 0x17742d28460909b 0x6f40e282388bbb 0x21461588356909f 0x15e423885810b71) (w 0x21560d0848090a7 0x15ac2e4856105ed 0x17260a188268ad7 0xa4a42bc11f0225)))) (q (q (q (w 0x17942b7485984e2 0x177c27f45e589fe 0x17542eb85de90b7 0xdc07145d589fe) (w 0x177e1fd84d28baf 0x179a2b7c5810add 0x217627f822f0a3e 0x14fa42fc7af09d1)) (q (w 0x7342f3853f8ab2 0x1840fa855989fe 0xd3c00a835090c3 0x13fc2ee85da90c7) (w 0x177603680908bb7 0xd3a432c1810521 0xeb2433c8630576 0x4c08943ad88a6))) (q (q (w 0x782434c1dd03be 0x81c0ee486b824a 0x21be1f884d090db 0x77a438c49f09e9) (w 0x48c2004873899a 0x15762ae829890eb 0x11fc24481bd0965 0x178e2f184fe90ef)) (q (w 0xf3c1ea811b07dd 0xfbe1b384d48237 0xe1a2bcc5810af1 0x2ec1c745818666) (w 0x13fc420837690f3 0xa4243dc09f1083 0xac41a7487d8252 0x37401080e090ff))))) (q (q (q (q (w 0x1c4e389833e9103 0xa12385c1fd0e15 0x4c0ee488383da 0x82c26a488583be) (w 0x207619b881c910f 0x1ac2444c50b0d01 0x14143a546b18a0e 0x144628880008e97)) (q (w 0x3b2000c5130001 0x149c07645138a46 0xa662ad829881db 0x13fa1dbc57f076d) (w 0x173c2c144ff8bce 0xa662e882988a47 0x1442293c57d0ac9 0x15f42ae45118afa))) (q (q (w 0x62a680008ab7 0x1b4a2a6c3311091 0x1d041e7455d8a0a 0x15f638986b08acb) (w 0x13922bfc1d50dad 0x14424045838f5e 0x174600781e28b9f 0x173e23f85cf0641)) (q (w 0x210a2f3c73510b5 0xfa42af46d38596 0x77403e88568e27 0x9c0a4474183be) (w 0x1402585208f5f 0x1c02787789087 0x222e359854e9093 0x2dc446c2d70719)))) (q (q (q (w 0x20de1978836911f 0x224624083310911 0x224e27c81610885 0x225603e80770011) (w 0x122244bc04b0641 0x8c0a448998772 0x169e2d384e49137 0xa0a445c88b0509)) (q (w 0x1aac263489d8a9e 0xc1c24146ab850a 0x2262450c18b113f 0x77a44cc18b060e) (w 0x13ea451c1a300ee 0xc1c1a048a584ba 0x22a618d8356914f 0xa4a455c2b506ad))) (q (q (w 0x15e42c648ad83ca 0xb2c15283cf06ea 0x22be3c084708b1b 0xcfc20685ad0ad9) (w 0xc2c16582a50776 0x22ce03e80e09163 0x10be218842f0abd 0x61245ac2070225)) (q (w 0x22de14b829302b6 0x22e60bf82590529 0x13d245dc0970719 0xc1c1a848bd8952) (w 0x79424584d4917f 0x230e02888429183 0xdd2462c1c5095d 0x441ab485390a6)))))) (q (q (q (q (q (w 0x13d446284fa918f 0x23260388350918b 0x232e1d183a50541 0x20ba2d1c5150b45) (w 0x12c192482f8666 0xd52466c355069e 0x6cc24d48cf80e2 0xc4c23f41b3898e)) (q (w 0x6cc25f449b894a 0x1d603a83548367 0xb82468c4a70901 0x20c45548d385d6) (w 0x235615183549157 0xd3a2c9c5150b25 0xb7c1c648d7855a 0x122c24048d98176))) (q (q (w 0x904132814891b7 0x237e12e823c91bb 0x6aa470c2b506a9 0x238e120823d0372) (w 0x1572472c04d03bd 0x92c35348e783f6 0x23ae212846091d3 0x2122476c2a5067d)) (q (w 0x23c619188ef80a2 0x23ce11d81530f5d 0x23d614e82ad1199 0x231247bc30708e9) (w 0xb841c648f9887e 0xc8c003804f11f7 0x6840ee48fd908a 0xf9c0fe86aa91ff)))) (q (q (q (w 0x236e1dc88da9203 0xe6e1cf839b0541 0xd52481c07f11c1 0x82c1484905855e) (w 0x242621f84f4920f 0xe3418382c70f81 0x6dc0d647c18716 0xa82485c1e303c2)) (q (w 0xa82486c36106ba 0xa5a487c36906ce 0xfe440b4911843a 0x75c0874913853a) (w 0xd541f180130242 0x12ac10284d283af 0x75e0eb84d8922b 0x245e21d826509f5))) (q (q (w 0x2466255826109f1 0x8e411e804d0355 0x17843b084709237 0x247e0e284b0923b) (w 0xfd4490c20f09b1 0x249609284d89247 0x23b2493c44b10cd 0x17962f288ed8616)) (q (w 0x1222439c8730901 0x58427c4929863a 0xbbc17583869257 0x24be1ce8870925b) (w 0x24b618b892d1219 0xbda498c1a10475 0x67424149338596 0x24b449749358946))))) (q (q (q (q (w 0x2dc11e492d921a 0x24de22084f6925f 0x24e6150843f10e1 0xa4249dc3150e3a) (w 0x684434493d84b2 0x25060938400927f 0x14624a1c48b09a5 0x44a4a2c29d0952)) (q (w 0x13da4a3c3fb07e2 0x22f415049498876 0xaac46648bd8e3a 0xa741d4494b853a) (w 0x253e12e8238929b 0x20124a8c20b0525 0x224c438495385d2 0x224e24f82d106fe))) (q (q (w 0xde2453c059114d 0xd424aac5c10af2 0xd424abc31b00f6 0x6e40d349598636) (w 0x2576073829492b7 0x16f240ac2e91029 0xcb4192495f8ab6 0xd54025887e92c3)) (q (w 0x11c42842b18562 0x15bc2dc4851809e 0x23e614f88f890ff 0xd024b1c29f0885) (w 0xd7c46749658616 0x259e03b80dc919f 0x1a9a4b4c51d0459 0x62c0ee496b8486)))) (q (q (q (w 0x1b0636084c692db 0x13da4b7c2ef09ed 0x22bc2b44971894e 0x22be28f822c8ad3) (w 0x13da4b9c21b09b1 0xcd4258497582ba 0x6124bcc4d312ef 0x3824bdc0f101e6)) (q (w 0x125c217497d80de 0x27c1bb497f8932 0x4c02580089303 0x261615983549307) (w 0x5aa4c3c13f0479 0xbe41c74989825a 0xa0a17cc31906ae 0x50c120498b8492))) (q (q (w 0x92c36d8798931b 0x1e6605b838e8db7 0x263e11e81b90481 0x11fa4c8c0ad0479) (w 0xc824c9c335065a 0xcb444b4995865a 0xa942b588ec912f 0x23b60ce82388ad7)) (q (w 0xa5a0d9c95f0365 0x9a4149495f8432 0x1aae1f386aa932f 0x26660ce84a30901) (w 0x266e070801106a9 0x267611e804d0471 0x1d624cfc53302d5 0xd942f749a1813e)))))))) (q (q (q (q (q (q (q (w 0x191a4d1c1ed0e46 0x90c12e89a58506 0x26a638e838a934f 0x1f024d5c0f702d9) (w 0x103a3e0c7e10f02 0x1e2c23849ad884a 0x26be0de81aa8f17 0x794238876d039d)) (q (w 0x1db626884d90916 0x26c61a7898306a9 0x26ce024800d0011 0xd444dac3330715) (w 0xf524dbc049009a 0x26e60e787b38f66 0x103c4ddc79302d1 0x26fe38c858e937b))) (q (q (w 0x18d24e0c53302dd 0x26d415049c38d9a 0x203603c880c936b 0x1c7430082510d0d) (w 0x191a4e2c77b0736 0xe324e3c60101ce 0x1c324e4c77b138a 0x732386c4fd03da)) (q (w 0x9023b1c1ed0ec6 0x1c3c14249cb83b2 0x27364b083548e1f 0x2cc365807f0011) (w 0x38406f80b70fea 0x12400449cf8c6a 0x11fc0de81a693a3 0xa3c07549d38912)))) (q (q (q (w 0x7b438749d58422 0x9240f682868e1f 0x1fc382428789fa 0x1dec40680e101be) (w 0xafc15d47058f8e 0x27661ab835113af 0x1a044edc3030cb1 0x277e22d844f13bb)) (q (w 0x12224f0c3170911 0x278e18b847f037a 0xc5c4f181a70911 0xabc046836e93c7) (w 0xd5c1a88335099a 0x7840d6831708fe 0x1dea4f2c07f03c6 0x204c4da49e78e0e))) (q (q (w 0x1a143db8756936b 0x6dc4f2475789fa 0x7424f4c1e303c2 0x223d9c3bb0f66) (w 0x1dea4f5c07f00f2 0xbf41ab49ed88ae 0x4d43c649ef809e 0x90c3c6c4530cfe)) (q (w 0x277c308877b0526 0x27c606f8097139e 0x171c22987870cfd 0x27c40f281cf0a76) (w 0x1fc03c86fb139e 0x4043bd82f30d96 0x18424f8c9df0c22 0x19fa4f9c9df0dee))))) (q (q (q (q (w 0x27de11689f5826a 0x794149824308a6 0x27cc29d8547039e 0x3743f880970fea) (w 0x4043bd89f101c2 0x19fa4f8c9df0c22 0x27bc3f849f388a6 0x27c402c80e101ba)) (q (w 0x78a4f7c6cb0ef6 0xec02681df116a 0x20407080dd0fe2 0x27b4365877b13be) (w 0x22d44f78624916b 0x180245ac9ed0cfa 0x18940538101050e 0x1c404080090bde))) (q (q (w 0x37c4e7805900fe 0x184436587f101c2 0x19f445a864713be 0x78c312428793da) (w 0x5b407b8101139f 0x924141854f0d5a 0x1fd4052804d0c02 0x19f4143807901ba)) (q (w 0x184436584fd13da 0xa1e45a864713be 0xd5245ac9a30c49 0x268e159880f065a) (w 0xbcc4b3877f01bd 0x22ce01d88b28eff 0x1dfe143877f0e0e 0xb644f6c9f50c69)))) (q (q (q (w 0x5ac096838f0482 0x7b4142854f0d5a 0x19c024804b0bde 0x189414384fd01ba) (w 0xbcc01d86fb0efe 0x104a4f7c9df0c22 0x27bc06f49f18772 0x27e622b867c93df)) (q (w 0x277c30889fb8202 0x18424fec77f0c4a 0x180412489df0f1a 0x25c05b80ab0c6a) (w 0x1e364f789fd050e 0x27be0c58195139d 0x1a0c2a786b90456 0x9241ab83171316))) (q (q (w 0x18d4300800f0022 0x2dc05589e701b6 0x262e3e384fd012e 0x200434187b50ec5) (w 0x17bc00480250046 0x1fc03880790c4a 0x262c06e80590102 0xa1c3c687c70e0a)) (q (w 0x90412b81aa8f1b 0x11243dd498b847a 0x8a24ffc65913fb 0x28060b587958f2a) (w 0x27fc33f8a03826a 0x1a0c3da89df0c22 0x281612187c71002 0x14bc37488ad0399)))))) (q (q (q (q (q (w 0x184433f813502d6 0x1a0c3da805913be 0x20044c58635140a 0x1e400480250046) (w 0x374040862500fe 0x1e3432387050f8e 0x22b632c89fd050e 0x8bc3d3818b139d)) (q (w 0x4d40b5852d0dd6 0x18d404b89df0c22 0xc5c341800f016e 0x36c4f3801106ae) (w 0x1f1c1438705115a 0x78410081ac939f 0x20940b549fd83c6 0x6140928292904b))) (q (q (w 0x1a1c37882950892 0x28164ef824304a2 0x184422886c70cf9 0x8ac2a385c713be) (w 0x27f43128195140a 0xc5c34189cf0cfe 0x3c00883570702 0x279c06d86350c02)) (q (w 0x25c05b80ab0162 0xa1c3e38705115a 0x114c06dc78d0c8e 0x5417f80da8e0b) (w 0x38414380df0e0e 0x12243ec8682915b 0x115c2a0867d0786 0x1dfc31289df0c22)))) (q (q (q (w 0x25c382867f01b6 0xe1416380b1016e 0x1e3432380df115a 0xbec1c74705850e) (w 0x1c1c06e804b0eff 0x1c1401b803b0012 0x209206dc28701b6 0x10042694287826a)) (q (w 0x4840d681de8e0b 0x1e36485811301e2 0x191c145896f09f1 0x3dc0f081e50ee2) (w 0x11f428c86a507a6 0x36c06a8097068e 0xa8c0c583c90d02 0x127c3588684868f))) (q (q (w 0xd4423f83590916 0x35424d82a1068e 0x20ca1a3c68101b6 0xaac1a347d984a2) (w 0xf2420383c305fe 0x151435485470d76 0x184409a818b045e 0x1f64343809713be)) (q (w 0x62c11786b90ba6 0xa404b878d0a42 0x1a0405386010ce2 0x18d430881350792) (w 0x35438380090166 0x1302155c9df01b6 0x127c34287b70d4a 0x36c27e84810916))))) (q (q (q (q (w 0x1a0c28b8687068f 0x1aa4117818b0f4e 0x5a4296852f0dd6 0xf0c15586250202) (w 0x184404b8407026a 0x2cc31a80a70c02 0xf2434089df0012 0x94442f42ab93e6)) (q (w 0x1e9e27e89a10726 0x1f6608180fb0ef9 0x115c33e844d0555 0x20ce24486828557) (w 0x19f4203850f0786 0x18944f989df0c22 0xa8c4ef8521012e 0x13c06d80d506ae))) (q (q (w 0xaac42887f5009a 0x13dc17783a88557 0x1204119850f89f2 0x21461c282fe8feb) (w 0x13f428b86db138d 0x277c308813501b6 0x127c48086848a2f 0xc942f7864709f2)) (q (w 0x39407380c3018a 0x30e06d84fd0156 0x1a1c06188510179 0xc04b86350a2e) (w 0xd6440789a3000a 0x114c33f82b306aa 0x115c33e844d0d02 0x30e15580db01aa)))) (q (q (q (w 0xb8c17489a709f5 0x16ac230842505fe 0x1ac42e685cb0aae 0x122c24f86850d4a) (w 0x2dc33e84fd0fea 0xf2c0b645178152 0x16ac2d68461081a 0xdec2bd85770a66)) (q (w 0xbfc21384fd058e 0x19c428b86870eaa 0x30c05b80a9064a 0x19fc1e186810cfa) (w 0x1844229844d08ae 0x203c1aa830706b2 0xc00282b31346 0x277c04b80d50556))) (q (q (w 0x4b42cd40c381b6 0x1ab4384816903a2 0x1e9c342863509c6 0x114c33f84270812) (w 0xaae4ef86110202 0x1844342840913e5 0xb4c486437b93be 0xdec15583cb8696)) (q (w 0x20431280710bde 0x2430080c300b2 0x38c338807900fe 0xaae34380c30eaa) (w 0x11821bdc0c301c5 0x13541f2848b0b4e 0xd241c744e389b2 0x145412a843109c6))))))) (q (q (q (q (q (q (w 0x17bc16d81f103d2 0x1e4038807f0012 0x13f40f287b706f6 0xedc34380c301b6) (w 0x95619e82f306e2 0x1c0c18882f1075d 0xb6c096838d071e 0x16403f80091022)) (q (w 0x40412a80e3101a 0x277c30880c305e6 0x191c07382ab0c02 0x1c242a7828504ab) (w 0x40406d84fd039e 0x184406186d10c4a 0x952155c05913be 0x1c42f782ab03da))) (q (q (w 0x30c368862501b6 0xf4212ac0c301c6 0x6241c742ab87ca 0x1b44312433d85b6) (w 0x1e0423a43718186 0xcf6061833c86f7 0x13e21dbc4090d09 0x135414d828b0752)) (q (w 0x36c073849f0a32 0x4b44e04409928a 0x1e241ea87b50b1e 0x16406186830776) (w 0x233415183710202 0x14642458255128a 0x10241e4845f1296 0xf2422f83b70796)))) (q (q (q (w 0x404387864704aa 0xcf427e837100b2 0x277c2f7861113e6 0x1e403f800900e2) (w 0xcf60ca81ca84ab 0x30e061825501c5 0x184212ac1bd09ed 0x30c4fc437193be)) (q (w 0xf2e36281688187 0x24f2204c3bb0fad 0x1134340443182fe 0xb041aa40c38186) (w 0xe8407545178586 0x166e06189da8b1f 0x169e22584490785 0x1844412868313c6))) (q (q (w 0x2dc31a809713be 0x19fa2e6c1c90ef6 0x173409a86c58892 0x277c308859b0d02) (w 0x1dec07180b70c6a 0xbd4341459b8186 0x1dec07b8803062e 0x27a417ac9df0c22)) (q (w 0x19f4224867f0786 0x196431a80db0896 0x17363bd89e7016e 0x82c1b7841f0b01) (w 0xabc04683c30c8e 0xd4445589e50ee2 0x66c0c581e506ae 0x242c0f181e1062e))))) (q (q (q (q (w 0x16ac3e142af81b6 0x8ac43a854709a6 0x109422382510536 0x51427c84230d0e) (w 0x74c07981b9037a 0x277c27e818b035a 0x5161e286810c6a 0x81432386ab0d09)) (q (w 0x107e0f284fd0402 0x277c308851b0d09 0x4b43ce444783ca 0x10f427a84230d0e) (w 0x82c48684cd0c8e 0x79420f80f5088e 0x3dc340814503be 0x26c41ac867d020e))) (q (q (w 0x200c18b83c5002e 0x1dec31a82af021a 0x51417a867e828b 0x200c33e83850702) (w 0x18942e682af021a 0x18d432c86010b36 0x2ac05b89e7012e 0x30c3bd80e3016a)) (q (w 0xabe4ef845c828b 0x1efa17ac44b0cf9 0x36c34287b70f06 0x1dec4068144883f) (w 0xab434f41458186 0xcdc26182a106b2 0x7340c584830916 0x16427e86850f6e)))) (q (q (q (w 0x204c1c580810c4a 0x51406a80c30ef6 0x1b5c26b443d81b6 0xab415083370906) (w 0x10f4486869f07b2 0x167c2cc853f0d52 0x278c1dc83c30826 0xb1c409838b0102)) (q (w 0x277c3088135044a 0x3541c782df0cfe 0x1e403f800901b6 0x10f6061877b028a) (w 0x8a421382510c0d 0x14dc2d686eb0822 0xcdc3a181cd0a76 0xa841cd86870896))) (q (q (w 0x1643bd82ad1352 0x184409a80db01aa 0x1894341819513be 0x24341a781450102) (w 0x4043d9439b8186 0xd3c151839b0cfa 0x1644ef8611121a 0x2043128683032a)) (q (w 0x13dc343439b828a 0xd6426187570916 0x19f44e282ad069e 0x8a421283bb0486) (w 0x1bac2e184110826 0x14ec29b87090b5a 0xe6c34287b7039a 0x4d421e8683032a)))))) (q (q (q (q (q (w 0x1644ef861109fa 0x204c1c580810c4a 0xe3c16f867f058e 0x1fc00480db01aa) (w 0x30c3bd814500f2 0x1a7c1ef83c28737 0x9741d78333106e 0x32c0d5870d0c8e)) (q (w 0x8f40c581b90486 0xac1cd86350482 0xe3c1c5881305be 0x36c06a80590ef6) (w 0x1fc00480810c4a 0x51403885ef00f2 0x12341bd439b8186 0x13dc0e686870a6e))) (q (q (w 0xfcc22186850f6e 0x16406d83e30896 0xd3418380810c4a 0xc5c1e38683028a) (w 0x1dec1cd83110542 0x4043b3443d8186 0xa6c26a8404888f 0x19f41f1843d0896)) (q (w 0x50c33f83c7088e 0x6dc0de810f047a 0x6ac07880f30372 0x1644ef86110316) (w 0x20431280db01aa 0xc1c03c807f0012 0x1a0c0a2834d0692 0x30c3bd839b062e)))) (q (q (q (w 0x9742a58686821f 0x1c7c2a782810c8e 0x90c27e85370e12 0x9841fb80f4887b) (w 0x171426043f78e3a 0xfdc343848d0a96 0x73c07b83e307ca 0x13f434287b7087a)) (q (w 0xe44121877b01b6 0x6fc145821e87ef 0x247a260c4d51076 0x1e9433e44d789e2) (w 0x1a143db83f7087a 0xe444ef861101b6 0xf1c1c684d70982 0x8ec0a1802b0276))) (q (q (w 0x1c402c810f0482 0x20431280db01aa 0xd2403c807f0012 0x1a0c1888145069a) (w 0x30c3bd839b062e 0xe741378032821f 0x152c0968687005a 0x14dc375871f0452)) (q (w 0x130434287b7039a 0x13f41c8837f09ae 0x1c3432380e70ef6 0x189434181950486) (w 0x13021fbc0db0bde 0x73423a87b70916 0x8a42a286e90ec2 0xe3416f867f026a))))) (q (q (q (q (w 0x1dec06d824307ee 0x65418389df0c22 0x75a1fbc6250d06 0x231434341d787e6) (w 0x8a423a842509c2 0x16b437587810822 0x1edc0e6853b0a6e 0x4d4223867d03ae)) (q (w 0xb7c150867f078e 0x18441c682c705ae 0x36c06a805913be 0xc1c03c807f0012) (w 0x654188834d0692 0xc5c341810f0c6a 0x204312877b0736 0xb20ebc0c3028a))) (q (q (w 0xbd20b1c15902c6 0x184433f8443088e 0x1234343839d13be 0x73429b878108ea) (w 0x65418380590f6e 0x204312810f0c6a 0x58c18b86830d0a 0x1dec1cd81d706fe)) (q (w 0x1e4061807f0012 0x10f606d814501aa 0x10f420c80330059 0xc441fb84f702c6) (w 0x1e403f80090692 0x122c1bf807101aa 0x123434383a1073a 0x73429b878108ea)))) (q (q (q (w 0xc1c02c80db0f6e 0x18940878635032a 0x1a0c34281450102 0x30c3bd839b062e) (w 0x92c386443d83ae 0x7344608474888f 0x8a2260c6e90ec2 0xbc4016812d1392)) (q (w 0x191c07383af0536 0x111e06d8687088e 0x40426c83f30cf9 0x18440e681d103ca) (w 0x220c323451b93be 0x13dc0b180f5042a 0x11d424584d51076 0x1c7428d85370f02))) (q (q (w 0x13042a98545088e 0xfdc0eb837f087a 0x1a0c0878635032a 0xc1c1a483170622) (w 0x1643bd84fd0736 0x20431280db01aa 0x17bc03c807f0012 0x30e061814500e2)) (q (w 0x36c1258251138d 0x277c5018610821f 0x3c2904145821e 0x277c0a2818b13de) (w 0x51606d80c301b2 0x75e29281950f29 0x43c0a2839b8c4a 0x19f44ef8611026a))))))))) (q (q (q (q (q (q (q (q (w 0x104c3af8476828b 0x149429687e10f02 0x204c3cb43f78776 0x6ac18c87d3136e) (w 0x4b4120823d0372 0x30c06b862507ee 0x1a0c4ef861101b6 0x444eb443d8ef6)) (q (w 0x3d2223c35706a2 0x3ac12c828b0bbe 0x1a0415d835506ca 0x152c3fe829b0d0a) (w 0xe341c880cb075e 0x35c27e8009004a 0x36c06c84470622 0x1a1c0a286350186))) (q (q (w 0x191a260c2430ef6 0x7840f2828b0502 0x90c48f84c1001e 0x90411e819f0332) (w 0x1dec18880d709fa 0x1a1c0a28635087a 0x16c42e985bb0aae 0x364223830708ee)) (q (w 0x19f41dd80c301b6 0x82c34244c18d06 0xa042a5851b8c8e 0x11a22a2c1e509fa) (w 0x13842618685099e 0x7941c883590a8a 0x7841c6868106aa 0x3dc16384270022)))) (q (q (q (w 0x103c004815902a6 0x8c0a4816f0826 0x170c2e984c1025a 0x16c42ab85330b5a) (w 0x10f423b85bb0b6e 0x277c30880d709fa 0x3642238319060e 0xeec20380c301b6)) (q (w 0x1a0c0a286350cfa 0x1dda21ec77b0d0e 0x62c120823b0046 0x1a0c0a28635087a) (w 0x36c06180d713be 0x134a0a2c4070d0e 0x139c145846d0556 0xe3444183910c8e))) (q (q (w 0x24341b282d50bde 0x1aa42c4854f0eae 0x14b429786ad0e3e 0x18941ac81010a4a) (w 0x3c00881e306aa 0x8c121891f0012 0x62c120823b025a 0x277c30880d709fa)) (q (w 0x1a0c18c83110cfa 0xc5c0a2867f0d0e 0x30c06d80d9088e 0x10bc27442ab8ef6) (w 0x17bc1c681f10722 0x11241b282d50d02 0x72c2498495121a 0x1aa437484750eae))))) (q (q (q (q (w 0x14b429787810e3e 0x90c31281010a4a 0x35c27e823b03c6 0xc1c33e89df0c22) (w 0x51433f86870d06 0x3c09682ab062e 0x24008835506b2 0x1dec22383190046)) (q (w 0x10f606d80c301b2 0x1d5c1b084490e09 0x6dc0de852f0d52 0x18940d5852501e2) (w 0xc6433e89df0c22 0x51433f86870d06 0x36c06c8447062e 0x11b61ac877b0186))) (q (q (w 0x3d410787850d09 0x11b40f0819903ca 0x441aa8359087a 0x8c09e8009001e) (w 0xc6418384fd025a 0x51433f86870d06 0x36c06c8447062e 0x10f6155877b0186)) (q (w 0x1a041aa83590d61 0x236400484490022 0x170c2e9854b0722 0x13f424684750b62) (w 0x1a0c18c83070cfa 0x8f412182ab0d0e 0xc5c0a2867f087a 0x35c3bd80d9088e)))) (q (q (q (w 0x108a155c0db0186 0xb5616a838d05de 0xa844868517102d 0xaac34282d585aa) (w 0xf1418880d7087a 0x111c18b81450cfe 0x1dec06180db01b2 0x51416a867e8557)) (q (w 0xc4406b8317078a 0x30c06c877b088e 0x1edc3dc414581b6 0x184406d8101032a) (w 0x3c48542d593be 0x123416a43c58f1a 0x1e540b742d58d0a 0xb540a2812d087b))) (q (q (w 0xf143128101032a 0x1a1c1558635021e 0xc1c33e89df0c22 0x111c18b86830632) (w 0x1dec06180db01b2 0xf4c1ac88d4828b 0x112434083e7083e 0x72c33f853b0d76)) (q (w 0x40434287b70eea 0x18940ca86110cfa 0x1a0c4ef8319078a 0x36c06c8447062e) (w 0xaae31a877b0186 0x243423a85171035 0x14dc30587810542 0x35c3ba81cb0cfe)))))) (q (q (q (q (q (w 0x19f40808311060e 0xf1431281950c22 0xc5c34189df0632 0x30c06d80d9088e) (w 0x51415586350ef6 0x243428b84d885ab 0x4d41fb441f8542 0x79420f860b0cfe)) (q (w 0x18940ca82ab05aa 0x184406b8635078a 0xc64188867d13be 0x36422383170d06) (w 0x1dec0a280c301b6 0x13ec2a889a68557 0x13f41ce843f0f82 0xb5606d877b01ae))) (q (q (w 0x8c1c684d70479 0x13440088009004a 0xa84486851706aa 0xc5c18c831101ae) (w 0x30c06d80d9088e 0xb521fbc2ab0ef6 0x182c33f845d0776 0x19f406b89df07ee)) (q (w 0x36422383170d06 0x1dec0a280c301b6 0x23e422e42d58556 0x277c06b860b073a) (w 0x36c06c8447062e 0xb543bd81450186 0x233c2c7838c87ef 0x35c001801105c2)))) (q (q (q (w 0x1dec0a280db0186 0x153427b441f87ee 0x11b611e823b0832 0xb9c24784910abd) (w 0x118423a80fb029e 0x16c42d5818b02da 0x153c2aa82410d5a 0x191c3c88283025a)) (q (w 0xabc236824304ba 0x35c27e868107ce 0xc1c33e89df0c22 0xaac0a283170d06) (w 0x1dec22382d50d0a 0xabe06d80c301b2 0x11a41af81830125 0x334279826501d6))) (q (q (w 0x8c1c6823d0742 0x277c20f8009004a 0x1124155831901ae 0xfdc1508517055e) (w 0x3643bd84470622 0x3360a280db0186 0x8c0a4854d0db1 0x33412e823d0476)) (q (w 0xaac16a82af0892 0x35c4ef8447028a 0x33606d80c301b2 0xab44da41458896) (w 0x1bea0c1c35706a2 0x30c00180070606 0x19fa155c1450d02 0x280409a82ad88a2))))) (q (q (q (q (w 0xc5c341810f13de 0x60c18c8009001e 0x36c06b80d9019a 0x184406182ab0ef6) (w 0x146c0f0410f93be 0x11d40d58283091a 0x8f40c581b90486 0x16c40b5812d0482)) (q (w 0x16bc2d285570a66 0x109c1f183e508c2 0x18d4228867f078e 0xc1c27e8687021e) (w 0x4400783170d06 0x3340c183190012 0x1dec06d80d701b2 0x51434080c30556))) (q (q (w 0x13d2087c9df0c22 0xe3417588c50992 0xf8c28b82a10e3a 0x2384008800f078e) (w 0xc64004810f08a2 0xaac0c183170622 0x36406b877b019a 0x1f3a066c0db0186)) (q (w 0x189431a8101032a 0x1a0c29088490776 0x19fc33e831b00a2 0xec4ef83710fe2) (w 0xbf41ab830708ae 0x36c06180d9019a 0x43c17c8008821f 0x36c06c80d708a6)))) (q (q (q (w 0x30c066803b006e 0x3363c886468187 0x43e058804b01c5 0xe320a2c49f08fd) (w 0x210a0c1c0ab0742 0xaae1c7805108ae 0x1f1a157c8dd0475 0xe3216ac0c308a6)) (q (w 0xbe643c8323065e 0xfde00180070109 0x107e06184570f8d 0x13e43f182fb021d) (w 0xa140fe86851126 0xb64343845f09fa 0x43e06187c70d96 0x153c2ca87e70821))) (q (q (w 0xb6433f8135021e 0x60c2f7838b058e 0x1a1c05580e50742 0x36c124824b0c02) (w 0x30c1b886cb0f8e 0x1abc3df410f8486 0x13dc24586b088db 0x614297815d0d52)) (q (w 0x117c07b811f02d2 0x13dc0b184428923 0xb6c1c7854d02c7 0x1f403b86f50012) (w 0x7840ee80d901aa 0x1edc14886250922 0x12d41ad846d03ca 0x199c22f837113be))))))) (q (q (q (q (q (q (w 0x114c06d80e90bde 0x1f1c36584570cfa 0x127c0b1446d8186 0xe3c1c6832f0646) (w 0x1dc37a800905b6 0x78406c80d500fa 0x127c0d6416388a6 0x1403e84f703be)) (q (w 0x61408980f302ba 0x82c1488163023e 0xd1c341416388ae 0x14bc0c581950d52) (w 0x40403081691062 0x11b434281630c4a 0x19fc1e1867d026a 0x944343845308ae))) (q (q (w 0x39c07486010bde 0x277c121810f0c8e 0xdc436587c701b6 0x894061866708be) (w 0x58e3998682821f 0xedc418818b032a 0x19fc1e1867d026a 0xdc43e3845308ae)) (q (w 0x36c07485ef00c2 0x13921a3c0c30cce 0x40424581690e02 0x115c1e1867d0902) (w 0x19fc213837109fa 0x11b606187c708a6 0xdc409a810f1401 0x65423686828923)))) (q (q (q (w 0x19fc09a84910316 0x43c1b887c708a6 0xd1e1a386870186 0x153c356816d06e1) (w 0x27ec27e810f0506 0x191c1b880c30f8e 0xdc21a3c625068e 0xa0c2a786ad02d6)) (q (w 0x1bfa236c4fd021e 0x4d44f942ab8556 0x30c3e3846d0923 0xec155446d86e2) (w 0x1f1c06d89df01ae 0x1f1a155c0c30d96 0x12461b880c30922 0x30c3e382fb0555))) (q (q (w 0x1a141ad86b08557 0x1a1c240848b093e 0x19f41e187fd0646 0xe3c22b8391065e) (w 0x1dc00482db071a 0xb54071867f00fa 0x1aa411680970556 0x14b429786eb0e3e)) (q (w 0x13f4500816b0316 0x199c1b886cb0f8e 0x17bc1a3810f0186 0x36c236864701d2) (w 0x3dc4b6410f8922 0x147c0b482290557 0x1f44e842fb8a66 0x77a1a3c1e103ba))))) (q (q (q (q (w 0x1ffc4c1800900a2 0xe341c582db068e 0x43c31a80b70f8e 0xc8a236c0c30d96) (w 0xb6c43c8491865e 0x7741a380770342 0x115c42b449383c2 0x19fa24ac25d0522)) (q (w 0x125434387fd05aa 0x1ffc1c889df09fa 0x124c4d5852d0e3e 0x1b2c05b87c708da) (w 0xdc4061810f0c6a 0x1ab42a784fd134a 0x1f1c23684931356 0x30c08786350d96))) (q (q (w 0x1bec071449586e2 0x90c11d819f03b2 0x11b424987ff092a 0x18d405b87c70dfa) (w 0x11b606186cb021e 0x67c0ea87ab01c5 0x30c36580b70f8e 0x12561e184808927)) (q (w 0x90c145812d0199 0x11b4249823b0482 0x2dc1b880db09fa 0x30c365810f0c6a) (w 0x62c0a48240819b 0x191c10f876301de 0x19f2236c28b037e 0x62c0968831083e)))) (q (q (q (w 0xfdc236823b047a 0x38c02c80890bde 0xdc406d89df05aa 0x1b2c0878635016e) (w 0x22606686250186 0x8ec20fc0510efd 0x1b2c0878635016e 0x1bf43e3803b0df6)) (q (w 0x1d744fc446d8186 0x224236828b0c8e 0xdc43e380db03ca 0x22606686250186) (w 0x43c31a80b7083d 0x1f1c01d86fb0d96 0x52220fc0c30dfa 0x107c120815508a6))) (q (q (w 0x1f1c4ef803708da 0x1b2c0878635016e 0x20d424a441f8186 0x39407484570646) (w 0x21e41fb838d065e 0x5540a4800705b6 0x11b605b80e30482 0x394178815f0065)) (q (w 0xb6c1fb802d071a 0xffc1b684e28067 0xedc41c812b084e 0x19f41e180f50d0e) (w 0x115c415825d051a 0x4c2f7870d0c8e 0x6ac01989d100da 0x62c02482310372)))))) (q (q (q (q (q (w 0x277c27e824308da 0x18941b887c701b6 0xb5433f8089019a 0x2dc20f80e300b2) (w 0x30c365810f0c6a 0x4b441889f88067 0xcc11d823d0316 0x189420f80e300b2)) (q (w 0x43c31a80b7019a 0xdc406186cb0f8e 0x40433e40338d02 0x1f1c22680328113) (w 0x1ae444e40338186 0xc544d440c38452 0x47c3cf40cd8542 0x1f408980f101de))) (q (q (w 0x134a06dc1df03ba 0xb0415e410f866a 0xb560b280f4857b 0x21521dbc3bb08e5) (w 0x8c40d343f7893e 0x13dc17481b90846 0x108a20fc43909ea 0x13d427b837f0462)) (q (w 0x124e27987d088db 0x13e424ac2330719 0x11b420b84190926 0xb0c2e784d30dae) (w 0x14420f82a1121a 0x264c24f848108fe 0x10ec13284f6882f 0x20ec36b81b701ea)))) (q (q (q (w 0x11fc028841709aa 0x18c220bc49f0902 0xadc00c441f8606 0x11b62988168856f) (w 0x1892249c1010e29 0x94c30040898112 0x130e3f986108983 0x87a26bc12509a5)) (q (w 0x1fac27f44e180e2 0xe04197832489fb 0x13dc19b84ae8a37 0x1b522a2c4fb0a6f) (w 0x222a9c4811122 0x2bc07140398072 0xd401c406780ce 0x155604680e08073))) (q (q (w 0x2cc00445819192 0x78c02689668b1f 0x192415286428b37 0x17160df82388b63) (w 0x99421d8537122d 0x1736132891a8a6f 0x12ba2efc32f0641 0x113c221460b8fee)) (q (w 0x13e427b814905de 0x113c0a446318db2 0xcdc27d81590886 0x13d2357c631053e) (w 0x6dc2e246cb9256 0x12b630584ac8b8b 0x1602305c72f0c69 0x15544d8458180de))))) (q (q (q (q (w 0x240f18017001e 0x1bc01380af046e 0x1b6e2c584808dab 0x18ea37ac5170805) (w 0xc6c4ec441f883e 0x200c00b89cc8df7 0xe3c40982e08dfb 0x1c0608581e28dff)) (q (w 0x1c0e10a821b01e9 0x11a2382c45b13b9 0x6ac11d47098996 0x274401e80e28e1b) (w 0x1c363b7870c8e1f 0x8f23a1c4210785 0x1d5e05980df0046 0x8ea3aec1ab0481))) (q (q (w 0x13da3afc0df1366 0xeec3134763893e 0x1d7e3ab875e8ecf 0x17b23b8c2570525) (w 0xbbc22145ed8606 0x1dee13082388eef 0x1a423bfc48b113d 0xc0c32b47838606)) (q (w 0x86c14b47858cee 0x13dc3bb84f88f13 0x135416188748eef 0x21d426c478d89a6) (w 0x1e342588335053a 0x1e5e1f384608f2b 0xa423cec2671321 0x112c201479f84ba)))) (q (q (q (w 0x98427b440388d2 0x49423447a58956 0x1eae10d879e8f4f 0xde23d9c1810f3d) (w 0x1e2c1e747b58596 0x233400282ba8f17 0xb0c20247b9864a 0x14aa094c4cf0252)) (q (w 0x4d42074405826a 0x9d40798276899f 0x9de105893c84eb 0x191a295c73b0d0d) (w 0x82c0ee46ed8dda 0x113422b84008f7f 0xeec35e85e28f83 0x1f0e04f89548d7b))) (q (q (w 0x1f1e31e835b0bd5 0x17ba3e7c20b09b1 0x1f4e34287d186b6 0x6b22cdc0770b35) (w 0x6f423e87d780a2 0x1fae3e986668fcf 0x219a3f8c1bd03b9 0xa423f9c34f0582)) (q (w 0x6b23fac17904de 0x1fde0f081dd0092 0x11da3ffc06f0129 0x200e185896510fe) (w 0x3d2406c72f0da1 0xb0426c4817842a 0x4fc4e84825869e 0x225a41cc23b047a)))))))) (q (q (q (q (q (q (q (w 0x13c28d48438692 0x1f463e886668a37 0x1ff22a5c5010a95 0xec44b247fd8a06) (w 0x1c0604187009093 0x14da42fc27d1169 0x141c3cb453781e6 0x20961b088248f2f)) (q (w 0x1b0a2f2c3b30bc9 0x140441f45078a0e 0x16361da858c8d87 0x1b4a271c50309c5) (w 0xed42b546d38766 0x20fe28288e88ad7 0x1aaa43ac3b51161 0x92435346ab8a16))) (q (q (w 0x110e0ac844290f3 0x21fe014838305c5 0x12ce44884b30901 0xf42441c00d118d) (w 0x1d6c14848938776 0x22762278610912f 0xf4a44fc2010521 0x1408943d3854a)) (q (w 0xaec1aa48ab835a 0x22c600681e0915b 0x1842052c0a512cd 0xc0c32d47058e0a) (w 0x1dc4728966916b 0x33438e888c9183 0x21660738858819b 0x12021f6c59307d9)))) (q (q (q (w 0x47c3fb459387c2 0x23160738996911b 0x77a463c1c509a5 0x3d2466c4d3037a) (w 0x212433348cf8402 0x235634188498ce2 0xd4246cc2cb0825 0x5fc13b48dd8662)) (q (w 0x2396023823a84ef 0x1d4c3d7c7af0475 0x1f92474c25701e6 0x6842a947e58302) (w 0x12cc08483c29203 0x11042568936922f 0x24ae1f28468923f 0x252e49f811f11fd))) (q (q (w 0x8e2018c03102c9 0x8e24aac17703a6 0x66407a4965825a 0x25be0bc893c92db) (w 0xa424c1c3310961 0x5c612b875302e2 0x12223a9c4590785 0xc5c23f4991809e)) (q (w 0x218e18b88629343 0x90411e826312d9 0x23fc00981de934b 0x25b40ef49a78342) (w 0x13e24d9c013020e 0x20124dac54d0a36 0x20161a88357057e 0x96409e85a10a6d))))) (q (q (q (q (w 0x26de1c083208a6f 0x1ddc2a28963095d 0x22c600788b092c7 0x12c60d081990961) (w 0x1512023c0470481 0x25b24e0c96302ba 0x27160ef81e10212 0x152a4e3c2310521)) (q (w 0x139a2a5c5010baa 0x1f3a2eac3770efe 0x27261fd877f92f2 0x273e269897709b1) (w 0x7d41ad80610d69 0x205c10d84d28d6b 0x83c07a481789a6 0x5224ebc20513a3))) (q (q (w 0x98411d49e38832 0x87e10f84d493cb 0x9fa4f3c07d0011 0x23bc241427f8df2) (w 0x27a610380f48df3 0x188632d81010c41 0x1b324f7c5330d99 0x2041b649f98b8e)) (q (w 0x10343c9816c93f7 0x133c2da84728f27 0x27f60ca85b58776 0x1f3623987cd02d1) (w 0x119c26984ab01e9 0x2196432829102fe 0x40421ec1350879 0x250e1f28942940b)))) (q (q (q (w 0x9ac503c26f01e9 0x11a2505c8651413 0x21941fd84d309de 0x134a432ca0b0302) (w 0x4d43ef4a0b893e 0x196416586708fbf 0x85422080f4941b 0x2192507c8650436)) (q (w 0x97427b4a118e06 0xc60a580309427 0x5fc432870909ed 0x1c265078a1104de) (w 0x283e30e81350c51 0x13fa508c26b0525 0x4042364a1593de 0x204c402838a942f))) (q (q (w 0xb0c34f4a19862e 0xb6c3f942c18582 0x120c1ec80490012 0xcdc41b88630d3e) (w 0x200416082a112a6 0xc5c1c588131432 0x200628185e28583 0x23423b9c1010ee5)) (q (w 0x4f42d04863833a 0x64e0c981d092a7 0x286637684ab0e7d 0x76011801d05a9) (w 0x1b3431481010d11 0x142434c42d582da 0x7bc4454a1b8a16 0x287e0d08482943b)))))) (q (q (q (q (q (w 0x28862c584210291 0xde23b5c0f30ed5 0x1d7c06e496992d2 0x288e03981e08ebf) (w 0x103a512c46b0fed 0xfc42694a278b5a 0x92c28280c29453 0x109c51388008187)) (q (w 0x22be45784fe8a0b 0x1aca41fc033107d 0x13942e98a2b8066 0x12244488320945b) (w 0x1c7c39a85d4945f 0x128c10a84d48bab 0x28762848a1c9463 0x23e0df81c3011d))) (q (q (w 0x12720e1c7eb0d6d 0x6e43e54a338656 0x23de24588f68f97 0x1a9a0e1c0330385) (w 0x28ac2a74a358066 0x127c27c42818502 0x28e627684d0946f 0x72a4afc0e912bd)) (q (w 0x236c27245758aea 0x85414948db899e 0x13f609a84fc9477 0x28cc23b4a3d8316) (w 0x148c2df83bd08e6 0x105a1dec5130a2a 0xfd440b43c18782 0x4be09781688a2b)))) (q (q (q (w 0x148e22883c707c5 0x153a2dfc94309c9 0x8a2202c283080a 0x6f43ca4817826a) (w 0x6fc27b49438f1a 0xeec23b4a338382 0x282c1618940947f 0xb0c46549418e4e)) (q (w 0x29063938a0b146e 0x12ac20082c309a9 0x66c4684915922a 0x291602c80929487) (w 0x77221ac5a30869 0x24a22d1c1b9037e 0xb2c3ee49298346 0x291e08287f68fbb))) (q (q (w 0x82c1f8817d10d1 0x55e0ab80d282fb 0x8ec120815504f5 0x292e15182fe9493) (w 0x17ea526c1eb0509 0xa943d6425384a6 0x24f40a9882a8bf7 0x12c2528c96d149f)) (q (w 0x140c3404a53866e 0xccc161836c94ab 0x136252bc4d509a6 0x127c2e74a5986da) (w 0x99413080f494b7 0x40415286bc94bb 0x1ebe3d782388d7b 0x234e015841d11a5))))) (q (q (q (q (w 0xd4a38ac0f70e29 0x4243fb43538576 0x21e643c860094bf 0xa1407b81e503c1) (w 0xfc426c4a6182da 0x29964b6886894c7 0x299e07a896d13c9 0x254a534c0030575)) (q (w 0x142c3534a6b84ca 0x13f4155816e8d4f 0xaae27f8533026a 0x19fa536c4b109a9) (w 0x4340044a6f941a 0x14cc5304a718786 0x4041e94a618aae 0x29ce1d084fa87a7))) (q (q (w 0x28605080a30a21 0x3d2051c13508d9 0x128c269451184ca 0x11ee23d84d294eb) (w 0x13ea53bc0e90525 0x54c07a4a798752 0x224e080889294f7 0x9744b1818101e9)) (q (w 0x29fe137891e94fb 0x270e27f85331385 0x1eee32c87090f75 0x1dda540c26b01e9) (w 0x1202541c0f304d6 0x1b3432e4a85838a 0x198c181869a950f 0x2a2e04581e09513)))) (q (q (q (w 0xa42546c1270f3d 0xa943454a8f82fe 0x49c47f877e9523 0x2a4e10380f1023e) (w 0x1fda373c2070dcd 0xce402a4a958b46 0x2a02067c0cf01a2 0x34624f8a370d96)) (q (w 0x1f0254bc9930b9d 0x2a6650587270586 0x1c9c4c983ff06d9 0x295c0684a9b9416) (w 0x3cc53f4a9d893e 0x24fc2d3890094ff 0x9644a9493f8896 0x2a860068822953f))) (q (q (w 0x2762551c185113d 0x2a960f08357002e 0x2a9e3df83e10911 0x1a7a23dc3d708f5) (w 0xf8a34fc7cf07b6 0x1a7c26481d90696 0xc5c553847b1342 0x3cc0e28aa288f7)) (q (w 0x7741f084b30902 0x8044f4469f8896 0x2a8e1a484889343 0x21b2553c29f06dd) (w 0xf0a48bc0f1122e 0x82c4808aa987c2 0x2aae0d081df1046 0x2ab603d80830011))))))) (q (q (q (q (q (q (w 0x297a1c4c2c70711 0x9dc5324a5f81e2 0x10c44b64a658416 0x6644744aaf90d2) (w 0x238409483e291d3 0x74c09d8009056a 0x4a611d823d033e 0x74e10380f11391)) (q (w 0x11a2470c26f151d 0x3d44e4c44102fe 0x1c2437a85a71486 0x81c3d946f58896) (w 0x11fc23d88428f67 0xf741eb8a9d03c2 0x127c505872707ea 0x11ee4ba877687bb))) (q (q (w 0x127c393884308fd 0x2526137894892eb 0xd441ab82bf06dd 0x2ac624f878c951f) (w 0xdbc14d82e31011 0xace00182b31362 0xa42559c1e30a42 0x2ad60ee8869023e)) (q (w 0x9bc21d84ad1291 0x1f2446e84ae895b 0x81c4d38008895f 0x290c41e80f51186) (w 0x9c22e8a9f0842 0x9742d081a10476 0x78408f896c8f93 0x299246ec79f03be)))) (q (q (q (w 0xd2c15c4a9f83a6 0x5740c2434b802a 0x1f840c588da830b 0x1acc42d84fd0ba6) (w 0x28e07b80a291b7 0x241a55bc3f10f9d 0x44a55cc97b038a 0x22ac3fb4abb802e)) (q (w 0x2a2c48848ab90d2 0x82439389411562 0x173c38e80d09223 0xfcc1eb836706ca) (w 0x1c9c24f891107ea 0x82443282091416 0x1ca447480f481a3 0x23fc08481a108a2))) (q (q (w 0x68448b869e86cf 0x2ae4269469f88a2 0x22c400447298efe 0x37407080a710cb) (w 0x2408683469223 0x38401088649517 0x3a4052806f01ba 0x6b40dd8716814b)) (q (w 0x3a403788c103be 0xa5c04786ee835b 0x1bc07480a50526 0x29601d845c811f) (w 0x6ee00281130b35 0x3822cdc26d0e89 0x1bbe04081bb078a 0xa6c38bc44508d1))))) (q (q (q (q (w 0xfec390874586da 0x299413b87bf1296 0x2244040806f0416 0x23a42d38aab0966) (w 0x2ae60d0844b0892 0x21fa54fc44b153d 0x1c2453f42e985d2 0x12b607984ac90ff)) (q (w 0x2392466c2051199 0x142c14248e58092 0x5f61fd817c94ff 0x247a0e9c70903a5) (w 0x69437c491f81e6 0xed61da86bc8df3 0x1b9235ec20b0efd 0xecc3da46e581d2))) (q (q (w 0x5c610081708767 0xbe21d8c3b11005 0xbbc234477f804a 0x1ed6188838d075e) (w 0xac401c2ff08b9 0xdb415f80090b92 0x1c841b3878d0942 0x96412088ff134e)) (q (w 0x12ca15fc1a10476 0x95c15f869f0e86 0x36406a823b0482 0x68407481df1146) (w 0x8ec06a8aaa857f 0xafc4d0828b12a6 0xa7c47d42bf8342 0xd9e37f8323065e)))) (q (q (q (w 0x34259c77f0011 0x2dc06f80dd12ce 0x2dc37e880c8e43 0x2237ec08101ae) (w 0x8c0cf8129014a 0x20411e823b1136 0x444e640a58da2 0xe3c53c41299106)) (q (w 0xd1c0a1802b0886 0x1f8c254836d0536 0x47c09384d309b2 0x8ec52780f5033e) (w 0x3a4073825d11be 0x3d2221c7090f3e 0x25ec4e0474382b2 0x13dc0de886891f7))) (q (q (w 0xd643ff87ea92cf 0x9ac4bd889e8fff 0x28bc2108aa8939b 0x35405b80af03c6) (w 0x9740d085a10476 0x21c420a83c294f3 0x127c54e8a571536 0x54c0a443dd87ba)) (q (w 0x1fac10487fe882b 0x28461008a108fff 0x201254dc4650529 0xa4417780a50a36) (w 0x23ec2a283c709f2 0x9744e68081095e 0x434159845c814b 0x1abc05b80af0012)))))) (q (q (q (q (w 0x208c2d0823b004e 0x20412e80a50342 0x27a446e42b381d2 0x3bc37a891e8d5f) (w 0x112412e88e90d5e 0x77c3eb8aa48d5f 0x95254ec9e90faf 0x9ac44f81df08ca)) (q (w 0x113443f8a9d0402 0x1bf452742558d5e 0x7840ef88dd033e 0x81c4604aa98102) (w 0x20407086ef078a 0x844608864878b 0x1bbe04080dd01c2 0x9c427b81850529))) (q (q (w 0xc5c0f180bd08fa 0x840048883001e 0x81c04080dd01c2 0x109c33f40218dde) (w 0x19643cb845310cb 0x12fc2e583030b56 0x276a2e5c6a50cfa 0x172c342488388ae)) (q (w 0x1a14343848d1106 0x199c3e986830b97 0x10ba555c68101d2 0x118424c849703fe) (w 0x236a217c4bf098e 0xab4263c251084e 0x16ac354842f0d4a 0xafc31a88010bc2)))) (q (w 0x18040b386811556 0x1f4c2f7868501ce 0xab6343866701d2 0xbdc16382f91419) (w 0xa941a1856d0ac6 0x24333844d0cb2 0x16406a807d00ee 0x2b6c4490cfe)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(14,71333560143779537324466315),(16,42041764586507857577563718332718514322),(24,39216972464638635146480076288618102922),(25,95),(28,11745247375),(35,842270998262898835),(51,102814606057614),(58,972895730301067417),(68,126456051392551),(71,9298028310144627433625),(80,1824007880823758854),(81,6161789040201474465839),(82,42041866003515193292193574532721074350),(97,562985691509047338),(102,9335146996416430424203),(103,465519862336850895076083253388),(104,9335174031207864656025),(109,5111736730875826035725387250909340),(118,222104838832168),(135,1121523865128444088),(136,1035929631336022183),(141,108816532174566936611143750),(148,73148055835457595490033799),(151,1360119526213394470),(155,32340684347767820887670790),(162,1139547611231699154),(171,66497856833793073716871316),(177,1139547610090455154),(184,7121285486199667286183),(185,869298093920878735),(190,75264524651099022461124785),(193,139102919409821),(194,1080994214576505000),(195,131954281685166),(196,7933050325029493072014),(198,17833685210871661313736710),(201,11437247068317056942099),(214,8929093428670436401305),(217,7626502961104250170341420817875020),(221,8486326528306989760659),(225,74961296707188076745490488),(233,9187568552321285021865),(235,34760417613448189867057194),(271,616567892008974100318041473176),(297,7600761188634916823101),(298,42041866003515495376074525600069828758),(314,1135012671898730652),(315,9187564022332975931565),(319,4722659249834531610662),(320,70373106745400),(323,4243233054552609906714),(332,26374471756),(341,455617247536115730158467899439),(342,41875712499082459120334435632548659247),(343,76473192009122789901680778),(344,1040450275608486035),(345,42041865998561619045247274197794013345),(347,569517103203583678677785886855),(348,977398780709625990),(350,1049465171377447046),(351,5111768931522758894287151170961569),(352,1094502817254269082),(361,932357836096258187),(362,11142887389289425362991),(372,128657693171867),(378,1974374),(380,599229175598864247485581377675),(381,130873009199294454394380330),(414,11437499272096421175334),(419,101167352037514),(421,119310837670039),(425,569517707998579937309006938246),(431,119311441690777),(435,599233709255209296722970951818),(440,46),(445,1878064824006098994),(452,990912328638873675),(461,55010368007506331573805098),(469,138553297944732),(470,131957167341614),(472,34760233285634986286137366),(473,12765628834750780792858),(474,316947410622438421332469669935),(475,13651113095330943262770),(478,61479310120983581885907971940762877992),(480,9335174031210683621558),(482,599232500181721142918775160992),(485,176474770718758),(489,108202698242195238399959087),(494,626472924476754926023403298968),(502,4427691511729749327912),(503,1121530461929537689),(507,9335174031210079281335),(513,9150670557825929183400),(514,4722848403767928774703),(516,11621966739224950030378),(522,1053939631262097546),(523,9335174031210683580598),(527,131955221282874),(535,7627097173532180577970737516314649),(536,1085473625619234989),(537,37480722275684918531293224),(538,37480832969660159670714408),(542,3947873480190435123238),(545,344407132454231551289568326520966175006874),(547,8486470663288824971407),(566,576512432504389670),(573,9335151511563211866289),(584,1089992620221554834),(585,576517383460937775),(586,8117553791813956362419),(589,1139544311555875029),(598,9335169527061300125869),(599,9150688575523980214422),(600,9298262511619103187123),(601,599229175598796675348692066438),(608,85770296107069),(609,11437765008663691845682),(611,4928942484120514279424217441493021),(615,13355929156955920621615),(619,1121530463204548777),(624,64986847187276621310918807),(625,75263602093181567148851260),(638,38689574254271261716135983),(639,28992077918),(642,4612194984015730294826),(643,4464634545523806421080),(646,213856219643910),(647,9335151499467107565724),(648,1139514622124392616),(649,213308745809960),(650,9187577554022981533865),(651,128107534688406),(652,9187577558973267247304),(653,133055739748507),(654,2842939),(655,3547451),(656,8486326530506415587462),(657,1089998668676251814),(658,1360143716006092842),(659,3318099),(660,96218006110347),(661,16913465473),(664,20335034462),(665,3547439),(666,106115020226720),(667,76473708734137883092770989),(668,1080970025589129376),(671,3547447),(672,7121280982050149761170),(673,113643749955257344492765209),(674,9335169527061367193780),(677,4612231017210527318076),(678,136355885244595),(681,9298276039463032791218),(682,977382834233852046),(683,3547457),(684,4722789852024635015190),(685,27179778124),(686,1441220604597854264),(687,378344153630998568),(689,3481935),(690,1544791853705740358),(691,3383639),(692,1544798451580813394),(693,34760417753075723381891146),(694,40214035463103046056355569969526456408),(695,3514711),(697,3383643),(698,1562779860714536998),(700,3514715),(702,2454458798286921186300601679102022),(703,837771247530205330),(704,7933045809333962743950),(705,11622025295916583190588),(707,173176235835430),(708,3449191),(709,1859759),(710,2170475350252355925755882562535503),(711,102814740267142),(713,1099011915244781735),(714,3383659),(715,131954280882240),(717,1085473624679514269),(720,1094478076094898346),(721,103916131229862),(723,1974499),(724,38690090848700109802897464),(725,3481969),(726,3481963),(728,8486466149785069477952),(729,24897773610),(730,287236849716500806075570077743),(735,940909692278138368193603641404),(736,28723642462),(738,102816753819818),(739,3481903),(740,8966176068551893532811),(741,9298275976233664520280),(742,76473487157030168680571050),(743,9003105606939157643476),(744,824256598411174023),(746,69290938346567771454956415572857290778),(747,113809789468811),(749,576522881959002206),(750,972865490711117959),(751,995415378779332754),(752,28186771550),(753,28455207006),(754,38689869442725882091987023),(755,23287824478),(758,113259899133976),(765,108202661326189092844003375),(769,8486340029205837258813),(772,105558351282222),(773,10402971706),(784,8486430115490425069607),(792,9335151508261589835914),(808,136352327802993),(825,8486484158686758821927),(838,8929260079443331440723),(847,5111781311830473302099378235170990),(848,2029367053930761338902),(849,2941231),(850,136354877808745),(851,62128715735100),(852,3449209),(853,4464621029226359300152),(854,3383599),(855,5132063720829071766905652126269590),(856,13872496542763753201752),(857,27717009502),(858,38690090808156164995727385),(859,4722911482202540408888),(860,3383611),(861,3481959),(862,76171514204269011489185972),(863,69519986937908557633470598),(864,4722911475605470642232),(865,4612231017210527285304),(866,1974378),(867,166033168457775),(868,100617260548135),(869,139104597278893),(870,166033436925999),(871,1094477525801844870),(872,118209782169742),(873,4722848418613416312911),(874,64986662719836433367130265),(875,837771247731761298),(876,139104596893867),(877,134156727500975),(878,1121523864993988761),(879,1139547611231568050),(880,869296444452176025),(881,1121530463808848073),(882,118210453250190),(883,1085473625350676640),(884,3449143),(885,3416379),(886,16913006721),(887,118209849516192),(888,1139531664957218976),(889,106115288629401),(890,626471111014243031384363171990),(891,28521652262),(892,9003105611335123452051),(893,73450730012249808406995078),(894,599227965676834873488524402834),(895,8634062630277010899082),(896,968374537145409671),(897,136902151184556),(898,1966126),(899,14698111110),(900,139104932995265),(901,4464634531777360658457),(902,73146948904731627220058258),(903,7600864798369482096774),(904,3449175),(905,36573880323514957748928556),(906,91817811623983),(907,76171219020335035855536300),(908,29058523174),(909,869298093920985248),(910,139103053766856),(911,3416445),(912,8929210537654112149664),(913,136352328237113),(914,106114953126063),(915,1139547611231617208),(916,5111783787408652634993281514004654),(917,1139516821147631770),(918,842270997189091467),(919,12550627462),(920,1085473625686343855),(921,1139547611231699122),(922,3416411),(923,136352327803005),(924,1139547611231748312),(925,16644055165),(926,16644964481),(927,16644571265),(928,8486331036855090684078),(929,130304208887976),(930,41875570507365394138988525701561680024),(931,1139543209829310624),(932,990912328639307915),(933,68725785501725),(934,9298212941231439749181),(935,121508115734677),(936,128650578813027),(937,15705333935),(938,138553096110173),(939,103366643679371),(940,94905289007684416478355482),(941,1116994424628682904),(942,73146911988722732079726738),(943,103366643679386),(944,3449203),(945,1139547611231781052),(946,118208037339289),(947,8486321992267675230262),(948,986406530055766216),(949,1116998273120706712),(950,5050894460773731803735194545209366),(951,102816753819802),(952,869297544769216672),(953,3800281511003225972778),(954,34760565381055563587575855),(955,9335151511563211866284),(956,8633918497494601515146),(957,1139513522210095274),(958,1918659564040838266886),(959,599229175598796675348692066443),(960,3416435),(961,131957099675727),(962,131956026753114),(963,1360145915297783846),(964,1121502421899878560),(965,35063091988392191936053318),(966,9187577558973266985127),(967,24897773606),(968,576496490458243114),(969,3984978658962427994150),(970,623997044361407791257462669479),(971,1657391190910009447),(972,120410617757883),(973,995401083450040472),(974,1139531114798727325),(975,1139516821147680944),(976,76171218835662161023672476),(977,120960977617083),(978,1139547610761617589),(979,1085497268139139241),(980,10335928343),(981,9335174003719671251113),(982,13208332681418425950255),(983,8633923006042299809964),(984,113810192121991),(985,9335137974922652344489),(986,41875570502409704899132764465868800154),(987,136350246838327),(988,4908912642396202648349303235002568),(989,139104932708545),(990,1441222257623441463),(991,1121502422369714342),(992,128106997809320),(993,38689094629935189449990173),(994,1139531116342493384),(995,9150422813659485626426),(996,5132051341127000919071551087108270),(997,139102986346675),(998,35063091961341453690814502),(999,1121523865061171383),(1000,117657945710681),(1001,136349643120727),(1002,1634839654044090394),(1003,4908912641489139218137072927146134),(1004,31131758528153741401669642),(1005,139104060407989),(1006,109411771653779054783848495),(1007,32644945066126123295170586),(1008,3416427),(1009,1103514963975757970),(1010,1085473625686335657),(1011,134704335896755),(1012,35063092006408789468790858),(1013,136353804386393),(1014,120409074057386),(1015,13892731023),(1016,1103483076057931942),(1017,8597218685024632193230),(1018,1139516820946280621),(1019,8929061902373466046630),(1020,83568722632727),(1021,1139544860908855483),(1022,14020088508102268911676),(1023,9150548936995349200985),(1024,233104854622302),(1025,72544183289043224811126926),(1026,995413729243398294),(1027,13208386729563971436582),(1028,113813010833543),(1029,972895728220422279),(1030,968376736503939206),(1031,968389382498336903),(1032,2066283060076317294614),(1033,120410617782426),(1034,121510196502728),(1035,11585037196439035723823),(1036,1616823056242884630),(1037,136904768684149),(1038,136355885326525),(1039,74960522106096258303393944),(1040,131956025802831),(1041,1094477526070509718),(1042,1121514518809747640),(1043,1094477526070542490),(1044,869298094457823392),(1045,869297544030929050),(1046,106115221528736),(1047,139104060383445),(1048,3800277004654618165270),(1049,124258908258418),(1050,9039899997201130422428),(1051,133605831188693),(1052,6936818041062713122950),(1053,136905573990569),(1054,1094498968359362743),(1055,8389140539),(1056,4722789871818260496410),(1057,119861331779735),(1058,8634067138824709456076),(1059,1441220604597829661),(1060,12618554848791562485782),(1061,1135037413930541228),(1062,120409141239986),(1063,134702725243050),(1064,8080624277618901082254),(1065,287236849347507371761057022026),(1066,1099011914909311159),(1067,1035925232752582790),(1068,139101174431901),(1069,27918336094),(1070,4722789853673566847002),(1071,977399328853729337),(1072,38690090763120168722120729),(1073,1139544311555645621),(1074,128651249983597),(1075,8486475169637500305608),(1076,8486331036855090659496),(1077,824256049930616982),(1078,869295345343209638),(1079,1121530463808970968),(1080,1139547611231781084),(1081,75264598406563314047271062),(1082,284758853980834210783664201807),(1083,9298276039463033012434),(1084,702631916922740795),(1085,38689094629935189986861085),(1086,1049444828667314345),(1087,1139543762806513837),(1088,10738647179),(1089,1892465),(1090,101167352135815),(1091,1121530462130938039),(1092,16107184193),(1093,70375052943416),(1094,73146875104243433854083241),(1095,990912328303599755),(1096,133605831123122),(1097,108203104088588605979025455),(1098,12282159242),(1099,74960522106096258035064984),(1100,133597307232307),(1101,1053937981860438159),(1102,1974318),(1103,869298094457921712),(1104,134156726722611),(1105,133603012305043),(1106,1139540462862344379),(1107,12618523288958145331287),(1108,1094492920239800467),(1109,599232499111769452597506064552),(1110,69521204589668203077222534),(1111,4722789854223926640666),(1112,101167351849095),(1113,113811735707783),(1114,126457662546022),(1115,8855306451275415355552),(1116,1085473625619144864),(1117,120960977551387),(1118,9335174027361318961352),(1119,118761685434451),(1120,101167351988371),(1121,1035943925054292115),(1122,106115221594269),(1123,1121523863249158325),(1124,118761685926041),(1125,139103053611165),(1126,1121523862846480534),(1127,869296445190406312),(1128,1139544311555596466),(1129,130305953980587),(1130,12618662937388286410774),(1131,1040450275608510665),(1132,13355924648408021327914),(1134,76471679376112044857458838),(1135,1139516821147566234),(1136,1139543209829400749),(1137,8929066404872709161106),(1138,103366643605651),(1139,11806479223652350386217),(1140,8633945524040772264110),(1141,1657454963591094376),(1142,1094478076094881962),(1143,1053958323832209555),(1144,73148646126798443791212718),(1145,70729097265498520244568235),(1146,8929264583050610270409),(1147,1666466566462398514),(1148,9335169527061703000269),(1149,626472622208523650349258907822),(1150,599233709292125307270466224332),(1151,1094477526137757862),(1152,76171477315281164759933111),(1153,127008090284167),(1154,972895730502123655),(1155,1121502422705299632),(1156,1139544862318362829),(1157,8929061901822569136274),(1158,136903762043084),(1159,136903761952921),(1160,6789226065828391338130),(1161,9298280542513911234761),(1162,626472924366146514227314466984),(1163,623996742166819333808791634089),(1164,1139547609687875765),(1165,8929070911221921120426),(1166,4722888963654916227154),(1167,9335169527061702738093),(1168,1121523865061089449),(1169,1121523315305275561),(1170,1121523865061040297),(1171,8892303539259110441160),(1172,1094498968963309715),(1173,132506990280809),(1174,9335174031209609765079),(1175,120409141239978),(1176,1094478076094898330),(1177,12322906978081263181894),(1178,1121529911972421813),(1179,1139544862318100653),(1180,76473745663681218024734920),(1181,76473745663681217957617864),(1182,869297544769175725),(1183,623996742166850855707648311464),(1184,76473745663680668939780273),(1185,623997044361407791257462661287),(1186,9335174029561080512725),(1187,9187564044322335940742),(1188,1139544861915488429),(1189,73450729886136926427553966),(1190,995415378108162204),(1191,1139516821147631786),(1192,1121502422705299616),(1193,8966176069101918019757),(1194,465521978879489530049099808910),(1195,1094493471136735379),(1196,1094493471136465043),(1197,851282596369686674),(1198,106115489988765),(1199,106114684625049),(1200,1089990971155439762),(1201,626472622208523650349258932396),(1202,103366643826731),(1203,5132034006942586749124248197251240),(1204,232760536037143348928926007322),(1205,103912439529537),(1206,842273747646120104),(1207,869297544769167533),(1208,1139544312226742453),(1209,1121523865061171369),(1210,76473745663672971553079447),(1211,1135041812513890484),(1212,76171514204269013099806900),(1213,131953543487662),(1214,100616052613262),(1215,4612231018311314153512),(1216,104575551798932480008347677),(1217,1135041812513841332),(1218,972895730904776839),(1219,846779546028163211),(1220,20268277807),(1221,73147133372170714242826386),(1222,1058448728715903115),(1223,102816485294234),(1224,1094498966211616915),(1225,133605831155925),(1226,981904030141407378),(1227,869295895300276381),(1228,1121529913046163637),(1229,972895727750660231),(1230,103366643761299),(1231,29058523178),(1232,106115288719532),(1233,968391031765778567),(1234,6899906535768945041562),(1235,1094477526137757831),(1236,1139531116342476954),(1237,20268245039),(1238,1630433364417462314),(1239,1103514961828012178),(1240,972895730300936330),(1241,6899911046515666509959),(1242,76473708765672976156090523),(1243,8154424767462272884882),(1244,31133455732197912253612054),(1245,199564514902054),(1246,3984978658960616013862),(1247,24092467238),(1248,626472622208523650349258932401),(1249,837739906616508463),(1250,8523238036351483216022),(1251,7121285486749288890539),(1252,1139543212446720173),(1253,6899906535768877908119),(1254,9335133471322756522158),(1255,9298280542513306992820),(1256,1121498024323219628),(1257,8966135548799832473746),(1258,9187311815255613776028),(1259,136901614297260),(1260,8486470663288824971398),(1261,1687665),(1262,1966286),(1263,175),(1264,1094498968963571890),(1265,1067448780742549642),(1266,1139513522210095258),(1267,100615448576138),(1268,869296445190471852),(1269,14429642890),(1270,128655343083563),(1271,238051448545327),(1272,1630427866859126826),(1273,1695850),(1274,128646820257835),(1275,11585609153591711752218),(1276,233653402034223),(1277,8006841801074392891543),(1278,287236849716500806075570118703),(1279,1925326),(1280,270248416591077418),(1281,481918149437308975),(1282,32342565974218931517669423),(1283,1139516821281865896),(1284,139101174472872),(1285,1139547611231748280),(1286,119860592730187),(1287,8633913996085943459883),(1288,1139516820879220896),(1289,1139544861982597307),(1290,576519582484226095),(1291,4722830405312002252842),(1292,134703060787329),(1293,136355549028417),(1294,66526762246199),(1295,1099011913835569335),(1296,124806113878154),(1297,828762947891437703),(1298,6863017558368784269427),(1299,1914089222441812010),(1300,1121530463808970936),(1301,3383424),(1302,576529479565672508),(1303,8966135553199758000274),(1304,1121529912375124149),(1305,139104060121269),(1306,8590467132),(1307,1139547611231649980),(1308,9335174027911947329752),(1309,1121502422705283232),(1310,54104153276174366415478831),(1311,13651108587333000773682),(1312,9335174031207529119901),(1313,1139544311555612853),(1314,972878684850651159),(1315,73146875104243433854066857),(1316,76169411027718040785748122),(1317,113813010628679),(1318,1441222253865263145),(1319,869297544769151130),(1320,58337570707452373815853210),(1321,9298262516566905512115),(1322,16107184253),(1323,9187577548526832779416),(1324,75264192524147749270519960),(1325,76473745663672971553325268),(1326,139100906021032),(1327,8929264565456276480169),(1328,15975704609036243050543),(1329,1121528813870317752),(1330,616566985831122729758635704488),(1331,9334894775044209442970),(1332,1035941177416278155),(1333,9335147005211651268781),(1334,623997043402050974995499638963),(1335,128657491869771),(1336,8634098644228005576842),(1337,1139540462795194525),(1338,1121529913448792245),(1339,106115490054297),(1340,76473524172121553822474401),(1341,98967926169768),(1342,5132063721132004198084110181605548),(1343,175929444278328),(1344,1139516821281800360),(1345,9335151511563211907253),(1346,1094498966950027442),(1347,11142887376088306507823),(1348,138554572914812),(1349,1040432681274458250),(1350,9335101946125633388713),(1351,9150553451042148909206),(1352,8855473044873370263623),(1353,76171513983567890065268905),(1354,8929075414271926919334),(1355,9003105606939157668054),(1356,9335174031208804188328),(1357,1085497815277732000),(1358,40213812359079028733242325650369773718),(1359,623997044361412274516326277294),(1360,8965959893569615552647),(1361,8966135552650069295255),(1362,69521167673662056447795350),(1363,1117012018358452376),(1364,626470807823458353403903008929),(1366,118209782145162),(1367,596756619291466620428480790696),(1368,76473745663680668939780263),(1369,2765610947132962244440455793507223114286825622),(1370,69520355917831526730317998),(1371,9187564043225643098295),(1372,76171292838815086467801262),(1373,1035937327380496551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2572502,get4 s2572502 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2572502 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19643388a0d0ad5 0x236e2b4833e8ad7 0x1bfc555c0070efd 0x2dc07188db060e) (w 0x113432c82a50ad6 0x1a0c33f83bb0cce 0x15ae33e84490ada 0x1c4c0c5814f0451)) (q (w 0x12fc27287a110d2 0x7e428f8397072a 0x152c2e185d303ca 0x94435986c309fe) (w 0x59c33e856b0c6a 0x3a42f780e70c02 0x112c3438683091a 0x199c07487d30d0a))) (q (q (w 0x154c06d414f855a 0x13f40c5844b0b4e 0x2ae433f863504a2 0x1a1c156814f0892) (w 0x53e073860102ce 0x106446e80d50479 0x15143cf88fb02ba 0x1a92156c9cd04ba)) (q (w 0xab40f285a91106 0x1a1412e8545084a 0x1a044e680e90fa6 0x19fc21480ec855b) (w 0x7fc24784530ab6 0x12fc32c830503f2 0x1aa423083030d82 0x7e62f185ab0bc2)))) (q (q (q (w 0x11440ffc6cd0cfd 0x13fc29981f90d4a 0x59c34082ad0c6a 0x3a43e985ef0d0a) (w 0x81c3cf41f98d06 0x23a43d980f4855b 0x19fa1cac25d123e 0x18d4224848f942a)) (q (w 0x59c0fc8449072a 0x276a0fcc14f0cce 0x285433f839588a6 0x79424581c289cb) (w 0x16418381e108fe 0x5bc1a1833f01ee 0x178c2f085c70e22 0x196433e8135054a))) (q (q (w 0x113422585a70cfe 0x18d427286810892 0x1f4c0a781f914f2 0x53e07486850cce) (w 0x10b418481910e25 0x133c48e84730856 0x178c2d6848d0776 0xab20fcc5e10ec2)) (q (w 0x237c3a1815914fa 0x19f2156c25d0a8a 0x2772184c67f08a2 0x10b6224842b88a6) (w 0x1ca421383e50bb5 0x1a1c1058a9f0d02 0xaaa2adc67f02ce 0x18042ad863504a2))))) (q (q (q (q (w 0x1a1c0a7820b01ce 0xbfa155c42d0cfe 0x5c22e88a505d2 0x23740f08a8b02ba) (w 0x35c30580af0166 0x1e7c112844301aa 0x1fda221c7090416 0x19fc22186350146)) (q (w 0xaac38489cd0416 0x1a041ca8167029e 0x28e0a782ab0e12 0x36a155cab9057d) (w 0x13f4340818b0896 0x9441058167098e 0x39c31a86870c02 0x28c155842d0cfe))) (q (q (w 0xf7206dc167029e 0x82c05180db01a2 0x16fc23040a3829e 0x34617d85af0bb2) (w 0x16406e87b10c15 0xa942b3865911aa 0xc2c358857d0b86 0x1ffc34186670ce2)) (q (w 0x1a0434282250e42 0x23e104808e81b7 0x123406d85070fd6 0x1a0434286830d0e) (w 0x53e2e5868081b7 0x53a155c8c11515 0x2cc155414f8fd6 0x53c037820901ba)))) (q (q (q (w 0x28c06d867d0d06 0x79452f88b6829f 0x1a0c343848d0386 0x28c06d867d0d0a) (w 0x6b206dc14f02ce 0x36e0a780db0412 0x3d40a7c2010ee1 0x1b120d6c6e71172)) (q (w 0x199c3f584bf03f2 0x170c3428687091a 0x6b431a867d0d66 0x6b4047844b0d06) (w 0xec2047c0a301b6 0x1d542a540db8776 0x6b634286830d0e 0x7e612c825701e9))) (q (q (w 0x56c12b8a9301e9 0x3c409386bc8557 0xafc0b388b6857f 0x23c051820b052e) (w 0x7140be84d2872b 0x22aa0bec20b0372 0xe540be86bd07e2 0x254414b82ab057e)) (q (w 0x28c0b3808f0416 0xa5c44680f4811f 0xa4c0bec25d04de 0xe56051808f1422) (w 0x10ec3a1896d129d 0x123a1eec5451382 0xf7431a80f5095a 0x28441ca8207052a)))))) (q (q (q (q (q (w 0x81c503808f0146 0x28c0478a11072a 0x1d1c37380f4872b 0x23c50883950877) (w 0x5f44a843958146 0x23c50883950416 0x28c414408f8146 0x16840a989a082fb)) (q (w 0xfac182855e872b 0x10bc182c499092e 0x18fc31d87c70a86 0x169431985eb0c7a) (w 0x1e5a1f5c6b30b86 0xc14360442f884e 0x19ac2f9835b0a86 0x170c50a86930d2a))) (q (q (w 0x27bc34843058d66 0xc1627f83eb060a 0xfae36083e71169 0x17b41f5835b0ccd) (w 0xc042af43eb8d0a 0x1adc1f48499092e 0x1a2c32f835b0d82 0x1a6434d866d0bea)) (q (w 0xc14228845307d6 0x8241ca88cf029a 0x28c14a829303ca 0x78a180c08f02fa) (w 0x3d21cac485114e 0xa54100844382fe 0x28c0be83010526 0xc0634f894a82fb)))) (q (q (q (w 0x12fe33f84fd0c69 0x47c43684c78316 0xa2418082430a87 0xc060b3808f02fa) (w 0xa2418080a3116d 0xa26216817d02ce 0x107a180c2591341 0x1b3434a441f88ae)) (q (w 0x5340f28304885b 0x8241808207119e 0x28c0be8289052e 0x8240f283ea860b) (w 0x114c0518289052e 0x1f0a1f5c30508a2 0xe5c286830f059a 0x157c02d805f0a4e))) (q (q (w 0xd0c19f80ed0a26 0x1c441f48499092e 0x178430386c10d6e 0x534136835b054a) (w 0x3d42fa868b0cbe 0x1a6434d866d0c76 0xc14228845307d6 0x79410382090602)) (q (w 0x28c1448535052e 0x16e0be808f08d6 0x28c373893f0c69 0x17e0b3808f00b6) (w 0x171c07a89ab0b45 0x28c14b815b0bc6 0x16c05186e702fa 0x11b407b83948513))))) (q (q (q (q (w 0x70c09a818b0916 0x199c33f87d1097e 0xf0c2f087110d0a 0x1b9c49f817d0486) (w 0x16c22481670146 0x8240f2805f011e 0x16e02d844b0512 0x90c12e8543052d)) (q (w 0x28c02d82070526 0x168453d829480bf 0x18d20beca1104ba 0x17c0be868109ca) (w 0x10ac051805b011e 0x28c02d8a110876 0x17e0cf800880b7 0x19fc33e85a5085d))) (q (q (w 0x1a1435986870d02 0x16c3088459011f 0x227402d861108aa 0x9b438d40a380b6) (w 0x113c48b88688387 0x11241e181a11202 0x23e215808e84db 0x7840cc810501e9)) (q (w 0x22da144c96f03be 0x47c45542cd823e 0x2040ef43018fee 0xc3e4bd8300860b) (w 0x26021cac4550c21 0x1ae42b9822b1142 0xfa60788a46872f 0x23e3408883011d)))) (q (q (q (w 0x180431a82510359 0x235c15041ad8d0e 0x10be226808e87d7 0x1d543388a0d06e9) (w 0x942dc87b50af2 0x24406860b08e2 0x604091830711de 0x7845578aa51366)) (q (w 0xeec04082250862 0x10c633e84490cfe 0x1adc48e8359117d 0xeec217843103ca) (w 0x19f4341867f091a 0x28c040808f0892 0x1bba217c0e70d0e 0x10bc37388b9119e))) (q (q (w 0xe22217c08f0146 0x24742098097060e 0x147c1dd81350eb2 0x1b1442d87e109fe) (w 0x9440d6854b0722 0x19f43418601091a 0x184407386350d0e 0x265a0d6c42f011e)) (q (w 0x10bc1e243898402 0x112c34280a3035a 0x278433841ad811e 0x13f4457818b013e) (w 0x180433f8251026a 0x18441e186350d0e 0x23c13680a30892 0x6b607380a3835a))))))) (q (q (q (q (q (q (w 0x28c2cd838901e9 0x112c04781ad0dce 0x23e047844f011e 0x16a2051c20707d1) (w 0x79410485e906b6 0x15144e0893d084a 0xf9c12e88e912c6 0x18341d6861b0c2e)) (q (w 0x16c309808f00b6 0x6b41478aa8835b 0x227c4f4426d811e 0x294256826d0f3e) (w 0x296047825d035a 0x53c149820707b9 0x23c12e80a5052a 0x5f41598a78814b))) (q (q (w 0x9c229814901de 0x6842d087c90476 0x296047825d014a 0x247c07a8201155d) (w 0x29e20d6c25d0fca 0x230c004807d0d5e 0xf0c11d8489004e 0x11240d085a102fa)) (q (w 0x97405287e5035a 0x35c4aa40a5811e 0x81c2a282ad0e86 0x6b612e879f113e) (w 0x27940b880d503b5 0x5e40bd89c112da 0x23c12e81ad051e 0x53c4e04179814a)))) (q (q (q (w 0x115412e8179052a 0x3d20a7c08f014a 0x23440ba813910da 0x11540d085a10786) (w 0x974052844f029e 0xa3c18740a5811e 0x18440ff86348273 0x2940a7c4ff0a66)) (q (w 0x227c0408a9c82eb 0x5d422984ad0272 0x23c052861100b6 0x28444f482928273) (w 0x23c0ba84ad0272 0xa2c38a8a948273 0xf1409c80a50c22 0x4e6052861100b6))) (q (q (w 0x11b407b808103c1 0x16c31a867f026a 0x143a0bac0a50c22 0x2a3c18b8ab308fa) (w 0xf0c24d808101ce 0x16c22e81750412 0x10ac04781390c22 0x20426381de82eb)) (q (w 0xa2c215861100b6 0x5d605281750486 0x5e630886ef00b5 0x5e410381bb0041) (w 0x4e4052861100b6 0x276a010c08f02ea 0x86340802108b6 0x28f209cc09f0765))))) (q (q (q (q (w 0x81c3f281df0486 0x18d404082550dea 0x23c02d84490cfe 0x29605286110042) (w 0x1b9c508874701e9 0x8422780a482eb 0xacc02d86108043 0x16e047802108a2)) (q (w 0x16c18489c30c21 0x5f202dc0210792 0xa5414989c1040e 0x16c0a78a1104ba) (w 0x1164047802108a2 0x86010844b0042 0x1ec2418335151d 0x16e18d89570346))) (q (q (w 0x208a047c1fd0d55 0x1172052c1a10d7e 0x14820a7c2df05b6 0xe320bcc19f00f6) (w 0xac42a8a2f09e2 0x172411d82410786 0x8f41328a6682f7 0x5ee0d0817a835b)) (q (w 0x6b60d6813b14cd 0x1d7a0bdc00702f5 0x17c11d41bb8152 0x7fe1e5828283b7) (w 0x8f212ac3130905 0xcec069426d92d6 0xa7419688ac81a7 0xc2c51f42ad864a)))) (q (q (q (w 0xab615689d88567 0xc260d188c30911 0xbe2187c4490c95 0x24bc0ed802b000e) (w 0xd6e4c381da8677 0xb7e00382df05f1 0xb121c4c0230da1 0x26421a4c34d0692)) (q (w 0xe24497404d809a 0x6443ec434d8676 0xeb6002890a8713 0x203a1e2c901134d) (w 0xf2e00289a3064a 0x175a094c0050251 0x129412a43dd816a 0x68c18d848884ab))) (q (q (w 0xabe0cf82ae87d3 0xbe600380bb05f1 0x2216bc2d7070d 0xc661c68319004a) (w 0x20438389d901c6 0x2455688a8885f 0xb5c4224431878e 0x684059872c85af)) (q (w 0xb6c17c443b901a 0x12661968844892f 0x152256c07912b1 0xecc33d4055808a) (w 0xd5225fc6950cc6 0x1a62263c011001a 0x1a12272c5010a06 0xaea280c625143a)))))) (q (q (q (q (q (w 0x2043688355098e 0x123e019848e8a4f 0x179a134c2691475 0x9444b445358066) (w 0x150e1658033013e 0x10441d982270ff9 0x1acc2d685790ba6 0x109c28188010b82)) (q (w 0x85446242278066 0x150e09a85428ab7 0x157e14d829d074d 0x1bb412584050cfd) (w 0x104c44c8374880b 0x1ae41658135102e 0x15ae01985950ae6 0x191c22784050c21))) (q (q (w 0x14ac24744058892 0x6043c4448f8c22 0x123c2ad80f50adb 0x112422780e70b36) (w 0x101634383ab080a 0x3d2247c033142d 0x9a62b6859b04d2 0xd4e002804906a5)) (q (w 0x1b5a2bec3fb1241 0x120c44384d506a6 0x89a1a9c32f066e 0x3144cd42278596) (w 0x89c34042bb8576 0x10141c886590f06 0x1572113c4050f0a 0x239c32341ef83de)))) (q (q (q (w 0x13a4273868112fe 0x216c38f84ff0aae 0x92c323455d8066 0xe4434284e50aba) (w 0xc6c0d3455d880a 0x7cc07e81ce8b37 0x139c4bf867d0c4a 0x1c7c27f853f09d2)) (q (w 0x3f6019805910b6 0x90c06780390a71 0x374038868101fa 0x25c01080e701be) (w 0x1cd4433830706ee 0xbc401984e510b6 0x219c18d832f074e 0x157c1d5855d0722))) (q (q (w 0x1a14202822708a2 0x3f620287848073 0x20fc32340398072 0x126024857e83e7) (w 0x20429382bb06a9 0x20dc1eb84d0844f 0x70c38142bb866e 0xf5c24041c388ba)) (q (w 0xdde44384d10a82 0x139c2e9856b0f05 0x29c481800889cb 0x90c149821d019e) (w 0xbc41bb848b09ca 0xaec3088659074e 0x8941c8845908a2 0xeac2ad80e7095a))))) (q (q (q (q (w 0x70c53d8422819f 0x90c14982950436 0xbbc51585d309ce 0x122c1d38479102a) (w 0x33c28c835310ce 0xeac2af80e70ab6 0x7cc20282250722 0xf6423f40398072)) (q (w 0x8542cd40cf89a2 0x221c26a847f0902 0x101452a80388387 0x33e067834e8073) (w 0x1014544803901f9 0x3f643286808073 0x205a0f9c44b13b9 0xc1c0c583750a3a))) (q (q (w 0x139c245847f0902 0x92c165856b0ba6 0x1bb401986470cfe 0xf0c32c844f0c22) (w 0x19c41c881f313ba 0xcc12586a68577 0xaec32384490d02 0x25c39a83b28497)) (q (w 0xdbc03880dd10b6 0x9a44ee42bb8066 0x19fc32c80e70576 0x9a215dc3330722) (w 0x140c39d868101ce 0x157c1d586710576 0x1a1c4ff824b0072 0x1b4c4c086048073)))) (q (q (q (w 0x2044e9424b8066 0x92a134c4ad06a2 0x92e019885b0e6a 0xaee3288a1b0c99) (w 0x20405e8a6906a9 0x1b4c33f40bd8a4e 0x13fc2998a8685e3 0xbc21a9c0330e7e)) (q (w 0x1cfc33883778722 0xf0c134830706a6 0x89422786110896 0x4e609c860086a7) (w 0x4d404f824912d1 0xcc33f8601141a 0x11643088597074f 0x101632c88210cb2))) (q (q (w 0x4e223cc09f0c01 0x1396019885b0e6a 0xc1c32c824b1041 0xe4420283c304d2) (w 0x92e1a9873f044a 0x1cfc1c886d30f05 0xe941d183eb060e 0x92c1a986710cb2)) (q (w 0xddc32c424b8072 0xf0c13483070e7e 0xd4c3c282250496 0xcc43c86468497) (w 0xd4c22482ba86a7 0x394488424b8496 0x1c8c0fe80810bde 0x13fc2ab828503ca)))))))) (q (q (q (q (q (q (q (w 0x191c342873f095a 0x2532125c24b0066 0x20c48242bb8536 0xcc43d860086a7) (w 0x2041ed835486ef 0xd540df84e08747 0x1ccc12a83d90a1e 0x134439383a30dae)) (q (w 0xe8e256849f1076 0xf0c05e86d70901 0x1c9c24f84ad0746 0x89401c824b0576) (w 0x120418d857e8747 0xfcc28b83c30fe6 0x1c9c11283a31196 0xe4125849f09a2))) (q (q (w 0xaec22485188747 0x27721edc451093e 0xf6c46583eb87f2 0x92c24f84d10746) (w 0x2f40d3424b8072 0x120424d850f04d6 0x112c1e1847f0636 0xaec01c824b044a)) (q (w 0x19fc2728658817b 0xf7c13441a78e7a 0x69c3384269869e 0x2a6a05ec0bd0722) (w 0x13dc0d3c27101ce 0x2f401c824b04e2 0x9c423d895c8747 0xe412583a3017a)))) (q (q (q (w 0xe8e43e8468817b 0x60422143db8806 0x13b415d83db87b6 0xe405e84a7103a) (w 0x20437a44058496 0x9a443344438fca 0x1964178867084d3 0x1cf413484ad860e)) (q (w 0xaec20282250722 0x374063809084d3 0x246073881f00e2 0x92a063c9f50c21) (w 0x9a4253881d0122 0x1cf2134c0bd0072 0x207413480210886 0xcc01c824b017a))) (q (q (w 0x1e1439e8376817b 0xaec2288867060e 0x9a605e83910892 0x9c407385390121) (w 0x92c22a82690892 0x1cf2048c0bd0072 0x2f404880210892 0xd3a048c0330496)) (q (w 0xfcc1ec82a1065e 0x25243b183c305de 0x70c10a80f51412 0x127c39384d11076) (w 0xe4112824b0122 0x2f61d386468123 0x19c41c8844f0c22 0x4d44f841c38892))))) (q (q (q (q (w 0xc1c245861108fe 0x1b4c35b87e1089e 0x19fc506865910b6 0xd7c2f781fd0066) (w 0xd641c886850c8e 0x70c39f83a50122 0x70e22486710072 0x1cd433f81390cb1)) (q (w 0x4e6019839110b6 0x2040c585590c49 0x122c402848300b2 0xe4436986b7060e) (w 0x92e019867f0cb2 0x100a0e1c1c313b9 0x10d408b80f502fe 0x143c2d684a70fba))) (q (q (w 0x90c127824d0aee 0xbbc04f89690766 0x18040638a0d05ca 0x196433f82bb0752) (w 0x13741c8844f0c22 0xe40e180910666 0x1892126c03308be 0x1a14010824b03ea)) (q (w 0x28cc40f424b8066 0x9c40738859034e 0x1f9452180f4834f 0x9c422581a70786) (w 0xd7c15082c31392 0x244199824d074a 0x4e20d3c0390386 0x17ba09cc1a70e7a)))) (q (q (q (w 0x232c1d283630496 0xd640d3873d0272 0x4e601c81c30122 0x1acc19585c30365) (w 0x19f435282e50a0e 0xe4422883a906ee 0xccc1ac84dd08d6 0x1124340873d0d0a)) (q (w 0xcc01c80910272 0x169447584f6834f 0x1a9428386b30916 0x69c13884510cfa) (w 0x1a14224873d0d02 0x70c04883590272 0x4e633880330072 0x8ac0c587530e65))) (q (q (w 0x15ec09a851f0c22 0x283404f83b312d2 0xcc32c867f0c02 0xccc28782430722) (w 0x24409c8039093e 0xd8401c88cb0ce2 0xa0a0d3c0910272 0xe5c2a784491112)) (q (w 0x127c3008647013e 0x19c43dd80330486 0x127c19983910a1e 0x69c04881390072) (w 0x24409c83611196 0x142432940398072 0x198a048c7370d3a 0x202c052413984a6)))))) (q (q (q (q (q (w 0x24cc32541a79046 0x29920d9c0330c82 0x220e1c7cf07f6 0xcc298422b8876) (w 0xcc28086468497 0x4340418822849b 0x244178865884a7 0xe441e18877060e)) (q (w 0x24622583c3106e 0xbc2134c0390c69 0x217c44542e58dda 0xb9418388670066) (w 0xe4432c86470dda 0x21ca172c44b0abe 0xb9411381a10102 0xf0c04882690abe))) (q (q (w 0x1d92048c3ab0896 0x24433842278152 0x96c07381ba8123 0xe601c863504b7) (w 0x1a1a048c0910756 0x4240ee40fd81fa 0x2772172c1a113ae 0xcc50e40918122)) (q (w 0xcbc199886685e3 0xcbc19b8a1e8657 0xcc054826c86bf 0x1a2c080862a84db) (w 0x18444c4826c86c7 0x165c01984ff0a66 0xeac22486ed0cb2 0x246048826908aa)))) (q (q (q (w 0x242136ca550d0d 0x87a01cc3ab0072 0xcbc19b89351076 0x87e019888a8123) (w 0x1cf41b784ad10cd 0x3a40b986e486ef 0x113c195825d06ee 0x9a4126839108b2)) (q (w 0xbbc1ed41738072 0xcac22e88630752 0xdde01c825d0786 0x9a4126817303e6) (w 0xcc42041738576 0x96c4ff8172872f 0x25020b9c269049a 0xccc048425b824a))) (q (q (w 0xfec3d38a0a8123 0x98413289dd01ea 0x9a4048850f09e6 0x24601c8173093e) (w 0xcac1d3c5110a1d 0xe40b9849f04d2 0xcbc1d3432b8576 0x20ec10b832b019e)) (q (w 0x9a404883650e4e 0x24601c8173093e 0x143c28c832f019d 0x284c177890d0576) (w 0x9a4048870904ba 0x24601c8173093e 0xe9448683eb09a1 0x5cc04888cb093e))))) (q (q (q (q (w 0x1b543b540918072 0x9c0048149134e 0x215440e89310b42 0x33e22785a707d2) (w 0x9e49880270b41 0x24413482530455 0x2074013800882e7 0xf0c22e88550e02)) (q (w 0x9a406781a102e6 0xf7c4ec40cf8122 0xc6c03483e90862 0x33c002800700b6) (w 0x15541b7405b8122 0x2940d381df001e 0x11540d080811046 0x16c1af82bb08a2))) (q (q (w 0x24c202dc09104d2 0x9a402d82670152 0xdda02dc0390122 0x1cf4225844f0576) (w 0x16c04882690042 0x3140be40698066 0x8439e87e500d2 0x97404881a10476)) (q (w 0xcc01c805b04d2 0x112422887c880d3 0x1a40d0894f0282 0x24401c805b04d2) (w 0x99417280f480b7 0x94c004802704c2 0x1a624f8a1f0636 0x275c393884303bd)))) (q (q (q (w 0x287c03483c314d6 0x9a424f83f70342 0xe601c809100b6 0xde202dc033067d) (w 0xcc1ba40698066 0x33e01983428123 0xd020a0c0330689 0xcc1be41738066)) (q (w 0x69e01982f682fb 0x218210bc0330e95 0xcc27f422b8066 0x9a601985e084a7) (w 0x1702172c03310b5 0xcc2f142f78066 0xcae01988528637 0x260219fc03310b9))) (q (q (w 0xcc48e43418066 0xd16019854a8687 0x14121afc03312d1 0xcc27e43758066) (w 0xde601985d486ef 0x124a1bec03308d9 0xcc35343a78066 0x8601980208757)) (q (w 0x25ca019c3f91471 0x86c4bc83d987f6 0xf6e38480f107f6 0x11fa1f4c56f019d) (w 0x159402d43eb8b4e 0x101605b838c87e7 0x69a218c19b01e9 0x27bc2cf44438ac6))))))) (q (q (q (q (q (q (w 0x127c371893888db 0x124e250883a8907 0x133a1afc09f06bd 0x1bac3f0822909be) (w 0xeec09a86cd0a5a 0x8b428e8340895b 0x97410a891a8683 0x3409444df8f3e)) (q (w 0x248c15c83e28253 0x20c4c242b987ea 0x2ec4e5817687c7 0x145c20044e1827e) (w 0x2b605689a489cb 0x13f610287f11451 0x13fe00288c313b1 0x26321f6c11d07d9))) (q (q (w 0x4d419f45018166 0x141607480dc867f 0x1bf2283c5d10a41 0x67c0234509934e) (w 0x9ec065838c808f 0x6841e1817b145e 0x67c259417b9262 0x2dc19d81550482)) (q (w 0x12ce10781de84f7 0xba228ec1090571 0x782174c2ff08a6 0x142603f80af0a12) (w 0x149e4ba892d0e4d 0x77a1cbc30b072d 0x5ac30842038406 0x14e6185817c8a63)))) (q (q (q (w 0x191a2a0c3bb0b19 0x11342a5c6810a16 0x1a0c3ba86248aab 0x13da2acc67d0cfe) (w 0x144637687a50a22 0xc2c124809f0681 0x14421a0c6830c02 0xd7c2fc455b87f6)) (q (w 0x171448d43418682 0x103c1dd86828abb 0x18d433f81350cfa 0x1596132823c8abf) (w 0x15622b5c1950c75 0x15e41d9457793ae 0x24341d280bc8af7 0x19c439f85550dda))) (q (q (w 0x155432c40bd8722 0x894236855e8aff 0x127c54b446d8cfe 0x1bb433888750d06) (w 0x199c2bf873f06b2 0x163601582f88abf 0x13b447e45978292 0x83c36b459b893e)) (q (w 0x11fc0db805101ea 0x16a639f86ed0e66 0x1cfc26981e50aee 0x18442d384490896) (w 0x15de31a854b089e 0x246a2c6c58d0c61 0x13cc2c685c513a2 0x11242cd844111fa))))) (q (q (q (q (w 0x1bb42aa873f0a96 0x14fc26186248b1b 0x62c183805b0ae2 0x1634399847f10aa) (w 0x166c269857703ca 0xd642aa86ed0882 0x113c2d384490e7e 0x112c33e8667054a)) (q (w 0x1442261c57f0a96 0x24ba26bc73f09ae 0x113c22480ef0b2e 0x54c49745118a96) (w 0x23f4278851101ea 0x1bb43d284d7093e 0x152c224873f0aaa 0x56c2bb45118986))) (q (q (w 0x11b424f87630b1b 0x130c23485110c6a 0xa7416183610abe 0x169c39f86ed0536) (w 0x112433f844b0cfa 0x11b62a5844f0c22 0x13d436584630aed 0x130e2a586ed0e3a)) (q (w 0x157c48680bd1211 0x169c39f86ed0986 0x112433f844b0cfa 0x18d42a5844f0c22) (w 0x62c3a086248987 0x10fc4fe85b508d2 0x132426682a10d06 0x130c24584a9093e)))) (q (q (q (w 0x19f439f86ed0c6a 0x1844224867f0896 0x130e236854b089e 0x14461dd82cb0f25) (w 0x1c7444780b70ef1 0x19fc2bf85110ce2 0x19f408086ed0892 0x152c22786110896)) (q (w 0x112c22787410c4a 0x125427d45118a96 0xb1c16586710e3a 0x11cc2db85ad081a) (w 0xeec23485110316 0x13341508683087e 0x122c254849f0992 0x19f42bf873f0dda))) (q (q (w 0x152c224867f0896 0x135a24ac4c308da 0x135e2a5846708ca 0x152c39f855b08d1) (w 0x157c19984988a23 0x144421f890d0542 0x11b4261849509ae 0x169c39f85550dda)) (q (w 0x112433f844b0cfa 0x296c1a0446d8a96 0x4d405e82cb0cce 0xe941ce86350ce2) (w 0x144415082430722 0x132416184f709ea 0x169c2bf873f08d2 0x113c30884490cfe)))))) (q (q (q (q (q (w 0x11b4212882f0a96 0x163427b40bd8dda 0x152c23386ed09ae 0x4040ca87cc8683) (w 0xe941808624874b 0xeec3088635026a 0x11ca180c67d0d06 0x1f12233c18b0b66)) (q (w 0x19c4183866706c2 0x236423885fb058e 0x1f843c085890826 0x4040b4852d0a5e) (w 0x15fc23387410c4a 0x1334245844f0c22 0xd0424f86830776 0x1bb42368425017a))) (q (q (w 0x19fc225867d0e7e 0x10d21b0c54b0892 0x1374239818f05ce 0x19f434183bb08be) (w 0x45c31286110262 0xd8409685cd01ea 0x122c24f84cd0602 0x112c22784490cfe)) (q (w 0x2f41a084ab0a96 0x1bb439f846d084a 0x19f431281010f1e 0x152c225844f0c22) (w 0xc060408666831f 0x69c07b82a503c2 0x16dc299856302da 0x1d040c584730b76)))) (q (q (q (w 0xeec1b0840b031e 0x122c24f84cd0d06 0x11b421280bd0682 0x113c33e867f0c22) (w 0x1cfc376844b0892 0x27da05ec57f0a96 0x18d42a582430892 0xd062b4805a831f)) (q (w 0x26e21b0c3d70785 0x19f40f683bb0202 0xf5e2f786250cfe 0xd4415180590102) (w 0x184405e834f1192 0x152c2258449089e 0x10d61c883b28817 0xc2c183840b0ccd))) (q (q (w 0x162408088068817 0x6cc22585610c92 0x18442aa8449061e 0x79440c41b3889e) (w 0x4041dd882507aa 0x192c225864910ce 0xd3c15186110aaa 0xc3e05e835100b2)) (q (w 0xa8c04081b30c3d 0x102c321834f06a2 0xc2c183854b017a 0xf563f984d08367) (w 0xf5c187440b90de 0x1844493844911ea 0xd3c151846b089e 0x23242aa862500b2))))) (q (q (q (q (w 0xc3e05e83510102 0x1bb4341849f07d5 0xf5e221853a869f 0xc1c0d9834f0e7d) (w 0x10240c741b38a96 0x4d424184fb0d06 0x19fc33e829f087e 0x1554224844b108a)) (q (w 0x25c1c382c7017a 0xe1e31a86ed0716 0xfae21f84371089 0x1e8c22783870c21) (w 0x5944ea80de870f 0xb84015801f004a 0x5c162401f8706 0x2d4004807d075a))) (q (q (w 0x3d400f838f0162 0x13c40f285590afa 0x134426c86110956 0x15542258449089e) (w 0xfe439c83a1073a 0x1bb405e83870e3a 0x28cc26d401f8c6a 0x2c605e86ed1432)) (q (w 0x6cc39f801f0ce1 0x1bfa1d6c54b060e 0x994497802b027a 0x1d72204c0b7071e) (w 0x1bfa233c0070056 0x3d42be84670892 0xeb405b838f0812 0xfe439c85550162)))) (q (q (q (w 0x2f433883870e3a 0x152c18381b30e7e 0x1c741fc8a390dda 0x6cc39f8671070e) (w 0x152c05e86ed060e 0x1cfc05e80328367 0xe1c38e801f0dda 0x2dc376873f0a96)) (q (w 0x11242a54033871e 0x152c00f873e875b 0x119c2be80f4803f 0xfe439c85550812) (w 0xe0c37680bd0e3a 0x2c400f873f070e 0xeb4170871d07f2 0x152c39f8387073a))) (q (q (w 0x28e401985550dda 0x1bb41c3871d07f2 0x7e39f854b017a 0x19f424583bb0fd1) (w 0x19fc212844b09a2 0x1cfc05e87390d06 0xce3768437058e 0xb8639f80bd09a1)) (q (w 0x19f431289fd0c21 0x112c2be8635089e 0x12ac27680f5080a 0x1a0c01982e10916) (w 0x109439f80bd0e72 0x1bb421b867f0882 0xce0d9854b08c6 0x104c01f801b0711))))))))) (q (q (q (q (q (q (q (q (w 0x16b40c7822907a2 0x16ec2db851f0d76 0x18d43088471026a 0x99422783bb029a) (w 0x122c33f80f50486 0x11243ed84fb0d06 0x1c7449d867d1212 0xfe41fd83f1117a)) (q (w 0x6e376873f07ca 0xfe27d815b08d1 0x1bb20c7c6ed073a 0x13c4268403f807e) (w 0x1b44040850685c3 0x7942ac88c30646 0x112422784d90c22 0x1cfc05e87390896))) (q (q (w 0x13dc3f383838dda 0xa7401f851b05c2 0x2f439c818f117a 0x63e31a86ed0e7e) (w 0x18d41cc851b0705 0x63c07a857d0352 0x1bb405880bd0e72 0x2ac1c142e18e7e)) (q (w 0x13d427d84a904e6 0x3d42be81a905c2 0x1ce40588635031e 0x6cc00f80330036) (w 0x1bb439f80bd0a96 0x23bc4d787788157 0x15f42338449089e 0x13d401f840501ea)))) (q (q (q (w 0x6c05880bd0e72 0xcc2a581b3003e 0x2ac05b873f0dda 0x6b41a98008807f) (w 0x23c4278870d0afa 0x113c26884d911de 0x1c741cc87390892 0x6c05580b7007e)) (q (w 0x2f4376801f0066 0x6e39f81b30a96 0x11241c187790c69 0xc940038051089e) (w 0x2f439c832f0a36 0x18d200fc6ed0e7e 0x14402788ef0706 0x113c27a84a9064a))) (q (q (w 0x1cfc05e87390892 0x6c2a5801f0dda 0xce3dc831e803f 0x1bb443884f50952) (w 0xfe400d80bd0aaa 0x1cfc2a5801f07e2 0xe42d38a5a807f 0xfc401f832f0066)) (q (w 0x1554376801f07f2 0x6c39f854b017a 0x1bb42d48726803f 0x282019c73f017a) (w 0x16f41e7817d054e 0x167424e85890af2 0xeec20687e90b32 0x246431a80330d06))))) (q (q (q (q (w 0xca4254832f035e 0xa8407a867d0786 0xf941fc83fb07e2 0x12d42a586ed09ba) (w 0xce33f82cb0e7e 0xb2c1dd881b0fd1 0x1cfc05e87390d06 0xcc17a803f8dda)) (q (w 0x110421f84370cfe 0x152c376801f084a 0x7e00d86710366 0x1e2a019c44b0a95) (w 0x3d4152815b1256 0x13d43ed86670916 0x6cc376830f09f6 0x19f4224867f0776))) (q (q (w 0x1cfc00f834f0066 0x11a2055c54b0036 0x2f405583fb124a 0x1342055c54b0e7e) (w 0x199c245854107ca 0x2ac1c8830f0656 0x112433f82cb0776 0x19f433881b3017a)) (q (w 0x1cfc00f834f0066 0x199a055c54b0036 0x16241e782a50816 0x10341f2848b0b32) (w 0xb2c1dd803f0fd2 0x2ac21284370cfe 0x7c1a780330cfa 0x1bb439f801b0ce2)))) (q (q (q (w 0x6cc2a580bd0aaa 0x1aec2c8811a8037 0x12f416485b70532 0x1e2c1a087e908e2) (w 0x51a00fc3bb054a 0xb1c0d340338b2e 0x6e00d857e807f 0x24da055c0b30359)) (q (w 0xe9c30e40b18996 0x87a05ec2d50c6e 0x1d84134411b83ca 0x16ac18d414788e6) (w 0x6be1c98378831f 0xb920d9c56f0281 0x6c51a427386f6 0x9f400d82848533))) (q (q (w 0xa9e16c838e850b 0x29d2164c1bf118d 0x16b418d42d5842a 0xb864c9849285b3) (w 0xc3e21385031459 0x6aa18fc90f0e4d 0x267c129432580a2 0x5743b1855c8657)) (q (w 0x6c08d434182a6 0x3cc2558776869f 0x98442784f686a7 0x28a44bb8a6284c3) (w 0x122402689b686f3 0x13c190437b8476 0x94a1c1c32f0702 0x49453d43878e32)))))) (q (q (q (q (q (w 0xa621c4c2950526 0xbda13ec27d0492 0x6a14cc2a507d2 0x1cf40104399905a) (w 0xfa600d821e875b 0xe1a16cc2d90825 0x13cc425440981ee 0x21fc39e440d82c2)) (q (w 0xc6a213c01b0a56 0xaac14b443793f2 0x1bfa155c20b12a2 0x2e600380b911de) (w 0x39c42c876f0711 0x10fe0548267047a 0x119e13380a90479 0x29b2236c3330a1d))) (q (q (w 0x273c200829d0586 0x2992200c1990342 0xacc32a41d383a6 0x195c330865d0cb6) (w 0x120e3a8867c88e3 0x19c2249ca5314ad 0xec634186670762 0x260c191832d09a9)) (q (w 0x1c944e38176892b 0x19e41db86748933 0x294c06984b0876f 0x9a438888d481a7) (w 0x164199801b0716 0x74c0cf84950166 0xde444a8081089e 0xd640d081d50332)))) (q (q (q (w 0x184c06d860e893b 0x36e30c860d0c2a 0xa6614c868d02e5 0xfe4037849d06d9) (w 0x7540cc89cf0102 0x139c343449d8342 0x8f41218a2b0ba6 0x3ac06f827b0eaa)) (q (w 0x204001806f0166 0x4ec22781d30036 0x273c1fd80f5112a 0x122c0d0819906f2) (w 0x74e0ea849d09aa 0x74c131802f01a5 0xfec07a849d09aa 0x7540cc81a1139e))) (q (q (w 0x190a017c8950166 0x153c23882990506 0x9a451587110ec2 0x148c22487a30036) (w 0x90c41a844d0696 0x20402c823d08ce 0x36a069c3590e12 0x50c225833b0656)) (q (w 0x1f8c069812d0462 0x15f400d84d306b2 0x2ac38480ef07f6 0x113c04080b3005e) (w 0x1640cf81a10316 0x225400181d903aa 0x1a0c24183b0805f 0x2040d080590316))))) (q (q (q (q (w 0x36e00d82f681a7 0x138a0a1ca8d0155 0x1a0434380fd0486 0x50c20082bf0522) (w 0x22540ea81a10f9e 0x3f42304143805e 0xa820e9c01b0d02 0x2ac4a283ff05a6)) (q (w 0x16941ac803703a6 0xaf41f2801b1456 0x50c1ac84d90006 0x204017889503aa) (w 0x34e22b80d306b2 0x225405981d514a1 0x36424c845c8287 0x7640ea81990556))) (q (q (w 0xc0a1851d005e 0x2040d083c7112a 0x97441c845c84f7 0x1474059802f04f6) (w 0xf1c44a80030286 0x74a0a1c0810342 0xf9400d818f831e 0x117415c80ab139e)) (q (w 0x50c1e380810006 0x76444a802f01a6 0x74e0d0819903aa 0x49c4e7846701d5) (w 0xd6c13dc15b01ea 0x4fc01a852902ee 0x6640d0814303a6 0x1bc00181d903aa)))) (q (q (q (w 0xd606988950166 0x34e23a830b076d 0xd20bbc3ab0c81 0x50a01ac02f0856) (w 0x20424b80b305be 0x50e44a80350342 0x2ac24a84930f45 0x6640cf814f0572)) (q (w 0xbc00181d903aa 0x2cc16f83c700de 0x684040849705f2 0x1382017c895006a) (w 0x37c0a1802f04f6 0xd419d82310efe 0x684040806f0166 0xc0ea8199033e))) (q (q (w 0x1304323402f912a 0x83c1fd89ce806b 0x7844e289428287 0x68407a820f0286) (w 0x80a0a1c02f0332 0x10f431a414f8336 0x19fa0e9c67f033f 0x1802101c63506ee)) (q (w 0x19fc34386590a86 0x9ee3aa86350ce2 0x3d214cc0c70c69 0x78215cc1210ede) (w 0x5ec06f42bd9012 0x974155417b8056 0x22c417442ab92a2 0x57442b8abb114a))))))) (q (q (q (q (q (q (w 0xc3a169ca4f023e 0x116c32c42df8916 0x3dc1c3861085d3 0x90c40b89f285f3) (w 0x127c23d430f8c6a 0x3f412880d08657 0x4d407386010d0e 0x82c31a86810cfe)) (q (w 0x25ec3fb84530656 0xbe4010820b120e 0x114c10140d18c22 0x1efc0c580d10486) (w 0x34630882f90042 0xc3c34380fd0b05 0x114c12187bf0316 0x134c505848b0042))) (q (q (w 0xa5c45b8a95024e 0x82c17c80d112a2 0xa5a068c6110042 0x34432c4203859a) (w 0x3dc0e940d185d2 0x78430881df0316 0x944229865884a3 0x41408f82910486)) (q (w 0x2352128c20703c2 0xc8c1c582fb0ae2 0x1dc04080d5026a 0x196422986350cfe) (w 0x90c27884a906b2 0xa443c68ab11242 0x42409186110406 0x1641038105023e)))) (q (q (q (w 0xb841b6412384a2 0xfd422983c30a4e 0x1c9c14b808b0586 0x1fdc32c8a0b024e) (w 0x81c07882510246 0x34439e80d104da 0x80e39e80d08247 0x81e22b8a991155)) (q (w 0x48c32c820b139a 0x12ac54142518406 0x115410587f501ea 0x9b4101812304a2) (w 0x112c43440d181a2 0x34622680d08247 0x1962101c52b0041 0x120c0a340d181a2))) (q (q (w 0x11ec341818b0916 0x115c229894b0e82 0x8410589070cb2 0x51e17480d104ba) (w 0xbc0f082d311b9 0x82c32c84570e82 0x1cf4068825d120e 0x10020a3c2e9028e)) (q (w 0x241c55a894b057e 0xb7c3c642518416 0x90c12c814303ba 0x80c105845704a2) (w 0x1a1c229867f0d02 0x94606881470cb2 0x774082817101e9 0x9444b78143020b))))) (q (q (q (q (w 0x3440a382030416 0xa24017810481a3 0x782082c20b12de 0x113432c4147805e) (w 0xe2068c0d102e3 0x13ec498837b0702 0x224441e82650882 0x5441142518342)) (q (w 0x3c5504289802e 0x11c0aa88e4857f 0x209c0aa82b8859b 0xb4e47280088573) (w 0x12c1668a211079 0x24c2023c007008e 0x6840ef81e30572 0x162c1f080a48573))) (q (q (w 0x11c0f182b9009a 0x9fa023c1a1000a 0x108432085a10486 0xf8430883c308a6) (w 0x3dc068801b0b16 0x6840f181df03ca 0xe142118802809b 0xf142668355145e)) (q (w 0x11c11a826502c2 0xafc144883d0572 0x12040e080f5021a 0x6840f181df0242) (w 0x20f44288a2e846b 0x9fe15f82890342 0xf8c26686d50445 0x16844a9845d04fe)))) (q (q (q (w 0x11c08680f5046a 0x7040f181210572 0x163c0d081df0902 0xae4023817101a2) (w 0x42c2c7404d809a 0x6840f182b9009a 0x2cc4f3404d808e 0x3cc13282631492)) (q (w 0x42e02381a101a2 0x168c36d85930225 0x5ea0e2c0f1038a 0x209c0d085010046) (w 0x115c0bb865e82f7 0x5de0b8824301a2 0x5dc2c7817b0011 0x34403e8081038a))) (q (q (w 0x13408580470342 0x9c03e82d2808f 0x1912023c04d008e 0x1924321864f0566) (w 0x243c049404d8c96 0xcc447e410b8422 0x17320bbc8f9108a 0xe7447c417b81e6)) (q (w 0x23e43b48844838b 0x51c0ee42358e3a 0xee01d80e2828f 0x9fe083820f028d) (w 0x5e2166c02705a5 0x142c1414179800a 0x5d60ba801a8507 0x10ea169c74905ad)))))) (q (q (q (q (q (w 0x1c15742d78006 0x70e55b81c2855f 0xd3216fc15b0681 0x142437742e18166) (w 0xbe6102891485d3 0x13fa17dc0bb1555 0x1cc085407b80f6 0x30606080568217)) (q (w 0x11a2187c9bb0821 0x12e41f9433b87fa 0xca4212801f096e 0x5dc47e848309ea) (w 0xa94179845f0cfe 0x14ac0e286670cfa 0xcec07a401f8d06 0x5d427d826f051a))) (q (q (w 0xca63f280f482ef 0x8b21a0c44109de 0x5dc28f80cd012e 0x41c00481410ae2) (w 0x3d40ee81df00b2 0x13ec121826f0516 0xc1c0ba847d0682 0x344225867d054a)) (q (w 0xd6452287ea819b 0x15242b7805b0282 0x9c4145822900ae 0x120427c818b0486) (w 0x24a42278299019a 0x5d400f83151486 0x19f415283070c6a 0x11241e180d10cce)))) (q (q (q (w 0x7e22580210a56 0x9c421284790fbd 0x13e427a86350486 0xf340d340cd8ff6) (w 0x158c2d688d902de 0x27c11685470b8e 0x9c431a82990c02 0xd0427d88a50486)) (q (w 0x18445218a0d019a 0x112422785a70cfe 0x19f410180d105e6 0x2362066c6710896) (w 0x28c063809f0faa 0x9c407a86350c02 0x344121826b04ba 0x1cc43a040a38cfe))) (q (q (w 0x80444f87cb018f 0x120c05187e501ea 0x33443f86830892 0x28e22582030ce2) (w 0x153410080c7113d 0x13ec27c83eb0682 0x31e22580d105e6 0x8d43eb83fd0691)) (q (w 0xbcc0e28845003e 0xa2c12e844b01a2 0x9ac13780f502ea 0x7a066c73d018e) (w 0x41c1a3401f862e 0x7c1c582d30e0e 0x5d4145825d019a 0x31c135826f01ea))))) (q (q (q (q (w 0x8439e84490e7a 0x28c39e401f8406 0x94200fc01f0042 0xbcc48f85370786) (w 0x259a051c25d01a2 0xeec3f084cf084a 0x290c0b586830a5a 0x11241e182990cfe)) (q (w 0x3c4225867d044a 0x1844101826b0402 0x23a2063c3ad089e 0x113c06386350892) (w 0x28c19440c7875a 0xeb4225820304ba 0xf944e440a3818e 0x16c2b385c3098a))) (q (q (w 0xc1c33387eb054a 0x24dc245848913c2 0x2d407140cd84de 0x3340ea8031003a) (w 0x19f4068839d0742 0x109c137844102fe 0x112400f844b0786 0x8240f2844f0146)) (q (w 0x1a1401080f511c2 0x761d68203018e 0x7407382bb0805 0x7c07a817f0882) (w 0x1a1401080c702ea 0xd7a00ec3ad0406 0x1c72010c671141a 0x103430080210676)))) (q (q (q (w 0x1f940c0824304e2 0x18d414c867f003a 0x80c22780a30892 0x1a1400f8391075a) (w 0x34200ec0d105e6 0x11a200fc6810606 0xa6c22584450e82 0x7400f87090416)) (q (w 0xc6082801c8043 0x134c010833513f5 0xc40e189470116 0x26cc224814303be) (w 0x82c0a382770556 0xc600f801d0e12 0xdb2051c449003d 0x112c01083c31546))) (q (q (w 0x22c09186bd01de 0x134c3e782c9066a 0x1c240ef8013128e 0x82c14b8907003e) (w 0x62c0e94013803a 0x241c12181670026 0x28c01880f7003a 0x82c22587408027)) (q (w 0xf42010c01f003a 0x28a41f2867d0906 0x10c40de88cd0d06 0x1624051802103b2) (w 0x59c105816d0a5e 0x5fc0c080f501ee 0x4e00e8013003e 0x7c0bf81810861)))))))) (q (q (q (q (q (q (w 0xb4152803e8043 0x112c0aa815f0cfa 0x20406c82790cce 0x158c1a380e701aa) (w 0xa5c12188170a8e 0x62c0cd8021120e 0x18d410581e10f7e 0x7400f87090062)) (q (w 0x92a010c0d10026 0x13f433e86cd095a 0x82c01087f70d06 0xc431a87bf0316) (w 0x7400f87090d0e 0x227400f86c50026 0x10240f04013803e 0x1e04069868c803b))) (q (q (w 0x7f431e401f84e6 0x47c43540218bd6 0x28dc0b08870805b 0xfe152805a8063) (w 0x16e1c68491071d 0x22e2b787eb02e5 0x17c2051ca910cbd 0xfc0b9862700c2)) (q (w 0x8440608094818f 0xc12060c10b00e6 0x269c05240cd83ca 0x18a43de8692814b) (w 0x14d41d940d18c96 0x366221831a81a7 0x1a2a082c49f1075 0x1a5c33b86910566)))) (q (q (q (w 0x6c53041238cda 0x1437d41438026 0x5d6235891282bf 0x8ec11e819d0711) (w 0x66e10a877082ef 0x79c0f5812f0a25 0x4ce099848e825f 0xf42031c0630325)) (q (w 0x3d208cc11d0232 0x28dc3938105037e 0x2242ba8068823b 0x25c53786250ce2) (w 0x8f413d40698316 0x3d40b0875500d2 0x86c10a874303ca 0x3d412c823880d3))) (q (q (w 0x8543a1806904f6 0x1743be40698436 0x17bc0e581d103d2 0x4c412080e90316) (w 0x25c04e8099025a 0x16541d98411022e 0x3d4300853f0ae6 0x19c432c8089141a)) (q (w 0x17642e986250cfe 0x58424584eb04f2 0x134c14b82430592 0x10943aa80690522) (w 0x59c22e846308ca 0x174c01a84e880bb 0x1d5402e801b1456 0x1d9c314405d884a))))) (q (q (q (q (w 0xcbc1c083a880d3 0x149204cc4f908fe 0x16c406c409d826a 0xc408e40d98036) (w 0x192c16580d88063 0x95c47640d98c8a 0x3d412d87aa822f 0xc7c52b411d822e)) (q (w 0x8445114131893e 0x64e366864a82c3 0x192c00d84370c5d 0xbcc3048013033b) (w 0x1f401d41a78026 0x69e22981a6837f 0x240e1c0b7037d 0x1b240b641c5834e))) (q (q (w 0x714026818b00fa 0xb94299878108ae 0xbcc308804704a6 0x114c0d380090036) (w 0xaf20d3c45b0026 0xfa20e2c2ff002a 0xc00281a70026 0x85c33741d383ca)) (q (w 0x85c2ff41d58bfa 0xb920eec5390cf6 0x26b427b401f803e 0x122c18681d5026e) (w 0x11cc23b81bf0152 0xeec08c82430362 0x1994335821f0756 0x140d3800b0cd2)))) (q (q (q (w 0x16b435d86110006 0xb943c081230636 0x115c009801b08b6 0x2e17980470386) (w 0x360e2800d0579 0x13e427b82ef05c6 0x90c14141198006 0x6c12985570232)) (q (w 0xb1c00641198026 0x6fc054809703ba 0x2c00f848b0232 0xc00281a703a6) (w 0x1e0409182f70af2 0x115c009801b05ca 0x1a0c17980470386 0x2212005c2f3008e))) (q (q (w 0x114c0e9800b0316 0x23c2f7400b889a 0x18d441f8686811f 0x42c06480948233) (w 0x243c1088073075e 0x9d407288b2812b 0x52c009818702ca 0xbb4175800b0006)) (q (w 0x81c07a800d08a6 0x434226878d037a 0x584083807303be 0x326108845b0016) (w 0xb8c06080950715 0x128400680c9121e 0x1f9c0de82070f2a 0x114c22681df0f1a)))))) (q (q (q (w 0x8440b0810d020e 0x2c001800500e6 0x81c0c7400d88b6 0x136426a83e5037a) (w 0x114c00580130036 0x115c22d8869089a 0xdb43e0810e80e7 0x6f41038118812b)) (q (w 0x1cc04a82c309a6 0xc00281a710d2 0x3422b845b0016 0x140d38013069e) (w 0x83c1a3400d8006 0x36001800d020e 0x20c009801b0039 0x4c00d811b001a))) (w 0x191a006c45b0c22 0x36006801d8026 0x28bc027804b0571 0x27c1a1107a)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,224851335921670),(5,963884132261617799),(6,136903090692231),(9,1581239),(13,1572993),(14,1499200),(15,4908922549543367785345734207529010),(16,9150422813657874776121),(19,1094478076094898315),(22,100617193595030),(23,1121499123834839191),(24,1139547611231650008),(25,73148646149317538956542123),(26,105563586273341),(28,1094496220117393614),(29,113809789468807),(31,12618036865563303231567),(35,133603213631566),(36,102266997989527),(38,7505090787060779112545626662371378),(39,8966135553199758074039),(42,954879131560116373),(45,8929210537655118545042),(46,343046002885185278202735519829029104361519),(47,842273747645841542),(49,11437373171306787553299),(51,102814606057614),(52,8634112154473641828406),(58,972895730301067417),(61,8486470661088258408595),(68,126456051392551),(69,129666444702583427904978966),(71,5608355196091935424577),(72,1558296054712647754),(76,626471413319534456980045529243),(78,11142315362309506523183),(80,1824007880823758854),(81,8855473096552094556231),(82,73450729886136926427529366),(85,1139513522344231051),(86,8080516178031825715357),(88,76473745654669618575777965),(92,8634062628076712738963),(94,91282533493061179851931695),(97,562985691509047338),(99,846820506821127387566534443087),(102,118209782366265),(103,1540279456911376406),(104,96723216208178772049920106),(105,4722848418613416288282),(108,70730646931632092510543936),(109,3506368),(118,222104838832168),(126,138554573144173),(130,1139547611231617193),(136,1035929631336022183),(139,1094480824873951402),(140,16912957505),(142,5132066197314535751313687005462698),(148,1089990971020664967),(151,960732746783178471124440047654),(152,76473745663670222505738424),(153,4722830386070548766731),(156,9298086840439994327101),(160,1540278906820018198),(161,1950159254032228399),(162,1139547611231699154),(163,1121499123901980838),(167,1094475326912929942),(171,66497856833793073716871316),(175,8966153565948462940307),(177,1139547610090455154),(184,1974350),(185,1540279456911474710),(186,9298280541962477576307),(187,8965986917917568270490),(188,8486470650642897944723),(189,9335142475223409205418),(190,1558295504352788506),(193,139102919409821),(194,1080994214576505000),(196,7933050325029493072014),(198,17833685210871661313736710),(201,11142887368390785589295),(205,1121502422638174368),(206,1053947878403735599),(207,6862670713568786505766),(214,9334894775043940892811),(215,8458366497383761163933457907425306),(217,1932092074401251350),(221,103366643679389),(235,34760417613448189867057194),(237,6936818045460759527558),(247,11806479223652350386231),(249,1892558),(252,106115557187752),(255,4722659249833927589926),(271,8590467128),(275,118210050629785),(277,4722911466257004249113),(294,16644571318),(297,3539072),(298,1139544310817661106),(304,1139540460647653546),(308,3440768),(310,16913399937),(313,576524531696025650),(317,76170960693846115024601135),(318,4362559517),(319,1121499123834757255),(320,70373106745400),(322,21475369016),(323,4243233054552609906714),(324,1094484123408851079),(339,1058466323049865370),(342,599232500292500697545736077446),(343,76473192009125538680750227),(344,1040450275608486035),(347,569517103203583678677785886855),(348,1094477526070411414),(349,121510666248348),(351,1094477526070321287),(352,1094502817254269082),(358,8965964399369407094918),(362,1121529913448865973),(363,1094492919501873291),(364,576519582752784426),(367,76473745411448850015985837),(368,73148092607368896418242694),(370,3408000),(372,7932942225992777425031),(376,8120705079),(378,1974374),(379,3506304),(380,76473745650164369345388712),(381,8929210537654111821963),(384,12282159190),(388,8966153571994233585811),(391,3984978645766476480550),(396,66499000721098818089771142),(397,3473536),(402,1089987120515678387),(405,76473745663680669208248497),(414,11437499272096421175334),(415,4722848400468722704410),(417,576524531696156754),(418,563016481593065532),(425,9335174029561348718773),(432,15705383139),(433,8855473083357954695207),(435,599233709255209296722970951818),(440,46),(442,563012083009732650),(446,70371898638374),(449,121510397894811),(452,869298094256513184),(458,1925166),(459,4722884447410435317786),(460,101166680899713),(461,55010368007506331573805098),(465,8892393599155553304745),(466,287236849531992808752303956010),(467,70375656841263),(469,7583834172),(473,12765628834750780792858),(474,316947410622438421332469669935),(478,61479310120983581885907971940762877992),(480,9335174031210683621558),(485,8929206034605582499975),(489,108202698242195238399959087),(490,75264635318065312367788238),(491,170979360325702),(492,1121528812863496361),(493,1121529364297031849),(494,120410416005259),(502,4427691511730084937772),(503,1121530461929537689),(507,9335174031210079281335),(514,120960977551547),(517,75264635367604908268863694),(522,1053939631262097546),(523,9335174031210683580598),(527,131956899004474),(534,11142968456277848973359),(535,69521352181640139468365958),(537,37480722275684918531293224),(538,12766142253354638237722),(539,70375925309487),(542,3947873480190435123238),(543,139101174456477),(545,233651523108934),(547,8486470663288824971407),(566,76473561097148644541825180),(568,7505090787060779112545627602010162),(572,85768014356507),(573,9335151511563211866289),(577,128658296430691),(587,8929210537655454359691),(589,1139544311555875029),(599,9150688575523980214422),(601,1121496924475957398),(607,856730678146176996341057290266),(611,118761685377159),(623,626472924439766858985140256938),(626,8855486620552029077654),(640,129205167079563),(642,106113208098966),(646,213856219643910),(647,9335151499467107565724),(650,9187577554022981533865),(651,128107534688406),(652,9187577558973267247304),(653,133055739748507),(655,3547451),(656,8486326530506415587462),(658,1360143716006092842),(661,16913465473),(664,20268302378),(665,3547439),(668,12765664862997775466522),(671,3547447),(674,9335169527061367193780),(678,136355885244595),(681,9298276039463032791218),(683,3547457),(686,8929070911222122463402),(690,1139513521673158810),(693,8855274888140710928435),(694,1121528811319795872),(695,3514711),(700,3514715),(701,15827788350986566361114),(704,7933045809333962743950),(707,173176235835430),(708,3449191),(723,1974499),(738,102816753819818),(739,3481903),(740,8966176068551893532811),(743,9003105606939157643476),(747,113809789468811),(750,972865490711117959),(751,995415378779332754),(754,38689869442725882091987023),(765,108202661326189092844003375),(769,8486340029205837258813),(784,8486430115490425069607),(825,8486484158686758821927),(848,2029367053930761338902),(849,2941231),(854,3383599),(858,38690090808156164995727385),(861,3481959),(867,166033168457775),(870,166033436925999),(871,1094477525801844870),(872,118209782169742),(875,837771247731761298),(876,139104596893867),(878,1121523864993988761),(879,1139547611231568050),(880,869296444452176025),(884,3449143),(885,3416379),(888,1139531664957218976),(889,106115288629401),(891,28521652262),(892,9003105611335123452051),(895,8634062630277010899082),(898,1966126),(900,139104932995265),(901,4464634531777360658457),(903,7600864798369482096774),(904,3449175),(907,76171219020335035855536300),(910,139103053766856),(911,3416445),(917,1139516821147631770),(919,12550627462),(921,1139547611231699122),(922,3416411),(924,1139547611231748312),(926,16644964481),(929,130304208887976),(930,41875570507365394138988525701561680024),(931,1139543209829310624),(934,9298212941231439749181),(935,121508115734677),(938,138553096110173),(939,103366643679371),(941,1116994424628682904),(944,3449203),(945,1139547611231781052),(949,1116998273120706712),(950,5050894460773731803735194545209366),(953,3800281511003225972778),(954,34760565381055563587575855),(955,9335151511563211866284),(956,8633918497494601515146),(957,1139513522210095274),(958,1918659564040838266886),(960,3416435),(963,1360145915297783846),(968,576496490458243114),(971,1657391190910009447),(972,120410617757883),(973,995401083450040472),(974,1139531114798727325),(975,1139516821147680944),(980,10335928343),(981,9335174003719671251113),(982,13208332681418425950255),(983,8633923006042299809964),(987,136350246838327),(997,139102986346675),(1000,117657945710681),(1004,31131758528153741401669642),(1008,3416427),(1013,136353804386393),(1014,120409074057386),(1015,13892731023),(1017,8597218685024632193230),(1020,83568722632727),(1021,1139544860908855483),(1032,2066283060076317294614),(1033,120410617782426),(1035,11585037196439035723823),(1038,136355885326525),(1039,74960522106096258303393944),(1041,1094477526070509718),(1043,1094477526070542490),(1045,869297544030929050),(1048,3800277004654618165270),(1049,124258908258418),(1055,8389140539),(1059,1441220604597829661),(1060,12618554848791562485782),(1062,120409141239986),(1066,1099011914909311159),(1068,139101174431901),(1075,8486475169637500305608),(1080,1139547611231781084),(1087,1139543762806513837),(1088,10738647179),(1097,108203104088588605979025455),(1098,12282159242),(1099,74960522106096258035064984),(1101,1053937981860438159),(1102,1974318),(1105,133603012305043),(1106,1139540462862344379),(1112,101167351849095),(1116,1085473625619144864),(1117,120960977551387),(1122,106115221594269),(1128,1139544311555596466),(1129,130305953980587),(1135,1139516821147566234),(1136,1139543209829400749),(1137,8929066404872709161106),(1138,103366643605651),(1145,70729097265498520244568235),(1147,1666466566462398514),(1151,1094477526137757862),(1156,1139544862318362829),(1158,136903762043084),(1159,136903761952921),(1164,1139547609687875765),(1165,8929070911221921120426),(1174,9335174031209609765079),(1175,120409141239978),(1181,76473745663681217957617864),(1186,9335174029561080512725),(1187,9187564044322335940742),(1188,1139544861915488429),(1191,1139516821147631786),(1193,8966176069101918019757),(1197,851282596369686674),(1198,106115489988765),(1199,106114684625049),(1200,1089990971155439762),(1202,103366643826731),(1206,842273747646120104),(1208,1139544312226742453),(1213,131953543487662),(1214,100616052613262),(1221,73147133372170714242826386),(1223,102816485294234),(1225,133605831155925),(1226,981904030141407378),(1228,1121529913046163637),(1230,103366643761299),(1235,1094477526137757831),(1236,1139531116342476954),(1237,20268245039),(1239,1103514961828012178),(1240,972895730300936330),(1241,6899911046515666509959),(1242,76473708765672976156090523),(1246,3984978658960616013862),(1247,24092467238),(1252,1139543212446720173),(1253,6899906535768877908119),(1255,9298280542513306992820),(1259,136901614297260),(1262,1966286),(1263,175),(1264,1094498968963571890),(1265,1067448780742549642),(1269,14429642890),(1270,128655343083563),(1279,1925326),(1280,270248416591077418),(1281,481918149437308975),(1282,32342565974218931517669423),(1284,139101174472872),(1285,1139547611231748280),(1286,119860592730187),(1287,8633913996085943459883),(1289,1139544861982597307),(1298,6863017558368784269427),(1299,1914089222441812010),(1301,3383424),(1304,1121529912375124149),(1306,8590467132),(1307,1139547611231649980),(1312,9335174031207529119901),(1316,76169411027718040785748122),(1317,113813010628679),(1318,1441222253865263145),(1324,75264192524147749270519960),(1325,76473745663672971553325268),(1326,139100906021032),(1333,9335147005211651268781),(1335,128657491869771),(1336,8634098644228005576842),(1337,1139540462795194525),(1339,106115490054297),(1343,175929444278328),(1344,1139516821281800360),(1346,1094498966950027442),(1351,9150553451042148909206),(1363,1117012018358452376),(1373,1035937327380496551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2572502 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xd52039c7d10e15 0xc4c43340959576 0x1a12060c29d06ba 0x32631285ef0d6a) (w 0x34e33f80d30cb1 0x2c622080b108d1 0x13ea085c2e70865 0xac40bc410f91a6)) (q (w 0x46e2638009007a 0x1fea091c4170d05 0x19f209bc38308fa 0x115c31287f91062) (w 0x62c4ee80130c22 0x21fc09686670e56 0xa440798545043a 0x5ec0ac825d02a6))) (q (q (w 0x27720a5c9df0026 0xc2c3b6416190fe 0x19c4044848300c2 0x115c00986250bde) (w 0x52c0b08611016e 0x4f44ef86670d06 0x87436c84cd0996 0xa4407981590a8a)) (q (w 0x974009817b02a6 0x54c24f8896827b 0x52e12e80130db2 0xa4c14a82df103d) (w 0x586079825d0026 0x12941b585dd0d9d 0x2dc11c84f70576 0xe2410e815d0e9e)))) (q (q (q (w 0xa4c14a875702ee 0x974074843f0de2 0x17ba0b2c13d01e6 0x1cf434286250456) (w 0x1e7c470815d0ec6 0x8e40c580130cce 0x97409e81650296 0xf7c1f0801882bb)) (q (w 0x2cc06b80d50012 0x25241e1882b133a 0x88409b8145093e 0x57441580ef01e6) (w 0x5940a5823902c2 0x3be009825d027a 0xf0420b841b0239 0x4c24f87630eee))) (q (q (w 0x47638480ef04ba 0x3c40db81850f3d 0xce40218052826f 0x4f610a81c68087) (w 0x494093833309b5 0x4f407a850f0f56 0x10fc11d884d0086 0x1e64236404384ba)) (q (w 0x494093841d09b6 0x3d448d83250f56 0x1ddc509843f0026 0x10c09b870904ba) (w 0x1c3a021c7091426 0xaec52c4137854e 0x140038149026e 0xcdc4d78325046e))))) (q (q (q (q (w 0x114c15b8008826f 0x35c06a82bb08a2 0x1ebc4268501015e 0x49c08f81370476) (w 0x246c1c487ab024a 0x10fc02184ab01ea 0x3bc4ef825d0026 0x10643d74043823a)) (q (w 0x246c45289df01de 0x47400980431232 0x1c4f1411f84ba 0x246448d811f135e) (w 0x47402187fb114a 0x3bc4ef825d0026 0x1a041f380c88087 0x1cf434280890cfa))) (q (q (w 0x199c02189df0c22 0x1fe431240c98026 0x5c208ec0130cce 0x14f42b780cf054a) (w 0x18942f781f5039e 0x184434280890cfa 0x199c02187eb0192 0x10e08e89df0026)) (q (w 0x115c4ee40c98896 0x10e0648043019f 0x3d43d7823704c1 0x9740c0844908ca) (w 0x10c3798a768193 0x3d2021c25d01de 0x6c45c856d0336 0x171409280f481df)))) (q (q (q (w 0x14ac12e8293052a 0x47600d88b901de 0xd4c14a832b1235 0x474136873d04ba) (w 0x4b400d801313da 0x2641b08738823b 0x28dc17780c5121a 0xd4c48d849f0ec6)) (q (w 0x1cf412e804311be 0x26600d801304da 0x3164f6811d025a 0x47e00d80130c49) (w 0x59c062817f0191 0x27b4096852b11be 0x153454740c98036 0x169c01c849b0ff6))) (q (q (w 0x3243cf855d089a 0x253c46f892f01aa 0x14ac074825d0086 0x31408e812d0026) (w 0x110a064c01b13da 0x72c00c853b0546 0xa440f281110012 0x8cc06b80d50166)) (q (w 0x660c5801b0026 0x4aa06bc44701c5 0x11f406b807f022a 0x3d414583fb09a6) (w 0x112c009882b047a 0x35e00d844d022e 0x35c05b8a6f0031 0x113433e86590202)))))) (q (q (q (q (q (w 0x4b408f844b034a 0x31408e89ed02ce 0x157414840198192 0x44600d80130466) (w 0x6c4c7882b01e9 0x641ed8111022b 0x31406489ed025a 0xcd43a240198036)) (q (w 0xa2c1fd83d909a6 0x1c2411e882b022a 0xf5c0e541118036 0x19f432c8101054a) (w 0x112c2268a6f03ca 0x44411980b70522 0x47c0c580190cce 0x47407489ed025a))) (q (q (w 0x6600d80c50192 0x4c343805d08d1 0xfec05b844b01ce 0x45c11c825901ea) (w 0x4b400c8241089a 0x324384811d13da 0x6a02ec01b018a 0x26fc449411583f2)) (q (w 0x3d40de84d307ca 0x1a0c00d828f02fe 0x640bf80f51332 0x19f408083c313da) (w 0x31408f801b0192 0x27b208bc67f023a 0x60408b412592ca 0x66062801b0032)))) (q (q (q (w 0xa3408a805d07b5 0x6c06289ed023a 0x112c00c405d8192 0x66062805d024a) (w 0x17629286a31125 0x3160308a770bdd 0x72c07480870bdd 0x18940b4852f0dd2)) (q (w 0x21e00d82930026 0x21c064c10105e9 0x4c00c86250316 0x31431240878036) (w 0x21a062c01b0026 0x6040bf80f5036e 0x32435040878036 0x640098625010e))) (q (q (w 0x9b4043c01b0316 0x45e4bd81a88193 0x246c4d780070829 0x6c009847b06a6) (w 0x1cf419581170656 0x21c0b3801b0026 0x1dcc33e40878192 0x6c00986250896)) (q (w 0x7940c580190193 0x45e043801b0522 0x184333890d06a1 0x103c2cf853f039a) (w 0x1b5c02881450772 0x10943a180990092 0x62c51b876305de 0x189433f81b703ca))))) (q (q (q (q (w 0x8742f7821b0026 0xd42024c01b0e7a 0x3d447286d9099a 0x6ac192804309be) (w 0x1cf410d80490352 0xa5400c8013022e 0x21c00d8291036e 0x794064826c8093)) (q (w 0x62c00c801b0522 0x3d2024c049010e 0x127c0a283c30a2a 0x9bc4ad81a900a2) (w 0x4c39e826d04ba 0x19f2028c1b90036 0x189431a844b140a 0x90c0c5801304ba))) (q (q (w 0x62c0cf40878036 0x35c08840998486 0x3bc0c0895f07b6 0x2641188233022a) (w 0x47c225867d0202 0x19fc02880870a56 0x1260b3801b0092 0x1d5453780910ce1)) (q (w 0x1c44063866713c2 0x5bc296852f0e6a 0x19642448359060e 0x113407383db07b2) (w 0x4c0c0856d12be 0x6c29580490032 0xf241e1811f0202 0x2784226827a80a3)))) (q (q (q (w 0x26c0c640878092 0x5040f882a90c02 0x1ba4388822d039e 0x5bc296852f0dd6) (w 0x199c0308101087a 0x128c07a814d010e 0x642448481060e 0xf0c08f867f0092)) (q (w 0x39c31a80510792 0x454121852b0036 0x10f204cc5ef00a2 0x19fc04c8683032a) (w 0x18d408f81010486 0x204204cc051022a 0x8b404b80dd00b2 0x40414b81e50b0e))) (q (q (w 0x14408a86350132 0x6408f801b0486 0x56c54280f48133 0x640eb86830132) (w 0xf0c121811f0092 0x14408a86350792 0x3d454286828133 0x874074839903ae)) (q (w 0x14408a86350132 0x12400c83c90786 0x90c00d811f0a56 0x1ebc31a409985ea) (w 0x134c063c48b074a 0x1a0c1dd80f30092 0x112c33e867f05aa 0x264295821502ce))))))) (q (q (q (q (q (q (w 0x32600c811f0036 0x1214196804500a5 0x1a0c2518a31027a 0x19f406483e500ba) (w 0xa4c074844b0786 0x12400c8215118a 0x6c08f852b0cfe 0x12424040458132)) (q (w 0x14c02e868280a7 0x3d40bf82910996 0xfc41fd83c30cfa 0x14ac33f801907ca) (w 0x11404c801b023e 0x104c2268a6e80a7 0x14cc292405d8cfe 0x18d4426805d0b3e))) (q (q (w 0xeec14881e50eea 0x112c07a867d02fe 0x12400c846b07b6 0x6c295811f0cfe) (w 0x11a202ec0450132 0x14c02482390e86 0x11402880f502fe 0x199a029c01b0132)) (q (w 0x204408f8061010e 0x3a40f285ef00a6 0x5fc4ae82950522 0x40402883c301ea) (w 0x6c08f80190792 0x17434180450132 0x154c341404585ea 0xa4c3a386e080a3)))) (q (q (q (w 0x2a02029c01b01d2 0x6c07480530e8e 0x176504801a80a7 0x26f2043c87f0f5d) (w 0xe8a04cc1010776 0x19c2064c01b0302 0x25c33382c108f2 0x1bac2c4822d07a6)) (q (w 0x4c312852d0a5e 0x11a40b783e50036 0x112c33e81010302 0x9c412180130c4a) (w 0x5c4064825d0c6a 0x35e00d80450032 0x3be00d80130735 0x19f407780d70d05))) (q (q (w 0x97431a82430896 0x6c02280190192 0x19c445d822c8193 0x14b416382cb0dd6) (w 0x1204276816f061e 0x19fc0b880490032 0x189408080c9084a 0xf0c00d8013008a)) (q (w 0x1fac01f40d78792 0x122414883070432 0x1c4433889e10cce 0x5bc187852f0596) (w 0x19fc0b880490032 0x40406484250302 0x4c02287090c4a 0x3be1e483c30036))))) (q (q (q (q (w 0x90c12e80d70c69 0xbd400d804501de 0x1a0c04c82f481af 0x64064842501ae) (w 0x6c00986250cfe 0x1fac10980c48193 0x121c183803f0282 0xf944e480f5094e)) (q (w 0x278433382a507a6 0xb2c38885890ce2 0x5bc18786830a5e 0xf0c33e81010132) (w 0x19fc0b880490032 0x32402e80130c4a 0x112c022801b0e12 0xeec06384f68133))) (q (q (w 0x1240b3844b0cfa 0x6400986250cfe 0x5fc07a89710d06 0x32402e8099084a) (w 0xa42062c0450036 0x21fc27b80f50382 0x31e235801b00ba 0x3d447080530eb5)) (q (w 0x314063868312e2 0x32402e8099084a 0x6c02287090026 0x1140678088808b) (w 0x143a029c01b0026 0x95424f86df062e 0xcf403086830cce 0x14bc3748053039e)))) (q (q (q (w 0x12400c863502d6 0x8742f780130c4a 0xa440f280450e7a 0x6c14a80e70036) (w 0x146c06a835080a7 0x1b640a584fb099a 0x253c39587af02b2 0x1cf410e80530086)) (q (w 0x59c00d8291052a 0x253a029c0450092 0xbf44ee405d91e6 0x1843d4866706ae) (w 0x6c009862500b2 0x26c127877c80c3 0x7940d888590c02 0x7440e680f901fe))) (q (q (w 0x4c312852f0dd2 0x1bac114822f0036 0x26600c816b0a5a 0x6c28280610bdd) (w 0x10404c8059012e 0x6541178475060e 0x189419586830c6a 0x11ec24580130e7a)) (q (w 0x14b43c086eb008a 0x14c02e801902d6 0x9b400d81670092 0x11bc4194041808a) (w 0x9b2029c3070772 0xd84505405d808a 0x65450040618e66 0x3d410d80610d06)))))) (q (q (q (q (q (w 0x6400986250c6a 0x9bc12e82430092 0x6c020805d04d6 0x112400cc0450e7a) (w 0x10636f86828037 0x64229801b13b9 0x184422787050033 0x6e51a80198032)) (q (w 0x1a0a022c15f0d05 0x11ac0d54049862e 0x18624f868280bb 0xc9a04cc46b0645) (w 0xc74341409b88d6 0x31e23e8682818b 0x139a064c01908c1 0x68434140d58032))) (q (q (w 0x3be250868281af 0x1a0a07cc1a30d05 0x21c434141118b92 0x45e4118682822b) (w 0x94a08ec0191455 0x64134411f8032 0x49e00c82e4824b 0xc6a095c01905ed)) (q (w 0x228c34141378032 0x5064968682827b 0x1a0a0a4c93b0d05 0x642f2414b8b9e) (w 0x5664c98682829b 0x1a0a0adc0190f21 0x2664341415d87ee 0x586235898a82bf)))) (q (q (q (w 0x1a0a0b2c0190685 0x2154341416b934e 0x5c647f868282df 0x1a0a0bbc7630d05) (w 0x11ac4da417991a2 0x5fe4a9868282f7 0x1a0a0c0c6f90d05 0x29043414185946e)) (q (w 0x63600c837c830f 0x29320c7c019074d 0x641da419b8032 0x68623584ae833f) (w 0x87a0d1c46b05f5 0xc2434141a58032 0x6a600c81fe834f 0xf2a094c46b0251))) (q (q (w 0x11ac15641ab88d6 0x6e623582e0836f 0x125a0dec2d70d05 0xe434141bf88d6) (w 0x9e01386828073 0xf6a0e0ca6b0d05 0x641cb41c388d6 0x71e4138682838b)) (q (w 0xd9a019c46b0065 0x6405e41cb88d6 0x73652d8682817b 0x1a0a0a2c1450d05) (w 0x6416c41d38e72 0x11e023868283ab 0x273a026c46b0099 0x11ac23841d788d6))))) (q (q (q (q (w 0x1a0c00c81ae83bb 0x7a615c8682835f 0x238a0f5c2cd0d05 0x11ac4b041f188d6) (w 0x7e600c827283eb 0x1a0a0ffc2bf0d05 0x11ac02d42018512 0x80e00c828080b7)) (q (w 0x1a0a103c019067d 0x2943414105820a 0x34600c80d0814b 0x1a0a099c0190265) (w 0x6406941318262 0x11ac00c801e81a7 0xc60188682803f 0x1a0a060c0c10d05))) (q (q (w 0x6421b404f809e 0x21e23580868033 0x191a0a7c14f0d05 0x15ec09542098232) (w 0x7b4101420b8726 0x4dc1dd8a268427 0x205c0da81f8842b 0x6d608f851f0322)) (q (w 0xbe20fcc3ed0191 0xa6c553421781e2 0x86e38881248433 0x191c10ec1ed0349) (w 0x886096818c843f 0x1902112c01b0c8d 0x91c1de40d981b2 0x8ae22c86108453)))) (q (q (q (w 0x1842116c12d02b5 0x20c0d5423188b6 0x6ae02587ee8107 0xbcc02381bf0135) (w 0x6ce0d9812a8137 0x18940dfc08903a1 0x8d608f818b0a7e 0xf3417f82c703a9)) (q (w 0x19f40d9818d0546 0x19fc31a813508ae 0x16422980370136 0xc04040804b060e) (w 0x12c004845b0c22 0xdfc2ef409b80fa 0x26c10f8624846f 0xb44190421f8bde))) (q (q (w 0x14640454239853e 0xcc422684570256 0xc1c02c829d065a 0x86c0b9408b8cce) (w 0x199c18380590fd6 0xf9407e80c88437 0xd643408031058a 0x4742b785a502e6)) (q (w 0x1134150821b0256 0x54229808b0132 0x199c04282370472 0x26c025830700b2) (w 0x21616d8008802b 0x5f2045c07f0096 0x19c43008635013e 0x26609585790482)))))))) (q (q (q (q (q (q (q (w 0x1ba404c818b037d 0x116c3088625024a 0xac06f80e708ae 0x1644f580370052) (w 0x22c163809b060e 0x2200ac21f002a 0x54036804b05ba 0x24405f817c8117)) (q (w 0x180406d85790036 0x39416386470ce2 0xdc18380df01d2 0x1c411c82e30052) (w 0x214045804b002a 0x5600a804b00da 0x292c0d9401b8312 0xc1c02c801b0cce))) (q (q (w 0x1b7200ac1ab002a 0x112c044401b87f6 0x19fc3c386110026 0x113c08f85330c22) (w 0x26cc0a340298c6a 0x243201bc0f3040a 0xe403080311212 0x1b613f80f48097)) (q (w 0x56a02ec7cb00b9 0x2a3a042c12d0486 0x1b2045c3510666 0x25b43bd4037806e) (w 0x171c298406d81ea 0x7940d24091826e 0x58c0bc82228133 0x27e00981608137)))) (q (q (q (w 0x21a013c1b9004d 0x65c103408784ba 0xf7400a838e817f 0x19f200ac2db016a) (w 0x7bc34940b5831e 0x1a54314864b0c72 0x4c0d286528193 0x7ac0ef40db83ca)) (q (w 0x1842073c0d702d6 0x904096813f0352 0x3dc00482430166 0x4f40b8816b01ce) (w 0x4c32980d701b6 0x3a637b813681b7 0x1392079c143023d 0x24207ec1d3020a))) (q (q (w 0x15ac3154091825a 0x4f602c81ce820b 0x4fe33f80190c69 0x56e1aa81f506ad) (w 0x452022c06b0089 0x2ec0d6406b8872 0x7440c580528177 0x1612029c1010bf6)) (q (w 0x692000c3bf0002 0x20fc34a40218042 0x34e0698670822b 0x19fc3388a0d0a71) (w 0x58e178862682c3 0x7ec3cb81510215 0x42e1d581a503ee 0x1ae035890d0061))))) (q (q (q (q (w 0x546188835d10cd 0x12403081410815 0x1840a083d482d7 0x30c34740498092) (w 0x3be07783ee8187 0x18ac50783750c59 0x18420a0c0690c52 0x63c31b4173817a)) (q (w 0x4c22d817282f3 0x115c229811f0a66 0x6d41b9822e82e7 0x5f608f851f0322) (w 0x3b43ec80a1017d 0x104c21482cf02fa 0x49c3f08069042a 0x2fe313810301f6))) (q (q (w 0x112407dc17313b9 0x19402981b28207 0x17ec09980630002 0x14fc2038101054a) (w 0x60928589023e 0xa6081802901f5 0xf2029c0a30f59 0x59c22e403d82ce)) (q (w 0x3ee0b381128147 0x251a080c1670a41 0x59c0c0410382ce 0x5ce0b3889a8227) (w 0x1de20bec167034d 0x59c019418182ce 0x1ee0b3807a8067 0x2e20c4c167055d)))) (q (q (q (w 0x59c05240b982ce 0x2560b38094814b 0x46a043c167010d 0x59c048411b82ce) (w 0x59e1fc82a08123 0xbc40c7c0290c8d 0x23dc3f941918d0a 0xe20cbc4d909aa)) (q (w 0xef201cc06b0092 0x5e40ca82470d8e 0xeac0cd81a50362 0x47c299811d0a9e) (w 0x612024c1250ec2 0x69412181e50262 0x12d4024406b8756 0x65a098c18f09ba))) (q (q (w 0x194286418586ca 0x17d40c2866700c6 0x4bc09981e503da 0xd8c082833d03a2) (w 0x63c098868b0c76 0x47c29f85330392 0x1902031c1250ec2 0xa431786490002)) (q (w 0x90c21c81768003 0x1a2a032c3ab00d6 0x199c000806500a6 0x18c09183b90072) (w 0x162420381c908a6 0x60c88395024a 0xe625a883f0091 0x14cc01486c70c91)))))) (q (q (q (q (q (w 0xa41044053823e 0x1362000c00100c7 0x19648780ef02ce 0xa82000c4490001) (w 0x1ae486817502a2 0x8a2000c4510001 0x6941d5819b03ce 0x48e0bc8704820b)) (q (w 0x4be324809d0c95 0x48c09780490d21 0x408f85330e0a 0xbc434984b50052) (w 0x14cc3828123025e 0x1260148001023e 0x10940508a730ce5 0x5a40fc80ed01fe))) (q (q (w 0x58c30181a50336 0x914123809d0d16 0x4d41438a030486 0x48c0ca812f0092) (w 0x16942a781c90052 0x408f8533023a 0x1c12024c4dd0e0a 0xe4064405380a6)) (q (w 0x153c0e480290d22 0x14c3828001023a 0x30a01cc1230092 0xe40ca8135013a) (w 0x1c1402980490246 0x8ac01cc11f0a66 0x14e014819c8093 0xe204ec0010092)))) (q (q (q (w 0x6406840a1883e 0x30e08e854f0392 0x4742a781050d21 0x1b340928761032a) (w 0x14cc1e480c3096a 0xa40c784dd023e 0x28400080490072 0x27436681148073)) (q (w 0x47c29980a10072 0x180201cc0490002 0x7941218249030e 0x63c34081a50756) (w 0x4640c880390c6a 0x14cc2164039831e 0x64a024c11f107e 0x227401c409d8052))) (q (q (w 0x12e0b5804a8143 0x14cc05081c90179 0xe2000c001023e 0x18ba000c0010896) (w 0x42a010c0290042 0x643144039907e 0x114c11880010c3a 0x1a4401c86888033)) (q (w 0xe608e85a50c72 0x14e22980530461 0x23a01cc0390d25 0x23e340867d0fd6) (w 0x1b34010806f0285 0x14c01c811f0a66 0x113411884530032 0x5644a2401988ae))))) (q (q (q (q (w 0x26542ef80308043 0x3e406280408063 0xe600680150012 0x8601c80210399) (w 0x188a01cc9ab1449 0x17dc05f82c70306 0x18a413e818d03aa 0x18ac0348141141e)) (q (w 0x8c400080290c3e 0x47c299809c8083 0x79401c40538462 0x14cc0208217034a) (w 0x14c00c8231023e 0x14a01cc63508a6 0x18d422982310092 0x431240398072))) (q (q (w 0xd9405380ea8003 0x2407e85d71102 0xa4010817d0102 0x18c00c800d0462) (w 0xe422983c30002 0x1dc079400188ae 0x277422680008033 0x1c7418c89a88003)) (q (w 0xa604081428043 0x78201cc89d0001 0x8441b2801b012a 0x10624680728037) (w 0x401c8449027d 0xc601881448003 0x201cc1990001 0x97c000404984ae)))) (q (q (q (w 0x18e05b800080a7 0x2034c0b30001 0x2a400040738466 0x256057800080ef) (w 0x204ec23f0001 0x99c00040a18476 0x2a61208000814f 0x2057c0d70001)) (q (w 0x99400040b38276 0x2f61318000816f 0x205fc72f0001 0x44400040c39056) (w 0x32608b8000818b 0x2068c15d0001 0x27c00040d782be 0x19e0338000813f))) (q (q (w 0x2076c79d0001 0x5bc00040f991ca 0x3fe0b8800081fb 0x2082c17f0001) (w 0x68c000410b8226 0x44e0ed80008223 0x208aca490001 0x89c00041178376)) (q (w 0x4760c080008233 0x2091c1c70001 0x2b4000412f8a02 0x4c62028000815b) (w 0x2099c2e90001 0x2ac00041358312 0x2e605c80008157 0x2023c0470001))))))) (q (q (q (q (q (q (w 0x9fc000413b94ba 0x5060a38000827f 0x2017c02f0001 0x7ac000414383d2) (w 0x5460f88000828f 0x20acc84d0001 0x804000415d83fe 0x296052800082bf)) (q (w 0x2027c04f0001 0x10c000400b8016 0x21e04380008087 0x20b1c1bd0001) (w 0x1fb400041678382 0x9e013800082d7 0x208dc11b0001 0xdc000405f80be))) (q (q (w 0x5be4e58000806f 0x20b8c5650001 0x36c000406d80da 0x39e073800081b7) (w 0x43a000c0bb0001 0x29e05381830742 0x5341e784bb02c9 0x13c1dd86bb0616)) (q (w 0x19c41e1867f026e 0x2ee333867d054a 0x17ba053c0a701d9 0x2f407a40ed8426) (w 0x82c329405380a6 0x192c32086450bf2 0x43e096809c817b 0x4de05c8091013d)))) (q (q (q (w 0x75a047c08f0d09 0x50408180fb01e2 0x3ee15a815a81e3 0x282081c09102a1) (w 0x19fa042c16b010a 0x22407440a1833e 0x536067837101d3 0x3dc0ec810f02d1)) (q (w 0x79400481410bae 0xeac0d280190486 0x47c299800d06e2 0x5344ee86470d02) (w 0x27740a6800d017e 0x1c01e8066801b 0x19e006824c8033 0x17c042410f803a))) (q (q (w 0x44a00ac371002a 0x212202fc3ab0486 0x175c02c806f0fd6 0x47c2b7802900be) (w 0x5400683710256 0x1a04033810f13ba 0x1f401d89dc801b 0x2a006c067001a)) (q (w 0x25400489dd0106 0x19c006806900c6 0x29c1cf806a8017 0x40c1b8400d8896) (w 0xa601e80e2802b 0xdc201dc00700f2 0x1892003c0070052 0x1c07c824301da))))) (q (q (q (q (w 0xdc400a80190c8e 0x1894050867c800f 0x2a00cc44b0cb2 0x1400a40298892) (w 0x11a2003c007002b 0x8401684f30a2e 0x112c04086d1085e 0x80c0fe86848043)) (q (w 0x1bc017801d0bde 0x44401980e302d6 0x412180b70042 0xdc405c8009004e) (w 0x3ac04688b08003 0x72c07180dd0236 0x29c000800300fa 0xa405c80070016))) (q (q (w 0x112c00d400186e2 0x1a141a286868043 0xe4406580eb0042 0x9401381310486) (w 0x204368800901ba 0x1042f740218172 0xbc32386850d0e 0x38c121816b00de)) (q (w 0x16c08880270056 0x8605c80210396 0x3402981570159 0x1c5a006c13f006e) (w 0x88c3b58517005a 0x154006821906de 0xe4458808d01d6 0x38c06e811b0622)))) (q (q (q (w 0x1f437f81cb023a 0x2e400080210006 0xa4003800b06e2 0x3604081b68003) (w 0x8607b822102dd 0x12cc0c5801f0ccd 0x504269848b0042 0x112c05583fb041e)) (q (w 0x8605d8684803f 0x3400f80258cb2 0x112c1b881350012 0x5c40a980b0801b) (w 0x8401b8141016e 0x56c092876103ba 0x38c0c58011001e 0x34001807d023a))) (q (q (w 0xe1b881350896 0xdc400e808101e5 0x2cc054400d800e 0x76017889501ea) (w 0x4040c581a50099 0x83c0928761003a 0x112c07881e5040a 0xa4000800306e2)) (q (w 0xe006800b000e 0xc00ec44b0049 0x1c0148001001a 0x26406c40038016) (w 0x56c00e844b0282 0x1f40718011001e 0xa40008003000a 0x2c226800b000e)))))) (q (q (q (q (q (w 0xe226800a8003 0x1fc04a806301f5 0x1e225800a800b 0x199a006c75501a5) (w 0x1c074400f82c2 0x1604045401186e2 0x4a40d0817b09f2 0x78c01c80730266)) (q (w 0x24031815b002e 0x5e040809500d2 0xdc400b801b01d5 0x4a407080770016) (w 0x254034800900c6 0x211c2ff400b8102 0x4e43a684bf0766 0x47c10185790aae))) (q (q (w 0x2c3aa80bd0256 0x25c004813303ca 0x18c04a807700d2 0x1c01480110002) (w 0x4ac2bc800e800f 0x18c04b8029000e 0xdc2000c0030002 0x8d404e4003826e)) (q (w 0x24406180f50092 0x70c00181b700b2 0x7cc00989ff13ba 0x4f2001c3710002) (w 0x37c31280890f6e 0x27c004802301c6 0x4009811f0a7e 0xec0f9800306e2)))) (q (q (q (w 0x644ee400386e2 0xdc400980030cce 0x4c00a800113fe 0x1e05f80038002) (w 0x17433984350c41 0x25c051808702da 0x47c299812b0af2 0x27fc33f800d0026)) (q (w 0x25c0008371000a 0xc031809500ee 0x7143384005800e 0x1402186670eaa) (w 0xc04b806300ee 0x115c07440038002 0xc000801306e2 0x275c44a80a48003))) (q (q (w 0x4bc1b8816708a2 0x50a001c001015e 0x160008063112a 0x1e2f7821d0c49) (w 0x1e6c06f400b8c8e 0x55401581730262 0x140b58159018a 0x2c057837100c6)) (q (w 0x4b40b4400d8002 0x41c2a7806d0d5a 0x240648a7f01ee 0x204066807b0d02) (w 0x59c057812f06e2 0x114404784510002 0xe00586470006 0x25453881210135))))) (q (q (q (q (w 0x20408e80c903be 0x2c057837102c6 0x42409d400f8002 0x6940f280ff01ce) (w 0xc007804f0786 0x34000800b0c8e 0x19c401a81ae8007 0x79414285510c02)) (q (w 0x50c0ef809700ee 0xc00080db015e 0xe323800b001a 0x90c034822d0245) (w 0xc03e8147112a 0xdc4000800b0c8e 0xac40e838c8007 0x18c002816b02b2))) (q (q (w 0xf0c07e804f01a2 0x2bc224844b001e 0x26c2002c0010016 0x57c07e8051099a) (w 0x77c04a800914e2 0x58c040811d0192 0x3e00080af06e2 0x3c00685a7009d)) (q (w 0x2c00180050892 0x11c00340038002 0xc323800105e6 0x1622580ce8007) (w 0x189400280b506e1 0xe00180078026 0x5241b483f903a5 0xc40018001028a)))) (q (q (q (w 0x1124033400b8002 0x184085800a801b 0x2e00083710096 0x15c32380990125) (w 0x4641b280c1008a 0x406b800300e2 0x3e00680050786 0xd6432c803f0cf9)) (q (w 0x204c18380c709aa 0x4943888063022a 0x122c01a80d48023 0x4407787550296) (w 0x49c0f2871f00ca 0x35c0018647034a 0x3c34386670002 0x19c00683c30016))) (q (q (w 0x90c1124005800a 0xc00280e5022e 0x16033844d049a 0x41412182030c8d) (w 0x23403a804f0786 0x5740af810d12fa 0x794106800901ea 0x53c0348063012a)) (q (w 0x1bc064814303be 0xc0008005015e 0xe 0x0) (w 0x0 0x0 0x0 0x0)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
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
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h31 h48 h55 h59 h61 h79 h95 h111 h112 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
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
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2572502 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1421,(R Z2696 u114 114),(R (R Z3952 u48 48) u112 112)⟩,⟨(R u79 Z557 79),(R (R Z1629 u16 16) u31 31),(R (R Z2960 u123 123) u125 125),(R (R Z4137 u48 48) u112 112)⟩,⟨Z935,(R u40 (R u8 Z2015 8) 40),(R u63 Z3265 63),Z935⟩,⟨Z1226,Z2309,Z3763,Z1226⟩⟩,⟨⟨(R u65 Z231 65),Z1444,(R u119 Z2739 119),Z4038⟩,⟨Z637,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2994,Z637⟩,⟨(R u82 Z998 82),(R Z2112 u97 97),Z3341,(R u82 Z998 82)⟩,⟨Z1274,Z2365,Z3813,Z1274⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1499 u95 95) u125 125),Z2794,Z4067⟩,⟨Z698,(R u98 Z1828 98),(R Z3093 u59 59),Z698⟩,⟨Z1064,(R Z2193 u59 59),Z3589,Z1064⟩,⟨(R u82 Z1329 82),Z2525,Z3854,(R u82 Z1329 82)⟩⟩,⟨⟨Z522,Z1533,(R (R Z2881 u24 24) u55 55),Z4111⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R Z1901 u97 97),Z3195,(R (R (R u79 Z775 79) u95 95) u111 111)⟩,⟨(R u82 Z1120 82),Z2257,Z3683,(R u82 Z1120 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u119 Z2633 119),Z3883,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1426,Z2707,Z4019⟩,⟨Z597,Z1643,(R (R Z2964 u123 123) u125 125),Z4153⟩,⟨Z952,Z2067,(R u63 Z3271 63),Z952⟩,⟨(R Z1233 u72 72),(R Z2324 u111 111),Z3787,(R Z1233 u72 72)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1469 u31 31) u61 61),Z2757,Z4045⟩,⟨(R u79 Z647 79),Z1766,Z3003,(R u79 Z647 79)⟩,⟨(R u82 Z1011 82),Z2117,Z3496,(R u82 Z1011 82)⟩,⟨(R Z1283 u81 81),(R Z2377 u112 112),Z3828,(R Z1283 u81 81)⟩⟩,⟨⟨(R u65 Z446 65),Z1503,(R u127 (R u119 Z2834 119) 127),Z4073⟩,⟨Z710,Z1855,Z3111,Z710⟩,⟨(R Z1072 u81 81),Z2200,Z3595,(R Z1072 u81 81)⟩,⟨Z1341,Z2594,Z3861,Z1341⟩⟩,⟨⟨Z541,Z1538,(R (R Z2911 u104 104) u128 128),Z4118⟩,⟨(R u79 Z809 79),(R u98 Z1936 98),(R Z3201 u61 61),(R u79 Z809 79)⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2269,Z3718,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩,⟨Z1397,Z2656,Z3922,Z1397⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1430,(R (R Z2724 u55 55) u61 61),(R (R Z4025 u48 48) u112 112)⟩,⟨(R Z613 u68 68),(R (R Z1654 u95 95) u128 128),Z2969,Z4158⟩,⟨(R Z965 u81 81),Z2091,Z3325,(R Z965 u81 81)⟩,⟨Z1242,Z2329,Z3794,Z1242⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),Z1478,Z2768,Z4053⟩,⟨(R u79 Z657 79),Z1789,(R Z3016 u114 114),(R u79 Z657 79)⟩,⟨Z1027,(R u98 Z2151 98),Z3540,Z1027⟩,⟨(R u18 Z1299 18),(R u63 Z2394 63),Z3833,(R u18 Z1299 18)⟩⟩,⟨⟨(R u65 Z452 65),Z1510,(R u127 (R u119 Z2843 119) 127),Z4077⟩,⟨Z721,Z1880,(R (R Z3118 u123 123) u128 128),Z721⟩,⟨(R u18 Z1094 18),(R (R Z2219 u111 111) u123 123),Z3615,(R u18 Z1094 18)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2616 u55 55) u59 59),Z3868,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u79 Z545 79),Z1542,(R (R Z2933 u59 59) u61 61),(R (R Z4124 u48 48) u112 112)⟩,⟨(R u82 Z907 82),(R u98 Z1949 98),Z3222,(R u82 Z907 82)⟩,⟨Z1156,Z2276,Z3724,Z1156⟩,⟨Z1402,Z2678,Z3934,Z1402⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z1437,(R u119 Z2730 119),Z4031⟩,⟨Z625,(R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u36 36) u50 50),Z2978,Z4163⟩,⟨(R u18 Z972 18),Z2103,Z3333,(R u18 Z972 18)⟩,⟨Z1262,Z2361,Z3805,Z1262⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1495 u95 95) u125 125),Z2787,Z4060⟩,⟨Z663,(R Z1794 u97 97),Z3083,Z663⟩,⟨Z1051,(R u98 Z2161 98),Z3575,Z1051⟩,⟨(R u82 Z1319 82),Z2488,Z3840,(R u82 Z1319 82)⟩⟩,⟨⟨Z512,Z1528,(R u127 (R u119 Z2850 119) 127),(R (R Z4105 u48 48) u112 112)⟩,⟨(R u79 Z755 79),Z1892,(R (R Z3122 u123 123) u128 128),(R u79 Z755 79)⟩,⟨(R u82 Z1109 82),Z2223,Z3620,(R u82 Z1109 82)⟩,⟨Z1381,Z2623,Z3879,Z1381⟩⟩,⟨⟨(R u79 Z551 79),Z1551,Z2946,Z4130⟩,⟨Z922,Z1997,(R (R Z3226 u125 125) u128 128),Z922⟩,⟨Z1210,(R Z2300 u61 61),Z3739,Z1210⟩,⟨Z1410,Z2690,Z3946,Z1410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1423,(R Z2697 u114 114),Z3955⟩,⟨Z558,(R (R (R Z1630 u16 16) u24 24) u31 31),(R (R Z2961 u123 123) u125 125),(R (R Z4138 u48 48) u112 112)⟩,⟨Z936,(R u40 (R u8 Z2021 8) 40),(R u63 Z3266 63),Z936⟩,⟨(R Z1229 u72 72),Z2311,Z3765,(R Z1229 u72 72)⟩⟩,⟨⟨(R u65 Z232 65),Z1446,(R Z2751 u125 125),Z4040⟩,⟨Z638,Z1746,Z2995,Z638⟩,⟨(R u82 Z1000 82),(R Z2114 u97 97),Z3488,(R u82 Z1000 82)⟩,⟨Z1277,Z2374,Z3817,Z1277⟩⟩,⟨⟨(R u65 Z437 65),Z1500,(R Z2802 u114 114),Z4068⟩,⟨Z700,(R u98 Z1839 98),(R Z3094 u59 59),Z700⟩,⟨Z1069,(R Z2195 u59 59),Z3591,Z1069⟩,⟨(R u82 Z1331 82),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3858,(R u82 Z1331 82)⟩⟩,⟨⟨Z528,Z1534,(R u119 Z2886 119),Z4113⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z1903 u97 97),(R Z3198 u61 61),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1121 82),Z2258,Z3684,(R u82 Z1121 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2644 u123 123),Z3884,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z88,Z1427,Z2710,Z4022⟩,⟨Z598,Z1644,Z2965,Z4154⟩,⟨Z960,Z2076,(R u63 Z3273 63),Z960⟩,⟨Z1235,(R (R Z2325 u111 111) u125 125),Z3789,Z1235⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1470 u31 31) u61 61),Z2761,Z4046⟩,⟨(R u79 Z648 79),Z1777,Z3004,(R u79 Z648 79)⟩,⟨(R Z1021 u68 68),(R u34 Z2125 34),Z3536,(R Z1021 u68 68)⟩,⟨(R Z1285 u81 81),(R Z2378 u112 112),Z3829,(R Z1285 u81 81)⟩⟩,⟨⟨(R u65 Z447 65),Z1504,(R u127 (R u119 Z2837 119) 127),Z4074⟩,⟨Z713,Z1866,Z3112,Z713⟩,⟨(R Z1075 u81 81),Z2205,Z3596,(R Z1075 u81 81)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2598,Z3862,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z542,Z1539,Z2912,Z4119⟩,⟨(R (R Z829 u72 72) u112 112),(R u98 Z1937 98),(R Z3202 u61 61),(R (R Z829 u72 72) u112 112)⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R Z2270 u112 112),Z3719,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩,⟨Z1399,Z2665,Z3924,Z1399⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1432,(R (R Z2726 u55 55) u61 61),Z4028⟩,⟨(R Z615 u68 68),(R (R Z1655 u95 95) u128 128),Z2971,Z4160⟩,⟨(R Z966 u81 81),Z2093,Z3327,(R Z966 u81 81)⟩,⟨Z1247,Z2339,Z3800,Z1247⟩⟩,⟨⟨(R (R Z299 u66 66) u72 72),Z1479,(R Z2778 u50 50),Z4054⟩,⟨(R u79 Z658 79),Z1790,(R Z3017 u114 114),(R u79 Z658 79)⟩,⟨Z1037,(R u98 Z2154 98),Z3543,Z1037⟩,⟨(R u18 Z1303 18),(R u63 Z2396 63),Z3835,(R u18 Z1303 18)⟩⟩,⟨⟨(R Z507 u66 66),Z1516,(R u127 (R u119 Z2846 119) 127),Z4078⟩,⟨Z722,Z1882,(R (R Z3119 u123 123) u128 128),Z722⟩,⟨(R u82 Z1103 82),(R Z2220 u123 123),Z3616,(R u82 Z1103 82)⟩,⟨Z1369,(R (R Z2619 u55 55) u59 59),Z3873,Z1369⟩⟩,⟨⟨Z546,Z1547,(R (R Z2934 u59 59) u61 61),Z4127⟩,⟨(R u82 Z910 82),Z1958,Z3223,(R u82 Z910 82)⟩,⟨(R u119 Z1165 119),Z2294,Z3733,(R u119 Z1165 119)⟩,⟨Z1403,Z2681,Z3935,Z1403⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1438,Z2733,Z4032⟩,⟨Z626,(R u98 Z1735 98),(R Z2990 u50 50),Z4164⟩,⟨(R u18 Z974 18),Z2106,Z3335,(R u18 Z974 18)⟩,⟨Z1265,Z2362,Z3806,Z1265⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z1496 u95 95) u125 125),Z2788,Z4061⟩,⟨Z664,(R Z1795 u97 97),Z3085,Z664⟩,⟨Z1057,(R u98 Z2163 98),Z3577,Z1057⟩,⟨(R u82 Z1322 82),Z2499,Z3841,(R u82 Z1322 82)⟩⟩,⟨⟨Z516,Z1529,(R u127 (R u119 Z2852 119) 127),Z4108⟩,⟨(R u79 Z761 79),Z1893,(R Z3123 u128 128),(R u79 Z761 79)⟩,⟨(R u82 Z1113 82),Z2233,Z3633,(R u82 Z1113 82)⟩,⟨(R Z1388 u95 95),(R u119 Z2626 119),Z3880,(R Z1388 u95 95)⟩⟩,⟨⟨Z554,Z1552,Z2947,Z4132⟩,⟨Z924,(R u119 Z2000 119),(R (R Z3227 u125 125) u128 128),Z924⟩,⟨Z1213,(R Z2301 u61 61),Z3741,Z1213⟩,⟨Z1412,Z2691,Z3949,Z1412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1424,(R Z2699 u114 114),Z3956⟩,⟨Z562,(R (R (R Z1631 u16 16) u24 24) u31 31),(R Z2962 u123 123),(R (R Z4139 u48 48) u112 112)⟩,⟨Z948,(R u40 (R u8 Z2027 8) 40),(R u63 Z3268 63),Z948⟩,⟨(R Z1231 u72 72),Z2320,Z3774,(R Z1231 u72 72)⟩⟩,⟨⟨(R u65 Z233 65),Z1447,Z2753,(R (R Z4041 u48 48) u112 112)⟩,⟨(R u79 Z645 79),Z1763,Z2997,(R u79 Z645 79)⟩,⟨(R u82 Z1007 82),(R Z2115 u97 97),Z3491,(R u82 Z1007 82)⟩,⟨Z1280,Z2375,Z3826,Z1280⟩⟩,⟨⟨(R u65 Z441 65),Z1501,(R Z2804 u114 114),Z4069⟩,⟨Z701,(R (R Z1850 u68 68) u104 104),(R Z3095 u59 59),Z701⟩,⟨(R Z1070 u81 81),(R Z2196 u59 59),Z3593,(R Z1070 u81 81)⟩,⟨(R u82 Z1332 82),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3859,(R u82 Z1332 82)⟩⟩,⟨⟨Z532,Z1535,(R u119 Z2889 119),Z4114⟩,⟨(R u79 Z804 79),Z1905,(R Z3199 u61 61),(R u79 Z804 79)⟩,⟨Z1126,Z2259,Z3704,Z1126⟩,⟨Z1394,Z2647,Z3885,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1428,(R (R Z2721 u55 55) u61 61),Z4023⟩,⟨Z610,Z1646,Z2966,Z4155⟩,⟨Z963,Z2083,Z3317,Z963⟩,⟨Z1236,(R (R Z2326 u111 111) u125 125),Z3791,Z1236⟩⟩,⟨⟨Z244,(R (R Z1471 u31 31) u61 61),Z2762,Z4049⟩,⟨Z654,Z1780,(R Z3013 u114 114),Z654⟩,⟨Z1023,(R u98 Z2145 98),Z3538,Z1023⟩,⟨(R Z1286 u81 81),(R Z2379 u112 112),Z3830,(R Z1286 u81 81)⟩⟩,⟨⟨(R u65 Z449 65),Z1506,(R u127 (R u119 Z2840 119) 127),Z4075⟩,⟨Z716,Z1867,Z3113,Z716⟩,⟨Z1076,Z2211,Z3613,Z1076⟩,⟨(R (R Z1364 u31 31) u59 59),Z2610,Z3864,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u79 Z543 79),Z1540,Z2921,Z4120⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1938 98),Z3220,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R Z2271 u112 112),Z3721,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩,⟨Z1400,(R (R Z2671 u36 36) u50 50),Z3928,Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1433,(R u119 Z2727 119),Z4029⟩,⟨(R Z616 u68 68),(R (R Z1656 u95 95) u128 128),Z2972,Z4161⟩,⟨(R Z969 u81 81),Z2096,Z3328,(R Z969 u81 81)⟩,⟨Z1248,Z2348,Z3801,Z1248⟩⟩,⟨⟨(R u79 Z340 79),Z1481,(R Z2779 u50 50),(R (R Z4056 u48 48) u112 112)⟩,⟨(R u79 Z659 79),Z1792,Z3071,(R u79 Z659 79)⟩,⟨Z1038,(R u98 Z2157 98),Z3572,Z1038⟩,⟨(R u18 Z1306 18),(R u63 Z2399 63),Z3837,(R u18 Z1306 18)⟩⟩,⟨⟨(R Z509 u66 66),Z1520,(R u127 (R u119 Z2847 119) 127),Z4103⟩,⟨(R u79 Z751 79),Z1886,(R (R Z3120 u123 123) u128 128),(R u79 Z751 79)⟩,⟨(R u82 Z1107 82),(R (R Z2221 u111 111) u123 123),Z3617,(R u82 Z1107 82)⟩,⟨Z1370,(R (R Z2620 u55 55) u59 59),Z3874,Z1370⟩⟩,⟨⟨Z548,Z1549,(R (R Z2935 u59 59) u61 61),Z4128⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1969,(R (R Z3224 u125 125) u128 128),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u119 Z1168 119),(R Z2297 u61 61),Z3735,(R u119 Z1168 119)⟩,⟨Z1404,Z2682,Z3936,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z1439,Z2736,Z4034⟩,⟨Z627,(R u98 Z1736 98),(R Z2991 u50 50),Z4167⟩,⟨(R u18 Z985 18),Z2109,Z3337,(R u18 Z985 18)⟩,⟨Z1268,Z2363,Z3808,Z1268⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z1497 u95 95) u125 125),Z2789,Z4063⟩,⟨Z669,(R Z1796 u97 97),Z3088,Z669⟩,⟨Z1058,Z2170,Z3578,Z1058⟩,⟨(R u82 Z1323 82),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3848,(R u82 Z1323 82)⟩⟩,⟨⟨Z520,Z1530,(R u119 Z2855 119),Z4109⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1894,Z3177,(R (R (R u79 Z773 79) u95 95) u111 111)⟩,⟨(R u82 Z1115 82),Z2252,Z3639,(R u82 Z1115 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u119 Z2627 119),Z3881,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z555 79),Z1606,Z2948,(R (R Z4135 u48 48) u112 112)⟩,⟨Z926,(R u119 Z2003 119),(R u63 Z3235 63),Z926⟩,⟨Z1217,(R Z2302 u61 61),Z3756,Z1217⟩,⟨Z1413,Z2692,Z3950,Z1413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1425,Z2700,Z3957⟩,⟨(R u4 Z573 4),(R (R Z1632 u16 16) u24 24),(R Z2963 u125 125),(R (R Z4140 u48 48) u112 112)⟩,⟨Z951,Z2064,(R u63 Z3269 63),Z951⟩,⟨(R Z1232 u72 72),(R (R Z2323 u111 111) u125 125),Z3786,(R Z1232 u72 72)⟩⟩,⟨⟨(R u65 Z237 65),Z1455,Z2755,Z4044⟩,⟨(R u79 Z646 79),Z1765,Z2998,(R u79 Z646 79)⟩,⟨(R u82 Z1009 82),(R Z2116 u97 97),Z3495,(R u82 Z1009 82)⟩,⟨(R Z1282 u81 81),(R Z2376 u112 112),Z3827,(R Z1282 u81 81)⟩⟩,⟨⟨(R u65 Z443 65),Z1502,(R Z2805 u114 114),(R (R Z4070 u48 48) u112 112)⟩,⟨Z704,Z1852,(R Z3096 u59 59),Z704⟩,⟨(R Z1071 u81 81),Z2198,Z3594,(R Z1071 u81 81)⟩,⟨Z1337,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3860,Z1337⟩⟩,⟨⟨(R u79 Z539 79),Z1536,(R u119 Z2892 119),(R (R Z4115 u48 48) u112 112)⟩,⟨(R u79 Z806 79),(R u40 (R u34 Z1917 34) 40),(R Z3200 u61 61),(R u79 Z806 79)⟩,⟨Z1129,Z2265,Z3716,Z1129⟩,⟨Z1395,Z2652,Z3886,Z1395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1429,(R (R Z2722 u55 55) u61 61),Z4024⟩,⟨(R Z612 u68 68),Z1649,Z2968,Z4157⟩,⟨(R Z964 u81 81),(R Z2089 u33 33),Z3318,(R Z964 u81 81)⟩,⟨Z1239,(R (R Z2328 u111 111) u125 125),Z3792,Z1239⟩⟩,⟨⟨Z281,(R (R Z1473 u31 31) u61 61),Z2767,Z4050⟩,⟨(R u79 Z656 79),Z1781,(R Z3015 u114 114),(R u79 Z656 79)⟩,⟨Z1025,(R u98 Z2148 98),Z3539,Z1025⟩,⟨Z1288,(R Z2381 u112 112),Z3832,Z1288⟩⟩,⟨⟨(R u65 Z450 65),Z1508,(R u127 (R u119 Z2841 119) 127),Z4076⟩,⟨Z718,Z1872,Z3117,Z718⟩,⟨(R u18 Z1083 18),(R (R Z2217 u111 111) u123 123),Z3614,(R u18 Z1083 18)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3866,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u79 Z544 79),Z1541,Z2932,Z4123⟩,⟨(R u82 Z906 82),(R u98 Z1948 98),Z3221,(R u82 Z906 82)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R Z2275 u112 112),Z3722,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩,⟨Z1401,(R (R Z2673 u36 36) u50 50),(R (R Z3931 u48 48) u112 112),Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1436,(R u119 Z2729 119),Z4030⟩,⟨Z618,(R (R Z1657 u95 95) u128 128),Z2977,Z4162⟩,⟨Z970,Z2102,Z3331,Z970⟩,⟨Z1254,Z2349,Z3803,Z1254⟩⟩,⟨⟨(R u79 Z341 79),Z1490,Z2781,Z4059⟩,⟨(R u79 Z660 79),(R Z1793 u97 97),Z3082,(R u79 Z660 79)⟩,⟨Z1039,(R u98 Z2160 98),Z3574,Z1039⟩,⟨(R u82 Z1316 82),(R (R Z2404 u15 15) u48 48),Z3839,(R u82 Z1316 82)⟩⟩,⟨⟨(R Z510 u66 66),Z1527,(R u127 (R u119 Z2849 119) 127),Z4104⟩,⟨(R u79 Z752 79),Z1887,(R Z3121 u123 123),(R u79 Z752 79)⟩,⟨(R u82 Z1108 82),(R (R Z2222 u111 111) u123 123),Z3619,(R u82 Z1108 82)⟩,⟨Z1375,(R u119 Z2621 119),Z3875,Z1375⟩⟩,⟨⟨(R u79 Z550 79),Z1550,(R (R Z2938 u59 59) u61 61),Z4129⟩,⟨Z917,(R (R Z1984 u7 7) u55 55),(R (R Z3225 u125 125) u128 128),Z917⟩,⟨(R Z1176 u95 95),(R Z2299 u61 61),Z3738,(R Z1176 u95 95)⟩,⟨Z1407,Z2683,Z3944,Z1407⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z1441,(R u119 Z2738 119),Z4035⟩,⟨Z628,(R u98 Z1739 98),Z2992,Z628⟩,⟨(R u82 Z997 82),(R Z2111 u97 97),Z3339,(R u82 Z997 82)⟩,⟨Z1273,Z2364,Z3809,Z1273⟩⟩,⟨⟨(R u1 Z423 1),(R Z1498 u125 125),Z2793,Z4064⟩,⟨Z681,(R u98 Z1827 98),(R Z3092 u59 59),Z681⟩,⟨Z1063,(R Z2191 u59 59),Z3579,Z1063⟩,⟨(R u82 Z1325 82),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3849,(R u82 Z1325 82)⟩⟩,⟨⟨Z521,Z1532,Z2859,Z4110⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1898,Z3192,(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨(R u82 Z1119 82),Z2253,Z3641,(R u82 Z1119 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u119 Z2632 119),Z3882,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z1628 u24 24) u31 31),(R (R Z2959 u123 123) u125 125),(R (R Z4136 u48 48) u112 112)⟩,⟨Z934,(R (R Z2006 u104 104) u111 111),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z934⟩,⟨Z1223,Z2307,Z3757,Z1223⟩,⟨Z1414,Z2693,Z3951,Z1414⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
