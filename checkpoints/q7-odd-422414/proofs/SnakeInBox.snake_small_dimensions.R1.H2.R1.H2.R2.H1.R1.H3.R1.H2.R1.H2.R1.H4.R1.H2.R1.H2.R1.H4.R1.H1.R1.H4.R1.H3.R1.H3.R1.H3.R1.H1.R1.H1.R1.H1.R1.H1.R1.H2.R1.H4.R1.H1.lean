import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2500260 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 102816283967642) (lf 15638257891) (lf 117657408552976)) (node (lf 1812127763) (lf 5436448843) (lf 8389599349) (lf 16107462768)) (node (lf 2214830105) (lf 14228807826) (lf 3522841) (lf 136353804124246)) (node (lf 25841409253391) (lf 53332555817037) (lf 3391835) (lf 25841409253391))) (node (node (lf 13355786375) (lf 1630279) (lf 1117024664621465828) (lf 10201096216)) (node (lf 3691192343) (lf 12322848423588720623686) (lf 1761463) (lf 136351119769646)) (node (lf 1859747) (lf 9003002018649834406036) (lf 3506479) (lf 138553498501216)) (node (lf 131953073684624) (lf 139103322218653) (lf 3539303) (lf 131953073684624))) (node (node (lf 11476787339) (lf 963883583378350214) (lf 62129722712109) (lf 102265050841116)) (node (lf 14563877013) (lf 62128917192783) (lf 139104597410012) (lf 117660227125306)) (node (lf 819750800901554310) (lf 53332287348761) (lf 3309885) (lf 138554169589866)) (node (lf 4094074931) (lf 53332555800657) (lf 3506547) (lf 4094074931))) (node (node (lf 3154239495) (lf 15638077641) (lf 62129722695761) (lf 12215148598)) (node (lf 85772310036618) (lf 132506252353741) (lf 3260675) (lf 13825163342)) (node (lf 129205167055019) (lf 136904298930389) (lf 3408207) (lf 129205167055019)) (node (lf 2039991) (lf 128658163130530) (lf 3416479) (lf 2039991)))) (node (node (node (lf 1204363) (lf 11658900734476825231388) (lf 1044962122311188646) (lf 15369109520)) (node (lf 5570256915) (lf 7315628109) (lf 8389566517) (lf 100067235512366)) (node (lf 6509830169) (lf 7852433491) (lf 3440927) (lf 1876058)) (node (lf 1360112928808026126) (lf 68725718605901) (lf 3244381) (lf 1360112928808026126))) (node (node (lf 110510650499207) (lf 47834057990151) (lf 1630362445917470794) (lf 123155503644696)) (node (lf 5838659603) (lf 114912858300615) (lf 13872528070710125199448) (lf 113261912113206)) (node (lf 1482925) (lf 12617996333166656897094) (lf 3359031) (lf 15705350250)) (node (lf 3959857203) (lf 1008927826794610844) (lf 3457387) (lf 3959857203))) (node (node (lf 13624500363) (lf 5973286983) (lf 139104396091627) (lf 10469720092)) (node (lf 6107144219) (lf 62128917192777) (lf 1056863) (lf 15369453626)) (node (lf 32438747504683) (lf 53332287332377) (lf 3195205) (lf 32438747504683)) (node (lf 16443154611) (lf 106390194929471084095537184) (lf 3342709) (lf 16443154611))) (node (node (lf 113809185431691) (lf 1663051) (lf 1657395039200673872) (lf 13825761358)) (node (lf 121506572230797) (lf 132506252353681) (lf 3416479) (lf 126457662455886)) (node (lf 8633859947400709554314) (lf 136904298930329) (lf 3539279) (lf 8633859947400709554314)) (node (lf 136351657132184) (lf 958565) (lf 3441023) (lf 136351657132184)))) (node (node (node (lf 1105927) (lf 811075) (lf 62129454243881) (lf 136349106503696)) (node (lf 12013756563) (lf 14832771277) (lf 1135043461982748884) (lf 117659421818926)) (node (lf 53328528777233) (lf 14564368595) (lf 3178789) (lf 16643981402)) (node (lf 96218677297294) (lf 68725987057741) (lf 3490145) (lf 96218677297294))) (node (node (lf 2885804043) (lf 98531217785703672605851654) (lf 130307900334251) (lf 128653061865496)) (node (lf 5838921751) (lf 936862535504150670) (lf 16712114393) (lf 12214640694)) (node (lf 1368103) (lf 14564384967) (lf 3506487) (lf 16644874360)) (node (lf 92484965266054652776169490) (lf 794719) (lf 3375473) (lf 92484965266054652776169490))) (node (node (lf 1171471) (lf 5436416009) (lf 139104127639725) (lf 126454307012636)) (node (lf 3959644171) (lf 132505178595533) (lf 8658067553) (lf 136351925076026)) (node (lf 58827026554891) (lf 66526963769369) (lf 3342661) (lf 58827026554891)) (node (lf 30239992635415) (lf 123709823844560) (lf 3424633) (lf 30239992635415))) (node (node (lf 113811198697607) (lf 50033081278475) (lf 132506990739664) (lf 1335386)) (node (lf 2214813719) (lf 5839167571) (lf 3547567) (lf 138552290541646)) (node (lf 7315234859) (lf 51133398212635) (lf 3293523) (lf 7315234859)) (node (lf 1414163272303001642) (lf 2007269) (lf 83572547584016) (lf 1414163272303001642)))) (node (node (node (lf 2617368583) (lf 1876169) (lf 66528037642281) (lf 10939990040)) (node (lf 117108525670547) (lf 14832738445) (lf 2040023) (lf 15369355310)) (node (lf 811043) (lf 16443449557) (lf 3309867) (lf 126458870415456)) (node (lf 16174669969) (lf 139103322218709) (lf 3309923) (lf 16174669969))) (node (node (lf 5033517067) (lf 127007083520135) (lf 129758144315562) (lf 10469269532)) (node (lf 963870385950048390) (lf 113813011087502) (lf 70926889558077) (lf 131953610063926)) (node (lf 56628540203047) (lf 53332287348821) (lf 3473723) (lf 136354877866086)) (node (lf 6863008549520194945170) (lf 6376054863) (lf 3506545) (lf 6863008549520194945170))) (node (node (lf 5301739535) (lf 14564270279) (lf 8855504637150434525356) (lf 138548935098396)) (node (lf 50031738707979) (lf 114912858284177) (lf 3162371) (lf 15435874371)) (node (lf 102816082665643) (lf 136904298930391) (lf 3162443) (lf 102816082665643)) (node (lf 1396146124410372118) (lf 1859683) (lf 3187075) (lf 1396146124410372118))) (node (node (lf 936828446616682632) (lf 129206509478091) (lf 203417436569650) (lf 15436374118)) (node (lf 1288081172622163990) (lf 5839151123) (lf 3178773) (lf 15369683030)) (node (lf 1417357) (lf 12765570287955624935450) (lf 3424599) (lf 1417357)) (node (lf 102816283967642) (lf 1612345848116297798) (lf 95667175669776) (lf 102816283967642))))) (node (node (node (node (lf 1138823) (lf 68723570860085) (lf 15638257863) (lf 9664413712)) (node (lf 3422740499) (lf 6241755211) (lf 8121131093) (lf 16644333688)) (node (lf 2214830097) (lf 1744981) (lf 3244315) (lf 138552827412566)) (node (lf 166029410254886) (lf 68725987057755) (lf 3473755) (lf 166029410254886))) (node (node (lf 11208351879) (lf 47834058006599) (lf 1117020816129425608) (lf 113259898847256)) (node (lf 5838675991) (lf 12322848423588720623630) (lf 136354878636214) (lf 138550143057966)) (node (lf 10773348927599370633250) (lf 1761367) (lf 3522863) (lf 15435874405)) (node (lf 1466419) (lf 139103053717661) (lf 3178857) (lf 1466419))) (node (node (lf 13624270987) (lf 1035941177416278150) (lf 68727060930637) (lf 10469531676)) (node (lf 972861642219094152) (lf 53331750412305) (lf 16980541676) (lf 12482986042)) (node (lf 1035927981061849222) (lf 66526426882121) (lf 3350935) (lf 136355548954736)) (node (lf 7852171315) (lf 53332555800609) (lf 3539315) (lf 7852171315))) (node (node (lf 5301723143) (lf 14027399305) (lf 13577380161132188991568) (lf 12482723875)) (node (lf 102264984453258) (lf 123709085556881) (lf 3293443) (lf 123159127523406)) (node (lf 129205167022219) (lf 123709622493337) (lf 3440975) (lf 129205167022219)) (node (lf 1482905) (lf 827491) (lf 3359103) (lf 1482905)))) (node (node (node (lf 1335435) (lf 581699) (lf 1908841) (lf 126453501706256)) (node (lf 5570453523) (lf 14027432139) (lf 112434676557187076642734132) (lf 102266258800686)) (node (lf 6509830161) (lf 6241853525) (lf 3473695) (lf 15435874394)) (node (lf 11745452199) (lf 68725718605853) (lf 3318163) (lf 11745452199))) (node (node (lf 109960827576454) (lf 56630151012359) (lf 1630362445917470762) (lf 10201374744)) (node (lf 47832446984211) (lf 114912858300559) (lf 1693423836756607080) (lf 117659958689846)) (node (lf 1876141) (lf 12617996333166656897046) (lf 3408183) (lf 16107044965)) (node (lf 32439284424723) (lf 1135028616360984732) (lf 3539307) (lf 32439284424723))) (node (node (lf 95118293049483) (lf 7047028807) (lf 132507057873101) (lf 123155772080156)) (node (lf 50031738724379) (lf 62128917192721) (lf 25636634718) (lf 126456320278586)) (node (lf 58827026571307) (lf 66526426865689) (lf 3227973) (lf 58827026571307)) (node (lf 1482901) (lf 106390194929471084095471648) (lf 3252619) (lf 1482901))) (node (node (lf 113809185431687) (lf 50033081294923) (lf 16175177961) (lf 14362001443)) (node (lf 86321998758028) (lf 8855378520966094717072) (lf 3449251) (lf 128656685744206)) (node (lf 8633913990596238000266) (lf 9150562459341049888920) (lf 3244369) (lf 8633913990596238000266)) (node (lf 1531963) (lf 1876195) (lf 3473791) (lf 1531963)))) (node (node (node (lf 1006706695) (lf 11953940565911115726914) (lf 66527500755017) (lf 138548129792016)) (node (lf 14161240211) (lf 15906513101) (lf 1135043461982748852) (lf 11677679662)) (node (lf 319523) (lf 14832804051) (lf 3309861) (lf 16912449626)) (node (lf 1433773) (lf 53332555702301) (lf 3514795) (lf 1433773))) (node (node (lf 5033287691) (lf 98531217821732469624815622) (lf 130307900137643) (lf 131951596797976)) (node (lf 118207768879251) (lf 936862535504150670) (lf 2040053) (lf 15369420854)) (node (lf 30239724216359) (lf 14430036119) (lf 3522871) (lf 16913309820)) (node (lf 102816619602099) (lf 6376087639) (lf 3408241) (lf 102816619602099))) (node (node (lf 1140973579) (lf 7047159881) (lf 139104396091597) (lf 128653330300956)) (node (lf 6107127819) (lf 114912858316945) (lf 8658034801) (lf 138550948364346)) (node (lf 58827831861259) (lf 123709622509781) (lf 3162439) (lf 58827831861259)) (node (lf 170427993702438) (lf 15101296856) (lf 3449251) (lf 170427993702438))) (node (node (lf 783705509597364358) (lf 58829979607051) (lf 7852417075) (lf 15033172003)) (node (lf 2214813711) (lf 6107603027) (lf 3383707) (lf 14362034262)) (node (lf 7315365933) (lf 50033349713947) (lf 3342675) (lf 7315365933)) (node (lf 1414163272303001626) (lf 1892455) (lf 85771570872336) (lf 1414163272303001626)))) (node (node (node (lf 4764852231) (lf 1745101) (lf 108807751488355205353373736) (lf 95667712540696)) (node (lf 954862087519248530) (lf 1695823) (lf 2039991) (lf 126455514972206)) (node (lf 1368227) (lf 14564368533) (lf 3408175) (lf 128657893703776)) (node (lf 1417361) (lf 123709890928797) (lf 3342691) (lf 1417361))) (node (node (lf 9597722763) (lf 127008023109831) (lf 129207784521898) (lf 10940022812)) (node (lf 10330573015638421454868) (lf 1712209) (lf 14020102025498824900700) (lf 136351656640566)) (node (lf 56628540137479) (lf 66526426882133) (lf 3506491) (lf 138553901154406)) (node (lf 837769598330101922) (lf 778327) (lf 3391859) (lf 837769598330101922))) (node (node (lf 43433863553039) (lf 15638012103) (lf 9298226494919463764140) (lf 11677319203)) (node (lf 85232590957988797898440714) (lf 132506252353743) (lf 3187075) (lf 16107044931)) (node (lf 96218878664843) (lf 123709622509721) (lf 3195211) (lf 96218878664843)) (node (lf 1499315) (lf 7181492323) (lf 3219847) (lf 1499315))) (node (node (lf 1204243) (lf 129206509461643) (lf 203417436438578) (lf 15704342563)) (node (lf 1288081172622163982) (lf 6107586579) (lf 3277077) (lf 126458199326806)) (node (lf 1941677) (lf 12765570287405265141786) (lf 3490135) (lf 1941677)) (node (lf 12550815914) (lf 1612345848116297766) (lf 100065222246416) (lf 12550815914))))) (node (node (node (node (lf 1204359) (lf 68723570860077) (lf 15504007335) (lf 123154966773776)) (node (lf 5570224147) (lf 7315497035) (lf 8121131061) (lf 16912449571)) (node (lf 6509830173) (lf 5973385299) (lf 3359007) (lf 15033172058)) (node (lf 166029410254862) (lf 53332555816989) (lf 3490139) (lf 166029410254862))) (node (node (lf 13355835527) (lf 56630687899719) (lf 1117024664621449416) (lf 117657945423896)) (node (lf 47832447000599) (lf 12322848423588720590862) (lf 2039929) (lf 102266795671606)) (node (lf 1417379) (lf 48934106587159) (lf 3162419) (lf 15436914790)) (node (lf 32439284441139) (lf 139103053652125) (lf 3309929) (lf 32439284441139))) (node (node (lf 11476885643) (lf 1035945575462789254) (lf 68727060930605) (lf 113260167282716)) (node (lf 1269787) (lf 62127843434513) (lf 16980541660) (lf 123157785346106)) (node (lf 7046766631) (lf 66526426882073) (lf 3547567) (lf 138554572243056)) (node (lf 7852236853) (lf 53332287299617) (lf 3178869) (lf 7852236853))) (node (node (lf 5301985295) (lf 15638143177) (lf 1657395039200706664) (lf 12483584058)) (node (lf 1286173) (lf 132506252353737) (lf 3326211) (lf 13825253454)) (node (lf 6862972516324592599178) (lf 136904298930377) (lf 3457359) (lf 6862972516324592599178)) (node (lf 2039989) (lf 860261) (lf 3383707) (lf 2039989)))) (node (node (node (lf 1335443) (lf 614467) (lf 66528037642343) (lf 128652524994576)) (node (lf 10403094675) (lf 14832738507) (lf 139104933028021) (lf 11677491246)) (node (lf 18143888220177) (lf 6241820693) (lf 3490079) (lf 15704342618)) (node (lf 11745452175) (lf 68725987057749) (lf 3375457) (lf 11745452175))) (node (node (lf 1138699) (lf 56630687883271) (lf 1630362445917274154) (lf 15369175064)) (node (lf 3691175943) (lf 113813078204559) (lf 1693423836756607064) (lf 12214550582)) (node (lf 1876149) (lf 12617996333166656798742) (lf 3424567) (lf 16108003440)) (node (lf 3959873587) (lf 6510338139) (lf 3309933) (lf 3959873587))) (node (node (lf 112711552966797) (lf 5973352521) (lf 132507057873069) (lf 10469810204)) (node (lf 3959644179) (lf 101553901283135817486237712) (lf 8658067577) (lf 128655343566906)) (node (lf 32438747488267) (lf 66526963769417) (lf 3260741) (lf 32438747488267)) (node (lf 2007221) (lf 106390194929471083827036192) (lf 3375481) (lf 2007221))) (node (node (lf 113811198713999) (lf 58829979623499) (lf 16175177937) (lf 14362632278)) (node (lf 120956816408724) (lf 8855446076609772716176) (lf 3482023) (lf 131955220676686)) (node (lf 1417261) (lf 51133398278219) (lf 3162451) (lf 1417261)) (node (lf 33539064487963) (lf 1908965) (lf 3506559) (lf 33539064487963)))) (node (node (node (lf 2617319431) (lf 1679561) (lf 66527500754985) (lf 85772107743256)) (node (lf 10182981059645553156114) (lf 14027432077) (lf 1117027413064843444) (lf 123156980039726)) (node (lf 352291) (lf 16443416787) (lf 3326245) (lf 15033213024)) (node (lf 1433745) (lf 68725987057693) (lf 3539297) (lf 1433745))) (node (node (lf 2885902347) (lf 118211393167559) (lf 129758144512202) (lf 136349643374616)) (node (lf 118207768879239) (lf 114363102478478) (lf 16712016089) (lf 126456051843126)) (node (lf 56628540153895) (lf 972895731106496662) (lf 3359035) (lf 128658296356966)) (node (lf 102816485367955) (lf 6376087631) (lf 3457393) (lf 102816485367955))) (node (node (lf 1140973575) (lf 7047028745) (lf 139104396091565) (lf 131951865233436)) (node (lf 6107389979) (lf 123709085573321) (lf 8658034785) (lf 14362001475)) (node (lf 90067113590792198824411146) (lf 119311441764505) (lf 3211591) (lf 90067113590792198824411146)) (node (lf 170427993702422) (lf 15101296848) (lf 3506553) (lf 170427993702422))) (node (node (lf 927820697673220230) (lf 99739700883462732043010058) (lf 6644457523) (lf 15033720928)) (node (lf 2214780943) (lf 6107619411) (lf 3211535) (lf 123159664394326)) (node (lf 1417387) (lf 12765570287955625001034) (lf 3359063) (lf 1417387)) (node (lf 1414163272302936090) (lf 57731273482311) (lf 9663963152) (lf 1414163272302936090)))) (node (node (node (lf 4764917767) (lf 1876173) (lf 136905372803303) (lf 100065759117336)) (node (lf 1237015) (lf 44535523139599) (lf 1892567) (lf 128654538260526)) (node (lf 1400995) (lf 16443482325) (lf 3440943) (lf 131956428636256)) (node (lf 1974445) (lf 139103322218701) (lf 3424615) (lf 1974445))) (node (node (lf 10403029131) (lf 118211393151111) (lf 1941613) (lf 95667980976156)) (node (lf 10330573015638421454856) (lf 53331750412365) (lf 14020102025498824769596) (lf 138550679928886)) (node (lf 88859811120682653817520134) (lf 53332287348809) (lf 3522875) (lf 131957099724906)) (node (lf 819754100241744018) (lf 778319) (lf 3424627) (lf 819754100241744018))) (node (node (lf 3154239499) (lf 13490512009) (lf 9298240007367613317292) (lf 11678277678)) (node (lf 102814874558611) (lf 123709085573265) (lf 3195139) (lf 16643981379)) (node (lf 129205167038635) (lf 119311441666201) (lf 3342667) (lf 129205167038635)) (node (lf 1499317) (lf 106993846205060452603936802) (lf 3375485) (lf 1499317))) (node (node (lf 1812111379) (lf 113263389532298) (lf 203416228479026) (lf 15704809578)) (node (lf 1288081172622131214) (lf 102157552558725185994768402) (lf 3375385) (lf 128657222615126)) (node (lf 15906218125) (lf 1810525) (lf 3539287) (lf 15906218125)) (node (lf 12550815898) (lf 1612345848116068390) (lf 102264245534736) (lf 12550815898))))) (node (node (node (node (lf 1335431) (lf 68723570860061) (lf 127008828350631) (lf 9664503824)) (node (lf 3422773267) (lf 6241787981) (lf 8389566549) (lf 16912769148)) (node (lf 2214797329) (lf 6241820755) (lf 3408159) (lf 827482)) (node (lf 166029410222094) (lf 68725718605909) (lf 3539291) (lf 166029410222094))) (node (node (lf 13356032135) (lf 56630687948871) (lf 1925227) (lf 10201284632)) (node (lf 3691175955) (lf 12322848423038629232654) (lf 66528306077785) (lf 12214362166)) (node (lf 1482915) (lf 47834326425623) (lf 3277107) (lf 15704342629)) (node (lf 3691421747) (lf 1135030266232471756) (lf 3391851) (lf 3691421747))) (node (node (lf 13624369291) (lf 5436416071) (lf 110016824881924623227781164) (lf 117658213859356)) (node (lf 3959660571) (lf 62128917192781) (lf 16980476124) (lf 12483076154)) (node (lf 1400875) (lf 66526963769429) (lf 3178821) (lf 138555109113976)) (node (lf 1482931) (lf 106390194929471084095537232) (lf 3309941) (lf 1482931))) (node (node (lf 81605370723237347941498886) (lf 15638012041) (lf 1657395039200706640) (lf 13825064995)) (node (lf 121506572230805) (lf 123709085524113) (lf 3350935) (lf 15369617486)) (node (lf 8633913991695816810658) (lf 123709622395033) (lf 3490127) (lf 8633913991695816810658)) (node (lf 2039961) (lf 893029) (lf 3408255) (lf 2039961)))) (node (node (node (lf 89070240874630) (lf 680003) (lf 62129454243913) (lf 131951059927056)) (node (lf 12013707411) (lf 15906480331) (lf 139104664330421) (lf 113261375242286)) (node (lf 53328528777241) (lf 7852433429) (lf 3522847) (lf 16107044954)) (node (lf 11745419407) (lf 53332555767837) (lf 3440993) (lf 11745419407))) (node (node (lf 1812062219) (lf 98530627489893313900199942) (lf 1630361895557480490) (lf 126454038577176)) (node (lf 5838659591) (lf 114363102478534) (lf 1693423836756508760) (lf 123157516910646)) (node (lf 125356406571170) (lf 12617996332616565440534) (lf 3473719) (lf 16643981413)) (node (lf 3691405331) (lf 6510338127) (lf 3285391) (lf 3691405331))) (node (node (lf 918828891648401546) (lf 7047094345) (lf 139104127639757) (lf 15369207836)) (node (lf 6107127827) (lf 123709085573325) (lf 8658067569) (lf 131953878499386)) (node (lf 58827831894059) (lf 53332287234073) (lf 3293509) (lf 58827831894059)) (node (lf 1499191) (lf 123709890961617) (lf 3408249) (lf 1499191))) (node (node (lf 113811198697611) (lf 58829979639883) (lf 16175145169) (lf 737315)) (node (lf 120956816359564) (lf 1728595) (lf 3514795) (lf 136353267253326)) (node (lf 4094009387) (lf 51133398278171) (lf 3277139) (lf 4094009387)) (node (lf 33539064422427) (lf 1941733) (lf 3539327) (lf 33539064422427)))) (node (node (node (lf 1543626759) (lf 1745097) (lf 66528037642313) (lf 10200834072)) (node (lf 86321931657363) (lf 15906611405) (lf 2040039) (lf 11677769774)) (node (lf 417827) (lf 14832836821) (lf 3162407) (lf 15369764960)) (node (lf 1974447) (lf 105181121517887267174711324) (lf 3162467) (lf 1974447))) (node (node (lf 5033385995) (lf 127007486189767) (lf 129758144512170) (lf 138548666662936)) (node (lf 819738705199775878) (lf 114363102445710) (lf 2072701) (lf 128655075131446)) (node (lf 30239724199943) (lf 1777753) (lf 3391803) (lf 131956831289446)) (node (lf 102816619585683) (lf 778331) (lf 3482023) (lf 102816619585683))) (node (node (lf 3154255887) (lf 14027399367) (lf 139104127393965) (lf 136349911810076)) (node (lf 50031738707987) (lf 132505178595529) (lf 8657969249) (lf 737347)) (node (lf 90068884478223274941366282) (lf 123709622509769) (lf 3342663) (lf 90068884478223274941366282)) (node (lf 170427993604118) (lf 15101264080) (lf 3539321) (lf 170427993604118))) (node (node (lf 14026940557) (lf 99740291179273090748661770) (lf 203417436569682) (lf 15435874339)) (node (lf 1812127759) (lf 50033618214931) (lf 3244303) (lf 14362124374)) (node (lf 15906218155) (lf 12765570287955625000986) (lf 3408215) (lf 15906218155)) (node (lf 1414162721943142426) (lf 57731273482279) (lf 10939924496) (lf 1414162721943142426)))) (node (node (node (lf 4765048839) (lf 125358554317000) (lf 132506789404873) (lf 102264782405656)) (node (lf 1677910035) (lf 43435743043599) (lf 1892535) (lf 131953073193006)) (node (lf 1466531) (lf 14832803989) (lf 3457327) (lf 136354475212896)) (node (lf 1974417) (lf 123709890863261) (lf 3457383) (lf 1974417))) (node (node (lf 10403045515) (lf 127007486173319) (lf 68727060930667) (lf 100066027552796)) (node (lf 10268893333) (lf 53331750412361) (lf 14020102025498287898684) (lf 113262180548666)) (node (lf 127005338427527) (lf 66526963769431) (lf 3178813) (lf 136355146301546)) (node (lf 1482805) (lf 1843297) (lf 3473779) (lf 1482805))) (node (node (lf 5301723147) (lf 14564335817) (lf 1974385) (lf 12214255651)) (node (lf 102814874558603) (lf 132505178595473) (lf 3227907) (lf 117661569302606)) (node (lf 102816082649227) (lf 136903762043033) (lf 3359055) (lf 102816082649227)) (node (lf 1499289) (lf 126459139874978) (lf 3391869) (lf 1499289))) (node (node (lf 3422724115) (lf 128656552321162) (lf 2007157) (lf 16107044899)) (node (lf 1288081172219478030) (lf 118211795902611) (lf 3490073) (lf 131955757547606)) (node (lf 1433647) (lf 53332555817045) (lf 3359067) (lf 1433647)) (node (lf 12550750362) (lf 1612345298024710182) (lf 113259361976336) (lf 12550750362))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d2616083af0541 0x1d2e105821107f1 0xad23a6c25f043d 0x14123a7c2b904ae) (w 0x174c28e45058bca 0x1c64206871e8ea3 0x1d561a8862e8ea7 0x1d0c38e83510c65)) (q (w 0x1d6606a80f88eaf 0x1c623adc2d30569 0x7f23aac7390eaa 0x174c2e8475d818a) (w 0x1d8606a86c48ebf 0x163a3b1c35d043d 0x17462e887658ba6 0xf323b3c4ad079a))) (q (q (w 0x103425447698762 0x1c2c06a86ca8ed7 0x13cc2f184ca8edb 0x1dbe2f285cc89e7) (w 0x178a3b8c5e50b19 0x1dd62c687738bca 0x1de61e687778996 0x182a29ac5e50a69)) (q (w 0x167a3bdc7370596 0x1dfe1ff877d89da 0x132c3b9c7730b99 0x14a63b785288f03) (w 0x178c3b7c5e50b61 0x1e1626584690f07 0xb4e16982d9043d 0x64216cc4f10a1d)))) (q (q (q (w 0x4e40c1478782c2 0x1e2e2f684ca8f13 0x143c26584f10bdd 0x147c2db850a8a1f) (w 0x1e3e11082b68f1b 0x1c123c8c0d501f5 0x14923c9c3b1076e 0x1e3407d45258bb2)) (q (w 0x42405080fc8f2b 0x6e60e381b88f2f 0x10d23ccc44908e1 0x78c097479b8892) (w 0x1e7e16d83d68f3b 0x16423d0c66d001d 0x16dc2b247a38b26 0x1e9617283d68acb))) (q (q (w 0x14842b3c5930acd 0x13ae275852c8f4f 0x15fe2c685e50afd 0x141c29bc5e10a6d) (w 0x19c6338800e8f53 0x3a3d5c687001d 0x199400747ad8cea 0x84c27385508ccb)) (q (w 0xb5410f47af8a2a 0xf4c1eb839d0732 0x1ece11d82ae8f63 0xf522f4c5e90995) (w 0x87c1ce87b5859e 0x1ec41b383630f6f 0xe741cc821e8f73 0x1ef60bd84c68f77))))) (q (q (q (q (w 0x147a1aac3550ec5 0xb3c10f476389da 0x1f0627785308f7f 0x13023e1c50d03ae) (w 0x15e23e2c3ef07e2 0x1f2628487c78ba6 0x17942ba47cb865a 0x14222f2c5cd0aeb)) (q (w 0x198400747cd89d6 0x1f3e2db85ea8cc3 0x61c3e8c4cb0a3e 0x148e27885228fa7) (w 0x1aea2b1c7c70ac5 0x1f5635786ab067e 0x14323ebc5e10bbd 0x1ee435e44ef89de))) (q (q (w 0x4ba286c6b30d52 0x19b409747d98326 0x151c109466d8df2 0x47408f81fa8fb7) (w 0xfbc1f884c28fbb 0x1e763ee879d0fbf 0x1a1e3998687025d 0x14523eec1e30f3a)) (q (w 0x11ea273c12309ce 0x14aa274c4e90b76 0x14560ec81f30a6e 0x16023f0c1ad03e5) (w 0x15de2bb87e38bc2 0x1d123f2c235056d 0x1eea3f3c6f105b6 0x1fa616d82e50dce)))) (q (q (q (w 0x1c7a3f5c5650a15 0x1c7a3f6c4d1099a 0x1aea3f7c4d309ae 0x1a523f8c6af09aa) (w 0x19d633a87170fb2 0x3f2296c7510a59 0x142e28f84ed0a16 0xadc157804300e5)) (q (w 0xabc146821e8a3f 0x1bca3a8c2cf07aa 0x1c2a3ecc3bb076e 0xedc38847f385ea) (w 0x197632e800e8feb 0x23418f80e70135 0x39e334800e811b 0x19a638c84d50e71))) (q (q (w 0x17b23fbc50b030d 0x143c07e45ed8b26 0x1c7426a87428ff3 0x13b42da47ef8fde) (w 0x1a4419f86a089db 0x1c841c587048b6b 0xa4c22e47fb8c96 0x8fc15b47fd87de)) (q (w 0x81c0a781f48fff 0x200e09481e89003 0x16f2177c2ef0669 0xa2c13f45bd8ba6) (w 0xada402c2b70572 0x120425e4807847a 0x1ab409c870a9013 0x20360d181fa9017)))))) (q (q (q (q (q (w 0xada407c5cd095d 0xfbc22d48118576 0x20560e381fc9027 0x74a2e7c7d70b9d) (w 0x14b40c448178a5a 0x20662ec84d88a5b 0x206e09180010a22 0x12b20a5c14b02a2)) (q (w 0xd4425641518906 0x207e2f085ba903b 0x208639c849d0e01 0x208e24b84990df5) (w 0x136400048219042 0x95c12244d989b6 0x16ce3eb85b289b7 0xad2412c48108f5))) (q (q (w 0x5aa26dc2b909b6 0x178428d482782ea 0x20ae0d681d49053 0x20b6368814f0d41) (w 0x14f2417c2d7043d 0x4e41ff44f189e2 0x4841f583de8a7b 0x14d629a85dc9063)) (q (w 0x20ce02280470875 0x10da41ac2cb08d1 0x11fc23c48378892 0x157e3b7855e9073) (w 0x13123b7c1ad0d89 0x126c38f483b88fe 0x125c1ef483d8d5e 0x210624f83de907f)))) (q (q (q (w 0xcd2421c3190929 0x16ea422c3550166 0x16dc2d445bb9052 0x16de0a7842c8b53) (w 0x14ac423c5e10b4d 0x212e23684589093 0x11c2426c4f103e1 0x4c4204484f883e)) (q (w 0x169e41485a690a3 0x205a414c31d098d 0x17642b648178272 0x15662ec85588adb) (w 0x12fa429c2db07a1 0x10fc23344bf887e 0x16762e9859c90ab 0x11c22e9c317043d))) (q (q (w 0xc6410f48578846 0xd4c1ab821e90b3 0x21761b2821e90b7 0x12b242fc259043d) (w 0x218e2408861868a 0x10b2432c3130601 0xb543df48678b52 0x21a63b181848f7f)) (q (w 0xaba3fec17b0ff9 0x1864007486b85b6 0x440c85468c33 0x12c07545478426) (w 0x2066172821e8097 0x21b61eb829107a5 0x21be10a821b06d6 0xf4a3d7c7af0245))))) (q (q (q (q (w 0x1a4a438c3d504be 0x902439c6910766 0xb2c1e6424184b2 0x16e62c985b890eb) (w 0x21de34480570bf5 0x3e243cc4c50d45 0x20c243dc3bb0146 0x17842834407880e)) (q (w 0x21fe17183d490fb 0x1dce26587730959 0x1ddc1e448818902 0x22163f185e69107) (w 0xe0c443c4cb06ea 0xf7a444c3ad09a2 0x9c42a343df893a 0x1f3407e488b84d6))) (q (q (w 0xa5c22d488d83aa 0x223e21f842888b7 0x1d642c0c87d0b01 0x87a43ec0d506f2) (w 0x2172448c36706c6 0xb8440c485d86c2 0x224e06483789033 0x5ec22d489584de)) (q (w 0x7240fd445b88e2 0x226606380f8912f 0x226e2f881030c29 0xad244ec38306f1) (w 0xf2244fc047007e 0x15722bfc3770afe 0x413b84e50a86 0x9e422784349143)))) (q (q (q (w 0x16462dc85909147 0x16e620782c908c5 0x1f060ea87c10af5 0x752452c1fd0d15) (w 0x22a607c88a78f9a 0x15e62bc87650791 0x1d9605887cb01f1 0x15ea3e5c2bf0799)) (q (w 0xcb42f6c4cb0bda 0x22b62f384ca9157 0x21e2457c3951105 0xe0c44148798706) (w 0x21e61be88789163 0x132c2ef85e10bcd 0x84a2f0c4bb0bbf 0x1f3c2cf45518aa2))) (q (q (w 0x1a7c20683f90996 0x178c3b883c68b3f 0x15ee2c9857a8bc7 0x17ba2f3c0b11155) (w 0x132c0fb877189e2 0x14ce2a285328f9f 0x22ae26581d50bde 0x9615a8025055d)) (q (w 0x762459c20703e5 0x9412248b58a66 0x1e043b548b7855e 0x1e0605880f88ed7) (w 0xfe23c1c7830995 0x152c10948b9881a 0x118c2d984ba8a97 0x22ee06a81f68b67))))))) (q (q (q (q (q (q (w 0x84a45ec0d506f1 0xedc265454f8a9e 0xffc0a2841a917f 0x178c265414587f2) (w 0x178e0cf85f88837 0x132a2c2c5930b09 0x2c40ea47718ee2 0x230e3b5869e9183)) (q (w 0x1a6a2cfc59f0d35 0x12413e48c39186 0x7ca462c437086a 0x1dd41e547718ee2) (w 0xdda3bac383117e 0xf5a442c4cb110a 0xa8245fc3d5062e 0x16407d48c7844e))) (q (q (w 0x50608d81409193 0x1252248c3f10921 0x4841f0449587e2 0x6f608f81bc87c3) (w 0x59a0b2c11d02c9 0x4740b54167823a 0x5a608e816882d7 0x124a0a1c11b0285)) (q (w 0x47c0dd449387e2 0x11661f784588377 0x1092210c3ed0841 0xfbc22e442587da) (w 0x108e1f6842288bb 0x210a0dcc11f0371 0x48441f484387e2 0x209e08e8826907f)))) (q (q (q (w 0xf7a420c1211081 0x4540ab43df8242 0x8ce105823282af 0x9d213bc20d04ed) (w 0xfa42454275841a 0x6c608b81b08917 0xbf21f3c3e7088d 0x4540aa42fd841e)) (q (w 0x4f6089813c82ab 0x8ba118c20b0461 0x4641ee422f8416 0x111e1d8879687bb) (w 0x212a3cbc4d51039 0xedc3ac481d87de 0x212e1d6889c8eb3 0x228243ac4d710e9))) (q (q (w 0x4540a5489d841a 0x222e106888a8297 0x15fa450c3ad1161 0x8543a8457f875a) (w 0xec61d887748ea3 0x23bac1070eb1 0x139400044e389c6 0x137626e800089cb)) (q (w 0x226fc4df0001 0x1444091400189c2 0x48e289812289c3 0x84a288c5490425) (w 0x17bc26542138a9a 0x132e2f584ca8a27 0x140227fc59309fd 0x17642cb45018a8a))))) (q (q (q (q (w 0x15262ec85528a8b 0x156a28bc5d90a2d 0x176c26e454d8bb6 0x14462ed851089bb) (w 0x152a26fc5cb09bd 0x16bc000454b8b96 0x84e2d782128003 0x138a2a9c58b0ae1)) (q (w 0x162c2a744e38b16 0x13962a184e48a9f 0x3a08dc11b001d 0x4840074127824e) (w 0x47608e800e8243 0x3a08fc11f001d 0x19e40074125824a 0x156e340800e8a87))) (q (q (w 0x3a2b8c63b001d 0x19f4007458b8d06 0x3e2fb800e8b27 0x4ba003c007025d) (w 0x34097400b8016 0xf8c10883dc801b 0xf761f583e0825f 0x1e021f0c2931039)) (q (w 0xedc43e45978776 0x172e26888a08b5f 0x1d422ecc3bb0bcd 0x13441d845db843a) (w 0xd0c19d854e8763 0xcbc07b82a68687 0x1f8c3e3856506f6 0x179e45685e90996)))) (q (q (q (w 0x15822f5c26f118d 0x5ec40945ef8fc6 0x22ca31dc8570bef 0x1c08f46798196) (w 0x1140b4467d8016 0x1a0e3ae83768d03 0xcaa3a8c78308cd 0x215a2f2c4ad0bca)) (q (w 0x1fac07d475d88a6 0x1e2c2c288948f03 0x204e021827e8f07 0x11c240ec2b7055e) (w 0xe2c44a487d8bee 0x22c61cf887e9143 0x1972459c04102d1 0x231e005800d000e))) (q (q (w 0x232e34c81e3033a 0x16416287810545 0x233602880fa8f03 0x1d42467c0c910f5) (w 0x13bc07c48d1887e 0x13b423448d38f16 0x224c34945838b06 0x160c1db843504d2)) (q (w 0x20c41cd863d0ffa 0xaec2d9843f0d3a 0x1a8c34f837d0d26 0x103434c821f0732) (w 0xe6435184810d3e 0x160e34d8699043e 0x178246ac2fb1115 0x1a8424088c5087a)))))) (q (q (q (q (q (w 0xb6c34783b51062 0x17bc1ba48d78d26 0x235c3c1869c91b3 0x1a8c1cd863d06fa) (w 0xb6c34783b50732 0x87c34986a10b06 0x22fc10f45838d32 0x15dc19548d78d32)) (q (w 0x160e2c188d691b7 0xdf446bc0c91109 0x127434882f50c7a 0x87c1cd86930b06) (w 0x127443948dd8d32 0x179605285e491bf 0x1a4446bc2f511ad 0x160c46f88dc91c3))) (q (q (w 0xdf424c88e08b07 0x87c349839b0c7a 0x21ca46ec5830d32 0x160e2c188dd0932) (w 0x21ce34c81e5118d 0x221246ec43f0bc1 0x11cc1bb48df8196 0x12f2471c4bd0cf2)) (q (w 0x10f42d948e588e6 0x1a6c418840d118a 0x6b445448e78902 0x23a60bb845c9153) (w 0x118a2c1c58307a5 0xbc1bd48eb887a 0x15ec19548ed8546 0x186c19b80a30f16)))) (q (q (q (w 0xd4c34882f506c6 0x160e2c18699043e 0x23be11482231115 0x1a6a478c4491189) (w 0x1443c748f3893a 0x143c464478f865a 0x160e2c1869291eb 0x160c47bc3b70d25)) (q (w 0x111422187ae8b07 0x23e605187f88f5f 0x23ee27285570461 0x238e1c580cb11c5) (w 0x23f6064838b06ed 0x7f247fc86d0b05 0x221a480c0c50346 0x2204350490384de))) (q (q (w 0x120419b8772920b 0xa4c26349078d42 0x1a8c1ce83d51213 0x23fe47f8583120e) (w 0xf9a483c28d0869 0xf9e217842902e2 0x131a463c699118d 0x204272490b86fa)) (q (w 0x9bc216837b006a 0x222c47684e4921b 0xe04486855091db 0xcac1ba82230452) (w 0x1f1c3f188470652 0xc0c13785e9115a 0x114c224821f0d3a 0x1a3434b8699087a))))) (q (q (q (q (w 0x1a3c17a890b0cb6 0x6c119490f8d2a 0xb0415187491223 0x24561be883a9227) (w 0x4bc48a836d08ed 0x15542cc891304de 0x103420b85110a9e 0xe04346869708c6)) (q (w 0x17a42de82c106fe 0x13cc2d8878b0ace 0x245e21e84c6922b 0xdf419186a1122a) (w 0x106e160841a9233 0x127c34480ab11d9 0x88c114869b0aa2 0xbd4194832b044e))) (q (q (w 0x1a5c16089190d22 0xdfc1c0865b0d1a 0x22b43f185e90f8e 0x10a2055c78b0ace) (w 0x112434e826f07b6 0x242c34d88ed887a 0x1a7c4878691093a 0x1a5445688470156)) (q (w 0xb0c2f140ab8d1e 0x1e2c3d183c70bc7 0x2ac20d869f121f 0x1a8c349868f0d2a) (w 0xa841ed89108157 0x1a7413784290546 0x10f448a869f0892 0x1e2c42385671216)))) (q (q (q (w 0x14442aa86a1115a 0x1a3434b83810782 0x1a841a3833f069a 0x6c27285569223) (w 0x244c17d8035122b 0x10b41bc87490546 0x211c3f1826f1206 0xb043c58567115a)) (q (w 0xbec01789149233 0xde43a482a31226 0x3fa3a4c2c106ea 0x222c03182a5003a) (w 0x4bc23b82fb06e6 0x1d24135854f0b32 0x118c253840d1232 0xd3432d868d0d2e))) (q (q (w 0x144c16c8347067e 0x22b43f185e90b7a 0x13cc2d8878b0ace 0xe9410f426b8582) (w 0x18f426383a38746 0xf2a1d2c699020a 0x103423445e38bc6 0x178a489c2c10e93)) (q (w 0x244c34f88ed074a 0x1e8c2d8849d0d36 0x22b43c584f3108e 0x1a4c34789110d1e) (w 0x1a5405586a10b6a 0x23b447940ab8d46 0x178e20c8468874b 0x11e4255840d025d)))))))) (q (q (q (q (q (q (q (w 0x16642f181230382 0x12f422284430a9e 0x13b41a683470976 0x106c2de875f0fae) (w 0x12042f488ad0996 0x10fc25d45e38582 0xe0c24085e311db 0x2aa2f1c8ad0fae)) (q (w 0x1a842f183bf0536 0x2ae34b868d0cb6 0x1a8c26181e30929 0x1a841a8861b042e) (w 0x1a3432d85e3087a 0x106c13580ab0d2e 0x10f423340ab8d42 0xb0426584ed098e))) (q (q (w 0x178c35180ab06fa 0x1a5c346865b0d42 0x186c465869e8157 0x9ae35080ab06a2) (w 0x178e055869f121e 0x1a8a1d2c3a50d45 0x1a721d2c3a5098e 0x1a3421e8449121a)) (q (w 0x88c2a884c70cb6 0xbd419583290452 0x161442383a50d22 0x1a5c3c588ad0af6) (w 0xdfc1c0837d0d1a 0x1a7c2f183830d46 0x231a055c26b0156 0x95c238426b83c6)))) (q (q (q (w 0x16241cb43a584b6 0x22c17e43978a96 0x4ba045c47908ee 0x2ac34945898b32) (w 0x178e04e80f88157 0x23ce14482830851 0x1e62476c48111d9 0x7fa486c25f04ca)) (q (w 0x1a52487c16301be 0xf52488c0ab11fe 0x21c448849139032 0x12f248ac0ab0d2a) (w 0x1f5c23d837703da 0x17a445685bd0fc6 0x1a4c17a891506fa 0x1a8435184810d22))) (q (q (w 0x89c19449198d16 0x21c41be86829237 0x1a4c17a847b0346 0x1a4405586951222) (w 0x1f8c2f485bd1232 0x1a843518481115a 0x7f40ba86808d07 0x10d40ae845c9233)) (q (w 0xd4c1e9491d8876 0xd5c3d2491f9226 0x107c43e492191fe 0x24843414923842a) (w 0x239a492c0ab0d2a 0x1a7424e83d70576 0xd5c48a837d11da 0x22b43eb8911042a))))) (q (q (q (q (w 0x1a8414d89250d3e 0x2ac34a86830d46 0x1f5e43888fe8d07 0x13b434e88eb1189) (w 0xaec20684cb0f06 0xf5c34f869b1062 0x1a441ab8921093a 0xe8431e869311ae)) (q (w 0x1f5c1be87bb073a 0x1a54341829b0d32 0x131a055c6a10156 0x107c418468388a6) (w 0x1e0e2248799118a 0x10d421d829711d1 0x1dde3bb83ca8faf 0x1d3246bc44b0869))) (q (q (w 0x11c23a6c3170522 0x114426348e78896 0x7fc04881bc91d3 0x16f423b48eb83f6) (w 0x126434848ff8bd2 0xff620583fc9223 0x160a48ac48d118d 0xcba490c2170436)) (q (w 0x1e2c2bd89258162 0x126c34d8689044e 0x2ac34982f5092e 0x1e62055c0ab1222) (w 0x10f448549119032 0xbcc46a49278852 0x246e17a891a91ab 0x246a473c81911cd)))) (q (q (q (w 0x28407c491b8bda 0x24ae22a84c29253 0xdda471c20711c5 0x15ec2c2832b01e2) (w 0xabc12c88b6925b 0x1e2c4968882925f 0x3541bb492d85ea 0x1ac034865c9263)) (q (w 0x1f6c2ac827680d3 0x11f40e1848a80d7 0x1144261455988ee 0x24d60f3861a9267) (w 0x24d2465c8cb0c35 0x1264348892d0682 0x12240d38478926b 0x1a5449a86928913))) (q (q (w 0xca400e8230926b 0x113c26349378656 0x10415a4939843e 0x24ee13d843b0083) (w 0x1a4a46bc27911ad 0x24b62da8691125a 0x8ba2e8c5d10791 0xfec288801f0aaa)) (q (w 0x103416482c70906 0x1a5c34f859f1186 0x167434d80ab0d1a 0xb1c288493d8bd2) (w 0x1034257493f8aaa 0x1a6c27985cd0d3e 0x144628885549283 0x24fe1e5893f045d)))))) (q (q (q (q (q (w 0x1034407c4f3101d 0x220c08488ca9287 0x1a844a2c49d1282 0x12aa4a3c695126a) (w 0x24cc46349498902 0xf14234494b83c6 0x12ac23f894a929b 0x13cc2e689490d46)) (q (w 0x1a7c20683510c36 0x232a4a4c49d0d36 0x251c4a488cb86a2 0x251e34a89350d42) (w 0xfec00f894d127d 0x1a5c34f859f081a 0xf6c19180ab0d1a 0x167427985b10b1a))) (q (q (w 0x25141a3834d0bd2 0xfea49fc49d0d36 0x24fa20ac415026a 0x251c34e89451196) (w 0x232e49a86a10d2a 0x3f249fc0c501f5 0x232c49649458162 0xfe2465c695126a)) (q (w 0xa342e9492d8442 0x24d60cd87dc8ba7 0x1a432e827b0569 0x197613c875a84f7) (w 0x20ba3adc28f08e1 0x204c15b482f85a2 0x1d62409c23b0f66 0x8d440e49478162)))) (q (q (q (w 0x17de14785f69293 0x215a3adc75b10f9 0x149c0d845f78bee 0x186c0cd826a8a4f) (w 0x9ae08585f90212 0x229606280d51149 0x1a4a4a5c5cd0959 0x1a5446586a30706)) (q (w 0x1a240db88a4929b 0x3ec3c884470d16 0x229624e8690836f 0x9ee13d8069100d) (w 0x6dc30d809701d9 0xcc419041b780a2 0x126435088c308fe 0x8d410f82ff0132))) (q (q (w 0x6dc15a82b704f2 0x18f41be869904f6 0x2ac34788cb070a 0xf3415d878b09de) (w 0x13cc2c688750bf2 0x249a04cc6950d3e 0xf6c4a0855906da 0x207c423869b096e)) (q (w 0xb242a785c7115a 0xdfc34686970d3e 0xbfe46586950702 0x126423a893d0d41) (w 0x9a4018837b03ee 0x14400b82b509ca 0x31434580fb0eb2 0x9ec04c807b01ba))))) (q (q (q (q (w 0x17e42a882ff0d3a 0xf3443a82bb0592 0x163427785850a6e 0x1a7c279878b115a) (w 0x253432d868d0d2e 0xe1431e837f0702 0x1a3c34886951196 0x1124485407b8156)) (q (w 0x2074229890a8133 0xdc446682b484f7 0x11c421e842904d2 0x9ec11083f90816) (w 0x211c2ce83cd0576 0x22b42f4858d09de 0x1a741ed84f30f16 0x229434d807b0132))) (q (q (w 0x232c4a686950d26 0x1d2203dc0ab0d1e 0x126435042ff8782 0x13cc2d882ff0643) (w 0x127434d80990d3e 0xc8217fc8cb0d2a 0x167e34d83db0b3e 0x7c1fd840d0641)) (q (w 0x9243ed8549045e 0x1a3434b869f0b3e 0x1a54465837f0702 0x16741ed80ab0d22) (w 0x249a190c69b0bd2 0x21e22cfc5e306e2 0x87c2cf8335062a 0x1a6413d82d105ae)))) (q (q (q (w 0x1a741ed83370d26 0x11dc1b683e684f7 0x16942d68145094e 0x8841fc82530a9e) (w 0x1674190845f04f6 0x17a42778847103e 0x1a6c1ed878b115a 0x1ec17f869d093a)) (q (w 0x1a3c34686970d22 0xe044a684b70156 0x1a54465869306fe 0x94e2e684a880f7) (w 0x144034893f036d 0x1f6c2a4893680d3 0x9ee2bd85c0836f 0x1392168c449098d))) (q (q (w 0x9a41bd808101a6 0x8842a880690566 0xaec16485f9003a 0xf3443a832b0652) (w 0x1634277857b0b0a 0x26434f84f30f16 0x1a3c32d868d0d2e 0xe044a6837d0156)) (q (w 0x232c1c2863d06fe 0x1a4c03d82f50d2a 0xf3416481b680d3 0x13cc3c5858d0af6) (w 0x2ac34686970d3e 0x15d441d894a8567 0x1a0c40e82210652 0xacc24b86a106fa))))))) (q (q (q (q (q (q (w 0x232c1c0837f07e6 0x1ec34982f500d2 0x2ac3478695129a 0x6dc12584ae8567) (w 0x163c2ba875f0652 0x1a5c15d83cd0b1a 0x125c35083f30d1a 0xdfc1c080ab0566)) (q (w 0x1ec17a86951196 0x9cc27241b78d26 0x8940418551124e 0xcac194847d003a) (w 0x22b42bd8847103e 0x6dc34d83db0f16 0x1a3434b80690d3a 0xdfc1c0894d0cb6))) (q (q (w 0x1ec17a86951196 0x249434440698d26 0x11a42ac849b07ea 0x22b42d8857b103e) (w 0x26434f84f30f16 0x171c4a682f5096e 0xdfc34686970a9e 0x1a6c46586950702)) (q (w 0x22b440f85588133 0x1a6c04c869d07b6 0xcf42a785c7092e 0x1a41e0833f0b6a) (w 0xdfc03d832305ea 0x1a3434b86930702 0x253425b88cb0d2a 0x1ee10d845880d3)))) (q (q (q (w 0x1a204cc2f50655 0xca2034c69504d6 0xbd41ba41b785ea 0x28c07e85070fc6) (w 0x120446142258d22 0xcdc42e890484d7 0x24843df83d71162 0x1a8c34c80ab0d1e)) (q (w 0x1efc1ea42b380d2 0x2ac34780691242 0xdf411242ff8d32 0x216c448861b0d26) (w 0xabc13482b700a2 0xe7c2c183d704b2 0x1a449087bf05fe 0x41c34c80ab0d1e))) (q (q (w 0x1efc1eb88910c36 0x1a64055868f1242 0xbfc1cf82b30bf2 0x17b40db422580d2) (w 0x1a8442b826a8567 0x24843df83590476 0x1a64055868f00d2 0xacc348423b866e)) (q (w 0x176c14b82210476 0xf5419b83ab042a 0x1a449087bf07ae 0x1a4c34c80ab0d1e) (w 0x24e2112c2250d46 0xdf4443423b8f76 0xabc17a826905fe 0x8ec1ab82590d22))))) (q (q (q (q (w 0x2ac34789210f7e 0x9ae03482250d32 0x1eda159c7bb07a9 0x1a64055868f1242) (w 0x207217fc069044a 0xbfc10a831584b2 0x1a449087bf04d6 0x1a4c34c80ab0d1e)) (q (w 0x964486881c84d7 0x161444942ff842a 0x8d415782690f16 0x18f43dd837d0d26) (w 0x1efc13583d10742 0x2ac34786991242 0x1a4c470822500d2 0xf441d0863d06fa))) (q (q (w 0x1a6449087bf04d6 0x89403480ab0d1e 0x11c422a887280d3 0x130c0ce89148157) (w 0x1a84055846b044b 0x1a8c26b869f09aa 0x11b411240ab89a2 0x1a7c26a86a10156)) (q (w 0x2ae26886a309ae 0x67443942258d2a 0x133435084cf0d3e 0x1eea135c0690d46) (w 0xc861eb83d506ca 0x1a8413582250d32 0x13021e6c06909a6 0x21743a682930962)))) (q (q (q (w 0x1eec1e942938d32 0x1a84149869907cf 0xfd6034869f09a6 0x17aa258c0a11119) (w 0x21ca260c26f11b2 0x130434e88c508a2 0x20fc34d869105ea 0xf4c1be84970932)) (q (w 0xaec14983f5042a 0x1a7c26986a1079a 0x89434786930d32 0xaca149c26b00d2) (w 0xdd2159c69904ca 0x1a2405282f511b6 0x186c1ea837d03ba 0x216c44888c70d22))) (q (q (w 0x1a74229845504de 0xcdc159879908e2 0x1a3c34983d70d32 0xa4c1358069044a) (w 0xe6418c84c48567 0xe641e986991032 0x9ac14982b31032 0x89603482250d32)) (q (w 0x11c2149c4f103e9 0x1a2159c21f052e 0x1eec3da40ab8156 0x1a641b2c36510ba) (w 0x9ac0558695044a 0x1a7c16d83d4879b 0xf34350822509a6 0x1eec055869500d2)))))) (q (q (q (q (q (w 0x134c34f82db05fe 0x1a434c83cd0d42 0x9ac0558695044a 0x89413586990f62) (w 0x2172034c0ab0d2a 0x5ec26140ab859e 0x9ae06080ee844b 0x7fa1e6c0cb06ed)) (q (w 0x10643d743f582be 0x120435d44c1882e 0x33406884e48aeb 0x33c06984e28b07) (w 0xe7c1cd821e8b1f 0x3400586608b3f 0xe6426345a58d66 0x8c0c781408b5b))) (q (q (w 0x63e00385a48047 0x6422d2c16103fd 0xcc44e45b58286 0x17ae01381908bc7) (w 0x21722f6c8270321 0x9f22fcc36111ce 0x18f621d8437051e 0xf520c7c6b3031d)) (q (w 0xa3442f465b85ba 0x18fa345c2b5056e 0x129c25d468f8202 0x7fc04881fa8d27) (w 0x1a6606588008d2f 0x3ea34dc1e3031d 0x75a34ec0c9076e 0x6b423c469f9092)))) (q (q (q (w 0x1a8e21e842a8d43 0x6423a4c1c90379 0x74a08dc11d0236 0x53c38d47af835a) (w 0x169c21647b58d8a 0x6b435b45a7830a 0x20060d6847a8f6f 0x14461058511045d)) (q (w 0x206a403c5230305 0x4ba40dc21107c6 0x173c25548278272 0x20fe09c87188b9f) (w 0xb5c43e825b056d 0x69410181f084b7 0x21261cd87be834b 0x174c1ea485f87ae))) (q (q (w 0x221e11b87ba90f3 0x10ea446c3db08f1 0x17fa449c437051e 0xa92452c06500ae) (w 0x1943fc48c3844e 0x20fe41f86ae918f 0x1952465c0b10655 0xa8a466c6cf018e)) (q (w 0x213428948d98582 0x5542718518909b 0x236e0c9800682ab 0x1b2400580070cc9) (w 0x2c00386708ccb 0x17be2f782a28ce3 0x1992470c3850d59 0x6f40fc4665801a))))) (q (q (q (q (w 0x242e0af811c920b 0x2436261831d0929 0x17442564915898e 0x76e0ed81fa8ba3) (w 0x23a6228890d11d1 0x10da414c8290929 0x71c0fd490d88a2 0x124e41484929243)) (q (w 0xb0e16182cb0dd9 0x20a61c183850cb1 0x3ba492c26f0541 0x249e1cf83d5052a) (w 0x1c4a49cc1e5000d 0x24f64148649072a 0xeaa49fc4810c25 0x1aa24a0c3d310da))) (q (q (w 0x15e404c494b844e 0x25361ed86b48af3 0x5844a7c29708b1 0x73449084c50986) (w 0x254e0b0863c92a3 0x255610a82170755 0x21c23fdc93d0ff5 0x253c262493d92aa)) (q (w 0xcdc1e9494f8986 0x87a4abc37d12ab 0xea2171c2e305ce 0xc741d182910f76) (w 0x256615d83d68753 0x11924adc2c10795 0x20644914465881a 0xea42634923842e)))) (q (q (q (w 0x112426143a98986 0x257e137837892bb 0x10aa4b0c2650849 0x1e9c0c34963829e) (w 0x17961a285e492cb 0x1fb439084d50e8d 0xf6c3bf84ca8fdb 0x1b441a2861e8eff)) (q (w 0x986130842492cf 0x25a619f83450c51 0x25a431a83410e3d 0x1bd41a8862492d7) (w 0x85c10d82ea92db 0x25ac4b6870092df 0x25c6137874092d7 0x25ce38d83410c61))) (q (q (w 0x25d610a88910f49 0x25de16d82e91149 0xbd404c827b08f9 0x96e10a825a84f7) (w 0x1d3e10a827f0e9d 0x164a494c1011251 0x1ca449c800b001a 0x89c3f9493983ca)) (q (w 0xaa4bcc32b065a 0x6740c7497b84ba 0x1ae416086a892fb 0x26060a3843892ff) (w 0x260e1ea83530f7d 0x6124c2c85b07ad 0xb8c0d049819302 0x21024c4c819130f))))))))) (q (q (q (q (q (q (q (q (w 0xfac1ef484187d6 0xf860bd83e087bf 0x1a6a432c09310c9 0x25a44b6469b83be) (w 0x22f61db88bc92d3 0x19f242ac4cf10a9 0x1334404467d801a 0x12fe26784be9013)) (q (w 0x262465c3bb1195 0xed444a40998766 0x23f61db88fc912b 0x2282464c3bd1191) (w 0xedc3c848a1876a 0x233e08088ce8f23 0x251217fc25f05fd 0x46440d49458776))) (q (q (w 0x256e26b895a9037 0x176a474c12911d1 0x83403545db8436 0x8361da891a80d7) (w 0x552345c3170d15 0x4a44a84155822a 0x1dae269876a9237 0x16ca440c4cd1101)) (q (w 0x135c20d45b3899e 0x1e061de87808837 0x179a260c3e50981 0x135c2dc45e7877a) (w 0x6de1d981b68b73 0x256a46cc3af11b1 0x134c4764951875e 0x106e1d7841a91db)))) (q (q (q (w 0x1e0a481c3b51205 0x5dc22c4783842a 0x137c27b806688b3 0x1996364866492b7) (w 0x23124b6c3db07f5 0x262e1f5821d07de 0x136a122c74f0489 0x10343a344db8092)) (q (w 0xbac1e8498d8e76 0xbae10b821b0626 0x10dc21a804902c9 0x263e103880882cb) (w 0x264621b889308b9 0x236c005800d0235 0x342c5411b8326 0x264e39880070016))) (q (q (w 0x265638280990de9 0x10ba4cbc4810e05 0x14070499984de 0x267617a84769337) (w 0x24ae22a84931255 0x1cca4cfc39f10b5 0x1eaa399c7310902 0x2c006858b0902)) (q (w 0x4822c5c733000e 0xfac003800b001a 0x6ce0d9867c8e67 0x1c423d5c4810e89) (w 0x3824d0c6570716 0x268e34b81ff008e 0x12aa4d2c0a30131 0xd1404c49a7881a))))) (q (q (q (q (w 0x26ae49088ea9353 0x253c48a807b0929 0x26b64a781cd00f7 0x26be03d817b1229) (w 0x26c64c8817b086d 0x177e26685df1011 0x1862404c9210e65 0x1c316800b001a)) (q (w 0x1c2c949b38c5a 0x164e394800d0016 0x26d600680070239 0x34005800701cd) (w 0xc2428840e78dce 0x26e60638648936f 0x60a4ddc0fb0f22 0x11f22ddc4790b76))) (q (q (w 0x26f61ff81d9064e 0x26e24dfc3db0e15 0x4e434f49b981aa 0x7ec439866512c6) (w 0x474052819707b6 0x63c4d9866d0a86 0x19f400680070b26 0x10f422484550016)) (q (w 0x79c0f081e507de 0x12cc26184970932 0x2c405086248d3f 0x1a940a786b690e7) (w 0x3400387ac9383 0xef415249c38016 0x27160648640854b 0x21cc30e80a30d55)))) (q (q (q (w 0x41c0848604938f 0x6143c687909393 0x272e005800e8f1b 0x150a4e1c7171385) (w 0x1c94005800d000e 0x273647b80688e4b 0x1e9e0c287a70545 0x1e323c8c4ef0f21)) (q (w 0x201c289478d80ae 0x273e26784ca900f 0x24324e8c0b103ad 0x51c0c1490d82ba) (w 0x26562bd899493a7 0x1eba400c2f51001 0x173429984ab07ee 0x1e621fbc4f30a26))) (q (q (w 0x2242248c491105e 0xd6c37c8647073e 0xc6618c836a93ab 0x22a635589c71151) (w 0x3ea4ebc1ad0d55 0x1e324ecc0d500ae 0xe342a7478d829e 0xe441c6855093b7)) (q (w 0x1f2e1a687ca93bb 0x4f24edc39113b5 0x4f60c181850032 0x1e82349c693078d) (w 0x145c09e49df81ba 0x265c350413d89c2 0x1a8606a86f28a2f 0xf2a4f0c5a90855)))))) (q (q (q (q (q (w 0x227c3d049e38706 0x279606884d8913f 0x273e21f89e1139d 0xf5a149c2930a25) (w 0x1a843b849e785ba 0xe6c17149e98fb2 0x27b61eb89eb87a6 0x1bfa4f7c8b11122)) (q (w 0x64c33649f1832e 0x35445489f383c6 0x22a636086f30fb2 0x18924fac1cb01d9) (w 0x19b44fbc10703c6 0x22a40ca81930c02 0x133c16589e29153 0x27e605684d893c7))) (q (q (w 0x3aa4fdc2cf1121 0x160444a49fd82f2 0x28060f688aa93ff 0xf32501c7bf07a1) (w 0xc242454a05870a 0x1aac0d686c08917 0x244c1b083d2940f 0x1e4c4b5877286c3)) (q (w 0x36606c87ce9413 0x1dc18dc31b01dd 0x1de1e983d505c6 0xf4c1ea836305c5) (w 0x28360d687709417 0x269a507c1cd0989 0x67c3004a1189a6 0x285609981d29427)))) (q (q (q (w 0x6ae06681ab0f9d 0x285e0c480f703b1 0x285c09b81331035 0x1f3c0f880d1040a) (w 0x14cc29181a50356 0x1eba0d5c51309e2 0x4bc2cd84e70266 0x109c4f4820307ee)) (q (w 0x144c299866b0dee 0xfde0d681ab0292 0xfdc40dc14f0df9 0x265c28b81ad0356) (w 0x1aac38085e90b7a 0x1e4c36088a90d22 0x6ae38186f509a2 0x18924f2c0cd13c9))) (q (q (w 0x138250cc44703ce 0x81409b813313ca 0x1f3c0f881a5142e 0x144c27885330a46) (w 0x8160c087ae834b 0x13bc29981a51432 0x6ac0d6878b0a26 0x1b543c986f509a2)) (q (w 0x1a44355866b0dee 0x6ae36087031152 0x279a4f2c0a713f1 0x1b7c300865d10ba) (w 0x1be4028806500ae 0x28663ec81a493f3 0x19ac37b86d5099a 0x208a50dc1ad0e06))))) (q (q (q (q (w 0x14e43b181890272 0x21e415a45398d56 0x1b7c300825b13ce 0x19402b89f912ee) (w 0x1a840fb853900a2 0x1aac0d686f90dfe 0x14e42678a188a73 0x1bdc36a8a1b0e02)) (q (w 0x1aac0d687030cd6 0xfdc2de85168a73 0x265c38184cd0bd2 0x79c4e343f78fb2) (w 0x20aa411c0ff0a2f 0x142427586ab0a2e 0x1c044fc86a11046 0x53c37e86ab07ee))) (q (q (w 0x6ac3ec86910a72 0x19b20d5c8a90d82 0x53c42643f783ca 0x1efc42e83d68a2f) (w 0x217229cc39b073e 0x208e1ea83d7073e 0x11f206bc0d70de5 0x4bc245c4790916)) (q (w 0x138427385450b92 0x138c0a680d88a8b 0x11f4241808505fa 0x154c456881f08f2) (w 0x35e06b84e281b3 0x14cc0d6813903a5 0x121423c44838a26 0x154e2cc8123025e)))) (q (q (q (w 0x5243d7813701ae 0x145c0f88a15029a 0x207c29981ad0fc2 0x120c45685130a6e) (w 0x1b0433586f70daa 0x1e4c45486910d56 0x35e37a870109aa 0x1b040d684d713d1)) (q (w 0x35c34f86ff0d56 0x1eba06bc6f50356 0x13540f8c5130a66 0x135c0f844838e02) (w 0x4e4241869f0dfe 0x22a434886ab0d82 0x7c637a87930356 0x1aac3c984830de9))) (q (q (w 0x3dc0c244838d82 0x1f3c28985230a2f 0x1f3c50084d5035a 0x139a2e4c4d5035a) (w 0x4bc23d859b090a 0x207c2a980d9010a 0x154c27180ff115a 0x5340a481ef0302)) (q (w 0x4cc0d685c9029e 0x13bc40f8483026e 0x1c0426a878b115a 0x1b0433586f70daa) (w 0x1e4c45486910d56 0x3660f880d70dea 0x135c289853303a5 0x1f3c28b8a008907))))))) (q (q (q (q (q (q (w 0x275c28985230d56 0x1394042882a89cf 0x11e423d812f0b36 0x5340a48545038a) (w 0x4dc09984e7029e 0x207c29989d70906 0x1bdc36a88ad0a26 0x12dc35586c10cd6)) (q (w 0x7c425280d70f26 0x1bfc26b88a90d22 0x1bd40d580d90d3e 0x3664f284e081af) (w 0x74c27181390aa5 0x53c0a68149142a 0x207c29980ad014e 0x22b428988ab0f9e))) (q (q (w 0x5240df80d883e3 0x6740c2866d029a 0x271c3dc86df00ca 0xf6441c40d983aa) (w 0x1bf422488370986 0x207c0fb8147029e 0x285406c447b8a6e 0x1bfc23d851b0a56)) (q (w 0x1a843ec81f109a6 0x19ac37c86f70daa 0x281c34887010d56 0x35c0d588a90d82) (w 0x271c3ec88aa81b3 0x6ae35581ad03ce 0x3fc0fb89f91035 0x14c429584ef0a6e)))) (q (q (q (w 0x13240f389c71056 0x1aac0d686a10356 0x7c61b686f28357 0x1a4436081ab01b1) (w 0x4f206bc0d71152 0x5ec21c40d9829e 0x6ae02b8600827b 0x11f21b6c1cd0985)) (q (w 0x126c06b447b87b6 0x139e20687848907 0xf4a28bc26f0b6d 0xb9c3dd454590ba) (w 0xe6c40c88228b6f 0x1d1c1c187108b93 0x137c28180da8d43 0x82c107832e81b7))) (q (q (w 0x1e1611082b08a07 0x1f8605888a70b2d 0x23f240dc2270a79 0x1c40c8483985ea) (w 0x17fc160860e909b 0xcfc38848798586 0x25de267871c9153 0x1b824ebc66f01b5)) (q (w 0x19407e49e98b96 0x26d600589b493f3 0x2806006800b01c1 0xcaa3e9c1390fa5) (w 0x220c469857b06de 0xb043bc4a078f16 0x184c1c18602942b 0x286e16c80fa9433))))) (q (q (q (q (w 0x802070c03f01c1 0xe5a100c67d136a 0x27fc34e43978e0e 0xe4c1c7855093ff) (w 0xe4e06a88d2871f 0x259609c89651185 0x1ab250ec50f13b1 0x151a50fc6f30162)) (q (w 0x13bc34e4a21819e 0x1f8c14083788d3b 0x288e1c088ad0eee 0x1e24efc0df13bd) (w 0xc4cd4a258576 0x289e0ae84369337 0x272e003800d1395 0x38a514c1c90cf9))) (q (q (w 0x1af2071c003000a 0x3543524a2b8b96 0x20b6416873e945b 0x6223e8c7d10311) (w 0x1eb2517c1150226 0x11a2518c0df01ba 0x14b40ec4a338982 0xde446a83768a5b)) (q (w 0x222617a888891ab 0xc7e18b831f0185 0x28d6375843f0dd9 0x2c003800d0ae1) (w 0x1c006855a946f 0xe0c386455b8016 0xbc42a34a398e82 0x22ee0a788ba85e3)))) (q (q (q (w 0xdea51dc43f0b65 0x26d2139c0d304e6 0x4e44b64a3d82ea 0x1cf434f873e947f) (w 0x3243c04a418e82 0x27642ff478184de 0x1cf44d3873e9487 0x269c3684a458e6a)) (q (w 0x17ca523c6cb0d9e 0x253a524c1050216 0x1a643884a4b8252 0x1b4439f87470cae) (w 0x293608585fc8d33 0x293e26b84d10e89 0x2946367814f0e79 0x1afa529c1290341))) (q (q (w 0x143c4dd4a5580ca 0x295e081864a8a1f 0x281e1a080a3140d 0x26ca338c00d0ce1) (w 0x42c08485f10336 0x424082861494b3 0x156e396855a94b7 0x297638880d50da1)) (q (w 0x7ea338c7090ce1 0x1f7c0d98a5f936a 0x298e30489ca94c3 0x299631b83510e8d) (w 0x156a533c0a31351 0x17c2534c19b033e 0x1bc2535c10b0212 0x22044c94a35946a)))))) (q (q (q (q (q (w 0x1f1c3c74a6d8d0e 0x1bc23c7c5e90ff2 0x29be0518109118e 0x1e3e3bc82bb0f1d) (w 0x4a44954a718212 0x29ce22481649257 0x1b8404c87c90eb1 0xd0408488c70d7e)) (q (w 0xd0453847c98146 0x29ba3e4c7c90146 0x424463834113d2 0xd04084878f0146) (w 0x7744da478f8146 0x1a7c49581b303f6 0x77433849e98fbe 0x1162537c49b11d2))) (q (q (w 0x7f426381b308ae 0x220c062837d03fe 0x27a45038a6f11a6 0x4243e4878f0fbe) (w 0x1c4a22bc0a30682 0x17f222cc6d301aa 0x3e402b860301aa 0x290c370478f81fa)) (q (w 0x172c37947c98d7e 0x290e4408744940f 0x29be369814f0e81 0xd44250849b0e01) (w 0x1284503870294e3 0x115c53884570212 0x211c48b842a940f 0x22b40a783db06fa)))) (q (q (q (w 0x29cc36086fd1106 0x210449586fb13d2 0x4240bf84a1093e 0x29c4503869f08ae) (w 0x8944a7484188ae 0x1bfc4a18700922f 0x127c250849b0df6 0x115e22b884114e2)) (q (w 0x42c30481e31395 0x190406486c29083 0x281e51984669397 0x17c40858a1d0c4d) (w 0x119250ec4570c3e 0x184c306860f087e 0x1cf43d5888c88cb 0x26cc0cd8a1c911b))) (q (q (w 0x287622b81df03ba 0x28ce44c87590c91 0x77c22b849b0c69 0x12042508a0894e3) (w 0x18dc53884a5077e 0x1e540c24a7188ae 0x28de3278a368f2b 0x29c253ac77b10a9)) (q (w 0x268c21d4a7183be 0x10f4165875094ef 0x7844f489150c66 0x77c5388a1d03ba) (w 0x66c2f8475188ae 0x7740ef89b30ea2 0x12fc387445788ae 0x1d464b986fc897f))))) (q (q (q (q (w 0x25ce308805b0ddd 0x230a491c2191245 0xed449243b98772 0x24961d68a049187) (w 0x24aa139c3b704e5 0x87447349e98d3e 0xebe1d787ca91cf 0xbaa3e5c3ad13c5)) (q (w 0xeec3b242eb8622 0xeee36b89d68623 0x1e021cbc6d7072d 0x13543b346d78206) (w 0x12461f884908ecb 0x15e23b3c3bd118d 0xef447a43ad875a 0x1a4e26a86928af3))) (q (q (w 0x25d23c0c4cd140d 0x13541d748c78432 0x23d61da895e875f 0x9ea4afc3b713b1) (w 0x133c468427b8766 0xed61da88d48767 0x22363a1888d0e6d 0x1d0c37f87ab10c1)) (q (w 0x5dc4da48618c66 0x19f633e8a5e91a3 0x1c6a46ac17502d1 0x11040914975887e) (w 0x1c0402b88f88883 0xdaa47cc6110c6a 0x22021b5c3d7117e 0x1b024ebc5df12ae)))) (q (q (q (w 0x32c32c49d992ce 0x19b41a2877293c7 0x28164d9858b1326 0x18a405189950f15) (w 0x2632503c6f512d6 0x23e250ec80f1102 0x23e63088635020e 0xc6e1cd831b07a5)) (q (w 0x5fc0d0817503b5 0x264c533866c83b7 0x76c0cd86711366 0x76e0ee85e90f8e) (w 0x297e30181070c4d 0x76a2f9c1070be5 0xaec3c041db83be 0x80c1eb86210c2e))) (q (q (w 0xcdc4b383450676 0x1dd2101c88113ae 0x18dc36987130146 0x257a101c2030c26) (w 0x180436086f3020e 0x66c47c82030c4a 0x76c0ee8861140a 0x17342d88457140e)) (q (w 0x77c3c584ef09e6 0x80e080865883b7 0x19b2310c1010ca9 0x218653689b3068a) (w 0xf5a47cc1011131 0x21844c9495f9122 0x76e0ed819d03ba 0x17ce44d81010be5)))))))) (q (q (q (q (q (q (q (w 0xf4c430c3631225 0x126c0ef81da9137 0x23440d981fa83b7 0x1f7c48a89af08a2) (w 0x106420680d88367 0x203c38d84850ec6 0x5b44748a090996 0x1c7436289c312d6)) (q (w 0x36638f86730e2a 0x233c26283a1146d 0x1e2c3b984ef08fe 0x19b44d98671068a) (w 0x210c262416d9326 0x1efc18a448587a6 0x1d8e1cc87bb0f62 0x233e1cc8495122d))) (q (q (w 0x364242816d11d2 0x6cc0e7845703be 0x199206cc1db03ba 0x28dc17a8a6111be) (w 0x12141be83a10ce2 0x7740ce84571386 0x77406c819d0cda 0xdaa06cc49b03b6)) (q (w 0xee20b6c3d7062a 0x21bc0b641b3858a 0x76e28186d482db 0x1b1218aca1d1485) (w 0x149a1dcc6c1067e 0x295c30244578002 0x36403444859492 0x140e0cb806881b3)))) (q (q (q (w 0x149e390833f0e05 0x1442310c6210c65 0x192a00fc3fb003e 0xbac18046c18202) (w 0x237e083861085d7 0x7ca4b3c18d0569 0x263a4d7c207018e 0x128406c498f8716)) (q (w 0x264c19f89c281b3 0xcfc38e49d78cda 0x1b42502c7430dfe 0x77c4d943b98772) (w 0x264c3928943068a 0x7740c9855b0cda 0x362503c4a101b2 0x131a06cca07032e))) (q (q (w 0xe841ea8a0787c2 0x36624f80d89413 0x119243ac10b10e9 0x1cd2232c40d106a) (w 0x20d6232873b14ea 0x1e1250ec11d1321 0xe4c37047858576 0x46423e4a438d7e)) (q (w 0x1240204a49822e 0x11ee17a847a8083 0x29ca3aec75d043d 0xa3c42b492b9256) (w 0x20741578215043a 0xa3e155827c843b 0xada155c3db1331 0xbe41784a5785be))))) (q (q (q (q (w 0xbe61108a5685e3 0xef61db83bd0dc1 0x1c4a52bc3b70e15 0x12843ec4a61876e) (w 0x29b61db870894cf 0x1c32538c3b70e1d 0xd5c3ae4a75876e 0xfb43ad475d86a6)) (q (w 0xfb431d45f78bee 0x215c14b863b90fa 0x11c214bc21d046a 0x216a43ec3ed07de) (w 0xedc35649099212 0x9e442d4a6794ce 0x215c225885a84f3 0x214c1ab82790f66))) (q (q (w 0xede1db86c284f3 0x29b43ec885b0f25 0x1e4a53cc2cf07a6 0xef43c98a7907aa) (w 0x29ee0c6807294f3 0x10ea53ec19d1369 0x204a53dc93b14f6 0xa5c409c7b3051a)) (q (w 0x1f6453c879305b6 0x20aa14bca6d077a 0x8d43dd45298a52 0x1e4c16d8297043a) (w 0x127453683bd14f2 0x173c476421d8fb2 0x29e41be84c90902 0xe744a44297881a)))) (q (q (q (w 0x1e4c14b8a610f76 0x29b41de87d914f2 0x120451d429794ea 0xaec167876314c2) (w 0x874538840d052e 0x29e41be879314ea 0x295c3fa8a6d077a 0x1e7a10ec7d9093a)) (q (w 0xef43c988d710b6 0xa5e3ec83df14da 0x1eec3eb85d307ad 0xb3e5368a790f26) (w 0x1e4c167835707ad 0x1f6410e829707be 0x4e40b088f6859f 0x14cc41581d7076e))) (q (q (w 0x10dc04e84ab0bae 0x16cc154843d066a 0xc4c53087d70902 0xaec1e787bf0f62) (w 0xa5c538840d059e 0xf7c24e8a57043a 0x29e41be87930992 0x299c53683bd0fb2)) (q (w 0x8763ec84990fea 0x287214bc3450c45 0x7f44954125824a 0x48609081248553) (w 0x13ca092c15f0b69 0x13343a242cf843a 0x23d438943b789a6 0x1c4a1dec7410de2)))))) (q (q (q (q (q (w 0x12fc38644c993c6 0x13342678742897f 0x1fe402c860289e7 0x874521821d0726) (w 0x173e10e89308b67 0x173a3b1c0590c25 0x18a22c0c7590b02 0xe9a3c9ca6b1392)) (q (w 0x1f4210ac215042e 0x1d1a1d3c21d0272 0x25d438e47d1876e 0x1b84160870e8faf) (w 0x1fd617383d68fb3 0x1f0e10e87c301f1 0x23de04b80b30185 0x24ae39f84d30e79))) (q (q (w 0x24c638884d30e1d 0x252637184d50ddd 0x25d64e184d51325 0x1c6a4e4c103001d) (w 0x1a40a7882d09aa 0x1c12034c21d03d6 0x1cda4f1c71109aa 0x1e4a50ec73909a6)) (q (w 0xd5c3dd4a3b832a 0x13ce27987d09487 0x1f4632281010c45 0x1bc432c88950e81) (w 0x1aec0648928912b 0x295e10e86350cae 0x1bc2530c8fd0c89 0x1c82533c6e309a2)))) (q (q (q (w 0x25dc39047d78fae 0x1642fe4977949e 0x29ae05f80ea949f 0xdd2442c21d1109) (w 0x17be10e826f0bde 0x14d64c785350cf1 0x3e22e8c21d0ba1 0x87407e40f9843a)) (q (w 0xca610e832881fb 0x3ea1e4c21d0791 0x87407f40fb843a 0xde610e837881ff) (w 0xdd21bbc21d06ed 0x8741e54375843a 0xf1e10e83c68797 0xcba196c21d0659))) (q (q (w 0x874195432f843a 0xdee10e837a8657 0xa82151c21d0545 0x87415342a1843a) (w 0x142e10e850a854f 0x1fda33cc21d0ff1 0x87444147f7843a 0x220610e88808ff3)) (q (w 0x22aa441c21d1131 0x8743b94899843a 0x144e10e85128ee7 0x22b22f4c21d0bd1) (w 0x8743c548ab843a 0x132e10e84ca8f17 0x1f3a2f2c21d0bc9 0x87446947cf843a))))) (q (q (q (q (w 0x234e10e88e2915b 0x1de2471c21d126d 0x8741e64779843a 0x1dfe10e877e879b) (w 0x1d9247fc21d11fd 0x8743bb4765843a 0x1dae10e876a8eef 0x1e9a494c21d1251)) (q (w 0x8742f047a7843a 0x24de10e89ba8bc3 0x1dc22efc21d0bbd 0x8744e74771843a) (w 0xece10e83b29377 0x1a4a0d2c21d0349 0x8744034693843a 0x1f4e10e87d2900f))) (q (q (w 0x288a4b2c21d12c9 0x87414949cf843a 0x286e10e8a1a8527 0x2832258c21d0961) (w 0x8743ca4a0d843a 0xc5610e83148f2b 0x23724a1c21d1285 0x8743e448dd843a)) (q (w 0x143e10e850e8f93 0x28ca4bcc21d12f1 0x8743c74a23843a 0x23e610e88f88f1f) (w 0x203a281c21d0a05 0x874457480f843a 0x76e10e81da915f 0x285206cc21d01b1)))) (q (q (q (w 0x8742734a15843a 0xe4e10e839289cf 0x21d24fcc21d13f1 0x1a743c5421d843a) (w 0x21d62bd832c8d3b 0x14b23e0c7c10655 0x89c1974a338272 0x1b344ff864094db)) (q (w 0xdda4ffc6c30d7e 0x2982538c5070fc6 0x1b7c37886e105ea 0x3e43ac89c494c3) (w 0x120e24c8482938b 0x612100ca010401 0x133c343450b8a16 0x6ca500c1e50ab6))) (q (q (w 0x16407e41b380b2 0x29de0b08a7694eb 0xd261a4834f0aa1 0x16c41e5828908cd) (w 0xf2a144c2c70b1a 0x3ea163c2bd0702 0x27c272434f818e 0x29e602b850a813f)) (q (w 0xc1e18380890a8d 0x1f6186807d0a8d 0x144a03cc0e900f1 0x29fe07f830d85b2) (w 0x1f3a03bc3a100ed 0xa2c1474a81829e 0x2134037811e851f 0x21542af82a2823f))))))) (q (q (q (q (q (q (w 0x2a0e17a88848abf 0xdea351c3db0d45 0xa3413e4a8585ea 0x9fc4b3816884fb) (w 0x136a020c1750082 0x59c0b5800300de 0x5a6443881c82cf 0x23d20b5c1911399)) (q (w 0x6b42dd427f8b0a 0x158c4d444db8272 0x5cc0b881f48b77 0x7d61ce868282e7) (w 0x17ba341c1ad0f81 0xe841e945ef85ea 0x221e17a832e8f83 0xf9a04dc09b0185))) (q (q (w 0x1fac46443e78f4a 0x15c07d47eb8546 0x2a1e17a837692cf 0x271651189c50d85) (w 0x2312511c4490751 0x238a145c4350516 0x28c19548e385ea 0x15ec1974a89868a)) (q (w 0x13a627488aa9517 0xe1c1bd82731441 0x8a411187e30712 0x9bc2f388ab1206) (w 0xfa41f188fe84e7 0x45408c842e870f 0xe1c10582729207 0x211c48182f50bce)))) (q (q (q (w 0x3fa139c26f1156 0xa7c197438780ca 0x1c0a14fc37b01fe 0x134c26686ff13d2) (w 0x288608386249207 0x132a2afc26f0abd 0x22043814a8d8aca 0x1be44f68077066e)) (q (w 0x189408086470e02 0x1bd203bc1e503c6 0x78c31280770212 0x132a03bc19b0cda) (w 0x42c37a486790ce 0x9aa547c0770c02 0x22444ea83d5052a 0x9ae0728a8f0df2))) (q (q (w 0x30c04e880d1131 0x35a14ac08d01c6 0x13cc3558295120a 0x5d40ef81e704c6) (w 0x19b42cf83a1033a 0x78c13583d707a6 0x9ae0028a8f0df2 0x180413581030c8d)) (q (w 0x240c336426b80ee 0x288214ac70101b2 0x9ae03b860104d6 0x7860f081dd0529) (w 0x79414aca3d11d5 0x35c37c84d30e02 0x27f40478904901b 0x40c32389df03f2))))) (q (q (q (q (w 0x180437c866d147a 0x78406b826b00ee 0x1de03b860113ee 0x786463859f1135) (w 0x28920fcc1e31209 0x97c04d426b80a2 0x16a4265409b842e 0x191e299851284bf)) (q (w 0x1fd244dc2cb0795 0x282c3dd890386ce 0x22b40628814920b 0x1dc0cd880d0cda) (w 0x35c25b8935138e 0x142c0a389aa93ab 0x1a440d580d700ee 0x26ac0bb891493bf))) (q (q (w 0x271c0f381e30fba 0x35c25b89d513be 0x6ae0d587d293ab 0x35c37c81e30529) (w 0x6fc4ac878093bf 0xcdc4b4834b03d2 0x1b5433584a51102 0x132c27689df0c4a)) (q (w 0x20844ea8703099e 0xd2e34886ab0272 0xd2c4e3864703ad 0x1c0c26786ab13be) (w 0x4fc426434b93aa 0x191e4f989c68c4b 0x13ac1a586ab03ae 0x286a335c80d0bd2)))) (q (q (q (w 0x15e436f478180a2 0xfc3d0880d109a 0x169434b8601018a 0x1dc0b08787032a) (w 0x19ac09880d70696 0x203432388ac8af3 0x191e062834b00ee 0x5644a781c91369)) (q (w 0x23b40f888248cd7 0xf6c37d84970e02 0x1c0c21f842b085a 0x17742d485bd0cd6) (w 0x203416784cb0bd2 0x7f40ff81a3028e 0xd2c22f86f90c8e 0x7c62bc86fd01ae))) (q (q (w 0xd2e094848d129d 0x27c2246c36d1229 0xb3c2e6457983e2 0x19ae20084708c8f) (w 0xf74224869f0919 0x1bfa246c1f10dfe 0x19ae41881f10cd6 0x35c1ee84311355)) (q (w 0x78c4b587648f0f 0x1d9625280770dea 0x203615182691301 0x144c3c585230ace) (w 0xba436f860100b6 0x13343b282bb05b6 0x208415d8703132e 0x15e434887870cd6)))))) (q (q (q (q (q (w 0xfcc1ee81f10dfe 0x19b2246c48d1062 0xf7424688eb02ba 0x67c37f448d81ae) (w 0x51c0c2466b83e2 0x1bcc13786fd0876 0xa8c13485130a46 0x1e2c2b3860100b6)) (q (w 0x1bea3b2c6df0576 0x19ac3b2478790a2 0x19ae24685790d22 0x1c0c51183e10751) (w 0x1bd416b86f90706 0x1dc3bb86f305b6 0x19ac16d86f50576 0x284a16bc1f10dfe))) (q (q (w 0x19ae0c283a980b6 0x1bfc0a385130a46 0x1b7c2bc869103e2 0x61c3e987868ecb) (w 0x11ac1d482a70442 0x1d9421d843704d2 0x144c3c585230ace 0x12340f886ff0d56)) (q (w 0xea62bc86910dbe 0x1c0441282fb0de5 0x1bec0a58497035e 0x61c3e98133026e) (w 0x1804336805b037e 0x1bdc0ce819f0cd6 0x7c437f86ab0daa 0x17a42de85130a46)))) (q (q (q (w 0x1bf438185790d22 0x1bca17dc6df0752 0x1314062837d11ea 0x19b40a3889703fe) (w 0x35c17d89e90cd6 0x148c37e81f10dfe 0xea43c585850a26 0xbee2bc86910dbe)) (q (w 0xea60ff8697113d 0x1d6c15a80251166 0x5ec17d857901ae 0xb5c0f886ff08e2) (w 0x8c15b4601884e 0x1041d440238812 0x1a7c2518023047e 0x11c422980d7091a))) (q (q (w 0x109c30081f10dfe 0x1bea020c2d705f6 0x1aac0cf84970356 0x15e40f886ff0d22) (w 0x10cc53d82b48357 0x8c11f87a10d2e 0x6ac0cf893b0946 0x123406b80410dfa)) (q (w 0x7c437f847105f6 0x123c261404185ae 0xb3c2e684aa8357 0x130c4cb42d78e02) (w 0x102c23582d708fe 0x1bfc020841d0e02 0x16742f442d783e2 0x10da17dc6fd147e))))) (q (q (q (q (w 0x144c291846b13a6 0xb5c37d813905f6 0x1bfc35580410816 0x12342bc869103e2) (w 0x1c040ce83f68083 0x112434042d7899a 0xbee1b68921102a 0xb5c38189e90af2)) (q (w 0x1040f886ff01ae 0xb5c38189e90cda 0x1060f886ff0082 0x7ea06bc26f10cd) (w 0xdea0f8c1fd0d02 0x1aa435b82f504de 0x2c441542d78d5a 0xaa21d4c5870a66))) (q (q (w 0xaa628f88311336 0x151a157c28d055d 0x22f404283050066 0x5c2c289cf079a) (w 0x22b43c584ef01f6 0x1ddc3fc824d018e 0x9d61408274849b 0xfde19c833d0aa1)) (q (w 0x1ab220ec0590fd5 0x216c429448d8132 0x151e18680fa8a3f 0xe5626883950eed) (w 0x177a2bcc8750f15 0x12042f04601840e 0x21e4137841c8cd7 0x1076307873d0dda)))) (q (q (q (w 0xbd428487c71511 0x1d041c586528d03 0x97e12f842e8d23 0x1aae0db8a1f0659) (w 0x1b7e32488bd0c81 0x1b3a100c1e30401 0x144a37dc70f01aa 0x2c40ec46ff916a)) (q (w 0x1fb44f487ee8e07 0x226419288248ecb 0x120423c43259102 0x24544558721103e) (w 0x126c0d1883d0eca 0x4a447581fb039e 0x258c0ce87d6839f 0x124c45584c3108e))) (q (q (w 0x73c36281290eca 0x1e1e38d817b02ea 0x207c275859d1379 0x1e2409c851b0a3a) (w 0x20f438c86f5035a 0x1e1c25284970932 0x1c6c0e786c5029e 0x1c620e7c17502f6)) (q (w 0x1e8624f878787b6 0x1bd426183250e41 0x12740d6871f0926 0x23ac38c86c5092e) (w 0x1e84357812907b6 0x5d40bd88ab103e 0xc9638d8695039e 0xc943b284970f0d)))))))))) (q (q (q (q (q (w 0x64c34a871b039e 0xc960d687ce839f 0x26ba11cc2390811 0x133c3c544938f52) (w 0x1bd648d8a528d2b 0x1e9a3b2c0a10725 0x15c3ca4787828e 0x1e861d083d48f2b)) (q (w 0x3823d3c399130d 0x71c51e40e18122 0x10e021828e8fd7 0x8ee1b183670475) (w 0xeca147c0570fed 0x22c42a247f78582 0x89c44345458b3e 0xd961b287b0907b))) (q (q (w 0x15ec04c89790dc1 0x219e0b0843690a3 0x22323c8c7910f15 0x17a427685bd106a) (w 0x135436244ed8996 0x299a034c82d00d2 0xa9241ac9490d3e 0x1efc4114875858a)) (q (w 0x9c40248798d52 0x124e2498882804f 0x221e2ad84d31325 0x227e4c984cd0d0d) (w 0x22ce30284d50c21 0x1eea3cac0c70f29 0x21f43d883d505fe 0xc6426242ff85b6)))) (q (q (q (w 0x24ee26686ee916b 0x23aa4a4c2db10f9 0xfbc46849598252 0x239e10d88e691a3) (w 0x218a44dc4d71135 0x135c1444863899a 0x258e24d88ea8513 0x215a22dc87d08b5)) (q (w 0xb6c13c485790fa 0x174626a85d084f3 0x26a17dc12905f5 0x133c46e409b84c6) (w 0x22be26888ae91bb 0xc1a273c4d309cd 0xc8c3554307841e 0xbc610782f08d57))) (q (q (w 0x119243cc6b310f1 0xedc18a446589aa 0xede26a84ec862b 0x250a276ca0109e5) (w 0x1334335494389a6 0x25a64958a448cd7 0x24224bcc4d71429 0x129418a43cf879e)) (q (w 0xede25283b6862b 0x29b2484c1e3000d 0x78c51e49818162 0x265e0ce889e930f) (w 0x134c32b80c70da1 0x134c30748cd919a 0x133438949bd8c22 0x133430849d38e22))))) (q (q (q (q (w 0x16453149d58c26 0x1b4426686d293bf 0x1324266865693e3 0x19f2264c9d30196) (w 0x41c3c6467d8fbe 0x298c28181df1366 0x6740ee8671033e 0x1e3644f80d883bf)) (q (w 0x1ccc281817f14e6 0x164a4f9c19d03ba 0x77433289f303be 0x19f43c641df833a) (w 0x77e0ce81dd03be 0x1e360ef888701b1 0x5ec48a84f301b1 0x192206cc1dd03be))) (q (q (w 0x3643c641df8206 0x233c3de40d983ba 0x195c269865483bb 0x1b3c26986d08f1b) (w 0x36624d80d8919f 0x27ce32c84cf0ca9 0x1b0652d86c10c51 0x1ab222ec45d1189)) (q (w 0x22624fbc6270142 0x1c4a500c6290142 0x35435f4895912a 0x28043574a138dc2) (w 0x24dc4e580fa9403 0x2856064863e926f 0x35a4b8c9710e25 0x1c14371871b0fae)))) (q (q (q (w 0xe0c46e40d792ee 0x9361c2824c8dc7 0x1aa435f87650c45 0xd5447b47658dc2) (w 0x288603286ec9437 0x1e4a08fc11f0321 0x234421d4a2583c6 0x2c435a4a45886a)) (q (w 0x4c409c816a94cf 0xc5c3a682b294db 0xc5e06c80408567 0x299a53dc2c10d9d) (w 0xcac19488cb1296 0x208c17385449297 0x1f0443888588a8b 0x216c4f548598742))) (q (w 0x14d24f5c8b1130a 0x27242b84535835a 0x298c0818a368ae3 0x6542f9819303c6) (w 0x23a40ee49c98742 0x17cc0d081e70252 0x4e4c9c90742 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,125356406571143),(5,125356406571147),(6,125356406571155),(7,657604719695413264),(15,487301631484064890391735115939970007236679),(17,70126220951338424833982646),(18,114363102478471),(19,8634008563437687357575),(32,14362787926),(33,14027415695),(37,779209057533853835),(52,74962034901242087692312619),(53,262473514573395310948597170186),(59,14362001441),(60,66800826086393288456257672),(61,9335169525961721282732),(62,16617236399593237087901235419493253126),(69,111838108835818465202454612),(70,121508115734677),(76,1540281106246066198),(77,63173790476715710720688274),(79,123615100178949695544049670),(85,9187505493132019638479),(107,76171182126842490523484202),(108,183),(109,1825580289944514897476308764278790),(112,98416760938639),(113,12483518599),(115,113261778665550),(124,157232310468630),(125,157232310468622),(126,157232310435854),(127,157231907782670),(141,125356406595726),(142,94018043199622),(143,7637758287067730985106),(144,9298240006262598221958),(145,14905419600110310195234),(146,69520134529876093897367686),(147,99515601338502),(151,194620672491619),(158,129206173671594),(160,100067236438150),(161,126456052375686),(162,7302553858654636807934968194465862),(165,2170465435547780508135207559380998),(168,1693423836756377685),(170,163425616307353245215308726278),(171,10994736874783114616842),(178,8707921672960638042284),(179,70730646913613845308473515),(180,5132029055486136986701179913887948),(181,93469629595694),(182,74962034905761082764812440),(185,1414190210337841178),(199,100067639132214),(210,21270183481367067735327128900281384994),(213,139104060350645),(216,11289668611578937106450),(217,12322934004626561294353),(219,1540281106246066246),(220,102266796662930),(221,102266796671155),(222,100067639189650),(231,128657894252640),(237,188030850195478),(238,76473708756678423768105133),(239,85767947034641),(240,1085492869622636697),(248,1053945129088696492),(250,139104395993293),(252,6899902032168378114194),(256,1026923530921672857),(257,1134992876326101017),(258,11437247068317661093903),(262,4722830403664949731407),(265,14794739153262386675778),(266,138553499295945),(270,1585329197751664657),(274,16980541613),(279,12027664488512367419398),(280,12027736546106405347334),(281,12027736550504451858438),(284,8560329705973458714759),(285,9335110972568892022937),(288,977398780709625990),(290,579425459516324627911827079302),(294,2596396046595079620666413895909405),(297,15200693644017212915800),(301,9298244509316563935374),(303,576519582752784426),(304,136355549880529),(309,653098920910135311),(313,4722929491653046231119),(314,12175256457150223441930),(315,12175328513094859710474),(316,614091105937177056826095231183),(317,3615971714397513334806),(318,121509860958346),(319,15827788350986566361114),(324,1855545175393804320),(325,1062978719844016334),(327,211690075355004945),(329,576493741612023834),(330,125356876415156),(331,7600743172038122463310),(335,7018560560291902968519433935601686),(336,1504246261309063238),(337,1504246261309063182),(338,1504246261309030414),(339,1504245711217672206),(340,2821381867769869707152762694616149620438565008),(341,13355924651156800397354),(343,995409880751382726),(345,8892375604000712237256),(353,1080977166776803345),(355,106390194929469433955590176),(359,3383424),(360,139104396075228),(361,1026937277300465809),(363,104580717400733504317603866),(364,3547423),(369,1026944424327389329),(373,8855450581309045489808),(375,972895730300797011),(376,247614305056154502556540813318),(380,1085481319381712967),(381,1139543209426722990),(382,12470404365078758055954),(383,139104395993295),(387,2028471242300489109506482273075206),(390,2351232),(392,3247018808627060539418),(394,1135039062928728152),(395,1753174),(396,9150688561780017922200),(397,123709353599116),(399,995412625906122888),(400,1139547610225058000),(402,576493191587774490),(404,1540279456911474758),(405,1540279456911474710),(406,1540279456911376406),(407,1540278906820018198),(417,122408203798455938494070850),(420,123314123386405014953541657),(421,1139547611030438069),(423,1288061931168702478),(426,1026940026482163865),(432,1121528813669064924),(434,1139547610225057999),(437,9150598488137800417432),(438,16980476085),(442,1558296054712647754),(443,1558296054712647706),(444,1558296054712582170),(445,1558295504352788506),(451,1288072927291588630),(455,123314123386407213708361757),(457,576510784042172438),(458,563003285104230429),(459,37480131907821365445066780),(465,1139536064882999453),(466,132506990485703),(467,4722830383870988599310),(468,190771106373687),(470,316941969902793790644660994070),(471,12987052816778052313120),(472,563003285842821152),(473,68727060914256),(474,7017961338679986557122570189225990),(475,623994323983120669882964516914),(476,9150593984536695742522),(477,27202970889757340920266758),(478,104581381609634144050708506),(483,12987084341976316444752),(484,12987084341976316444704),(485,12987084341976316379168),(486,12765561280206010277917),(487,9335079445721696100561),(494,1917155),(495,1859799),(496,15906717905),(499,1139543212178546904),(506,102816082509963),(507,123314123386405015691821122),(510,1612416766616059942),(515,15235342503),(522,13208413748962376736809),(525,508960090381549647),(526,4868357723079779336619114633625626),(528,136355549880550),(529,136355080093896),(530,136355549880520),(544,1000289707918863523600560095266),(547,1288082823433101326),(555,1338782651207984607975840436797446),(556,138550948364315),(557,9298244509318241820880),(558,76171182131347189663367340),(562,7464550728467797449360258563367009),(573,13651072556336153288754),(577,16711630934),(578,123155772473377),(580,1666400588180938805),(581,112443752373287389384572978),(582,12618392649933865271318),(584,74962440806199844895621327),(585,4611951758295341178902),(586,136355885252788),(600,247725469443760142),(607,114856808354456190638047292),(608,2535600816102142132265419658395682),(612,9298275991627766390811),(613,3473536),(620,14351864145614343323654),(621,35062649239488633000812586),(622,14499438098204019736582),(623,14647012050793696149510),(624,14315123789751604543522),(625,14942159955973048975366),(626,15089733908562725388294),(627,66528037625936),(628,70376529477682),(629,3449143),(630,138554572636289),(631,3514655),(632,3547451),(633,138555110064257),(639,3514649),(640,3547417),(641,1974318),(642,3383583),(645,211692274378260494),(646,8301854572422441320502),(647,702631914573660174),(648,247614002861602096447494873094),(649,3539072),(650,18136064257745605194104854),(651,109411771653779054783848495),(655,72846193360509896199102668),(657,3547439),(658,3186995),(659,9298167937122211668057),(660,207261901709334),(662,16624574905800796888285198),(665,3547447),(666,4612231004014038671389),(667,3416379),(668,9187505493132288057501),(670,13208332681418425950255),(673,1035908187906162790),(674,1121521666641600657),(675,70370891874318),(676,3187015),(677,14647165200672710262850),(678,3219787),(679,14942313105852063088706),(680,15052993570294320398402),(681,67133518578305132504567109716080394274),(684,112443752373287389384835154),(685,131953476337776),(687,37783101309053013345296398),(689,2810191),(690,3481935),(691,3514703),(694,3187027),(696,5756041755717075517473),(698,1116992771535577142),(699,2842967),(700,576509136654090262),(701,3514711),(703,316941969902793790644325449754),(704,3394610782212584636438),(705,15089733922307694616582),(706,3514715),(708,222108463186019),(709,1135043457620213877),(711,14942272563556993163270),(712,3023201),(713,128654941454442),(715,1288077325875019802),(718,3449191),(719,1026944424931295389),(722,129205167055002),(723,3984978645766476480526),(724,3481963),(726,139104060448981),(727,3394610777814538125334),(729,62266542547537541495783446),(730,8486322025257252274310),(731,9335079445721964486801),(732,13577312604388663763017),(733,12359863514973929152534),(734,3449203),(740,9187564041576979865757),(741,563003285842886688),(743,1558296054712647739),(744,4464634536726975152160),(745,1026942225639629000),(748,576509136654090295),(749,123708951339206),(751,68727597662268),(752,576529479565672540),(753,262466865186225991416331493382),(754,38690090862199362336251929),(755,38688983926947801589170246),(756,3440768),(757,896312544523829383),(758,8633913992245169733770),(759,32342160285476293196767246),(761,85772108693537),(763,623996742093032377856596467912),(764,75264524660127665212891353),(768,563016480049291293),(780,684627416971264024),(784,1080949682677350433),(786,1040445325121503367),(797,623996742093032377856596476104),(798,1058470171071824010),(803,3088512),(813,123709823770769),(814,1058459725644046478),(816,819735405792378934),(818,102266662387770),(820,1117019166458519654),(821,68727597793372),(822,117659825176662),(824,12081004634),(826,123157382692910),(828,70370891841550),(830,139100771745964),(832,1292599619616432153),(833,3247018815224398929942),(835,138550546104444),(837,8412710712440176369806),(839,819740897712545817),(840,9298212941231439978587),(841,7708187196958688130282974519984208),(842,28723617905),(843,12550750355),(844,777502516148493539412450148399),(845,11543978038),(846,576510782230208526),(847,16980582641),(848,1135043453593067613),(849,1630433364417503274),(853,1540331134025130054),(864,123155772538913),(875,4169446095851568209937),(879,12765984654305782218780),(881,4612208498113751294043),(890,1139542659670909072),(893,131953878499355),(895,576490992228941846),(897,1396163716932059174),(914,126455918198886),(921,15235186860),(932,134702389682322),(933,196819561537603),(934,125359158403281),(935,1053956125748215946),(936,8634085150470546735193),(937,9150621011627119288416),(938,9150621011629736509529),(939,9150666047626010296409),(940,1288079525166710806),(941,9298244509318241714379),(942,5132063720829625326874743373750480),(943,3449209),(944,1008908577555570715),(945,1134986279256711183),(946,62266542718687526106284064),(947,576504186167099414),(948,12987084341976047943712),(949,544999334170386520),(950,126456320278555),(951,1008908577555275827),(952,576493741612089370),(953,70376865300568),(954,10551947470165225160721),(955,576514084792041504),(956,576514084523606048),(957,8855473062466563088465),(958,3481959),(959,576519583088295974),(960,238053864243226),(961,9335137998013806002377),(962,932356183070220359),(963,6309146804614532030478),(964,1360143716006092842),(965,3506304),(966,1117024659453255708),(967,10552375358860546015254),(968,576510784042172430),(969,123155504037921),(970,2176927492972105408529),(971,1693419988130209817),(972,1139543212648366288),(973,1139543212648317130),(974,139100771680409),(975,132506252411087),(976,139103322112157),(977,3514721),(978,132506252411081),(979,626470203840308025887215173804),(980,2580767),(981,1135039055613829232),(982,1008886590141939808),(983,170428262178854),(984,1139536065151566031),(985,1040449725382910154),(986,8634085135073625366571),(987,1053942375476846643),(988,1139536065151492249),(989,1139536065151606984),(990,16980345005),(991,1026944424327389391),(992,139103322177693),(993,247718872374001686),(994,16980418780),(995,3449175),(996,86445796998753055089745952),(997,106390084321065885076029457),(998,2547999),(999,576493191252230170),(1000,927827295346475041),(1001,576517380843626510),(1002,9150593984536427307062),(1003,9298240005718076661856),(1004,1080977166776877137),(1005,14315123807345938333762),(1006,102815881175164),(1007,2072805),(1008,391843407506702362),(1009,3416411),(1010,968388282987126926),(1011,9298172437973059895374),(1012,9335137992517120303182),(1013,15302287531),(1014,138555109933185),(1015,136355549806721),(1016,1117015865105063990),(1017,126450683011155),(1018,123709555286161),(1019,563012083009724495),(1020,576514084792107040),(1021,138553498763357),(1022,138554573168849),(1023,1040445877024571527),(1024,13651113082135461191735),(1025,136351657074840),(1026,1053956125546889354),(1027,70371898638374),(1028,124807120519338),(1029,1035927975893524519),(1030,827035228849936520824412823566),(1031,70376865202264),(1032,113812742193233),(1033,8634116679520457720015),(1034,12550840474),(1035,1364647315633487919),(1036,1085492869623087313),(1037,108202661326189092844003375),(1038,1053956675907190982),(1039,3416435),(1040,8053899350),(1041,1121521666642018461),(1042,1666400589724663858),(1043,13060772240176380764199),(1044,1134992874514653275),(1045,170428262178838),(1046,9150639005139001606187),(1047,1085492868750647503),(1048,1884387),(1049,129207784136843),(1050,1085490669324083278),(1051,1139543212648317098),(1052,1558314196654546973),(1053,16980344949),(1054,12618036867212570648598),(1055,8486511180284925698087),(1056,774703258211721249),(1057,136355885293748),(1058,68916704763853643288092819),(1059,3416427),(1060,8412728729037776216221),(1061,12765709902292852490266),(1062,932341341542989959),(1063,1085497268072218825),(1064,15828342356412694454294),(1065,1085491220020134095),(1066,1657393389933256784),(1067,9150670557827942711496),(1068,9335156008565165621405),(1069,1026944424662982860),(1070,1121521666642092236),(1071,8412728729038245978269),(1072,8892357587952868204697),(1073,1693422187488927769),(1074,14832787611),(1075,1062978719843836079),(1076,233649375363086),(1077,1085491219147604166),(1078,15101264077),(1079,1117016417008984216),(1080,15101296841),(1081,117657945169943),(1082,12322933991431280402446),(1083,819750799357165583),(1084,75263934260707022521090102),(1085,1288077324331466777),(1086,16175112400),(1087,123709823754385),(1088,8389599320),(1089,1288061931168702486),(1090,576511335945879578),(1091,1117024661064220801),(1092,563003285842878538),(1093,2028466290842674116885172300431366),(1094,916151800548483178192161341490),(1095,13356005721448725102666),(1096,1026944424662892697),(1097,129207784546474),(1098,104581381609634146198454364),(1099,134702725243050),(1100,70372435574806),(1101,12987016787981905428497),(1102,262466865186225991416331452422),(1103,1135043457620213889),(1104,12765709907790410670109),(1105,1139539913509298381),(1106,113259361722383),(1107,157783609982998),(1108,1116946039942357079),(1109,3408000),(1110,70370891874326),(1111,563003285641101341),(1112,123708816728209),(1113,1117015862554927120),(1114,76473708666597084633825432),(1115,8486466158589753508040),(1116,13208413754460270772294),(1117,11585037213481465954351),(1118,1558296054712582203),(1119,15101239504),(1120,170430141227058),(1121,12322906976431257542726),(1122,1062978719843991756),(1123,132506252288153),(1124,1288072926284955665),(1125,1540279456911474743),(1126,9150666026735557943323),(1127,1117024661466521658),(1128,15906275499),(1129,940939013525417482114432458781),(1130,128654538793098),(1131,1085496717980852429),(1132,12322934001327489499150),(1133,125356406595719),(1134,563013732679901276),(1135,1116971880478416921),(1136,819708464736944157),(1137,846849518089044367295929499720),(1138,114852675792873177769017395),(1139,1085496718383653069),(1140,139104865837229),(1141,102816552485034),(1142,14020088512500718198876),(1143,2028466291749552967052931537059858),(1144,9335137998015013961932),(1145,1630361895557636173),(1146,12765628834750780792858),(1147,7969961800084342595720),(1148,1288061930967343126),(1149,2068998919981883390543564107759622),(1150,1558314196654506013),(1151,70376529608786),(1152,12549775387),(1153,123708548259985),(1154,1139536065151049873),(1155,1062978719844114637),(1156,125355869544583),(1157,842269349062525062),(1158,1139539913509134509),(1159,129205166907531),(1160,76473450479742294387597524),(1161,1085492869623152852),(1162,139104865845428),(1163,139104597442794),(1164,1053945129088696491),(1165,1139542659670909103),(1166,76171182131347189529133243),(1167,1085492869623152855),(1168,12550840490),(1169,9298244509318174744777),(1170,12765583798204147130397),(1171,123708816728212),(1172,1288059731944095769),(1173,1117024664687747178),(1174,1612398074985767010),(1175,8486479672687237652682),(1176,136355549028442),(1177,139104597401773),(1178,102814606041212),(1179,1288131758478589966),(1180,136904902541418),(1181,1117005965943611470),(1182,138553566240924),(1183,1134986279055695888),(1184,1135030815652741276),(1185,66528037625944),(1186,1288077325875019790),(1187,10551947485560669921312),(1188,132506520920271),(1189,103371644007166285533864018),(1190,1035927977034801206),(1191,1139544862251368620),(1192,12987016787981905813536),(1193,8670987641421523443850),(1194,15101296729),(1195,15100256345),(1196,102816552427690),(1197,1582191371073917348503010435743750),(1198,139104597450987),(1199,1026944424058912921),(1200,136355549880537),(1201,136901748490410),(1202,31133049948876931300974606),(1203,1288055334098911249),(1204,113648177709828271225340010),(1205,1117015867252736089),(1206,1612347497450889254),(1207,1080981022584717456),(1208,1135035757279961163),(1209,9150512881256066572303),(1210,1117015864971198593),(1211,138554573062273),(1212,508960090113040416),(1213,109411071762566),(1214,132503366434870),(1215,8855364996965891448886),(1216,12618036865013211848759),(1217,8412728728488557338831),(1218,1026944424528707788),(1219,15302221977),(1220,8412728724089973620908),(1221,15772459214),(1222,9298276032309361516649),(1223,14020088512499241410589),(1224,9298240006267967209642),(1225,136351522848888),(1226,15828315339213513621526),(1227,1135043461713920129),(1228,13355924648408021327914),(1229,10470252679),(1230,1666395640378908759),(1231,8412728729038313152669),(1232,1116978477884440669),(1233,111612980969628),(1234,1540281106246066201),(1235,13872528070710125273191),(1236,12618117932005862875158),(1237,12550848682),(1238,1139547061274624172),(1239,1414199006430904349),(1240,1135039063265132714),(1241,98967590469656),(1242,125356406571179),(1243,2373289537630070148210128476233734),(1244,10469466139),(1245,563012083009732650),(1246,1117024658647949328),(1247,126451018653786),(1248,8633913996085943459883),(1249,123157383315552),(1250,1288131758478589974),(1251,117659959230487),(1252,9335133488917492400161),(1253,102265050841115),(1254,1425454),(1255,4722803382066446860314),(1256,170430141227046),(1257,138555109154906),(1258,1135043455203942416),(1259,9150593984536293769305),(1260,9150548933144977547322),(1261,122408351372412926619615298),(1262,123315045737123898500644930),(1263,810742500591001615),(1264,1914089222441812010),(1265,136354475286618),(1266,14351864157160289263626),(1267,123709555335313),(1268,16980517037),(1269,1026944424528289937),(1270,1026944424595398801),(1271,1026944420635943057),(1272,1135043458022514746),(1273,1135039057962737692),(1274,120958427046042),(1275,100065759412247),(1276,1288072927291637782),(1277,8412728726838752960665),(1278,95118293155988),(1279,579418204928159529598537957390),(1280,8264961083725534986290),(1281,8412728728488490205391),(1282,9150666047630171045977),(1283,139103926190289),(1284,139103926231197),(1285,1026944424863801489),(1286,576493741612130330),(1287,16980345013),(1288,1693419988130340967),(1289,113262180548635),(1290,819740900195745819),(1291,767614100285683728870908674075),(1292,1134986277444886544),(1293,68916704736806203980669064),(1294,1117024664419311718),(1295,117659958722583),(1296,1080977167783157775),(1297,9335137998015148204232),(1298,123157450194977),(1299,1062978719843836077),(1300,134705476690092),(1301,76169041687463665823301664),(1302,837769592356388891),(1303,166029410197518),(1304,8264983604474263158880),(1305,31131869222130632009891854),(1306,9298240005716868702286),(1307,98967590502428),(1308,1135035756072149085),(1309,123157047607329),(1310,15302295723),(1311,13208350699117684908079),(1312,1053910490579599466),(1313,9335079445721964552407),(1314,129207784521908),(1315,931005871798895159291025457210),(1316,24830951459),(1317,1139544862251368629),(1318,837748702038147105),(1319,837748700830187535),(1320,8855491099955487432747),(1321,131953543463056),(1322,927843781712404495),(1323,86447346507247450219020379),(1324,98966247841825),(1325,85772108308513),(1326,136351925075995),(1327,83572548124705),(1328,12766281923774676959310),(1329,98967590404112),(1330,9298275989428407902297),(1331,1035927976699158551),(1332,12080783472),(1333,707149814161399948),(1334,765690008891220007),(1335,9298212957725321977899),(1336,1292583676697788442),(1337,76473450479738993033724076),(1338,1288072926284922897),(1339,1058470169796796572),(1340,211692274378260497),(1341,8855274878243026100282),(1342,132506453442731),(1343,70370489188366),(1344,4722848400468722704410),(1345,576511335945920538),(1346,1558295504688332826),(1347,1558296054712688666),(1349,1932092074401251350),(1350,2744448)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2500260,get4 s2500260 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2500260 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ada4b2c05b12c9 0x1ae431f85fb0dae 0x126424d80408daf 0x5ec25984c29513) (w 0x2a3e0ba89588967 0x12cc548c4950985 0x4a40bd87bd0732 0x2a4e13782a282f7)) (q (w 0x3860ff80e103f5 0x1eea54ac9df01cd 0x26f254bc3a10c9e 0x272a54cc19b033a) (w 0x40c32949b99372 0x29c407c49cb8c1a 0x1c4411388b894e3 0x23242fd4a9b8e16))) (q (q (w 0x1e2c05884ef0d52 0x53c1494a9d915a 0x207c41d88008527 0x2a7e09788fe9077) (w 0x1ab2550c0d903d1 0x26fc3864a2d945a 0x29fa379c6f31536 0x240427449bf80a2)) (q (w 0xf5a274c2f51506 0xfe2480c96104c2 0x15dc1e6401f803e 0x1b2a4b0c2f50132) (w 0x1ada54dc6cd07b6 0x53c3c4494d929a 0x2a96128807c9547 0xa9a553c3df0875)))) (q (q (q (w 0x241c47842a78ace 0xea42e748f18892 0x288c3cc43a985ea 0x241e205892c8f33) (w 0x24b617a80d506f5 0x108421182650f3d 0x1c1c4ce86f684cb 0xf4a1f1c3e907c6)) (q (w 0x2652055c5390156 0x18d2210c78b0ef2 0x108e3808711134a 0x96148828d0049) (w 0x290229cc57b0655 0x49237bc4d509a2 0x1092092c00300de 0x1184335426784ce))) (q (q (w 0x1096167858d078e 0x4ba230c8810cad 0x17a42de808b0766 0x15b416785cd134e) (w 0xf044ed87db0b32 0xe44230833f069a 0x190c3268829071a 0x195c24084b709a6)) (q (w 0x7042a9408b8c96 0x12ac4d384190982 0x153c222848109a6 0x177c33585bd0886) (w 0x190c31c864d0bd2 0x70624088dd09a6 0xd1c1a682cf0b9a 0x22c325865709a6))))) (q (q (q (q (w 0xb3c2128252871b 0x134c325808b071a 0x12b2045c6570902 0x134c323848109a6) (w 0x105c25542538cae 0xc0c4a0438d89a6 0xb3c2e6838d0382 0x12dc2698253066e)) (q (w 0x70604586570902 0xf4c129c3371101 0x195c0e0808b06fa 0x7062bb83768117) (w 0xdde1ea89fb07a5 0x2a7a1c6c2f50d05 0x138c4458599090e 0x199220cc27104de))) (q (q (w 0x12744e344258326 0x118624e8316888b 0x29e2243c1611361 0x229c494454f8142) (w 0x21fc42e45538142 0x79451e456d87a6 0x190e05089f88aef 0x33c456808506f5)) (q (w 0x212a323c78b0b0a 0x1ea41a7464b84d2 0x58444b434f935e 0x195e34583d68c9b) (w 0xa7e17b80a9053d 0x167a04fc09f0691 0xe2c33542f78f4a 0x18dc3dd84c48cd7)))) (q (q (q (w 0xcdc3b5847f0902 0x18d4319862d06ae 0x1a0e24e862f06b2 0x20641ac849d0eb9) (w 0xd4e31683530d06 0x18dc26683370ee5 0x12041ac863506a6 0xd6431a83530c6e)) (q (w 0x68c40181f086a7 0x65c30d813903a6 0x36430e85130a66 0x18dc3178635099a) (w 0xdf423683d083a7 0x219c240843d0bc2 0x18dc266835307be 0x51c1348aa68d07))) (q (q (w 0x17c402d83a70546 0xf4431182bb05d2 0x15941a9862d04f2 0x51c3c442798996) (w 0xdf425d843d086e 0xb3c29185dd04f2 0x18dc26683df0a26 0x186c250861d0c6a)) (q (w 0x18dc24086350d06 0x74e31781d30c6a 0x12f410382f70c29 0xf4c1a9862d06fa) (w 0x13341a982cf0bba 0x74c30f86350c6e 0x126431a86370902 0x2a3446141d3893a)))))) (q (q (q (q (q (w 0x18b41f381d284f3 0x127431741d386a6 0x16c42698469081a 0xd4c1eb82bb059e) (w 0x18d40e9863309a6 0xe043ed41d38932 0x53c0d2435386fe 0x18ca1e8c1ad034b)) (q (w 0x135426b86350d3e 0x12f60e68a588977 0xf0c1a384c10d25 0x120444084ab078a) (w 0xb3c2ee85cd0b1a 0x12ec31b44ab89a2 0x7944d944bb89a2 0xa413544c18336))) (q (q (w 0x3a40c2861908ce 0x51c06e843d0746 0x20541b684c5121e 0x186c4a786331242) (w 0x67c2608aa1097a 0x296c3c98a3b0336 0xa631484bb0c5a 0x1662fd80590d51)) (q (w 0x3a60cb891b0cf9 0x2562135c1971235 0x3a606c80e902b2 0x12ee35c84d70d5d) (w 0x1c7a25ec0d9151d 0xa52260c6110216 0xa560e387df01b2 0x1f7c14a857703f5)))) (q (q (q (w 0x1c3c26b8704852b 0x36452981e88aef 0x36414a84a28be3 0x18cc05286b88c2b) (w 0x7a417d86f48c33 0x186e14a80e901b2 0x134c1be8a830d59 0x73435c80c5098a)) (q (w 0x1040f4819f102a 0x186c06c82950d76 0x189c1a287108c37 0xcb6196832f05ea) (w 0x102c1e484af0e3d 0x4c4204875f0b1a 0x1f0c11085090a0a 0xc4636083110b2e))) (q (q (w 0x99c13089bf00f1 0x273203cc0c50812 0x8e41d14267900e 0x4c403c8403023a) (w 0x271c18880dd04ce 0x1f7c020896b0fde 0x17c40a3861b0c2a 0x235421880c505f6)) (q (w 0x248440a804501d2 0x734262837d06da 0x1e614a80d903d2 0x10243fa82370481) (w 0x1f7c4cd81410f76 0x235421885f10c2a 0xdb44908815008a 0x24040e684c50742))))) (q (q (q (q (w 0x3a406c81e905f6 0x12f43ce8079052a 0x294426b87b4808b 0x1a64e680690d3e) (w 0x1e607f80d50e19 0xb7419082ff1255 0x19402b86eb0c1a 0x135c37b40e98e52)) (q (w 0x194c4e5834e8283 0x1ca41eb81e105d2 0xda43cf86eb00ca 0x10211cc1410e36) (w 0x81c24c8515014a 0xd842e486530196 0x125c31887350272 0x29040d682390e1a))) (q (q (w 0x1ca406c86b7094a 0x8e639e81410e36 0x9061f38a43123d 0x90402080a50719) (w 0x1c6c39483e7066e 0x1c3406c86b70282 0xf9c3dd886084cf 0x29bc1338631118e)) (q (w 0x1b3411c882d099a 0x50438d872902fe 0x90402242398e7a 0x1cf40a0871b0e52) (w 0x1cfc0ce893885f7 0x8e417d8741099a 0xd2c47542398e7a 0x1eda188c0d905f7)))) (q (q (q (w 0x51c18886cd01b2 0x133c3a0845f1256 0x142427581d50472 0x1adc07480a100f2) (w 0x1d0418886cd01b2 0x8e422f892b099e 0x18c40a381410e36 0x8e422f892b03ce)) (q (w 0x1b142688a6e80f3 0x1e40a7817f00d2 0x27fc080864080d3 0x2a4a074c37d0742) (w 0x187c02d80a50b76 0xaec17483630bfa 0x1afc1f383d51226 0x364120804105fe))) (q (q (w 0x3a211cc6c90d86 0x187c0cf85fd00b6 0x1afc11c839d1122 0x20b446782ff07ce) (w 0x1b2406c89c102fe 0x102074c079029e 0x17f424c805b0bde 0xdf41cc86c305c6)) (q (w 0x26211cc2bb0d92 0x2943618a930ac6 0xda402d80410c3e 0xf4c2fe833706b2) (w 0x1afc15d82390ada 0x1b2407483650642 0x1e40a780d91382 0x3a60a380d91356))))))) (q (q (q (q (q (q (w 0x26aa11cc12d113d 0x1bc2188c14701b2 0x1264020434f9276 0xe3654484f286c7) (w 0x13cc276812912c5 0x184c267860e8747 0x1af426786b88807 0xcdc3cf440b81b2)) (q (w 0x15ec40d80990d7e 0x75c29785310efa 0x12f609c814f014a 0x1b0c25e81e70c3d) (w 0xd8c0a786cb13e2 0x133c36784971536 0xc444e08a6f13e2 0x1e40a780d901d2))) (q (q (w 0x270c268868680f3 0xc4634f81e501d3 0x248433e44bd833a 0x12f60ce84bd0fda) (w 0x12f44bb82fb0fdd 0x51c06c807900d2 0x1ae426986ba80d3 0x134439d407981b2)) (q (w 0x133431a42fb8e32 0x134430244bd8c6e 0x12643f645158c26 0x5060a0871a8a5f) (w 0x36435784d10d79 0x1264193804089a3 0x3641ed847d07fe 0x7642ce851b103e)))) (q (q (q (w 0x4e43c4851d09d6 0xfc61f88a28864f 0x3640e3867d0375 0x205c3c44563833a) (w 0x25f444f84970e4a 0x68c03480d9038e 0x133435d45bb833a 0x158c2dd45ef8d7a)) (q (w 0x16ee26786368ac7 0x104302c0a103a5 0x147427588c103aa 0x100c06c8057030a) (w 0x102c0d184ed0336 0x13cc4bb806903ce 0x7940dd46158ac6 0x40c3ca461b81b2))) (q (q (w 0x221c4fe8a990f1a 0x6e40e38091011e 0x1a406c861b119e 0x5ec3ce408f8ac6) (w 0x72424c80d903d2 0x158c0478045122e 0x2446a408f8c2a 0x245c1a588eb0e92)) (q (w 0xd2c0dd417b81b2 0x36404787ef02f6 0x23e30a856302fe 0x17ba0bdc0570805) (w 0x135436841b981b2 0x14bc02041bb8d8a 0x13c450b81f689ab 0x1352297c5230a66))))) (q (q (q (q (w 0x134406c8a25128a 0x1484277851500ae 0x67c0ce878901d2 0x125c17d84d100d2) (w 0x133439c40e98fda 0x125c39242fb8e76 0x135616d82b489a3 0x125c0ce81e50e49)) (q (w 0x4e40f2897c8a2b 0x19c22b1c0d90a2a 0x21ac0f280e71332 0x10bc1ff82690442) (w 0x167428d884707b6 0x24e428a81830a3a 0x1a4074819d0ac6 0x1d04266873e8307))) (q (q (w 0x5fc0ce81f08a2b 0x116c1ea451d811e 0x274a22dc2db04ca 0x211c22d834f0556) (w 0x3a417d87890a36 0x60c28a81b900d2 0x274c26488f488b7 0x3fa264c37d0b3e)) (q (w 0x274c0dc80d50162 0x13bc264891f0082 0x61428d85210fc6 0x8e403480d900b6) (w 0x14540cf89d5033a 0x248c0c1851d13e2 0x21ba264c0e908b6 0xf5410f881303c6)))) (q (q (q (w 0x13241a782db117e 0x8e444f845b1246 0x3a6074819d0306 0x20740b482350945) (w 0xe743dd869f01b2 0x258435f416981d2 0x290c0208045014a 0x191431183e7066e)) (q (w 0x257c0b486a90dc2 0xe841ce837d01b2 0x1fa443e80e90fd2 0x224445a416981d2) (w 0x1a7c3e2824107ce 0x5a41ea82e505c2 0x123c262416981d2 0x11542298975043e))) (q (q (w 0x8a0c1c7c50d3e 0x60c20f823707ba 0x131a011c0d9098e 0x62428d88470d46) (w 0x1a401186690272 0x3a434f87f10282 0x281c0b4883501b2 0x3a434f88b300ae)) (q (w 0x22ca011c19f02d2 0x6b45198057033e 0x173a0c1c0d90fe2 0x14ec17a81898b0a) (w 0x127402042379176 0xdf44f182370473 0x36434f87f1035a 0x92c14289b6846f)))))) (q (q (q (q (q (w 0x10bc23c847d07ca 0x170c51f83ff0856 0x2c405685a10b56 0x4e41ed81830a5e) (w 0x1fc40d682370cd2 0x7c20c1c0d90d3e 0x60c0dd823793d2 0x504047806902fe)) (q (w 0x5a4074869f0046 0x5a611084088047 0x211c216826f13c5 0x8c03481850a36) (w 0x60e074869f0282 0xdf41ba82f50471 0x278c13780d9098e 0x6ea120c1410d3e))) (q (q (w 0x130c23f81f109b6 0x5fc120866907b6 0x3643f88141011e 0x1a40c2851b0fc6) (w 0x1940c1843d033a 0x60e074869f0046 0x90607482670c61 0x1ab43138a5f0c85)) (q (w 0x13bc4af82410a2e 0x61428d8521108e 0xa6c03480d9114a 0x10f41f781830046) (w 0x67c1f080e908a6 0x9bc02d85a68483 0x90436686c30bfa 0x10f422a819f03e2)))) (q (q (q (w 0x3a4047806902fe 0xdb424a40238046 0x60c34f85ad0986 0x7ea011c02301d2) (w 0x135c36240e99232 0x133c38741838d9e 0x186405285ba8483 0x270a133c40b01b2)) (q (w 0x221a142c55b09ae 0x6b419342e1839a 0xc9e25981a085cb 0x13421b6c17f0046) (w 0x66c0f2866505ca 0x1a40bf80e906da 0x4342a7408f811e 0x217432987f50c1a))) (q (q (w 0x1a41ce83a10f76 0x5040f386310e52 0x41c53c40e9811e 0xb942b6860c85cb) (w 0x79c31880e90142 0x1a404787290282 0xc842db856c811f 0x3a40bf832681d3)) (q (w 0x36435980230976 0x4ac443408f811e 0x7340ee40e9825a 0x23c48b87ef05c2) (w 0x66c276408f8046 0x142c058838c8283 0x504201817b0206 0x8c047840b00d2))))) (q (q (q (q (w 0x736083854e82f7 0x1a40e681e70c65 0x8c047840b09e6 0x7742a2840283bb) (w 0x27cc4bb84f30e5a 0x5ee047802302f6 0x100c0e681e70c6d 0x1a40bd84cf0282)) (q (w 0x8c047840b09e6 0x1b3c26786d28047 0x23e120871280d3 0x7dc13481470279) (w 0x14dc06a81ad150a 0x754298852b0b0a 0x102c01181ad09da 0x13b2047c08f04ce))) (q (q (w 0x1a401183a302ba 0x36424c8041011e 0x21743d383d280d3 0xd941458451089e) (w 0x125c418817f0642 0x592047c0690046 0x4b409583ef0cfa 0x1a424b8831011e)) (q (w 0x18f2034c02302fe 0x79422688d10016 0x20c43cf886d118a 0x12d42fc408f892e) (w 0xb6c4c5408f811e 0x8c034808f10fa 0x20ec1be858080d3 0x67c0e689d4811f)))) (q (q (q (w 0x51c09ec1b909e6 0x284083828e8283 0x12f4279819f13aa 0x18ca0bdc0690372) (w 0x206442741cd89a6 0xb442d687bb1062 0x1143198a730892 0x5fc31a81d309a6)) (q (w 0x8c096812900d2 0x107c1d282a883bb 0xfc440c89110f06 0x67c2d683a10f76) (w 0x5fc22482d112ba 0x8c096812900d2 0x233a133c17b0483 0x10402280a512c2))) (q (q (w 0x1e343fa8985066e 0xe843dd89311312 0x3641be839d0732 0x1e40ee812d0252) (w 0x5fc1338a5300d2 0x216c18c428f82f6 0xf4c43f8871098a 0x294c0968069051e)) (q (w 0x5ee0bd817f04ce 0x68c0d681fb13e1 0x41c258814704cf 0x275425e81b9027a) (w 0xf5209ec19f00d2 0xa3e22f805b0fce 0xa3c1a787e70cad 0x275409e805100b6)))))))) (q (q (q (q (q (q (q (w 0x117c0968069033e 0x9641b5413d899a 0x102424e846d07ae 0x99e13381b884b3) (w 0x294133827b13a5 0xf5c4c283370082 0x99e0dc812d01b2 0x99a09ec2410279)) (q (w 0x4c412c83d908da 0x6e409c82fb097a 0x112c034824102f6 0x962133c46b0046) (w 0x4c4133843108d6 0x6e409c82fb0046 0x966120806902f6 0x107c24e846f06d5))) (q (q (w 0x1a40dc813905f6 0x138c04481f284cf 0x5240a684b90246 0x207c0c2847d08f2) (w 0x15a42b0852309e2 0x9a40a084388113 0x8c1ec80890546 0x5940dc89f1035a)) (q (w 0x4cc25e8113037e 0x1cbc36e8747026e 0xaec0bf81290372 0x11c416d8973069e) (w 0x67c0bd824104ce 0x4f4034802304b2 0x10dc13487868113 0x2a1c4e94123886a)))) (q (q (q (w 0x20543f189a1018a 0x614027851b0636 0x1d1c094814702c6 0x6e409c80231042) (w 0x25cc04489ab00d2 0x239c23882db1032 0x4f412c819f04ce 0x8c03480d90482)) (q (w 0x112027c17b025a 0xb6452b4089893a 0xf344b08587068a 0xe8405282f50f1a) (w 0x1314020893106fa 0x4a406c82e1093a 0x287404488cf03ba 0x13cc0bd80790272))) (q (q (w 0x221a027c069009e 0x8c034804f11d2 0x1ccc33e8a72827b 0x6740a0c02302fe) (w 0x265a09ec04f027a 0x1a409e84f3009e 0x1a60e68634809f 0x68209ec0b10081)) (q (w 0x3a4482817f11d2 0x3a601184f3009e 0x5020bdc1e3113d 0x3a40ce817b03c6) (w 0x13e02781e7009e 0xc42074c1e50509 0x17020a0c19d009e 0x15dc17a88010312))))) (q (q (q (q (w 0x114423f84c706fa 0x10401184bb1266 0x1264022818301b2 0x5ee0a0804f12ee) (w 0x141c05882f5011d 0x5ec074408f928e 0x1e6a0a0c04f0282 0x87c14687990802)) (q (w 0x131c3ef895d063a 0x5043f687ef0892 0x20320bdc023009e 0x170c2df85230aca) (w 0x20d4032884f0576 0xc740bd841f0922 0x8c4ae8449098e 0x13c0a087ef0fda))) (q (q (w 0x6b404481ba8307 0x11fc06c87f108f2 0x1fbc01187ed12ba 0x60e0c1804f0282) (w 0x1940c183d90245 0x213c24882bb106a 0x257418e817b083e 0x8c3f68449098e)) (q (w 0x48e02781410fde 0x1f8c062837913c5 0xfc40b2851b03fa 0x25741be819d0f12) (w 0x3643f8817f098e 0x51c09186690892 0x1fbc3cd8269106e 0x8c02781410fda)))) (q (q (q (w 0x3ea011c1231062 0x65c3f7404f80a2 0x221a091c023139a 0x27340cb81931236) (w 0x23342a941418046 0x1e4504878d035a 0x64c44381e300d2 0x27340cb8141119e)) (q (w 0xb820b2c1230046 0x8c4e681970326 0x60e0a38aa682f7 0x6b404781f70082) (w 0x141c134853701b2 0x1e405088f90b5e 0x1a4086816506fa 0x26f40c9888703c6))) (q (q (w 0xe843c680cb032a 0x24c40a088cf098a 0x27340cb812302f6 0x13ac41540698046) (w 0x3942f989c50a12 0x1814439407983d6 0xd6404c8040811f 0x1a7c1a54123866e)) (q (w 0x50433e86648283 0x23c0ca819300f2 0x8c4e6806903ce 0x5043e08a3680f3) (w 0x1dd4332414180d2 0xb641a589b314c6 0xd6409180450afa 0x36404780790282)))))) (q (q (q (q (q (w 0x79c34f81950326 0x1e601189cd00d2 0x64c06c834b031d 0x8c4e680690d3e) (w 0xd2c142407980f2 0x1e401189cd0326 0x273203cc0690d3e 0x19c401181418326)) (q (w 0x1a434f834b00f2 0x10ec021832080f3 0x3a4399811b136a 0x2734034869f03ca) (w 0x64c03c87df0046 0x4f2021c023139a 0x8c28140698932 0x10c0c984ec80f3))) (q (q (w 0x8e03c8023139a 0xc32021c2c512c9 0x264a03cc5970046 0x3a60c981fb038e) (w 0x1dc444285dd11c9 0x4f61c58023059e 0x59601180650a8d 0x1e2a0bdc0230ecd)) (q (w 0x8c33c41858046 0x63e2cb82d68313 0x45408b81130a59 0x6e604586548343) (w 0x8c17a848111fd 0xe2422185e08377 0x9c41bd41cd8046 0x33c14f41dd81a6)))) (q (q (q (w 0x90647782a283ef 0xc940d681810dfd 0x19407342598046 0x9c6011876884cf) (w 0x12ba13dc0230791 0x8c25442858046 0xa7e0118466851f 0xf2a154c02308c5)) (q (w 0x8c1e342e18046 0xbee011846885cb 0x1fe20a8c02302a1 0x8c44c430d8046) (w 0xc66011857e8623 0x179a18dc0230bb1 0x8c16743218046 0xc9e0118772859f))) (q (q (w 0x144a1a5c0230959 0x8c2f4434f8046 0xdae01188aa86cb 0x17921b6c0230995) (w 0x8c3e7438d8046 0xf1e01188ac8747 0x8321e4c02311a5 0x8c3bc420d8046)) (q (w 0xf36011877e8797 0x1dda1ecc02311fd 0x8c40343e18046 0x100601187d287e3) (w 0xeb2201c023139d 0x8c52343ad8046 0x107e0118a0c8817 0x203a215c0230a1d))))) (q (q (q (q (w 0x8c1c9442f8046 0xe9e01183a68727 0x16ca218c0231109 0x8c16344358046) (w 0x10de0118a82858f 0x9ca192c0230649 0x8c34e42738046 0x97e011825e8873)) (q (w 0x29fa126c0230499 0x8c2bc443b8046 0x112e0118a9c8887 0x2802226c0231501) (w 0x8c3c844518046 0x1156011876488a7 0xa4a22dc02309d1 0x8c20c42938046))) (q (q (w 0x108601184208833 0x9e2231c0230c8d 0x8c0d242798046 0x8e01183d0834b) (w 0x1c821e8c4eb06c9 0x9fc0c2446794ca 0xf443d7427f8716 0x11a60d6831087a3)) (q (w 0x11ae1b683db13c1 0x1c12237c6e90dd6 0x6b438144919152 0x1b341e686ca892b) (w 0x12b6206896c8953 0x2042257c57b0309 0x28fc35244b380a2 0xc3225ac6cd0d96)))) (q (q (q (w 0x25e435f44b986fa 0x113225dc6cf0d8a 0x1a0443d44bd835a 0x132e43283348993) (w 0x10da266c10f0619 0x41418644cf8196 0x180435e8a430d5e 0xcdc1be86b30d76)) (q (w 0x1aba268c6a50c7e 0xd7c1ac861d099a 0xcdc1be84d1099b 0xdf426644d18c7e) (w 0x12e2266c63f066e 0x1acc52186af066e 0x187449a85fa8973 0x1abc25c810f0222))) (q (q (w 0x43e35984b71486 0x43c088c8810d79 0x18fc19b84cd0d76 0x11ac24e86b4821f) (w 0x225c32681470d6e 0x13142638843087a 0x1aec08783370222 0xcdc470830c8223)) (q (w 0xd7c36084b98c7e 0x44608883590d5e 0x12e631f81050971 0x436086887f0bf5) (w 0x21fc43b84390d59 0x216c1ad81d3021a 0x18fc35984b90d5e 0x18fa086c111021e))))))) (q (q (q (q (q (q (w 0x434268410f91c2 0x44612986ba821b 0xf5408883cf0d79 0x436359810d06b2) (w 0x1634470810504f5 0xcdc08686af059e 0x114352410d8c7e 0x18fc08786ad099e)) (q (w 0x17ea087c10d0082 0x8ec16b4111920a 0x1a9406589c70f72 0x15ec2c28099008a) (w 0xcdc35986ad030a 0x1abc08680410c7e 0xcdc24640cb821e 0x43402081850af6))) (q (q (w 0x1abc08288ae821f 0xb5e35e863f066e 0x43c16b8369138d 0x1aea086c10d0196) (w 0x32c35e810d1102 0x15ec24640cb866e 0x43602089c7030a 0x94c35d835906d2)) (q (w 0xcdc086410f866e 0xe841e783d4821b 0x43c35e86b3021a 0x2a4c356410d8196) (w 0x1adc02c82bb0ace 0xddc3d081850a1a 0xe84086823b120a 0x32c359810f0d7a)))) (q (q (q (w 0x43625780988197 0x1a6a087c0331509 0xe84347423b8336 0x94e30e81090d5e) (w 0x41408181110d5d 0x1aba088c2530d66 0x18fc1d082d78216 0x8ec2fd41118222)) (q (w 0x4461298111079f 0x94e11d868f0c39 0x1abc45888590989 0x8ec30e82530212) (w 0x249a129c1110d66 0x1abc1e988910182 0x1acc083810b0c3a 0x30612985fb0222))) (q (q (w 0x17ec06081030c7d 0x40c1e740c184a6 0x44631f81010c3a 0x1abc129c0cb07a5) (w 0xf3e11d85fb0216 0x6ec0e683430b11 0x12742ba88810082 0x16c273855f0d6a)) (q (w 0x1a6c35d81930d12 0x1ac435c86ad03ce 0x17ec06086bd0d4e 0x10e635482bb0476) (w 0x10e621c819d0d35 0xbb2246c79f05ad 0x123414880c1042a 0x21242fd86b30e9a))))) (q (q (q (q (w 0x8ec08886b30872 0xe7c4af4291879e 0x1acc1e7829105ae 0x8ee11d85fb0222) (w 0x167c17381070bf5 0x44435983d307ae 0x446065823b0c3a 0x187408881090d5d)) (q (w 0x32c4f641118476 0x260c1e9423b8d66 0xe7c16a89848523 0xd8a148c2910b3e) (w 0x17ec1cd88790366 0x1ae4065823b07a6 0xb5e42f83d28367 0xb9e16785cd1421))) (q (q (w 0x6cc35d85750d72 0x1ad435c86950ace 0x6ce06587c10d7a 0x1acc0d982f707a5) (w 0x78422241b38196 0x1acc11d85fb14ea 0x13bc35481b30222 0x70c22b42ed830a)) (q (w 0x1664097847708fa 0x34c00e83730b1e 0x114c54982a30102 0x16453a88c910ea) (w 0x444353865f0bf6 0x6142b384ef0d52 0x17ec16283650b7a 0xbb435c823b0d52)))) (q (q (q (w 0x760d983f30d5a 0x7416a859f04a5 0x32c1eb401d8d66 0x2ac411401d803a) (w 0x131c22788908157 0xe841e98a0903d2 0x273402d84008367 0x7a602b840080b7)) (q (w 0xc7a11dc13907e1 0x114c35642538056 0x78c00642ed8d4a 0xe6e0f1800a85ef) (w 0x3e3d6810b001d 0x10ea1cfc33f1285 0x28ec4e6825984b2 0xe8438286c501aa))) (q (q (w 0x19241d48640879f 0x187c4b086268753 0x1fd419b83a90202 0x364060808f0be6) (w 0x1eec02280770d82 0x193a1d4c6c106fa 0x261221cc62d0202 0xe7421c83a905c6)) (q (w 0xb8e2f986c10732 0x14cc0eb849d107d 0x2840848399869e 0x36451d89cd0182) (w 0x18c21cec2e30742 0x22ec19282690306 0x187c0d680d5117a 0x13c42d885850052)))))) (q (q (q (q (q (w 0xd3c16781850a46 0x3041be839d0c4e 0xe8406c8a3b139a 0x354218418385c6) (w 0x424313861f05ea 0x1dc02289c7079e 0xb8c06c80c10306 0x6b436140c186fa)) (q (w 0x27220c1c311021a 0xb8e24280c1118e 0x2a5c3dd81030c11 0x2412171c48505c6) (w 0xb8c060839d8fbe 0xbd40e080988183 0x192408287048383 0xea625b893485c7))) (q (q (w 0x27942708133030d 0x209c23c413381ea 0x4cc2cc81c50f5e 0xc940a4814d09c6) (w 0x29c078844d083e 0x14cc2de8469015a 0x6b41a783650a46 0x4ce0ca89cc81e3)) (q (w 0x52635d85750695 0x1aba0a6c4810719 0xcdc08641879456 0xe36350871e8697) (w 0x6120a6c2f50299 0xb1412043cf9516 0x7f4364424190ea 0x10dc0d181ad018a)))) (q (q (q (w 0x364359837d0622 0x18b405283d30e12 0x1acc24c804103ce 0x32421b42c58936) (w 0x10e608687088863 0xcdc1b4862d014a 0x126c02086b3058a 0x7b436442c58932)) (q (w 0xbd421b845b104a 0x177c1b285bd0e12 0x1a1c16287310b16 0x7b61be812d0256) (w 0x113e1628a110e61 0x1824373819700b5 0x1cb442b82e91292 0x162c1b2875f089e))) (q (q (w 0x128424e86b30e4a 0xfbc10c81ed0df2 0x16e096812b058a 0x1c2417a89551195) (w 0x16e1b287c700b6 0x1be424e8a110e49 0x162c1b2875f00b6 0xb14398812b025a)) (q (w 0x16c06c86b280b7 0x1c244ef8a9280b7 0xdb42b2898b0e52 0xba44a482bb0dce) (w 0x4b402d872d08e2 0x1f7c1f783ed0256 0x7b621f846a80b7 0x291413488890e11))))) (q (q (q (q (w 0x1a1c02d871707d6 0xb16095812d0fbe 0x16c38b83b10e11 0x4ac1f5c7df0d0e) (w 0x22dc37343ed825a 0xf6c44782690582 0x86439682c50e52 0x1c94343805b0e2e)) (q (w 0x1f7c1b588470cda 0x21f415d812b025a 0x125c24c83ed0576 0x1f7c2c582e68433) (w 0x1cb4398812d0256 0x4ac39282bb10fa 0x1c22162c219025a 0xb1424e89d70b96))) (q (q (w 0x1f7c343805b0e2e 0xfac10c812d0256 0xc9a10cc12d0256 0x16c24e858b13ae) (w 0x1cc4096812b0fbe 0x4b45088a68858b 0x18b416287251082 0x1cc41b2875f0f2e)) (q (w 0x1f7c2c5805b0e2e 0x86610c812b025a 0xd0421c42c583ce 0x1acc162862d014a) (w 0x86424c849b0cda 0x16c38b812b025a 0x16c4af85f280b7 0x4b602b81888257)))) (q (q (q (w 0x187a10cc5270e8d 0x42c09642c58212 0xf1a096c60b0e32 0xc4c3df42e79372) (w 0xfae02d837707ae 0xb2c42a85910f95 0x16c0cd839a87db 0x16c4c381f887df)) (q (w 0x16c0ad839a83f3 0xc06c849d0b6a 0xec535406f80de 0x1b1201dc2b9007e) (w 0x4e40ec81ad149a 0x13bc096878f0222 0xfe1b284eb030a 0x4b635683930d49))) (q (q (w 0x2e405b83330075 0xfa01dc0d90006 0xa4404e81ff07de 0x1bc4e68049008e) (w 0x2e424e803b016e 0xee02d80d90006 0xe6a01fc8a50875 0x36400180b70096)) (q (w 0xc05b80bf00b6 0xfc4e6404781b2 0x31404e843a807f 0x64c1cd4047808e) (w 0x2294023404980b6 0x2dc01d8049139a 0x27aa01dc0d90006 0xfbc01d404780b6))))))))) (q (q (q (q (q (q (q (q (w 0xe06c8003016e 0x1ec201dc05b043d 0x16c3dd404980b6 0x1be02d83548097) (w 0x1efa05bc05b1089 0x16c42d40b980b6 0x56e02d8818817f 0x224210fc05b10b9)) (q (w 0x16c006433380b6 0x2e02d800a801b 0x247a003c05b000d 0x16c3dc435580b6) (w 0x10e602d88da87df 0x174a227c05b105d 0x16c08d445780b6 0x116e02d8a0a8237))) (q (q (w 0x26d2238c05b13dd 0x16c4cf448d80b6 0x12e602d8a7c895f 0xf9a262c05b0b3d) (w 0x16c0f043e780b6 0x80602d820083c3 0xb4a266c05b1309 0x16c4c342d380b6)) (q (w 0x134602d8908899f 0x1512159c05b0565 0x16c32b44d380b6 0x136e02d8a0289af) (w 0x1faa1bbc05b06ed 0x16c1b044e980b6 0x13b602d85c886c3 0x27b2279c05b12bd)))) (q (q (q (w 0x16c148450b80b6 0xb5e02d82d68523 0x6ca055c05b0155 0x16c28f41b380b6) (w 0x144e02d8a1a8a1f 0xe6a17bc05b05ed 0x2940eb405b80b6 0x14560c989c28737)) (q (w 0x9ac3b7451783ca 0x1d52135c0d90d5e 0x104508851b893a 0x1c8443184811102) (w 0xd94228875f04d6 0x36438e81e30c52 0x65c28a85170e3e 0x11462408a1084d7))) (q (q (w 0xa1c05d8aa50179 0x145e24e86d48a2b 0x82c28ec0b1079d 0xdb228bc517041e) (w 0x4e41ff851f8efa 0x84410581970d1a 0x76a290c5170db2 0x11f436e81d10932)) (q (w 0x16742de88b907fe 0x84410583650f8e 0x1b6429086db041e 0x127c35341db8a2e) (w 0x1284353451783b6 0x129c3a544a183b6 0xd942bd859d0652 0x126c36e818507b2))))) (q (q (q (q (w 0x145c36c84a10daa 0x1a9c10782110416 0x34c07d41db83b6 0x884177420b80be) (w 0xcaa107c3f908fa 0x12043714211860e 0x2fe43f80be85df 0x41c39080470c25)) (q (w 0x23ea101c2030212 0xcf401780cf0036 0x4340c483c7079e 0x752194c1db05ea) (w 0x10a40b88155015a 0xf6c239837304be 0xd94275836b108e 0xf660ed80cf01a6))) (q (q (w 0x104c1fc8249051d 0xb4647882d0851f 0x9c20b1c163106d 0x27941a943418682) (w 0xc3427782bf0416 0xfe60ed81850796 0xf041a9824904f1 0x1f3407c43c183b6)) (q (w 0x133c4d5449b83aa 0xf6c39e44a181b2 0xddc1b384c4894f 0x288421d436785ae) (w 0x148611085da8a2f 0x15ac10580530599 0xdfc1a9854b13ca 0x76c0a542cd83b6)))) (q (q (q (w 0xd0e0ed83428297 0x226fc1db09bd 0x76c271400183b6 0x13960ed84e489c7) (w 0x1f6a109c1db0425 0x76c2a8452783b6 0x13660ed84d88a57 0x163a26ec1db09b9)) (q (w 0x76c2c1452d83b6 0x5560ed81548a5f 0x279229bc1db13b9 0x76c1c7453b83b6) (w 0x36e0ed80da871f 0x1f21a4c1db0691 0x76c1fb407d83b6 0x9360ed824c87ef))) (q (q (w 0x10622a2c1db12b5 0x76c011441983b6 0xd4e0ed83528047 0x12aa04fc1db013d) (w 0x76c0d244ab83b6 0x3c60ed80f0834b 0xa0edc1db0a29 0x13b41b040038012)) (q (w 0x13b624c8a9086c3 0x1192126c1050499 0x7ac21a446588be 0x183425e85fc886b) (w 0x13bc07d896710ee 0x149a28ac9cd030a 0x5440d7854789b2 0x5c40aa415183aa)))))) (q (q (q (q (q (w 0x55613789990852 0x14e20b8c51f12d9 0xc9c188818508e6 0xa1c1834327814a) (w 0xc34017801b048e 0x42422385970682 0xcac27782cf0b1a 0xcae0c2857b014a)) (q (w 0xa2a1a0c3930e21 0x1f2145c2db08da 0x9c412880130702 0x1e8c05e80bb04f6) (w 0x126c017853109fe 0x28408484b103aa 0x4c06981da80fb 0x3e4223827b04e2))) (q (q (w 0x13fc27787a3017a 0xc62009c0a10212 0x84c069838108e6 0x25427c84fb09b2) (w 0x95400a807f061e 0x70c08480bd0176 0xe041278150802b 0x9ec13880d30032)) (q (w 0x14142ca80f9088e 0x75c00a84fd0a02 0x17542988797050a 0x424050807d0026) (w 0x1364270401386a2 0x1e4c0ce8840802b 0x42c307407d877e 0x2641e1843680ff)))) (q (q (q (w 0x222a04ac0f501e6 0x7dc190833d0672 0x13bc113820d05ea 0x2ee0c285850af6) (w 0x2f611382a70309 0x3d60d680a10935 0xcc179834d0a8d 0x249413d82e10502)) (q (w 0x16143d180fb117a 0xed20a8c38509de 0x3ec16680fb00c6 0x13641a941db878e) (w 0xa84151801b0492 0x83610580cf06e2 0x84e29383470619 0x14ec1fc83470a4d))) (q (q (w 0x93e0c284ef0416 0xaf415f82c103b5 0x76e0c2858509de 0x9460ca81931081) (w 0x95606c80f10221 0x12644d980d91005 0x95409942718212 0xefc3c986170c56)) (q (w 0xa431b427b8212 0xd3c25585b10a46 0xb140cf8633059e 0x18d413881bf04f6) (w 0x42430b87930932 0x74c3144029877e 0x115c3d9826483a7 0xd541ab83590566))))) (q (q (q (q (w 0x182a132c2db0f3e 0xaec24e827189ce 0x72c3088927099a 0x65c531860f03ca) (w 0xa40e98193020e 0xa413581950be6 0x28406c83988397 0x4444e6804703a6)) (q (w 0x9ee0e5802901b2 0x404025808b0405 0x9ec01481d30d82 0x80e1ab87f48117) (w 0x22a05fc0bf07a5 0x1b0410180bf0932 0x67c310408b84f6 0x17c2045c27b0116))) (q (q (w 0x131425787a50932 0x72c04587930be6 0x9ee26e85548407 0x105c09b8233006e) (w 0x21c15282a31286 0x17fc30781d503ae 0x41c050843b0bea 0x14cc0c28567085e)) (q (w 0x237c4528323069e 0xd5419b83590576 0xa4410183d307aa 0x273404585f30f26) (w 0x44401481d30396 0x29b42a1402981b2 0xc0eb8075023a 0x14cc19a809d016a)))) (q (q (q (w 0x98c47b834f05d6 0x784262849d04ae 0xd6c1e983d70522 0x21e0dc865880eb) (w 0x802045c3b31395 0xaec3fe808b144e 0x20c41eb83d30182 0x180c30985350bfa)) (q (w 0x21c081860f0c22 0xf4c0608499093a 0x444014807506b6 0x2dc2b8408b81b2) (w 0x67402d84d10486 0x994463886d093a 0x1d4045815b0626 0xf4c1eb80d90222))) (q (q (w 0x10ea02dc02906b6 0x102a045c25914aa 0x21c34c84810c02 0xd3c27882cf0b9a) (w 0x4cc0c28585112a 0x66c10040b593ce 0xf7c3fe88c5016a 0xdf4436849d0932)) (q (w 0xf5c17489e707a6 0xf4c06080b586b6 0x11c4014835b00b6 0x273202dc02900b6) (w 0x4e41e840c184aa 0x65447589cd0cca 0x78c0cd8725091a 0xa406c8111093a))))))) (q (q (q (q (q (q (w 0x4de0f18028823b 0x3a0adc10b0c19 0x121401480b30006 0x1342001c05b023a) (w 0x25ec05b40b382f2 0x24c006804d0a26 0x3bc01e80b3001e 0x474242802901da)) (q (w 0xbda01ec13700b6 0x3ac276830102fa 0x85412e84cb066a 0xa4015821706ba) (w 0x4dc02d811d090a 0x270a015c003007a 0x1b12026c19d00fa 0x270c51881930182))) (q (q (w 0xa6407586730e2a 0x121401e80c300de 0x4dc01480030056 0xb92037c05b023a) (w 0xb3c4a1858d0ef6 0x1bc03f837d093a 0x79c19b84c1009a 0xa4001802b0186)) (q (w 0xf409b805b023a 0x3ac25080e28007 0x47424284d102f2 0xe014800300b6) (w 0x1e003800b001d 0x16c08e81370099 0x1c840858612801f 0x139c1d987348057)))) (q (q (q (w 0x133c44089b1078a 0x3c03f849d07be 0xa425b84990982 0x26c201ec05b023a) (w 0xf41ef81cf099e 0x12dc09b8097000e 0x16c08e8485001e 0x1ef2003c0290006)) (q (w 0x36433e81f9011a 0x19cc078400f812e 0xac00786c50e2a 0x121409b8003000e) (w 0x47406c81110052 0x16c09b867500b6 0x17d407885fc807b 0x364088810b0c0e))) (q (q (w 0xf412889cd001e 0x1c0158485026e 0xa4001805b023a 0x1e03689cc8007) (w 0x132a007c1991399 0xcfc21740298486 0x78c0cd85928057 0x294086870c807b)) (q (w 0x1d4403b80d90d6e 0xf431883bf0006 0x6742c9403d82b6 0x12040f1805b92d2) (w 0xb3c2e6873f0e82 0x164c23f822480df 0xb3c2e681e300b6 0x16e24c849d00de))))) (q (q (q (q (w 0xeb419f81e70e7d 0x2c401e80451472 0x1bf438680d90d6e 0x3543f0406f80b6) (w 0x1c3403786cd035a 0x1adc02d86fd007a 0x1524118405b81b2 0xcac18d406f8a4e)) (q (w 0x18c435b87270cf6 0x12643a880d90dfa 0x1c3203ec3bf00b6 0x1adc393867b0026) (w 0x18c403e873f01b2 0xe14186401380b6 0x1cfc1a8803d0e1a 0x16c318801300fa))) (q (q (w 0xf606783c68027 0x16e00c801b0799 0xd601a803704bd 0xd0203ec1591399) (w 0x2732046c3450146 0x218c38940938b4a 0x25e2be85d70132 0x743568a15078d)) (q (w 0x2962e586368147 0x6c01782870421 0x624186857b048e 0x1c140c28443078e) (w 0x43433787070842 0x2de00d85448167 0x91c471854906a5 0xc341e5857b036e)))) (q (q (q (w 0x1d8438240c1830a 0x2a142f180fa8187 0x6142c284ef0806 0x3ae53a85fc81c7) (w 0xfdc05480af09c9 0x30606083290806 0x19dc3858a670651 0x3be14482f081db)) (q (w 0x18fa078c2c90795 0x47600e86ad1072 0x18e44dc84191509 0x23f42bd84ef03ee) (w 0x4de0c2858505ea 0x28b4060810f08a5 0x6142c286af0d4a 0xbd41b5881f1492))) (q (q (w 0x165c19480c28183 0xf8c52480c10162 0x6141b584ef103e 0x1c32060c04105ea) (w 0x934356410f8046 0x1ac432f86a50c7e 0xebc12741598d5e 0xb1c36386d10d4a)) (q (w 0x56e36281850f46 0xee20bcc2af1039 0x8a40db417d893a 0x4bc2cc834309c6) (w 0x6ec0e681f703ba 0x15ec2c2848104e6 0xd3c0c286d305b2 0x1b442fe861f073a)))))) (q (q (q (q (q (w 0xbd436386630d7e 0x6c19d806e8333 0xf3c08680ff0492 0xa0c1a782d9070e) (w 0xbd40c2858506f6 0x2c4230401b886e 0x55c271851880df 0x3f605680fc81ff)) (q (w 0x11d4239828f003d 0x22f41bd83a306fe 0xb3c2e680330062 0xd942ce81850b0a) (w 0x13d42a68276803f 0x55e2a2806708c6 0x24b405482830bc5 0xc5a0dbc017086e))) (q (q (w 0x9a415c41b986b6 0xb0410689508377 0x73622782b68397 0x73e16987e50075) (w 0x13520e9c04b09b5 0x75616d825b0bee 0x89c05e8373065d 0x77620e870e817b)) (q (w 0x1bb433f872b03b5 0x1afa0edc7d90df6 0x18c07e41f794f6 0x118c10584d880c7) (w 0x9bc27783c10456 0x6141e5827907c2 0x1b2c35f81f70d9a 0x29ca07ec6c70cc6)))) (q (q (q (w 0x1a120bac83702ea 0x45408c867b1376 0x17f41a5850a8233 0x284c53a84690d86) (w 0xc5c0588597138a 0x7e60c284ef093a 0xf4c35e87f50095 0x24dc4c7820180b2)) (q (w 0x32c35686a50c7e 0x13bc0fc86bb003a 0x36416781850bba 0x80e023843483f3) (w 0x180a0fcc49703f1 0x18a2106c759032a 0xcdc1af89f7014a 0x84613589cc814b))) (q (q (w 0x84a10ac06f08d1 0x56c01e84d906a6 0xebc16380630416 0x1b4436286c30d7e) (w 0x125c10a86c70cc6 0xb3c0c2858d09de 0x1620adc1f901b2 0x1ab422981650266)) (q (w 0x3643528a2d0d52 0x187a0adc15b03f3 0xb5c19b83271056 0x26e41b284eb06ce) (w 0xcfc059420b94ba 0x82c18b83c70186 0xf1c52e849d062e 0xf2a037c06f02b6))))) (q (q (q (q (w 0x1ba105c1890966 0x474286406f892e 0x6142c286ad0182 0xfcc22280d9062e) (w 0x3640ad849d0536 0x88410540c180de 0x7435787d50886 0x1a9406088830c7e)) (q (w 0x127418b818509de 0x125c06c806f02b6 0x30614b86ee80df 0x1c4c24085290f2d) (w 0x56e4fb87110c4e 0x5b616d81e102d9 0xd144158533012d 0x124c32483670c4e))) (q (q (w 0x25e05881ad0e26 0x26e41d089f50365 0xfbc31380f5018a 0x3643888705012e) (w 0x25e17f809681eb 0x5f6361817d0219 0x1dc0d9c0b108d1 0x1bc105c1110006)) (q (w 0x2c40be821381b2 0xc03b80d90222 0xcdc16b417d80de 0x1b0c00d810d1372) (w 0xf8c0be82130da2 0x2c41f983650b7a 0xc03b80d90222 0x85624b89cd00de)))) (q (q (q (w 0x1dc06c81b30221 0x79c51d42178006 0x8540bec06f02fa 0x196c16e84d6844b) (w 0xd9c320406d80da 0x17f408381030c3e 0x8ae05589b8844f 0x8940368469044d)) (q (w 0x36408880b1042a 0x856037800300ee 0x8a44658283060d 0x15ec18d841b0446) (w 0xee2111c037030a 0x23641118225892e 0x1b1404581850ace 0x198c35f86cf14aa))) (q (q (w 0x44405882130d8e 0x1bc001807701b2 0x6542fe4223842a 0x88c0be89cc8463) (w 0xcec120819882fb 0x1b0c08689a9019e 0x22c0c285670af6 0x36408880b107e6)) (q (w 0x5f4037800300ee 0x1b3c35f86630d8e 0x84c368821514aa 0x78c212408b892e) (w 0x41e083861f0333 0x142c1be89b9086d 0x60c361833707a6 0x273410981070bfa)))))))) (q (q (q (q (q (q (w 0x444058817d0116 0x1bc001807701b2 0x2c408686c28117 0x89403b80d90222) (w 0x5f603780030426 0x13143698229026d 0x1e941e983e70d7e 0xf3c19b82490f3e)) (q (w 0x44405883f3021a 0x1b0c17a86c701b2 0x1dc109808b02fa 0x43a037c06f0006) (w 0x35422c81a10e0e 0xc03b80b101e6 0x1b9401186f08117 0x22c28b83870232))) (q (q (w 0x1dc0c284ef0162 0x78c332410f8006 0x279a0bec19b026f 0xe1c3754183866e) (w 0x13bc058808b021e 0x22e0018077030a 0x43e4dc83870fa1 0x1ae44e089bb0d79)) (q (w 0x1c6a109c94d0d6e 0x69439d40138026 0x285c08981390e46 0x53c10981ad097a) (w 0xd3c291836509d6 0x82427185408227 0x18402e80830352 0xe4c45d829302e6)))) (q (q (q (w 0x28b4176846b01ca 0x1ad432f81590d5a 0x85c1a784f1029e 0x285a072c06f01b2) (w 0x12f445d81599016 0x44c25b80e5035a 0xd3c275852309e2 0x53c03780d906ca)) (q (w 0x8c39d40e58026 0xe9c0d080238e46 0x2a8c0114113829e 0x44c079844d022e) (w 0x364088834f0a46 0x39607289cc8047 0x44e15c85eb0b69 0x2140e284110029))) (q (q (w 0x7cc23e8479041e 0x13c41b285bd0b3a 0x46a00ac09d069e 0x14c04f861d03c6) (w 0x5c0ca85fb043a 0xe4c201858d00a2 0x39413582cf05da 0x1ab435c865f0d62)) (q (w 0xbf2029c0d9145a 0x27e23e84790612 0x25440f782750859 0x157429b84bf07c2) (w 0x211c16785dd0b1a 0x5ce21f870706d6 0x2b40c480550419 0x10fc2dc81730a5e))))) (q (q (q (q (w 0x1db437d84590cde 0x9ac00980d501a2 0x13bc16785b101ca 0x1560378053030a) (w 0xe0c46e84811041 0x5ce385873b0e6e 0x29420a838d0619 0x71400a84e1066e)) (q (w 0x54c23c853b07d2 0x6b419283db02de 0xd942de859d083e 0x561e380a1015a) (w 0x14dc4a8889b00cd 0x19e26f84e509ee 0x4c06c81190029 0xad40ed401584d6))) (q (q (w 0x212c1d882690576 0x5cc00a87450e1e 0x165c07d831700a2 0x394135801300aa) (w 0x14c0c2858509de 0xf6c479401580de 0x131c21e85b9072e 0x226c10e837d0616)) (q (w 0x1db437d81950c06 0x16c42c680c701aa 0x1bc1b58847059e 0x64c3924055896e) (w 0x27a052c62f03c6 0x15bc245820902a2 0xfa40e2853f0b8a 0x54c23c853b0002)))) (q (q (q (w 0xc941ed816f022a 0xd942de841f035a 0x29c0c284ef0b2e 0x28405283c7015a) (w 0x5425b8055078e 0x9ac009806f00a6 0x26ca00ac21701ca 0x14e0f381e50326)) (q (w 0x264424c84cf02b5 0x36441880150326 0x19a02ac0d500de 0x251424a833d0032) (w 0x15418b8a1f0166 0x1bec22c866f0e0e 0x33406880d502fe 0x61427782cf0b1a))) (q (q (w 0x28b406c836509d6 0x283c338401981b2 0x654301889b06fa 0x163406a81930df6) (w 0x660618019059e 0x454018816f01fd 0x5c20f8325014e 0x55c16582fa8063)) (q (w 0x7e4206829b003e 0x16c418b84990d76 0x1ac435a8017059e 0x1abc35684030cbe) (w 0x61427780fb0062 0x109c0bf806f078e 0x2ec071401f81b2 0x1ae4356801f0152)))))) (q (q (q (q (q (w 0x1ad4358865f0d5e 0x13bc07d80170062 0x1bc06c8185078e 0x640bf8015084e) (w 0x35440587ae8033 0xd9427589cd01b2 0x814192401f80de 0x13bc4e6801f01f6)) (q (w 0x641b284eb030a 0x15641f83d08063 0x1392033c34d01e1 0x19c295806b08c6) (w 0x73c18184990d76 0x1ab420181b7062e 0x144030805d0cba 0xf1c07d86a90bf6))) (q (q (w 0x1614516816512ce 0x2734213818509de 0x36435c865f0d62 0x5406c80310d5e) (w 0x5606c820b0032 0x66001839f00ed 0x52018c0d91459 0x3540ac40a5832e)) (q (w 0x53c06c84bd035a 0xd3c291836509d6 0x145205dc9cd00de 0x36405d8031033e) (w 0xc600a8013014a 0x15cc04f8401025d 0x3dc517852f0b36 0x33406a81ad015a)))) (q (q (q (w 0xd3c29183650b7a 0x273440581d88177 0x30c05880ba8187 0x109c06a836509d6) (w 0x3ea05dc1ad139a 0xc9427784eb040a 0x2ec4e6818506ca 0x3640378031014a)) (q (w 0x1ab432582b48177 0x1aa42fd805105be 0x28b40b2896701f6 0x61435e84ef0b0a) (w 0x2ec4e6883102ea 0x1bc06c8031014a 0x1544e64015802a 0x5406c86af014a))) (q (q (w 0xe3a00ac21700de 0x254406d82a50492 0x1afc07e81f70976 0xb3c2c686c50d8e) (w 0x3dc36781850ace 0x1a9405380ad09ca 0x198c3668a9b006a 0x25b4125822e8063)) (q (w 0x15636686cb0952 0x11e423e83d9013d 0xc414d805503a2 0x426e856f0aaa) (w 0x198c05880ad014e 0x16f42ce86a50d96 0x1b3454d803506ca 0x1b1407e86c28003))))) (q (q (w 0x1562018c06f002a 0xdbc1bf8353069a 0x136410e889b0f96 0x14b401e85c70a8a) (w 0x16c018829b0d86 0x2a6c01a80010312 0x1b1436586630d8e 0x16f4167858d0d9a)) (w 0x1b3c03780d906ca 0xc17f002a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,72544183262012829409214491),(1,1761313),(3,113809185431598),(5,12081004683),(6,12081004691),(7,16174424110),(9,15705309290),(10,15033909307),(12,544997684231807009),(13,299612320805220889709454245910),(14,123707273224246),(15,837765192162402331),(17,76170812619913143276281878),(18,121509928083591),(19,8634008563437687357575),(20,4665501443627175622582528554221702),(21,66527433597015),(26,58830448975883),(29,14228750536),(30,50029926727699),(31,927837190413828118),(32,14362787926),(33,34155954825249060334985233),(34,16980295867),(35,123709487816849),(36,139103322177743),(37,139103322218696),(38,1085490667579375649),(39,157239759601690),(41,16711540760),(44,927841588460568591),(49,1288072927828508679),(51,544997683828957216),(52,136901411921943),(53,262473514573395310948597170186),(54,123708951093393),(55,1892538),(58,8302003193411114500151),(59,14362001441),(60,47832447057946),(61,9335169525961721282732),(62,102815948431406),(63,1080943082923106337),(67,1135043461646614556),(68,16980435131),(69,5111761502068839273082803934584865),(70,9149985928759489069081),(71,123705259122711),(73,129205166882862),(74,12618009845614806048783),(75,4888617850064106675789688847392800),(76,1540281106246066198),(77,63173790476715710720688274),(81,1013409975340630038),(85,136904298848413),(89,8265105163726486765590),(90,9298172441273742598289),(91,193140106259071069617402273802),(92,123709286916303),(94,846782120068754462747490697230),(95,123709823836305),(96,9150512885652033036366),(101,123709622239286),(107,76171182126842490523484202),(108,183),(112,102815746982031),(115,113261778665550),(116,1116995523670524024),(117,86445058939803186887917590),(118,69519949702104501967241248),(119,560804118059628196754333585902623382388742),(122,5030550145100471204886934593134624),(124,157232310468630),(125,157232310468622),(131,837765741850927121),(134,50033685356566),(135,708163969013839111172657520662),(136,12214255649),(137,69520872489714885332385934),(141,12081029262),(142,12766160308987115528246),(143,7637758287067730985106),(144,9298240006262598221958),(145,103372345069028727178616854),(146,8486434621845811880075),(147,99515601338502),(149,8301971694052447485985),(150,837769589873180694),(153,1187886),(155,102266125361210),(158,4612095878982787112986),(160,1417262),(161,126456052375686),(162,7302553858654636807934968194465862),(164,13873068536201118154806),(165,264949393471234821048244518918),(166,4612231004015917719577),(170,60149737269758787654810196241998233606),(177,9335137998015013806219),(178,43433863675930),(179,70730646913613845308473515),(180,1044962122310926407),(181,93469629595694),(182,74962293200716559061475485),(184,58830852251686),(185,76171182108763763604463702),(186,9335137998015013798062),(188,1053963822799904966),(189,43433863675926),(190,102264850227258),(193,123708950847577),(194,428),(195,76170591596771825752129568),(196,2147663886),(199,856740954015589664296890794010),(204,102266326687802),(213,139104060350645),(216,11289668611578937106450),(217,5838954551),(220,123709622001750),(221,113812742193227),(222,100067639189650),(224,3394610785512998518806),(229,3925385819705789055910756245440643864077795355),(230,1085484072321990798),(231,7933054828629254611086),(233,9335065929974676054216),(234,623996742093032377857737351310),(238,594281948618137126052137533466),(239,85767947034641),(240,132506251927705),(244,56628540203025),(246,563012083009773610),(248,1053945129088696492),(250,139104395993293),(256,68010047274604320721911823),(257,68010010381102425045205014),(264,15033172014),(267,483361),(268,9298276029016866521177),(270,1585329197751664657),(271,136904298930380),(275,8301967180556409454625),(277,1121520016166436891),(279,12027664488512367419398),(280,102266325909520),(283,9335137997462640672942),(284,15503638614),(285,56628540203050),(290,579425459516324627911827079302),(297,66801010747487710352638086),(301,9298244509316563935374),(304,136355549880529),(306,132506252402895),(307,927840490827931663),(312,8486150858780772532240),(317,1472695771055865862),(318,121509860958346),(319,4612167953620597448730),(324,1855545175393804320),(325,1085496717980999889),(327,113652235457531251960594505),(328,123709488226461),(330,16980582587),(335,202317723697232),(340,1657386792527921232),(341,13355924651156800397354),(353,1080977166776803345),(354,837753100084658209),(359,413),(360,1139543212648317134),(363,123709555335325),(364,3547423),(369,123155772031009),(370,1585320401323098192),(371,102265050628118),(375,4612231016111888146523),(376,247614305056154502556540813318),(380,1085481319381712967),(383,139104395993295),(392,3691397142),(394,1135039062928728152),(395,1753174),(397,48384350666807),(399,995412625906122888),(406,12618689922693643943958),(407,1540278906820018198),(409,123709622419609),(420,15052993577442018426905),(423,432),(432,136905372737693),(433,16711598166),(434,420),(435,123708950945945),(437,416),(438,424),(442,1558296054712647754),(443,123709823770777),(444,1558296054712582170),(445,1558295504352788506),(451,1288072927291588630),(457,50031738748950),(458,563003285104230429),(461,1396163716931960857),(462,139103321661585),(466,132506990485703),(468,139100771524753),(472,563003285842821152),(475,623994323983120669882964516914),(477,27202970889757340920266758),(478,104581381609634144050708506),(483,2147696662),(484,114860719424487787185266717),(486,58830784872486),(487,47834259308566),(494,1917155),(497,24832032869),(499,139104395993304),(501,1013428677575827609),(502,37783101309056312617992209),(503,139103322103961),(504,3154460710),(506,102816082509963),(507,15052993577442018517068),(510,1612416766616059942),(512,56628540203022),(513,436899196801646618),(515,15235342503),(529,12618689956782866890840),(533,85765866651662),(536,50583642497053),(538,927820692035207190),(539,50583642497050),(540,12081029255),(541,1745010702),(544,1000289707918863523600560095266),(545,48384350666774),(549,7600878292671192629274),(551,132505379938511),(552,1693422187489140839),(553,50031738748942),(554,7600896327964785492000),(556,138550948364315),(557,123709823328401),(558,76171182131347189663367340),(561,50032745381907),(562,911200039874400415334211051617),(563,9298276029012705771609),(564,3959873558),(565,59380809392170),(567,8634112167667311427626),(568,123705595469969),(573,13651072556336153288754),(577,16711630934),(579,9298240006267967332527),(580,1666400588180938805),(582,12081004715),(584,1117015858930720855),(595,1080992560946405475),(596,8634112156669644849190),(598,13208413754460539248678),(602,886435798775119776134115835951),(604,16174710955),(605,72543814246066556087255072),(612,4464521941234705711129),(614,123709488234700),(615,1400985),(617,136904298438801),(619,1013431426153570446),(625,1823976541990764550),(626,1841990940500246534),(628,1466539),(629,3449143),(631,3514655),(632,3547451),(633,123709018439833),(641,1974318),(645,123709554925713),(647,8892344074404871397580),(648,247614002861602096447494873094),(650,70729023456002026030497818),(653,9150593985084169961561),(654,47834259308599),(656,123708951339079),(658,3186995),(659,1747451636638908488),(665,3547447),(669,1751930493898776586),(670,13208332681418425950255),(674,193132550029904561722414415878),(691,3514703),(698,1116992771535577142),(701,3514711),(706,3514715),(715,1288077325875019802),(718,3449191),(724,3481963),(730,8486322025257252274310),(734,3449203),(741,563003285842886688),(744,4464634536726975152160),(758,8633913992245169733770),(761,85772108693537),(786,1040445325121503367),(797,623996742093032377856596476104),(813,123709823770769),(814,1058459725644046478),(816,819735405792378934),(821,563016481123295261),(824,12081004634),(840,9298212941231439978587),(843,12550750355),(848,1135043453593067613),(853,1540331134025130054),(875,594281947732747471301391278134),(879,12765984654305782218780),(889,886440030163260555902298308687),(893,131953878499355),(932,134702389682322),(935,1053956125748215946),(937,9150621011627119288416),(938,9150621011629736509529),(939,9150666047626010296409),(941,9298244509318241714379),(945,1134986279256711183),(950,126456320278555),(958,3481959),(960,238053864243226),(962,932356183070220359),(969,123155504037921),(973,1139543212648317130),(975,132506252411087),(977,3514721),(978,132506252411081),(981,1135039055613829232),(995,3449175),(996,86445796998753055089745952),(1002,9150593984536427307062),(1003,9298240005718076661856),(1006,102815881175164),(1009,3416411),(1017,126450683011155),(1019,563012083009724495),(1021,138553498763357),(1023,1040445877024571527),(1026,1053956125546889354),(1028,124807120519338),(1029,1035927975893524519),(1034,12550840474),(1038,1053956675907190982),(1040,8053899350),(1048,1884387),(1049,129207784136843),(1051,1139543212648317098),(1054,12618036867212570648598),(1055,8486511180284925698087),(1059,3416427),(1061,12765709902292852490266),(1062,932341341542989959),(1064,15828342356412694454294),(1065,1085491220020134095),(1066,1657393389933256784),(1076,233649375363086),(1078,15101264077),(1083,819750799357165583),(1088,8389599320),(1094,916151800548483178192161341490),(1095,13356005721448725102666),(1097,129207784546474),(1102,262466865186225991416331452422),(1104,12765709907790410670109),(1105,1139539913509298381),(1106,113259361722383),(1124,1288072926284955665),(1125,1540279456911474743),(1130,128654538793098),(1131,1085496717980852429),(1132,12322934001327489499150),(1134,563013732679901276),(1141,102816552485034),(1142,14020088512500718198876),(1146,12765628834750780792858),(1150,1558314196654506013),(1152,136355549880545),(1153,123708548259985),(1155,1612416773058781282),(1157,842269349062525062),(1158,1139539913509134509),(1159,129205166907531),(1162,139104865845428),(1165,1139542659670909103),(1166,76171182131347189529133243),(1168,12550840490),(1175,8486479672687237652682),(1182,138553566240924),(1183,1134986279055695888),(1184,1135030815652741276),(1185,66528037625944),(1186,1288077325875019790),(1189,103371644007166285533864018),(1190,1053968768856514614),(1191,1139544862251368620),(1192,12987016787981905813536),(1193,8670987641421523443850),(1195,15100256345),(1196,102816552427690),(1203,1288055334098911249),(1205,1117015867252736089),(1207,1080981022584717456),(1208,1135035757279961163),(1215,8855364996965891448886),(1216,12618036865013211848759),(1222,9298276032309361516649),(1229,10470252679),(1233,111612980969628),(1236,12618117932005862875158),(1237,12550848682),(1238,1139547061274624172),(1244,12483526683),(1249,123157383315552),(1250,1288131758478589974),(1251,117659959230487),(1253,1053928084376207393),(1254,1425454),(1256,170430141227046),(1260,9150548933144977547322),(1267,123709555335313),(1282,9150666047630171045977),(1288,1693419988130340967),(1289,113262180548635),(1292,1134986277444886544),(1295,117659958722583),(1298,123157450194977),(1302,102266795638811),(1306,9298240005716868702286),(1311,13208350699117684908079),(1317,1139544862251368629),(1319,837748700830187535),(1322,927843781712404495),(1324,98966247841825),(1326,136351925075995),(1327,83572548124705),(1328,12766281923774676959310),(1336,3394610782210772647958),(1338,1288072926284922897),(1339,1058470169796796572),(1346,1558295504688332826),(1347,1558296054712688666),(1354,927840490828726287),(1357,1053968769124950074)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2500260 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1b2c25684990da1 0x138c22040318d9a 0x51c01681bf08d6 0x4d40c885ed0236) (w 0x198c36380310262 0xd942ce86cd0d96 0xf1c05380ad0d9e 0x1443528597062e)) (q (w 0x614277800101f6 0x603780d9002a 0x2b4053827b045d 0x69c0a5402d8162) (w 0x6240ec8061035e 0x120a018c36509d6 0x1b441f880310162 0x1b1c25a84ad0822))) (q (q (w 0x4e41b2859d0d9a 0x1bc36580d90d4a 0x543678001139a 0xfc4116814a8003) (w 0x12a420881af034e 0x1b1c09c84b503b2 0x13ac36686a50d96 0x17f409983650b3a)) (q (w 0xc03b810b0162 0x36435286cf0002 0x603780150d8a 0x67c01680350a29) (w 0x2a6c36686630536 0x4e4254824b02fe 0x167425a86cb0d4a 0xc603780d906ca)))) (q (q (q (w 0x1b2c0188a550801 0x54352806f0002 0xc6000850301b2 0x15c01ac19f0bf9) (w 0xc40c4850300ab 0xd2018c001002a 0x401880358216 0x1002000c0150d8a)) (q (w 0x19c293403181ee 0xc0c24c84030da2 0x197429d81cf0d86 0x3ec028805d14aa) (w 0x1b1c0f485fd0062 0x436286cb0cc6 0x1bc0c284ef0d9e 0x36435280b1062e))) (q (q (w 0x4dc30f405b802a 0x27340c986a50142 0x16e06c801500b6 0x17c07d803711b1) (w 0xd24267861e806f 0x15142728289043a 0x1b1c098813b0322 0x1a9403786cb0cc6)) (q (w 0x163400a86c501b2 0x1a940eb817f00a2 0xd9427582cf0d9e 0x1b0c01e829b005e) (w 0x36400a8189078e 0x4e40eb403d80b6 0x1a94365803d139a 0x5402d836509d6))))) (q (q (q (q (w 0x1b0a01ec06f01b2 0xf435f84bb0396 0x198c363805b078e 0xb3c2c686cf0d8a) (w 0x540c2856709de 0x17f40be82c4807b 0x54362803d0216 0x227202dc197007b)) (q (w 0x3ec201884b00ba 0x5d401886c30da6 0x198c14d805b139a 0x421386c50d96) (w 0x1614277803d1062 0x29c056806f030a 0x606c80150d4a 0x17e4e6803102c9))) (q (q (w 0x1b2c00086bf00b6 0x36400a86a500de 0x16c02a89cc8003 0xf400a80010312) (w 0x54362803d006a 0x5611e82528003 0x25041f58335127a 0xd9c1bb80b506b6)) (q (w 0x2c4047831707de 0x3643528001013a 0x1b444ec8942806b 0x2714055829106ce) (w 0x13bc3658001006a 0x23a01ec06f030a 0x406c86a50332 0x1a9403786cb00be)))) (q (q (q (w 0x8c44e6405581b2 0x1540bd805b94ea 0x614277803d0d7e 0x5419a403d8d9e) (w 0xf4c1f582d50172 0xc5c036835b07ae 0x27400080b1011e 0xf2402486bc802b)) (q (w 0xd3c2ee858509e2 0x1ab431f82cf030a 0x400a80cb003a 0x26e200ac0d9007a) (w 0xf1c024c0010522 0x3d2033c01500bf 0x27e00083bf0726 0xc5c04f822b078d))) (q (q (w 0x5401e800100ce 0x5606c8015025a 0x126430782710c21 0xf5c4f389670576) (w 0x23c00f831706b6 0x273401e80010162 0x1bc00a818509de 0x10ac4f3887680cf)) (q (w 0x27e06c80cb003a 0x27c00f8067078d 0x5601e8001002a 0x2974313808d1285) (w 0xf1c1c986fb0eda 0x12c006809a80cf 0x1174046c1e30742 0x21b41eb809d0326)))))) (q (q (q (q (q (w 0x2d204dc08f06b6 0x5943e48471073a 0xf4c04d89cd003e 0x2c4047831706b6) (w 0x13bc418803d0002 0x7e00a806f030a 0x18fc21583c90401 0x7c065801d0d5a)) (q (w 0xd3c2ee858509e2 0x406c82cf030a 0x28b200fc015007a 0x7c06c83c708d2) (w 0xd402f401f807a 0x1b440a68458807b 0x44dc80ab05fe 0x17e36180d90d4a))) (q (q (w 0xdf43e3812310a5 0x132453885090da2 0xc5c17a805f01f2 0x235c279861f007a) (w 0x7c00082db01b2 0x1b0c01a806f1062 0x23c0cb809e806b 0x7c16d84f3006a)) (q (w 0x25c18b403d8002 0x28b411580490e22 0x12600080d901aa 0xd4024803d078d) (w 0x1bc41888d7003e 0x13bc02d4035803e 0x1afc0c2805502f6 0xa2c1eb403d806a)))) (q (q (q (w 0xb9a024c08f06b6 0x20c400080490406 0xf400f803500de 0x1240d983168093) (w 0x81c09e4049807a 0x1ab4516863f0d7a 0x401e8049003a 0x1bc41882d101b2)) (q (w 0x43200fc01f006a 0x1dc36182270306 0x2c400084690006 0x7c088800300ee) (w 0x20f435f403581b2 0x15ec0d986cb0d86 0x2c40378035030a 0x7c088800300ee))) (q (q (w 0xd9c0ef401f81b2 0x17f201aca5f0c06 0x10c2fe403d820e 0x1b42021c6cb0d7e) (w 0x12636586cf1286 0xc5c024821700cd 0xb5c148808f066e 0x36400e80ab06ce)) (q (w 0x6e202ac06f0002 0x189a02dc08f0162 0xde436f83330202 0x8841588269051a) (w 0x196c19b837d0636 0x10ec02882dd13ce 0x1dc08880b11372 0x36400181850b0a))))) (q (q (q (q (w 0x59c089405f8002 0x27341bc819304d2 0xfbc1bb802306fa 0xd42f989cb044e) (w 0x614028858500be 0x1dc08880b10876 0x1544dc80150006 0x7c037800101b2)) (q (w 0xcdc0338048802b 0x134c2858317138e 0x406c804708e2 0x1d418b402380de) (w 0x36400e808f0162 0x3ac50940358002 0x8c01a80f9086a 0x8e0c284ef002a))) (q (q (w 0x142c19b84690091 0x1dc058806f09a6 0x36400e80230006 0x10c4e640358002) (w 0x1dc03786cf007a 0x1dc01a81b30006 0x36400e80230006 0xc5a011c0150002)) (q (w 0x23c058839d016a 0x8c4dc8001078e 0xdf405f89c6806b 0x161435e88f5073a) (w 0x28c06c818504fe 0x1adc35686a90c7e 0x7c00080d9006a 0xd601189b9002a)))) (q (q (q (w 0x25bc1d581930119 0x14541e983d710da 0xf1c04e808f00b6 0x5400f800101b2) (w 0xf601a80231372 0xf435686d70d51 0x5400f80d9006a 0x22c52a40358046)) (q (w 0x2c421d8195139a 0x44400189b900ee 0x4ca01ec01f01b2 0x5401e839d021e) (w 0x1dc058818509de 0xd408880030046 0x2a5201ec00101b2 0x17cc01f81e30326))) (q (q (w 0x444058843b007a 0x26e401a800300ee 0x5606c80150046 0x8e1b0829102d9) (w 0x11540c48435149d 0x1db405e8a12806b 0xf6001807701e6 0x10ec01fc8a50a05)) (q (w 0x15ec01a8a5f007a 0x23c0cf8023030a 0x7c037801d03c2 0x8e00a800101b2) (w 0x24ba01ac19f0029 0xf540bc84d7055a 0xf616d82650f3e 0xc7c12980210669))))))) (q (q (q (q (q (q (w 0x1e941f389410626 0x16c047831707a6 0x3641e3844b013a 0x5401e80231372) (w 0xd4037801f0002 0x1ab402c84528043 0x36401a80210d4a 0x7c0008015007a)) (q (w 0x67c01f402180de 0x1dc08880b10876 0x1bc01e80210006 0x5400080d9003e) (w 0x1ab2000c0231372 0x25aa00ac6bd0762 0x5844e6401f8a36 0x8e03889cc8043))) (q (q (w 0x1ca01ac13f1399 0x57c4e6403d82fe 0x10e0c689cc807f 0x2732024c18b1399) (w 0xfd44e640558b6a 0x17e21c89cc80b7 0x2732033c91b1399 0x21344e6406f92a6)) (q (w 0x1ce53b89cc80e3 0x273203ac17f11a9 0x47c4e6408b8c4a 0x25e09289cc811b) (w 0x8da04dc4871399 0x3a44e6409f82fe 0x2960bf81f08147 0x273205cc90b1399)))) (q (q (q (w 0x14c4e640bb8226 0x1b603689cc80a7 0xf5203bc00300ed 0xaec15a40bd89ae) (w 0x30e2538736817f 0xad411083fd0eb5 0x2012063c44f039a 0xb6c05e40cb848a)) (q (w 0x3363ad82b4817b 0x2068c8510309 0x1f44d640d583d6 0x1d244a740db8002) (w 0x25640fd869701c7 0x1d1a06dc00101b6 0x3963a1873903da 0x3a638c87d708d5))) (q (q (w 0x4c40b5800708c9 0x42402940eb895a 0x3c614a800080a7 0x2074c0e90e35) (w 0x57400040f3836a 0x86010800081eb 0x206fc0df0001 0x7ec00040dd81ba)) (q (w 0x3f60ff800081ef 0x6c207fc1fd0001 0x1f4000410781aa 0xfe01f800080fb) (w 0x2085c7dd0001 0x243c000410f902a 0x46634b80008227 0x208dc91d0001))))) (q (q (q (q (w 0x19c000405b80b6 0x1be037800080cf 0x208fc9210001 0x202400041239346) (w 0x4b606a83ba824b 0x2097c9ab0001 0x1cc000413191d6 0x24e049800080e7)) (q (w 0x209ac90d0001 0x25c00040e181c2 0x26e04d8000812f 0x2022c0450001) (w 0x28c000409f813e 0x29605280008147 0x205cc0b90001 0x22400041378752))) (q (q (w 0x60b180008113 0x11f206ac0d502a9 0x29c0418085129a 0x2163c0834e8107) (w 0xcfc39c89810ddd 0x29e020894b0faa 0x119a049c09301b5 0xeda00fc01f03da)) (q (w 0x39407f81a30266 0x26c0a380e90026 0x23b430940e99062 0x24c074413b9432) (w 0x3a60f1848c8127 0xc54074801f0ead 0x1cea00fc14701ca 0x119409d870b07da)))) (q (q (q (w 0x1f400f80128277 0x1cea00fc8310136 0x1af209ec70b05de 0x4f209fc6b503da) (w 0x24c07e40eb81d6 0x564bf80148127 0x35e0a3802101ad 0x7e00f802101b5)) (q (w 0x4c209ec0030945 0x19e418809b00ce 0x172c05683050a21 0xa3c23b81d107fe) (w 0x1d141e384030b2e 0x1ae43d5888d0186 0x3ac39587370e1e 0xa6c062801301b6))) (q (q (w 0x16c4051834f05b2 0xdb43be82cf0b9a 0x7c03383650b7a 0x3ac03f414d8126) (w 0xdb42d8877d0266 0x11404d8013059e 0x53405180031062 0xaac354401f803e)) (q (w 0x1bb203fc6b50d5a 0x3ae39b870f0556 0x7720a6c83300dd 0x17742d881330276) (w 0x1a844a8413b859e 0x36c09d87430dde 0xb3c2c680c50026 0x24c00f8831029a)))))) (q (q (q (q (q (w 0x46407180f681b7 0x1b84379870e81c7 0x29c41882f5029a 0xdb43be81850af6) (w 0x7c06d800300ee 0x11200fc2110126 0x2a1450f40938006 0x1040c283c70b0a)) (q (w 0x19bc077870e814f 0x4411083cf05ea 0xbc19e80cb100a 0x2c44a280b300a2) (w 0xf8c1a782d9059e 0x872008c3650b7a 0x1514272840307ee 0x2a4057865f0d72))) (q (q (w 0x165c07d8033143e 0xb6402080a701f2 0xf8c167858d069e 0x1ba017c3650b7a) (w 0x7a019c14d00b6 0xe54096405b81e2 0x180c04080ad0596 0x14400380fb0312)) (q (w 0x51c01c82690176 0x1c4c1ed81ed111e 0x1ab4387870b0e1a 0xdb42d4834f05b2) (w 0x512003c8310136 0xe629d802d0b46 0x41c13685250a4d 0x11dc19e83390386)))) (q (q (q (w 0x1af40c3847b111e 0x33c35c86b7129a 0xbc07682f50022 0x1c24c804107c6) (w 0xdb42d480970536 0x20c404d83650b7a 0x352003c05b003e 0xf6c01b806308c6)) (q (w 0x1cec3a086f112e2 0x20c404d87450e26 0x6142b3834f05b2 0x1c32008c36d0b52) (w 0xbe370870f0fee 0x1cf201bca3508dd 0x18e01b82c101d6 0xdd4197829d016d))) (q (q (w 0x2c44a280cf01a6 0x1264020818f05ea 0xe0c1618063022a 0x16a4008802f0762) (w 0x5416c857b0b0a 0x26c1a7818506da 0x7c02d80071062 0x26a003c01f00a6)) (q (w 0x842008c0f11062 0xca003c503000e 0x36400340159062 0x33448382b6800f) (w 0xbe0d18310803f 0xce07f80f30919 0x143c40e82350095 0x2e2025c2db03ea))))) (q (q (q (q (w 0x6f2019c07d0066 0x1407f8053838e 0x271c19640058066 0x10c0ea40338082) (w 0x9e01380708087 0x1aa2002c00501f9 0x1adc31f86bd1142 0x1ae200ec6ad003a)) (q (w 0x74a02dc6b7027e 0x84402874f0662 0x123c251804f007e 0x314003894f00f6) (w 0x614277800500fa 0x133c047403f8042 0x16c0628007078e 0x1401f81470042))) (q (q (w 0x128c0258042807f 0xfe0108007007e 0x183c30681ed0c15 0x1fc35b40438ec6) (w 0x240c4cd80288097 0x10c1ad804708b6 0x3ec4d680371192 0x1614277818f0082)) (q (w 0x12c047809d030a 0xdb42d480c5078e 0x8403e803f0a06 0xa60028007028e) (w 0x19c16d84cd0945 0xde41880071126 0x9e04b802700a9 0x140628037010a)))) (q (q (q (w 0x50407140378052 0xfe01b80150052 0xf1c04781e30261 0x140628007003a) (w 0x540c285850052 0x266a01fc03f006e 0x164047814303c2 0x3ec028800f02d6)) (q (w 0x13bc0628007078e 0xa401b803f030a 0xe7400e4005800a 0x112c1e38597138e) (w 0x1040c2858509de 0x1609e8004801f 0x7603e81e50919 0xf1a014c0fd000a))) (q (q (w 0x79c281805b011e 0x1c0a3802101e2 0xde01480c5000a 0x9a008c5030021) (w 0x61427780c5009e 0x1401480370022 0x9c24c800e804f 0xa400880c5000e)) (q (w 0x79c2f9400f800a 0x1400780ab00da 0x7407e4011800e 0x1c3c42a870c803b) (w 0x740628437077a 0xaec03b8003008a 0x16141e9837d07ae 0x140c16785b1030a)))))))) (q (q (q (q (q (q (q (w 0x140078011002a 0x14842214011800e 0xda410f89c701a2 0x1c0028011066e) (w 0x16007800300ee 0x10dc542826f0d21 0x1606c8004800f 0x13bc07d8017078d)) (q (w 0x1440b5400f830a 0x460c284ef01f6 0x12443ea82f50a39 0x6142bd80410d56) (w 0xadc1308408802b 0x5e01a823f0046 0x7607e84e901fd 0x12011c49d0009))) (q (q (w 0x271c1e340278112 0xe2c21b402983c6 0x1424e8028806b 0x1ab2014c01d018a) (w 0x21c03c86bd006a 0x2e406e802900f6 0x1424e8041002e 0xf7400e807d018a)) (q (w 0x63c02040298042 0x61427785850046 0x8400e80c50052 0x1b407485f28047) (w 0x21c082807d0422 0x5c05c80dd004e 0x5e01083dd000a 0x42404a80e90c4d)))) (q (q (q (w 0xca014c07700fa 0x124074890102d2 0xf7403e802901ae 0x2c421d80210006) (w 0x5c0c2857b0112 0x1401180770222 0x5e281801d018a 0x37406f81270261)) (q (w 0x23420382b88043 0x3dc08c80e10246 0x14045802100e6 0xa600b801d0047) (w 0x53406284050021 0x1400e80170052 0x198403c80408023 0x37406f808b093a))) (q (q (w 0x10fc3354029818a 0x1ae435b86bd0d5a 0xa4013808700f2 0x14051849d0082) (w 0x4400b801d018a 0x3140c782388053 0x140c2858509de 0x140c0088029003a)) (q (w 0x184c1c588dc8023 0x180c49f89cb0c1e 0x414108810300da 0x28c0118021010e) (w 0x5c002808b004e 0x26a011c01d0022 0x140448141024a 0x47c02f4027802e))))) (q (q (q (q (w 0x4cc30140218042 0x3145308103000e 0x6142c280770006 0x22400b8021010e) (w 0x7401380110046 0x1424f8503000a 0x3fa002c005092e 0x3d40064007837a)) (q (w 0x14003800900ea 0x2607a848c800f 0x28fa003c00701f9 0x1af439d8741131a) (w 0x24540bb807a801b 0x62401880fa8023 0x76200bc18509de 0xd94275813900d2))) (q (q (w 0x27441174021800a 0x4e429e83fb0496 0xbe41e783628047 0x8c1ed84750c1a) (w 0x45c0d784e50aae 0xdb43be80690042 0x184028836509d6 0x1402b805d00ca)) (q (w 0x92c01c81d68043 0x199c1ed8a3f079a 0x17401086eb0dca 0x117c09c801700ca) (w 0x13ac1b6877d094a 0x1a00bc00506ca 0x15d45084007821e 0x72452540218d76)))) (q (q (q (w 0x18d2011c129014a 0x92c0164027895a 0xc6434836c8053 0x19441c180ab0e31) (w 0x1c2c3f988fd150e 0x165c25185070fc6 0x140b286e90646 0x1d542e84033818a)) (q (w 0x99438c81e30706 0x208424c84810e16 0x59437480330082 0x1c06280050e76) (w 0x8ec0a3811e8067 0x17ea019c033000a 0x6142778967033e 0x1c06280050066))) (q (q (w 0xcc25c81308067 0xd60f1862e8067 0x18cc31b84510c69 0x10401a849903c6) (w 0xb3c2e685970142 0xcc0c284ef078e 0x8201ac007018a 0x46c13480a70932)) (q (w 0x1aa42fd86b90cba 0x14401a86b50d7a 0x20c40b2896701f6 0x6142778007018a) (w 0x1401982cf0b9a 0x2600481308043 0x22019c19b01cd 0x14401840098042)))))) (q (q (q (q (q (w 0xec22783a5056e 0x130c146827d063a 0x43cd8147098e 0x20c400288370892) (w 0x12dc085862e8003 0x4bc0a3823a8043 0x28441881350042 0x2400380c5078e)) (q (w 0x6ac48a4021800a 0x10cc05f82a88063 0x4bc2068031087a 0x11424c81cf0d76) (w 0x228c00086b90d6a 0x3ec2fd80511062 0x1aa427785b112ce 0x3140b28185059e))) (q (q (w 0x840038009000a 0x2614880b48003 0x18bc0cf81730e32 0x59439a86e90c16) (w 0x1041e380a112ce 0x140c284ef0b2e 0x104c0164021818a 0x28fc1e685f50c22)) (q (w 0x75431d801305be 0x86c00b825b0272 0x4e41b6877d018e 0x103c0164017800a) (w 0x18342fa8a3f079a 0xa41fd402d8272 0x1df433f80c30a7a 0x18c2018c13906da)))) (q (q (q (w 0x10440a54027804e 0x12b4072848907ca 0x2400983db147e 0xb424c800d004e) (w 0xdb43be80170062 0x20c4b3800f02ca 0xf1c05083650b7a 0x10407d805d00a2)) (q (w 0x3140c284ef0b2e 0x1c00080210272 0xa41e64009800a 0x243758667147e) (w 0xdb43be80210272 0x3ec02e83c702ca 0x314000818509de 0x18ba004c005000e))) (q (q (w 0x14a006c60b026e 0xfc2007c09f0122 0x3c0118131028e 0x259c050800d0272) (w 0xd3c16c80c5078e 0x40038009000a 0x4c424c80108013 0x14022800f0046)) (q (w 0xffa006c001000e 0x60414f82690f0a 0x1ae402d843f111e 0xd942ce82cf0b62) (w 0x1ad44a6836b108e 0x3e35e80510d6e 0x3400782df003d 0x3ec2fd86a900a2))))) (q (q (q (q (w 0x253435a896702ca 0xd9416c859d0012 0x1c00080c5069e 0x260448001800a) (w 0x3e4062802f01fd 0x104058818509de 0xca006c001093a 0x86404c400f83ca)) (q (w 0x26a431b40118e26 0x522009c7130e8e 0x17342c2811d0faa 0x10424b82cf030a) (w 0x2400686bd093a 0x72000c0d90002 0x6c3774009818a 0xf8c00483870dc2))) (q (q (w 0x6141b284ef0b7a 0x1dc08880b10006 0x125c00283f30002 0x66c52c89c28013) (w 0x360f281e70f26 0x5e0cf8a250099 0x3040f1819b04cd 0x10ec4528065001e)) (q (w 0x1dc08880b101a2 0x1c06280050002 0x6ea004c0d90012 0x161421d837b00a2) (w 0x10c4043400f830a 0x6e03b82e30ff6 0xb9420b839105e1 0x1244388802b1196)))) (q (q (q (w 0x2a14337870f0e0a 0x1ffc15c82bb04d2 0x484028805d00c2 0x7406280dd0876) (w 0x1e8c2c280050226 0x2c40c2857b0022 0xf8c02280d90222 0xc03b83650b7a)) (q (w 0x4bc06f8074803f 0x54110801f003a 0x125c00d80d90012 0x140008003008a) (w 0x78c0cd86708037 0x3a00ec6270c06 0xbd406483cf0442 0x2c40808103003a))) (q (q (w 0x3e03b80d90222 0xcdc00988810845 0x3c04382d706ce 0xc0c2857b092e) (w 0x2c400d80090126 0x403b80d90222 0x1c1400c8710801f 0x5c2009c70b0e1e)) (q (w 0x1ac38c8753107e 0x2814124830b0712 0x4345438a85012a 0x3400a80110026) (w 0xf8c0c285850af6 0xc02283650b7a 0x444058843b00ba 0x72001c07701b2))))))) (q (q (w 0x44403b880b0736 0x255c543400d81b2 0x15c001800d021a 0x1c05880c50876) (w 0x161429980d90222 0x140078185069e 0x2414d800100ee 0x78c005803c8007)) (q (w 0x1409585f3004a 0x314003400587aa 0x140f08a5f0382 0xf54058833706fa) (w 0xb6c05e879f033e 0x3640ce80170222 0x403b80090006 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h55 h57 h59 h61 h79 h80 h94 h95 h96 h97 h109 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u92 := (R (R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u84 := (R u92 (R u88 (R u82 Z1007 82) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have good : Claims4 f s2500260 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1499 u95 95) u125 125),(R u123 Z2622 123),Z3907⟩,⟨(R u1 Z417 1),(R u34 Z1906 34),(R u57 Z2966 57),Z4010⟩,⟨(R u15 Z778 15),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3439,Z4122⟩,⟨Z1141,Z2331,Z3735,Z1141⟩⟩,⟨⟨(R u65 Z118 65),Z1746,(R Z2695 u84 84),Z3926⟩,⟨(R u15 Z518 15),(R Z1979 u55 55),(R u127 (R u123 Z3063 123) 127),Z4032⟩,⟨(R u82 (R u65 Z866 65) 82),Z2166,Z3542,Z4140⟩,⟨(R u88 (R Z1231 u84 84) 88),Z2371,Z3792,(R u88 (R Z1231 u84 84) 88)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1794 u97 97),Z2757,Z3945⟩,⟨(R u92 Z607 92),Z2019,(R (R Z3224 u125 125) u128 128),Z4054⟩,⟨(R Z964 u84 84),Z2230,Z3603,Z4161⟩,⟨(R u18 Z1293 18),Z2446,Z3840,(R u18 Z1293 18)⟩⟩,⟨⟨(R u15 Z317 15),(R u98 Z1837 98),Z2871,Z3984⟩,⟨(R (R Z666 u79 79) u109 109),Z2051,Z3323,(R Z4104 u109 109)⟩,⟨Z1064,Z2261,Z3682,Z1064⟩,⟨(R u96 (R u92 Z1427 92) 96),(R (R Z2539 u97 97) u121 121),Z3875,(R u96 (R u92 Z1427 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1526 u32 32),(R Z2643 u119 119),Z3911⟩,⟨(R u1 Z424 1),(R u34 Z1922 34),(R u57 Z2972 57),Z4017⟩,⟨(R u15 Z784 15),(R u34 Z2125 34),Z3463,(R Z4126 u109 109)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2337,Z3745,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z174,Z1764,(R (R Z2721 u55 55) u61 61),Z3931⟩,⟨(R u15 Z525 15),Z1985,(R Z3092 u59 59),Z4038⟩,⟨(R u82 Z910 82),(R Z2191 u59 59),Z3572,Z4144⟩,⟨(R u57 Z1242 57),(R Z2377 u109 109),Z3806,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1801 34),Z2781,(R Z3951 u109 109)⟩,⟨(R u15 Z622 15),Z2028,(R u63 Z3235 63),Z4058⟩,⟨Z1025,Z2236,Z3633,Z1025⟩,⟨(R u82 Z1323 82),Z2458,Z3849,(R u82 Z1323 82)⟩⟩,⟨⟨Z330,Z1852,(R (R Z2884 u24 24) u55 55),Z3994⟩,⟨Z706,Z2057,Z3331,Z4108⟩,⟨Z1072,Z2268,Z3688,Z1072⟩,⟨(R u92 (R Z1444 u84 84) 92),(R u34 (R u18 Z2561 18) 34),Z3883,(R u92 (R Z1444 u84 84) 92)⟩⟩⟩,⟨⟨⟨Z88,(R u34 (R u1 Z1669 1) 34),Z2654,Z3916⟩,⟨(R u65 Z449 65),(R u98 Z1942 98),(R Z3012 u121 121),Z4023⟩,⟨Z792,(R u98 Z2145 98),Z3488,(R Z4131 u109 109)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2343,Z3762,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z206 1),Z1769,Z2733,Z3935⟩,⟨(R u15 Z531 15),(R Z2006 u111 111),(R u123 Z3100 123),Z4042⟩,⟨Z917,(R u123 Z2204 123),Z3578,Z4150⟩,⟨Z1256,(R u63 (R u15 Z2392 15) 63),Z3826,Z1256⟩⟩,⟨⟨Z300,(R u34 Z1812 34),Z2788,Z3955⟩,⟨(R u15 Z632 15),Z2040,(R u63 Z3267 63),Z4063⟩,⟨Z1039,Z2242,Z3641,Z1039⟩,⟨Z1355,(R (R Z2482 u111 111) u128 128),Z3860,Z1355⟩⟩,⟨⟨Z345,Z1867,(R (R Z2906 u119 119) u128 128),(R Z3998 u109 109)⟩,⟨(R u15 Z725 15),(R u57 Z2067 57),Z3339,Z4113⟩,⟨(R u18 Z1083 18),Z2285,Z3704,(R u18 Z1083 18)⟩,⟨(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3895,(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u98 Z1737 98),Z2665,Z3921⟩,⟨Z492,(R u98 Z1949 98),(R u127 (R u123 Z3050 123) 127),Z4027⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2157 98),Z3524,Z4135⟩,⟨(R u88 Z1218 88),Z2367,Z3773,(R u88 Z1218 88)⟩⟩,⟨⟨(R u1 Z213 1),Z1782,(R (R Z2750 u119 119) u125 125),Z3941⟩,⟨(R Z564 u79 79),(R (R Z2010 u111 111) u119 119),Z3190,Z4046⟩,⟨Z935,Z2224,Z3594,Z4156⟩,⟨Z1282,(R u63 Z2399 63),Z3831,Z1282⟩⟩,⟨⟨(R u15 Z309 15),(R u98 Z1827 98),Z2802,Z3960⟩,⟨Z638,Z2044,Z3317,Z4091⟩,⟨Z1051,Z2255,Z3661,Z1051⟩,⟨(R (R Z1367 u31 31) u59 59),Z2488,Z3866,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R Z401 u80 80),Z1881,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4006⟩,⟨(R (R u15 Z747 15) u31 31),(R u57 Z2080 57),Z3412,Z4117⟩,⟨(R u88 (R u82 Z1114 82) 88),(R Z2300 u61 61),Z3719,(R u88 (R u82 Z1114 82) 88)⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z2615 u55 55) u59 59),Z3900,(R (R Z1494 u94 94) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1507,(R u123 Z2628 123),(R Z3908 u109 109)⟩,⟨(R u1 Z420 1),(R u34 Z1910 34),(R u57 Z2968 57),Z4014⟩,⟨(R u15 Z779 15),Z2117,Z3445,Z4123⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2332,Z3738,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z126 65),Z1751,(R Z2697 u84 84),Z3928⟩,⟨(R u15 Z519 15),(R Z1982 u55 55),(R u123 (R Z3068 u121 121) 123),Z4033⟩,⟨(R u18 (R Z900 u2 2) 18),Z2170,Z3543,Z4141⟩,⟨Z1235,Z2374,Z3793,Z1235⟩⟩,⟨⟨(R u65 Z233 65),(R Z1795 u97 97),Z2767,Z3947⟩,⟨(R Z613 u80 80),Z2020,(R (R (R Z3225 u94 94) u125 125) u128 128),(R Z4055 u109 109)⟩,⟨(R Z967 u84 84),Z2231,Z3613,Z4163⟩,⟨(R u18 Z1297 18),Z2448,Z3841,(R u18 Z1297 18)⟩⟩,⟨⟨(R u15 Z318 15),(R u98 Z1838 98),(R Z2880 u55 55),Z3985⟩,⟨(R (R Z670 u79 79) u109 109),Z2052,Z3325,Z4105⟩,⟨Z1069,Z2262,Z3683,Z1069⟩,⟨(R u96 (R u92 Z1432 92) 96),(R u34 (R u18 Z2551 18) 34),Z3880,(R u96 (R u92 Z1432 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u34 (R u1 Z1663 1) 34),Z2647,Z3912⟩,⟨(R u1 Z426 1),(R u98 Z1932 98),Z2991,Z4018⟩,⟨(R u15 Z786 15),(R u34 Z2128 34),Z3464,(R Z4127 u109 109)⟩,⟨(R u88 Z1156 88),Z2339,Z3756,(R u88 Z1156 88)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1765,(R (R Z2722 u55 55) u61 61),Z3932⟩,⟨Z528,Z1988,(R (R Z3093 u28 28) u59 59),Z4039⟩,⟨(R u82 Z912 82),(R Z2193 u59 59),Z3574,Z4145⟩,⟨Z1247,(R Z2380 u109 109),Z3809,Z1247⟩⟩,⟨⟨Z281,(R u34 Z1802 34),Z2782,Z3952⟩,⟨Z628,Z2031,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4059⟩,⟨Z1027,Z2239,Z3635,Z1027⟩,⟨(R u92 (R u82 Z1328 82) 92),Z2459,Z3854,(R u92 (R u82 Z1328 82) 92)⟩⟩,⟨⟨Z333,Z1854,(R u88 Z2898 88),Z3995⟩,⟨(R (R Z718 u80 80) u94 94),Z2060,Z3333,Z4109⟩,⟨Z1074,Z2273,Z3691,Z1074⟩,⟨Z1447,(R u98 (R u82 Z2577 82) 98),Z3884,Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u34 (R Z1729 u2 2) 34),Z2655,Z3917⟩,⟨(R u65 Z450 65),(R u98 Z1943 98),(R Z3013 u121 121),(R Z4024 u109 109)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2148 98),Z3495,(R Z4132 u109 109)⟩,⟨(R u96 (R u88 Z1210 88) 96),Z2344,Z3763,(R u96 (R u88 Z1210 88) 96)⟩⟩,⟨⟨(R u1 Z207 1),Z1770,Z2736,Z3936⟩,⟨Z542,(R Z2007 u119 119),(R u123 (R u92 Z3101 92) 123),Z4043⟩,⟨Z922,(R u123 Z2216 123),Z3579,Z4152⟩,⟨Z1262,(R u63 Z2394 63),Z3827,Z1262⟩⟩,⟨⟨(R u15 Z302 15),(R u34 Z1813 34),Z2793,Z3956⟩,⟨(R u15 Z633 15),Z2041,(R u63 Z3269 63),Z4064⟩,⟨Z1043,Z2250,Z3642,Z1043⟩,⟨(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3861,(R (R (R Z1363 u28 28) u31 31) u59 59)⟩⟩,⟨⟨(R Z347 u79 79),Z1872,(R u57 Z2922 57),Z3999⟩,⟨(R u15 Z726 15),(R u57 Z2070 57),Z3341,(R Z4114 u109 109)⟩,⟨(R u18 Z1094 18),Z2294,Z3706,(R u18 Z1094 18)⟩,⟨(R (R Z1470 u31 31) u61 61),Z2594,Z3896,(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u98 Z1739 98),Z2673,Z3922⟩,⟨(R Z510 u66 66),Z1958,(R u127 (R u123 Z3051 123) 127),Z4028⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2158 98),Z3538,Z4136⟩,⟨(R u96 (R u88 Z1222 88) 96),Z2368,Z3774,(R u96 (R u88 Z1222 88) 96)⟩⟩,⟨⟨(R u65 Z221 65),Z1789,(R (R Z2752 u119 119) u125 125),Z3942⟩,⟨(R Z588 u28 28),Z2011,(R Z3198 u61 61),Z4048⟩,⟨Z937,Z2226,Z3595,Z4157⟩,⟨(R Z1283 u121 121),(R u63 (R u15 Z2401 15) 63),Z3835,(R Z1283 u121 121)⟩⟩,⟨⟨Z310,(R u98 Z1828 98),Z2804,Z3981⟩,⟨Z643,Z2045,Z3318,Z4095⟩,⟨Z1052,Z2256,Z3663,Z1052⟩,⟨(R u123 (R u92 Z1371 92) 123),(R u57 Z2499 57),Z3868,(R u123 (R u92 Z1371 92) 123)⟩⟩,⟨⟨Z406,Z1894,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4007⟩,⟨(R (R u15 Z748 15) u31 31),(R u57 Z2083 57),Z3417,Z4118⟩,⟨(R u88 (R u82 Z1115 82) 88),(R Z2302 u61 61),Z3722,(R u88 (R u82 Z1115 82) 88)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3901,(R (R (R Z1495 u94 94) u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1509,(R u123 Z2635 123),Z3909⟩,⟨(R u1 Z421 1),(R u34 Z1911 34),(R u57 Z2969 57),Z4015⟩,⟨(R u15 Z781 15),(R u34 Z2119 34),Z3460,(R Z4124 u109 109)⟩,⟨(R (R (R Z1153 u24 24) u31 31) u55 55),Z2333,Z3739,(R (R (R Z1153 u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z127 65),Z1754,(R Z2699 u84 84),Z3929⟩,⟨Z522,(R Z1983 u55 55),Z3071,Z4034⟩,⟨(R u82 Z902 82),Z2174,Z3553,Z4142⟩,⟨Z1236,Z2375,Z3799,Z1236⟩⟩,⟨⟨(R u65 Z237 65),(R Z1796 u97 97),Z2768,Z3949⟩,⟨Z618,Z2021,(R (R (R Z3226 u94 94) u125 125) u128 128),Z4056⟩,⟨(R u18 Z974 18),Z2233,Z3620,Z4164⟩,⟨(R u18 Z1306 18),Z2453,Z3842,(R u18 Z1306 18)⟩⟩,⟨⟨(R u15 Z320 15),(R u98 Z1839 98),(R (R Z2881 u24 24) u55 55),Z3986⟩,⟨Z671,Z2054,Z3327,Z4106⟩,⟨Z1070,Z2266,Z3684,Z1070⟩,⟨(R u96 (R u92 Z1433 92) 96),(R u34 (R u18 Z2557 18) 34),Z3881,(R u96 (R u92 Z1433 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u34 (R u1 Z1666 1) 34),Z2652,Z3913⟩,⟨(R u65 Z437 65),(R u98 Z1936 98),Z3004,Z4020⟩,⟨Z788,(R u34 Z2135 34),Z3465,(R Z4128 u109 109)⟩,⟨(R u88 Z1158 88),Z2341,Z3758,(R u88 Z1158 88)⟩⟩,⟨⟨Z194,Z1766,(R (R Z2724 u55 55) u61 61),Z3933⟩,⟨(R u15 Z529 15),Z1997,(R (R Z3094 u28 28) u59 59),(R Z4040 u109 109)⟩,⟨(R u82 Z914 82),(R Z2195 u59 59),Z3575,Z4146⟩,⟨(R u57 Z1248 57),(R u63 Z2385 63),Z3816,(R u57 Z1248 57)⟩⟩,⟨⟨Z293,(R u34 Z1810 34),Z2783,Z3953⟩,⟨(R u15 Z630 15),Z2034,(R u63 Z3265 63),Z4060⟩,⟨Z1037,Z2240,Z3637,Z1037⟩,⟨(R u92 (R u82 Z1329 82) 92),Z2460,Z3858,(R u92 (R u82 Z1329 82) 92)⟩⟩,⟨⟨Z336,Z1860,(R u88 Z2901 88),Z3996⟩,⟨(R (R Z720 u80 80) u94 94),Z2063,Z3335,Z4110⟩,⟨Z1076,Z2281,Z3697,Z1076⟩,⟨Z1453,(R u98 (R u82 Z2583 82) 98),Z3885,Z1453⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u98 Z1735 98),Z2656,Z3918⟩,⟨(R Z484 u2 2),(R u98 Z1944 98),(R Z3015 u121 121),Z4025⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2151 98),Z3496,Z4133⟩,⟨(R u96 (R u88 Z1216 88) 96),Z2345,Z3764,(R u96 (R u88 Z1216 88) 96)⟩⟩,⟨⟨(R u1 Z211 1),Z1777,(R (R Z2747 u119 119) u125 125),Z3938⟩,⟨Z547,(R (R Z2008 u111 111) u119 119),(R u123 Z3105 123),Z4044⟩,⟨Z926,(R Z2218 u111 111),Z3589,Z4153⟩,⟨Z1267,(R u63 Z2396 63),Z3829,Z1267⟩⟩,⟨⟨(R u15 Z305 15),(R u34 Z1815 34),Z2794,Z3957⟩,⟨(R u15 Z634 15),Z2042,(R u63 Z3270 63),Z4081⟩,⟨Z1044,Z2253,Z3644,Z1044⟩,⟨(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3863,(R (R (R Z1364 u28 28) u31 31) u59 59)⟩⟩,⟨⟨(R Z348 u79 79),Z1874,(R u57 Z2932 57),Z4000⟩,⟨(R u15 Z729 15),(R u57 Z2076 57),Z3384,Z4115⟩,⟨(R u88 (R u82 Z1103 82) 88),(R Z2297 u61 61),Z3716,(R u88 (R u82 Z1103 82) 88)⟩,⟨(R (R Z1471 u31 31) u61 61),Z2597,Z3898,(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u98 Z1740 98),Z2678,Z3923⟩,⟨Z512,Z1962,(R u127 (R u123 Z3061 123) 127),Z4029⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2160 98),Z3539,Z4137⟩,⟨(R u96 (R u88 Z1223 88) 96),Z2369,Z3787,(R u96 (R u88 Z1223 88) 96)⟩⟩,⟨⟨(R u65 Z225 65),Z1790,Z2753,Z3943⟩,⟨(R Z590 u28 28),Z2013,(R Z3200 u61 61),Z4049⟩,⟨Z941,Z2228,Z3596,Z4158⟩,⟨(R Z1285 u121 121),(R u63 (R u15 Z2402 15) 63),Z3837,(R Z1285 u121 121)⟩⟩,⟨⟨(R u15 Z314 15),(R u98 Z1829 98),Z2805,Z3982⟩,⟨Z650,Z2046,Z3319,Z4099⟩,⟨Z1058,Z2258,Z3670,Z1058⟩,⟨(R u96 (R u92 Z1421 92) 96),Z2511,Z3873,(R u96 (R u92 Z1421 92) 96)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1900 u97 97) u109 109),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4008⟩,⟨(R (R u15 Z749 15) u31 31),Z2086,Z3432,Z4119⟩,⟨(R u82 Z1121 82),Z2329,Z3724,(R u82 Z1121 82)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3902,(R (R (R Z1496 u94 94) u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1510,Z2636,Z3910⟩,⟨(R u1 Z423 1),(R u34 Z1916 34),(R u57 Z2971 57),Z4016⟩,⟨(R u15 Z782 15),(R u34 Z2122 34),Z3462,(R Z4125 u109 109)⟩,⟨(R (R (R Z1154 u24 24) u31 31) u55 55),Z2335,Z3741,(R (R (R Z1154 u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z130 65),Z1763,Z2700,(R Z3930 u109 109)⟩,⟨(R u15 Z524 15),(R Z1984 u55 55),Z3085,Z4036⟩,⟨(R u82 Z903 82),Z2185,Z3559,Z4143⟩,⟨(R u57 Z1239 57),(R Z2376 u109 109),Z3803,(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z238 65),(R u34 Z1800 34),Z2779,Z3950⟩,⟨(R u15 Z621 15),Z2025,(R (R (R Z3227 u94 94) u125 125) u128 128),Z4057⟩,⟨Z1023,Z2235,Z3632,Z4167⟩,⟨(R u92 (R u82 Z1316 82) 92),Z2456,Z3848,(R u92 (R u82 Z1316 82) 92)⟩⟩,⟨⟨Z323,(R u98 Z1841 98),(R (R Z2883 u24 24) u55 55),Z3993⟩,⟨Z704,Z2055,Z3328,Z4107⟩,⟨Z1071,Z2267,Z3686,Z1071⟩,⟨(R u96 (R u92 Z1439 92) 96),(R u34 (R u18 Z2560 18) 34),Z3882,(R u96 (R u92 Z1439 92) 96)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u34 (R u1 Z1668 1) 34),Z2653,Z3914⟩,⟨(R u65 Z440 65),(R u98 Z1937 98),Z3010,Z4022⟩,⟨Z790,(R u34 Z2137 34),Z3467,(R Z4129 u109 109)⟩,⟨(R u88 Z1161 88),Z2342,Z3760,(R u88 Z1161 88)⟩⟩,⟨⟨(R u1 Z205 1),Z1768,(R (R Z2726 u55 55) u61 61),Z3934⟩,⟨(R u15 Z530 15),(R (R Z2005 u111 111) u119 119),(R (R Z3096 u28 28) u59 59),Z4041⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),(R Z2196 u59 59),Z3577,Z4149⟩,⟨(R u57 Z1251 57),(R u63 Z2390 63),Z3823,(R u57 Z1251 57)⟩⟩,⟨⟨(R Z296 u66 66),(R u34 Z1811 34),Z2787,Z3954⟩,⟨(R u15 Z631 15),Z2039,(R u63 Z3266 63),Z4061⟩,⟨Z1038,Z2241,Z3639,Z1038⟩,⟨Z1341,Z2472,Z3859,Z1341⟩⟩,⟨⟨Z342,Z1866,(R u88 Z2904 88),(R Z3997 u109 109)⟩,⟨(R (R Z723 u80 80) u94 94),Z2064,Z3337,Z4112⟩,⟨(R u18 Z1081 18),Z2283,Z3703,(R u18 Z1081 18)⟩,⟨Z1455,(R u98 (R u82 Z2586 82) 98),Z3886,Z1455⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1736 98),Z2664,Z3920⟩,⟨Z486,(R u98 Z1948 98),(R u127 (R u123 Z3049 123) 127),Z4026⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2154 98),Z3498,Z4134⟩,⟨(R u96 (R u88 Z1217 88) 96),Z2354,Z3765,(R u96 (R u88 Z1217 88) 96)⟩⟩,⟨⟨(R u1 Z212 1),Z1778,(R (R Z2748 u119 119) u125 125),Z3939⟩,⟨(R Z559 u79 79),(R (R Z2009 u111 111) u119 119),Z3177,Z4045⟩,⟨Z934,Z2223,Z3591,Z4154⟩,⟨Z1273,(R u63 (R u15 Z2398 15) 63),Z3830,Z1273⟩⟩,⟨⟨(R u15 Z308 15),(R u98 Z1826 98),Z2799,Z3959⟩,⟨Z637,Z2043,(R u63 Z3272 63),(R Z4083 u109 109)⟩,⟨Z1046,Z2254,Z3651,Z1046⟩,⟨(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3864,(R (R (R Z1366 u28 28) u31 31) u59 59)⟩⟩,⟨⟨(R u88 Z395 88),Z1875,(R (R (R u57 Z2933 57) u59 59) u61 61),Z4005⟩,⟨(R u15 Z735 15),Z2077,Z3385,Z4116⟩,⟨(R u82 Z1109 82),(R Z2299 u61 61),Z3718,(R u82 Z1109 82)⟩,⟨(R (R Z1473 u31 31) u61 61),Z2598,Z3899,(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2679,Z3924⟩,⟨(R u15 Z513 15),Z1971,(R u127 (R u123 Z3062 123) 127),Z4030⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2161 98),Z3540,Z4139⟩,⟨(R u96 (R u88 Z1228 88) 96),Z2370,Z3789,(R u96 (R u88 Z1228 88) 96)⟩⟩,⟨⟨(R u65 Z231 65),Z1791,Z2755,Z3944⟩,⟨(R u92 Z594 92),Z2016,(R Z3201 u61 61),Z4053⟩,⟨Z962,Z2229,Z3598,Z4160⟩,⟨Z1288,Z2435,Z3839,Z1288⟩⟩,⟨⟨(R u15 Z315 15),(R u98 Z1836 98),Z2859,Z3983⟩,⟨Z652,Z2047,Z3321,Z4103⟩,⟨Z1063,Z2259,Z3680,Z1063⟩,⟨(R u96 (R u92 Z1426 92) 96),(R (R Z2538 u97 97) u121 121),Z3874,(R u96 (R u92 Z1426 92) 96)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z1903 u97 97) u109 109),Z2965,Z4009⟩,⟨(R (R u15 Z750 15) u31 31),Z2094,Z3437,Z4120⟩,⟨Z1129,Z2330,Z3733,Z1129⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3906,(R (R (R Z1497 u94 94) u95 95) u125 125)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
