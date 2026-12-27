import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s2360860 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12148170901) (lf 66527500754985) (lf 123156980039726)) (node (lf 10403111059) (lf 1876169) (lf 136905574121688) (lf 136355548954736)) (node (lf 35736342732817) (lf 15101206673) (lf 3211591) (lf 35736342732817)) (node (lf 783720904639398026) (lf 136903762026649) (lf 9664151568) (lf 783720904639398026))) (node (node (lf 13355901063) (lf 35737953558581) (lf 1941675) (lf 136351656640566)) (node (lf 100615582834835) (lf 5973352521) (lf 3547567) (lf 100615582834835)) (node (lf 123708011454609) (lf 1744981) (lf 3539291) (lf 123708011454609)) (node (lf 3288719399) (lf 8389402717) (lf 117657945423896) (lf 3288719399))) (node (node (lf 15944059559947) (lf 1414162721943142426) (lf 201218144911406) (lf 126456722931776)) (node (lf 48929945346069) (lf 1679437) (lf 3326245) (lf 48929945346069)) (node (lf 1482921) (lf 1540279456911376406) (lf 3244397) (lf 1482921)) (node (lf 62126769446953) (lf 123709823844560) (lf 15033171996) (lf 62126769446953))) (node (node (lf 11745222791) (lf 1441187618913452064) (lf 203417436569682) (lf 136353804124246)) (node (lf 10403070090) (lf 13960298694) (lf 3440955) (lf 10403070090)) (node (lf 6715398561535624495238) (lf 66526426882073) (lf 3449251) (lf 6715398561535624495238)) (node (lf 132504104607889) (lf 7047274595) (lf 14362632278) (lf 132504104607889)))) (node (node (node (lf 1204363) (lf 1098981675319574676) (lf 132506789404841) (lf 131953073193006)) (node (lf 14161240211) (lf 125358554317000) (lf 136905574121688) (lf 14161240211)) (node (lf 53328528744465) (lf 132506252353737) (lf 3195211) (lf 53328528744465)) (node (lf 3288702989) (lf 136903761928345) (lf 15369109520) (lf 3288702989))) (node (node (lf 900812294115631238) (lf 35737953558553) (lf 1663147) (lf 14362001466)) (node (lf 14429659287) (lf 14564270279) (lf 3277077) (lf 14429659287)) (node (lf 352291) (lf 16443416787) (lf 3440993) (lf 352291)) (node (lf 97318524477583) (lf 8389369885) (lf 126454038577176) (lf 97318524477583))) (node (node (lf 96216999387275) (lf 68723839311931) (lf 7584194609) (lf 14362001475)) (node (lf 84628054252196339615170568) (lf 7315529805) (lf 3326251) (lf 84628054252196339615170568)) (node (lf 1876149) (lf 118211661586583) (lf 3211631) (lf 1876149)) (node (lf 97318524526737) (lf 1859683) (lf 16643981340) (lf 97318524526737))) (node (node (lf 97317584773263) (lf 12953551024) (lf 2007157) (lf 131956428636256)) (node (lf 85837127663781805736280084) (lf 1712209) (lf 3375425) (lf 85837127663781805736280084)) (node (lf 3825606697) (lf 66526963769369) (lf 3375485) (lf 3825606697)) (node (lf 1466419) (lf 6912794663) (lf 15436374118) (lf 1466419)))) (node (node (node (lf 2617434119) (lf 1396146674501730326) (lf 136905372803241) (lf 105565330604086)) (node (lf 10182981059645553156114) (lf 14430052551) (lf 1711436585126035516) (lf 10182981059645553156114)) (node (lf 12953329817) (lf 1728595) (lf 3408215) (lf 12953329817)) (node (lf 12684992683) (lf 9150593986187843141784) (lf 9664692240) (lf 12684992683))) (node (node (lf 2885902347) (lf 66524816023605) (lf 68726792233005) (lf 15435874362)) (node (lf 14429642899) (lf 14027399305) (lf 3391773) (lf 14429642899)) (node (lf 1400995) (lf 16443482325) (lf 3162467) (lf 1400995)) (node (lf 96218677297294) (lf 15034196172) (lf 286748) (lf 96218677297294))) (node (node (lf 11745239183) (lf 68723570860061) (lf 132507057660081) (lf 16107044931)) (node (lf 972865490711134356) (lf 14832738507) (lf 3391797) (lf 972865490711134356)) (node (lf 88859811084653856798556166) (lf 118761685827734) (lf 3391859) (lf 88859811084653856798556166)) (node (lf 132503030849705) (lf 860261) (lf 12214255651) (lf 132503030849705))) (node (node (lf 7674638256168252850316) (lf 581699) (lf 136905641074869) (lf 16107044965)) (node (lf 10738679958) (lf 53331750363153) (lf 3506497) (lf 10738679958)) (node (lf 11879653513) (lf 123709622509769) (lf 3506557) (lf 11879653513)) (node (lf 92484965266054652776169490) (lf 127008828350631) (lf 16644333688) (lf 92484965266054652776169490)))) (node (node (node (lf 10134610055) (lf 12282380454) (lf 9150666052578913616040) (lf 12214640694)) (node (lf 47832447000599) (lf 14430036103) (lf 3350935) (lf 47832447000599)) (node (lf 15101075617) (lf 118211795902611) (lf 3359067) (lf 15101075617)) (node (lf 15906349229) (lf 190221686292506) (lf 95667712540696) (lf 15906349229))) (node (node (lf 13624270987) (lf 33539064487963) (lf 1080994217999302828) (lf 12885450816)) (node (lf 14429905047) (lf 1663051) (lf 3195173) (lf 14429905047)) (node (lf 10773348927599370633250) (lf 1761367) (lf 3342691) (lf 10773348927599370633250)) (node (lf 35737416622097) (lf 1585320401323098144) (lf 475164) (lf 35737416622097))) (node (node (lf 1171595) (lf 12685050028) (lf 132506990543024) (lf 14362124374)) (node (lf 1269787) (lf 15906513101) (lf 3506487) (lf 1269787)) (node (lf 100617059360903) (lf 53332287348809) (lf 3252619) (lf 100617059360903)) (node (lf 106114751766673) (lf 1908965) (lf 12885426211) (lf 106114751766673))) (node (node (lf 3422740499) (lf 630857) (lf 1693419988130267224) (lf 1876092)) (node (lf 1318945) (lf 14027432081) (lf 3195205) (lf 1318945)) (node (lf 32438747504683) (lf 119311441666201) (lf 9663905808) (lf 32438747504683)) (node (lf 4094074931) (lf 127558852591782) (lf 11677417518) (lf 4094074931))))) (node (node (node (node (lf 1138823) (lf 16443154611) (lf 108807456308923179341512744) (lf 11677769774)) (node (lf 12013723795) (lf 1745101) (lf 16712106216) (lf 16107143280)) (node (lf 53328528777233) (lf 16174948497) (lf 3342663) (lf 53328528777233)) (node (lf 3288703019) (lf 136904298930377) (lf 105562780467216) (lf 3288703019))) (node (node (lf 13356032135) (lf 31339772813337) (lf 15906463915) (lf 12214829110)) (node (lf 118207768879251) (lf 7047094345) (lf 3383707) (lf 118207768879251)) (node (lf 1008911880453030032) (lf 5973385237) (lf 3318163) (lf 1008911880453030032)) (node (lf 3154468903) (lf 6510321693) (lf 123155503644696) (lf 3154468903))) (node (node (lf 42333143965709) (lf 1548349) (lf 1974385) (lf 131954281152576)) (node (lf 48932092846103) (lf 5436448843) (lf 3309863) (lf 48932092846103)) (node (lf 1876137) (lf 1540278906820018198) (lf 3309933) (lf 1876137)) (node (lf 62126769446929) (lf 123709823844512) (lf 1875996) (lf 62126769446929))) (node (node (lf 1433743) (lf 1441187618913386528) (lf 203417436569650) (lf 14362312790)) (node (lf 33537319477275) (lf 13960298638) (lf 3506491) (lf 33537319477275)) (node (lf 8486285992611741450374) (lf 66526963769429) (lf 3539321) (lf 8486285992611741450374)) (node (lf 7084346957107568115856) (lf 57731273482279) (lf 15033720928) (lf 7084346957107568115856)))) (node (node (node (lf 1335435) (lf 1499191) (lf 136904835915977) (lf 136351119769646)) (node (lf 14161436819) (lf 1630279) (lf 1711436585663037532) (lf 14161436819)) (node (lf 53330676293657) (lf 123709085524113) (lf 3244363) (lf 53330676293657)) (node (lf 7315365933) (lf 8265118743802991411352) (lf 126453501706256) (lf 7315365933))) (node (node (lf 900812294652502150) (lf 66524816023607) (lf 129757540335786) (lf 15033172026)) (node (lf 118207768879239) (lf 15638012103) (lf 3490073) (lf 118207768879239)) (node (lf 417827) (lf 14832836821) (lf 3490145) (lf 417827)) (node (lf 96768768688294) (lf 68725987057749) (lf 131951596797976) (lf 96768768688294))) (node (node (lf 9731956875) (lf 33539064504349) (lf 7584161873) (lf 15033172035)) (node (lf 119307817394327) (lf 5436448781) (lf 3211569) (lf 119307817394327)) (node (lf 1026919682631073954) (lf 118761685926086) (lf 3285391) (lf 1026919682631073954)) (node (lf 132503030849709) (lf 13060754226330580041762) (lf 1015836) (lf 132503030849709))) (node (node (lf 114910844559503) (lf 12953551008) (lf 8389599349) (lf 136354475212896)) (node (lf 85837127663781805736280076) (lf 62128917192781) (lf 3408193) (lf 85837127663781805736280076)) (node (lf 7046897705) (lf 123709622509781) (lf 3391869) (lf 7046897705)) (node (lf 32439284441139) (lf 128108608643271) (lf 16107044899) (lf 32439284441139)))) (node (node (node (lf 4764917767) (lf 1396146124410372118) (lf 9150666052579048063144) (lf 12214362166)) (node (lf 117108257235091) (lf 15503794375) (lf 3227907) (lf 117108257235091)) (node (lf 15100813465) (lf 696403) (lf 3424599) (lf 15100813465)) (node (lf 12685025453) (lf 6241804315) (lf 10200776728) (lf 12685025453))) (node (node (lf 5033385995) (lf 66524816023593) (lf 13429734148748914294828) (lf 16107044922)) (node (lf 118209782145171) (lf 15638143177) (lf 3490077) (lf 118209782145171)) (node (lf 1466531) (lf 14832803989) (lf 3195235) (lf 1466531)) (node (lf 1450033) (lf 14832795852) (lf 1335324) (lf 1450033))) (node (node (lf 1187983) (lf 68723839311925) (lf 132506789224625) (lf 16643981379)) (node (lf 972861642219094152) (lf 15906480331) (lf 3359031) (lf 972861642219094152)) (node (lf 100617059377319) (lf 118211594469526) (lf 3424627) (lf 100617059377319)) (node (lf 106114751783057) (lf 893029) (lf 12215148598) (lf 106114751783057))) (node (node (lf 7674638256168252833928) (lf 614467) (lf 136355885383860) (lf 16108003440)) (node (lf 10738679950) (lf 62128917192721) (lf 3522881) (lf 10738679950)) (node (lf 15637815465) (lf 136904298930391) (lf 3539325) (lf 15637815465)) (node (lf 100617462112403) (lf 127558852821190) (lf 1015843) (lf 100617462112403)))) (node (node (node (lf 11208351879) (lf 12282380438) (lf 1941731) (lf 15369420854)) (node (lf 47832446984211) (lf 15503777927) (lf 3416479) (lf 47832446984211)) (node (lf 106113677861009) (lf 117661972979858) (lf 3391835) (lf 106113677861009)) (node (lf 1433647) (lf 190221686226970) (lf 100065759117336) (lf 1433647))) (node (node (lf 11476885643) (lf 1414163272303001642) (lf 925799) (lf 117660629778496)) (node (lf 118209782145159) (lf 1486229663507824650) (lf 3227941) (lf 118209782145159)) (node (lf 1384611) (lf 48934106587159) (lf 3178857) (lf 1384611)) (node (lf 62126769446959) (lf 1585320401323032608) (lf 12885426204) (lf 62126769446959))) (node (node (lf 11745222795) (lf 1581121) (lf 132506722107568) (lf 15369683030)) (node (lf 1946378251) (lf 15906611405) (lf 3522871) (lf 1946378251)) (node (lf 127005875364007) (lf 66526963769431) (lf 3375481) (lf 127005875364007)) (node (lf 132504104607917) (lf 1941733) (lf 12886237248) (lf 132504104607917))) (node (node (lf 10134659219) (lf 11953940565911115726914) (lf 1693419988130267192) (lf 131956831289446)) (node (lf 18143888220177) (lf 15101206729) (lf 3227973) (lf 18143888220177)) (node (lf 10994466657705893576714) (lf 136903762043033) (lf 10939924496) (lf 10994466657705893576714)) (node (lf 3825639445) (lf 127008761233574) (lf 105564793733166) (lf 3825639445))))) (node (node (node (node (lf 1204359) (lf 12685058197) (lf 136905372803303) (lf 15369355310)) (node (lf 14161207443) (lf 1876173) (lf 16712106200) (lf 16644014200)) (node (lf 53330676293661) (lf 132506252353741) (lf 3457353) (lf 53330676293661)) (node (lf 3020251149) (lf 123709622395033) (lf 117657408552976) (lf 3020251149))) (node (node (lf 40133315338247) (lf 66524279136309) (lf 1859787) (lf 12885426234)) (node (lf 10268893319) (lf 99135754527527676485877768) (lf 3178773) (lf 10268893319)) (node (lf 1335331) (lf 14564368595) (lf 3375457) (lf 1335331)) (node (lf 97318524510375) (lf 8389369941) (lf 10201374744) (lf 97318524510375))) (node (node (lf 112161729912970) (lf 35738222026805) (lf 7584194665) (lf 136352327729216)) (node (lf 48932092846101) (lf 7315497035) (lf 3244331) (lf 48932092846101)) (node (lf 1482925) (lf 119311441748119) (lf 3342701) (lf 1482925)) (node (lf 91882494582086001678942224) (lf 123709823778976) (lf 15435874332) (lf 91882494582086001678942224))) (node (node (lf 97316511015049) (lf 1441187618644951072) (lf 203417436438578) (lf 15369764960)) (node (lf 51129237069845) (lf 13960265870) (lf 3522875) (lf 51129237069845)) (node (lf 8486322021408760414342) (lf 66526963769417) (lf 3187075) (lf 8486322021408760414342)) (node (lf 8855234388183685070992) (lf 7047274535) (lf 1876003) (lf 8855234388183685070992)))) (node (node (node (lf 1335443) (lf 1396146674501828646) (lf 136904835915945) (lf 11677958190)) (node (lf 29139004497941) (lf 56630687899719) (lf 1711436585663037500) (lf 29139004497941)) (node (lf 53330676293649) (lf 132506252353681) (lf 3342667) (lf 53330676293649)) (node (lf 7315234829) (lf 9150593986187843240088) (lf 131951059927056) (lf 7315234829))) (node (node (lf 2885787659) (lf 66524279136297) (lf 1941613) (lf 827450)) (node (lf 118209782161559) (lf 14564335817) (lf 3522841) (lf 118209782161559)) (node (lf 811043) (lf 16443449557) (lf 3514795) (lf 811043)) (node (lf 96768768688270) (lf 68725987057693) (lf 136349643374616) (lf 96768768688270))) (node (node (lf 9731956871) (lf 68723570860085) (lf 7584161841) (lf 1876035)) (node (lf 720660063086346376) (lf 7315496973) (lf 3162419) (lf 720660063086346376)) (node (lf 1368103) (lf 118761685926038) (lf 3482023) (lf 1368103)) (node (lf 106114751783081) (lf 126459139874978) (lf 11677319203) (lf 106114751783081))) (node (node (lf 114910844690577) (lf 106115489988768) (lf 8389566549) (lf 15033401440)) (node (lf 10805764239) (lf 53331750395921) (lf 3440961) (lf 10805764239)) (node (lf 11879653543) (lf 136903762043093) (lf 3416479) (lf 11879653543)) (node (lf 3959873587) (lf 128108608643239) (lf 16107462768) (lf 3959873587)))) (node (node (node (lf 9597689991) (lf 100617327796375) (lf 8855486620552901755048) (lf 117659958689846)) (node (lf 116560313360530) (lf 127008023060679) (lf 3293443) (lf 116560313360530)) (node (lf 12953329809) (lf 712787) (lf 3490135) (lf 12953329809)) (node (lf 15906250925) (lf 190221686292554) (lf 10200834072) (lf 15906250925))) (node (node (lf 10403045515) (lf 66524816023577) (lf 16175177933) (lf 16643981370)) (node (lf 12282159239) (lf 14564270217) (lf 3522845) (lf 12282159239)) (node (lf 1859747) (lf 16443416725) (lf 3228003) (lf 1859747)) (node (lf 35737416622125) (lf 1843297) (lf 11677319196) (lf 35737416622125))) (node (node (lf 11745239183) (lf 68723839311917) (lf 132506990739664) (lf 1015875)) (node (lf 972865490711134344) (lf 13758980237) (lf 3408183) (lf 972865490711134344)) (node (lf 127005338443943) (lf 1777753) (lf 3506547) (lf 127005338443943)) (node (lf 132504104607919) (lf 958565) (lf 475171) (lf 132504104607919))) (node (node (lf 5570207763) (lf 680003) (lf 134705476960436) (lf 16643981413)) (node (lf 10738647182) (lf 15101206733) (lf 3547567) (lf 10738647182)) (node (lf 15637749897) (lf 123709622509721) (lf 3383707) (lf 15637749897)) (node (lf 98968060313746) (lf 127558852821158) (lf 1335420) (lf 98968060313746)))) (node (node (node (lf 13355835527) (lf 12282282134) (lf 15906660555) (lf 126456051843126)) (node (lf 47832446984199) (lf 127008023044231) (lf 3449251) (lf 47832446984199)) (node (lf 123705863905425) (lf 14228807826) (lf 3440987) (lf 123705863905425)) (node (lf 26941189349415) (lf 190221015138330) (lf 10201022488) (lf 26941189349415))) (node (node (lf 13624369291) (lf 1414163272303001626) (lf 925743) (lf 123158187999296)) (node (lf 7896026202252887867526) (lf 1679563) (lf 3260709) (lf 7896026202252887867526)) (node (lf 1482915) (lf 1540279456911474758) (lf 3342697) (lf 1482915)) (node (lf 62125695688721) (lf 1585320401054597152) (lf 548892) (lf 62125695688721))) (node (node (lf 11745222791) (lf 35738222010417) (lf 1085497268139327664) (lf 126458199326806)) (node (lf 3959660571) (lf 14027415695) (lf 3359035) (lf 3959660571)) (node (lf 127005338427527) (lf 53332287348761) (lf 3408249) (lf 127005338427527)) (node (lf 106114751733905) (lf 2007269) (lf 1335363) (lf 106114751733905))) (node (node (lf 10403094675) (lf 1679561) (lf 1693419988130136120) (lf 136354877866086)) (node (lf 35736342732825) (lf 16174948553) (lf 3293509) (lf 35736342732825)) (node (lf 11745468587) (lf 136904298930389) (lf 95667175669776) (lf 11745468587)) (node (lf 93091568025198314593337364) (lf 1908841) (lf 11677491246) (lf 93091568025198314593337364))))) (node (node (node (node (lf 1335431) (lf 16443220149) (lf 132506789404873) (lf 126455514972206)) (node (lf 12013756563) (lf 1876181) (lf 16712007896) (lf 12013756563)) (node (lf 35736342700049) (lf 123709085556881) (lf 3162443) (lf 35736342700049)) (node (lf 7315234859) (lf 136904298930329) (lf 123154966773776) (lf 7315234859))) (node (node (lf 40134926082057) (lf 35737953558569) (lf 1859755) (lf 548922)) (node (lf 12282175639) (lf 14027399367) (lf 3227925) (lf 12282175639)) (node (lf 319523) (lf 14832804051) (lf 3408225) (lf 319523)) (node (lf 97318524510351) (lf 8389369933) (lf 15369175064) (lf 97318524510351))) (node (node (lf 9731956875) (lf 35738222026781) (lf 7584194641) (lf 12885917760)) (node (lf 84628054252200188107210772) (lf 5167996941) (lf 3309867) (lf 84628054252200188107210772)) (node (lf 1876141) (lf 119311441649815) (lf 3162479) (lf 1876141)) (node (lf 106114751783085) (lf 123709555343520) (lf 16107044892) (lf 106114751783085))) (node (node (lf 114908697059465) (lf 106115557105825) (lf 203416228479026) (lf 126458870415456)) (node (lf 51131384569877) (lf 13557612686) (lf 3350935) (lf 51131384569877)) (node (lf 7046766631) (lf 53332287234073) (lf 3219847) (lf 7046766631)) (node (lf 8855301943827363070096) (lf 6913024071) (lf 15435874339) (lf 8855301943827363070096)))) (node (node (node (lf 89070240874630) (lf 1396146674501828630) (lf 136905372803273) (lf 12214288438)) (node (lf 10182981059645284720658) (lf 12027736542807803314182) (lf 1711436585662906428) (lf 10182981059645284720658)) (node (lf 10805780625) (lf 8855446076609772716176) (lf 3359063) (lf 10805780625)) (node (lf 11879686315) (lf 9150562459341049888920) (lf 136349106503696) (lf 11879686315))) (node (node (lf 5033271307) (lf 66524279136281) (lf 68727060930637) (lf 1876026)) (node (lf 12282159251) (lf 15638077641) (lf 3244315) (lf 12282159251)) (node (lf 1368227) (lf 14564368533) (lf 3539297) (lf 1368227)) (node (lf 96768768655502) (lf 15034196180) (lf 10201563160) (lf 96768768655502))) (node (node (lf 9731956871) (lf 68723570860077) (lf 7583965233) (lf 15435874371)) (node (lf 7969714099905612644488) (lf 14027432139) (lf 3309875) (lf 7969714099905612644488)) (node (lf 30239724216359) (lf 972895731106496662) (lf 3359091) (lf 30239724216359)) (node (lf 97318524493969) (lf 827491) (lf 11678277678) (lf 97318524493969))) (node (node (lf 7674566190327676371080) (lf 12953452704) (lf 8389566517) (lf 15436914790)) (node (lf 87971266216078) (lf 62128917192777) (lf 3473729) (lf 87971266216078)) (node (lf 15637749927) (lf 119311441764505) (lf 3441021) (lf 15637749927)) (node (lf 3691405331) (lf 128108608413863) (lf 16643981347) (lf 3691405331)))) (node (node (node (lf 11208302727) (lf 100617260679318) (lf 9150634525732254580904) (lf 123157516910646)) (node (lf 1237015) (lf 15503909063) (lf 3326211) (lf 1237015)) (node (lf 15100813457) (lf 679955) (lf 3539287) (lf 15100813457)) (node (lf 12684992653) (lf 1558296054108602394) (lf 10939990040) (lf 12684992653))) (node (node (lf 11476787339) (lf 66524279021593) (lf 16175177901) (lf 1015866)) (node (lf 14429642887) (lf 15638012041) (lf 3178789) (lf 14429642887)) (node (lf 368681) (lf 9003002018649834406036) (lf 3309923) (lf 368681)) (node (lf 35737416622121) (lf 1585320401323098192) (lf 12214255644) (lf 35737416622121))) (node (node (lf 11745222795) (lf 68723839311901) (lf 132506990739632) (lf 123159664394326)) (node (lf 972865490711117960) (lf 14832771277) (lf 3424567) (lf 972865490711117960)) (node (lf 127005875314855) (lf 53332287348821) (lf 3539315) (lf 127005875314855)) (node (lf 132503030849681) (lf 1876195) (lf 1335354) (lf 132503030849681))) (node (node (lf 1812127763) (lf 811075) (lf 2039929) (lf 16644874360)) (node (lf 10335993998) (lf 16174948557) (lf 3178821) (lf 10335993998)) (node (lf 1400875) (lf 136903762043081) (lf 83572547584016) (lf 1400875)) (node (lf 1482805) (lf 1044962122311188646) (lf 100067235512366) (lf 1482805)))) (node (node (node (lf 11208417415) (lf 100617260679318) (lf 1941707) (lf 131953610063926)) (node (lf 10268893331) (lf 1035945575462789254) (lf 3514795) (lf 10268893331)) (node (lf 123708011454617) (lf 14363025554) (lf 3490139) (lf 123708011454617)) (node (lf 3288719403) (lf 1810525) (lf 105563317338136) (lf 3288719403))) (node (node (lf 13624500363) (lf 1414163272302936090) (lf 843823) (lf 15369502784)) (node (lf 1253401) (lf 1663115) (lf 3309861) (lf 1253401)) (node (lf 1417385) (lf 1540279456911474710) (lf 3178861) (lf 1417385)) (node (lf 35737416605713) (lf 123709622460577) (lf 14362001436) (lf 35737416605713))) (node (node (lf 1171591) (lf 1441187618913452080) (lf 7852417075) (lf 131955757547606)) (node (lf 10404224881745549475850) (lf 14027382927) (lf 3391803) (lf 10404224881745549475850)) (node (lf 127005875298439) (lf 48934106505241) (lf 3424633) (lf 127005875298439)) (node (lf 132504104607913) (lf 1892455) (lf 14362001443) (lf 132504104607913))) (node (node (lf 12013707411) (lf 1745097) (lf 1693419987324829752) (lf 15436054630)) (node (lf 53328528777241) (lf 16175079633) (lf 3342661) (lf 53328528777241)) (node (lf 11745452171) (lf 123709622493337) (lf 100065222246416) (lf 11745452171)) (node (lf 12685058227) (lf 66527500755017) (lf 117659421818926) (lf 12685058227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x6f60de81c30bf5 0x6f42be81bb0b05 0x1a1e1568288837b 0x1a2617382a705c5) (w 0x1a2e33d843d0c0d 0x1a2c21d843f0c11 0x1a361b485a88d17 0x15417cc2f905c5)) (q (w 0x13ce25084f28d1f 0x1a3633e868d0ccd 0x13b4348c5610abd 0x1a56132847b0d27) (w 0x14a234bc3790511 0x1a6e2af86998ac2 0x137234ec5750ab5 0x1a7e29284dd8aea))) (q (q (w 0x1a8633d82f30b15 0x106234ec69d09a5 0x6417246a382de 0x1a9e16786868d4b) (w 0x56410e46a985ca 0x1ab61d185c68d57 0xb9a357c2470b8d 0xa5c2c546a98d52)) (q (w 0x45c07a46b18b0a 0x13362b284cc8d67 0x83235ac0b901ed 0x92412f46b78456) (w 0x1ae626e84e884bf 0x115235dc11901e9 0x156425346bd85fe 0x1a9e19286a6894f)))) (q (q (q (w 0x149a35fc15b07e9 0xf1a360c56b0ada 0x2a407a46c385fe 0x1b1e03180f28d8b) (w 0x17da364c5e1001d 0x128c2b446cb80c6 0x1b3e296852a8d9b 0x1b4e1dd86d189e2)) (q (w 0xf7433b83870911 0x77c137448987b2 0x1b5e18483c68dab 0x13aa26bc49d09ad) (w 0x98c36cc56b0ada 0x14662ba85188db7 0x127c27146dd8a4a 0x137e2b684de8dbf))) (q (q (w 0x15a236fc6df0a3d 0x1b4c13146e18a32 0x1b962fa800e8dc7 0x3a2edc5db001d) (w 0x175c00745e38bc6 0x12a42a584bc8baf 0x962254c08f0272 0x9ac13784bd8326)) (q (w 0x9ec24c84fe8a97 0xa5c17046e78982 0x1bae0ca826c8dd3 0x98a34bc36f0d2d) (w 0x18c30046ed8da2 0x1bc617a82888ddf 0x11f2379c57509a5 0x13cc13146f58d26))))) (q (q (q (q (w 0x1be637984e88def 0x143a37dc5610a25 0x1bf62ad850f8aea 0x3322e9c5d3001d) (w 0x8ac33046ff814e 0x87a380c63b0c2a 0xd6c310470382b6 0x1492382c6170c2a)) (q (w 0x15b42b547078a1e 0x127c29583ba8e13 0x14ae0e3814a893f 0x1c2e33c85f50c1a) (w 0x1832386c0630359 0x52a385c70b039a 0x52a2f0c65b0bc2 0x1a0a2fac6790bea))) (q (q (w 0x100a385c70b087a 0x1302387c43d087e 0x13fc24cc1390932 0x3ca260c27b03f6) (w 0x734295471180ae 0x4bc099821e8a57 0x1c5603180f68e27 0x135238bc1d504d1)) (q (w 0x84c11e871989be 0x1c760f6823c8e37 0x146a38fc0630b31 0x1c8e28887218ada) (w 0x101434147258732 0xc541cc47278cfe 0x1cae17f86828e53 0x1cb632f84050cb9)))) (q (q (q (w 0x121c10381730295 0xf12397c193090a 0x18c17a82e305a2 0x4bc09982188e63) (w 0xe1c244872f0e67 0x47c135826f08ee 0x81419980948913 0xb8416882888e5f)) (q (w 0x7fc10c4735878a 0x1ce617a87348e6f 0xf0c03dc07b0e5d 0x14aa397c0d701aa) (w 0x14ae399815b0e6e 0xcbc102807d0129 0x29c37f872f01e2 0xfe203ec11f04d6))) (q (q (w 0x56c0d8409582b6 0x92412385ca8dff 0x16d412b860c8e5f 0x1cee2e7800e8e67) (w 0xd32389c713001d 0x1cfe1b7873d8632 0x105a0b1c12f02c5 0x1d0622c8457055e)) (q (w 0x120a3a1c20303e9 0x116a3a2c3d907ba 0xc3a3a3c2ad0566 0xb9417382ad059e) (w 0x17fc1ad860a8e93 0x17041d4866c8e97 0xf6c16c84388e9b 0x9fc141830e8e9f)))))) (q (q (q (q (q (w 0x157c235847c8ea3 0xa6c1724753893a 0x1d5e0dc82648eab 0x153a2a9c5610aa5) (w 0x11ac24745618aea 0x126e24d856b0aeb 0x1d66130856b89d6 0x123c3adc6d904c1)) (q (w 0x1d7e2b684d48ebb 0x1b342a747618aa2 0x123c24e856e8a9f 0x2c4007449d8abe) (w 0xba4172455f816e 0x1d8e384855c8d9b 0x8f23b2c1d508ad 0x1d9e0f682610d72))) (q (q (w 0x15423b4c36908f9 0xad401445518ada 0x1dae153829e856b 0x11923b6c02105c9) (w 0x1c64109476f88d6 0x1a7423f47718476 0xb9c3b582e28ee7 0x1dd60f6820e8ed7)) (q (w 0x128e27484a309a6 0x6c2269c24904c2 0x16b23bbc12f0262 0x9a23bcc2290456) (w 0x5040ef877b84b2 0xbf4144477d827e 0x128625084e48eff 0xf32272c22f0ed1)))) (q (q (q (w 0x15a21e6c13507ae 0x17c07a476989ba 0x1e0e15f82e68f03 0x8323c2c22b04c9) (w 0x7b423347198e32 0xec01b80f28f0f 0x6440c981ac8f13 0x1e360b681ac8f17)) (q (w 0x6c40b6801f02c9 0x101c22a478f835a 0x1e4e21684548f23 0xf023cac5650a0d) (w 0x18c39d479785fe 0xff41fb479980be 0x18240dc858c8f37 0x1e7e0cd81bb0f3b))) (q (q (w 0x86a3cec1bd0f39 0x8bc32247a183d2 0x17c00f80f68f47 0xa441b582888f4b) (w 0xd423d3c353069a 0xb9a3d4c3710522 0x9442dd47ab852e 0x1ebe19582888f5b)) (q (w 0xd423d8c06305c5 0x5cc20b46a78d4e 0xa223d9c45508b2 0xd4a3dac36b06e2) (w 0xe0c14447b78532 0x146e3af851a8707 0x1d7e235836108f9 0x1bc23dcc17f0361))))) (q (q (q (q (w 0x66437542fb85f6 0x18c17346eb8e9e 0x1eee17f82e08de3 0x3a2cbc597001d) (w 0xc24144413b8276 0x1ef602380f28613 0x1efe1e382d70785 0x1f0607980810d75)) (q (w 0xf0a373c6e70271 0x16fa3e1c3c5055a 0x1bb41dc47c581ba 0xebc14183b08ddb) (w 0xec617983bc875f 0x86a3e3c3f10799 0x146c10747c983e6 0x146e18a81ed0732))) (q (q (w 0x1f2e15782a707f1 0x9823e6c25704c1 0x77c22b46f58dea 0x159428382ba8f9f) (w 0xa2227bc27b09ee 0x116a1c2c38506fe 0x11fc283c1b307fa 0xe0a3e8c23504ca)) (q (w 0xc14184438386fa 0x1c400a802a860b 0xa5c1a9430980e6 0x1f561d0839a8fa7) (w 0xb8a3c6c78d0361 0xee23ebc03d006a 0x15523ecc3990dba 0x1f6e28f84610a5a)))) (q (q (q (w 0xaec24b84e70a19 0x43c07a47dd8002 0x144c34c83b88fbf 0x1a6607f85b48a27) (w 0x16d20eec1dd04dd 0x13fc13d47e18746 0x1f8e36c849089ff 0x136a28ac52d0a29)) (q (w 0x841a644db89ea 0x7417047e58696 0x94411e47e785c6 0x1fae029857c8fd3) (w 0x1f9e17087e7053d 0xf023f6c3550771 0x7c0b147ef86e6 0xf023f8c2190436))) (q (q (w 0x9ba3f9c2db05b2 0x21410d47f583c2 0x1fe620684868fef 0xfea27dc4fb04f5) (w 0x1a8c1fd47fb8536 0x101424046a387e6 0x157e2e7855e8ffb 0x10522e7c2bd0fcd)) (q (w 0x11a424547ff82de 0xd0438383b69003 0x13f627e827a9007 0x1faa402c1190f7d) (w 0x4142da47eb821a 0x147e296851e900f 0x9a2404c69304c1 0xcac1e3480b8486))))))) (q (q (q (q (q (q (w 0xff422b480d878a 0x20461fe8478901f 0x1152409c2970695 0x8d437a4815880a) (w 0x7d609981f4902f 0x11d20b0c12f02c1 0x4c40c0447587ba 0x59609781648303)) (q (w 0x104a1eec3dd08e5 0xf6420a441387b2 0x10661ec8418882b 0x105a21cc3db0871) (w 0x4cc3a1441787b2 0x1d0e12d879c88e7 0x5ea3ccc0590f31 0xf44201417b8252))) (q (q (w 0xaee13982ba8807 0x10ca095c12b03e1 0x49c0a841f187a6 0xa3e138828e82a3) (w 0x1c3a096c12d0795 0x28c39f43cb87a2 0x10ce02b87b88147 0x1f72387c7770f1d)) (q (w 0x9f439c473f84e6 0x125624a80008e73 0x224bc4970001 0x12dc09c40018926) (w 0x12de25c81388927 0x4e225cc4bb0271 0x13440fe4139897e 0x9ee27c827a83fb)))) (q (q (q (w 0x1102152c5050549 0x151c22044bb8a92 0x12c62b684b08883 0xa920fec56d03f9) (w 0x14b425542a58a9a 0x12ce29684b28957 0x12d2256c4f50959 0x159429844b589ea)) (q (w 0x11062b28440897f 0x1422268c5670a65 0x159c25b44f58ace 0x9ee2b3827a896f) (w 0x227cc5590a69 0x156425c40018ab2 0x13ee2ac84fa8973 0x13f224ac5230929))) (q (q (w 0x139c26444fd8a46 0x125e27384968993 0x3a097c12f001d 0x4d4007413d827a) (w 0x496092800e826b 0x3a098c131001d 0x177400741338266 0x14162f4800e89cf)) (q (w 0x3a284c5ed001d 0x17c400745238b66 0x3e2bd800e8a5b 0x52a003c0070295) (w 0x340a5400b8016 0xf3c13b812c801b 0x52e1428738825b 0x1fa21e7c28b05c1))))) (q (q (q (q (w 0x1c099453181ba 0x91c13045338016 0x151e06e85b48a6b 0x1f322a4c39f0732) (w 0x1004373454d846a 0x1bf419f43ff87fe 0x136c107455988fa 0x159e12a84988acb)) (q (w 0x37424886e10735 0x1a8a2b6c2510752 0x1f4a2bdc28b0792 0x1f8c13145b38622) (w 0xc6e042831a8bbb 0x11fa2f4c4970a71 0xff42f6c2650d26 0x17c622c84550366))) (q (q (w 0x2c00680070e75 0x1bf600280e08dcf 0x116429081b30ded 0x6cc2ee46f7885a) (w 0x101422a845b085a 0x2cc05d873a8bbb 0x1dde0b682188e73 0x1e3e230854f0915)) (q (w 0xcfa3cec6e10731 0x1f761cc87cd8e46 0x123a2acc0990ab1 0x1e7612880dd0f3a) (w 0x17e23f4c8130bfd 0x11ac40cc3150f3a 0x1a2c3f4881b8c16 0x16d4193832b073e)))) (q (q (q (w 0x1fa630282890c1a 0xf1c20f80ed05c5 0x17fc3d382ff0f66 0xc9c195839f1036) (w 0x1814144860d0b6a 0x20642ff47e98fd2 0x182c23585b5073e 0xcac3f488130c1a)) (q (w 0xc9e3028289064e 0x123c298845f0731 0xcc4242832688bf 0xc9e30282890656) (w 0x1fa6173828b0685 0xea412b86db091d 0x15342cc46db88d6 0x6f42b9811d09e6))) (q (q (w 0xea412b86db091e 0x153607c846b0bf6 0x4ba40cc099067d 0x41c132481b8036) (w 0x13cc180857d037a 0x8d4235847d0ac6 0x8bc2ac481d8bf6 0x127624e847c8ab3)) (q (w 0x207e23583a904ae 0x150a410c46908c1 0x62c411c1f109fa 0x17a62f4812c904b) (w 0x209e19e83e708c1 0x3d201cc0390e75 0xf439d404d809a 0x205e1b088169053)))))) (q (q (q (q (q (w 0xb9a415c1130d89 0x3d41a480b71052 0x1832414c79901e6 0x18242da81190a9a) (w 0x1cfa416c3c30f2e 0x20b4305482f858a 0xea43ce482d864e 0x9ac0c981e48f3b)) (q (w 0x90c135483184de 0x15a423c8445091a 0x15ec23048338ab6 0x20cc2878561067a) (w 0x1814345860d08d6 0x18322bdc6090c16 0xbfc304857b103a 0x17fc1aa860b062a))) (q (q (w 0x20b41bf859906d6 0xc9c1e286050512 0x8d440f85b48af7 0x15ec08c85fb0c1a) (w 0x20b41aa837f0b32 0x15ee30586050512 0x17fa40ec45304dd 0xc441a6481f862a)) (q (w 0x20ce2348484905b 0x204c40f4835891e 0x121423483290f3a 0x117a40fc37d0b6a) (w 0x1a2a22fc3a901ba 0x1e5c30685f9103e 0x1814144837d064e 0x22c3fb43278af6)))) (q (q (q (w 0x1f6e3ed83948af7 0x1bb2373c6050dcd 0x5ac20147f7820a 0x100e054834c82d7) (w 0xd441a580850639 0x123c0c581f0903f 0xff43c948378916 0x9b241cc4790916)) (q (w 0xa9c22a483b83c2 0x2a41a842a78556 0x20fe0f0845a907b 0x9e423c816b08f9) (w 0x1b041dc416b906e 0x1b441dc4841891e 0x150c41b484384c2 0xaac1fa454389fa))) (q (q (w 0xa741a8484587f6 0x211e043821a853b 0x35a424c3050789 0x1ee13580d500f6) (w 0x356424836b0785 0xa5613f8295103d 0x20e638486911071 0x1c2424784690905)) (q (w 0x177417483bb0a4e 0x12e4262817a8bbb 0xa7605b829c898b 0x1772425c0b706a1) (w 0x1b0424845dd880a 0xeb412886c18776 0xfcc0118160909b 0x57c10e484f87ea))))) (q (q (q (q (w 0x2c439d4851816a 0x1f963f2834d10a7 0x21561bb836d0511 0xeae1d58357076d) (w 0x215e1c483810511 0x121a42cc26f0bf5 0xb5c343485b880a 0x103c24346878656)) (q (w 0x217e21a845490bb 0x872430c24904c1 0x2b4243835107de 0x2196124826290c7) (w 0x1212433c2af090d 0x4b4410486988e2 0x21ae20884869043 0xc9a436c18f03c5))) (q (q (w 0x1fba193c27f0506 0x11d23f7c2cf05a2 0x1bb2437c4150282 0xc1442f48718492) (w 0x21ce3fc884e90bf 0xef243ac2490bb9 0xba43c946d18da2 0x14942b483b70916)) (q (w 0xae41e747938742 0x63c01b8180879f 0x1a2c21a84590856 0xaf437482e3079a) (w 0x117e128845e831f 0x146438485f90b6a 0x14bc29285270942 0x63c17483b710ef)))) (q (q (q (w 0x21e61aa860510aa 0xa2c43dc05305c9 0xe6428e86fb067a 0x151e2fc83150a8e) (w 0x146419e83cf0729 0x40c2da43cf8a1e 0x14941dc85470afa 0xd542ff8315079e)) (q (w 0x26411c812a90fb 0x11bc1f3859908ce 0x122c248828f0702 0xb1428184cf0512) (w 0x125c24a82c104f2 0x4c03b80330e7e 0xcf419f83950732 0x143c28c85610e12))) (q (q (w 0x11be1db85250a4e 0x17fc18a887d05d2 0x17342fe860510f2 0x180430682b306aa) (w 0x21f621a8288899f 0x18241c4838108aa 0x181408482f30b32 0xe242a3857c8713)) (q (w 0xf3c29283b9076e 0x11ba1c4c31506aa 0xc541c482e9055a 0x17f430288790bfe) (w 0xfca1c4c3550b9a 0x14c079446f852e 0x180426783888a8f 0xaa43f343898c1a)))))))) (q (q (q (q (q (q (q (w 0x9e414744cf85c2 0x1dc24b873f0a06 0xe64009803304f3 0x125e19f833d072a) (w 0xedc292850f0a32 0x21e6058873c8a07 0xb8c14882890f32 0x1f923ccc60505c2)) (q (w 0x5823f2c3950622 0xb941fd80190e72 0x1ce614b840d06a2 0x21a60ed88690dcd) (w 0x21a42fd880710c9 0x6cc3f2852109e6 0x217420884590512 0x107c15f87390d16))) (q (q (w 0x17e43cc82b9084a 0x1ce60c7860d0c0a 0x7160e284b70995 0x12de14c86a506a1) (w 0x1cea265c739090d 0x157a027c04f0096 0x1d4402782e7057e 0xd4419483190ffa)) (q (w 0x157e4098297103e 0x1a9617488770775 0x1a9407c810d10b1 0x121c181857d08a6) (w 0x1804265855f0d16 0xaea265c60d0712 0x25c078455f8f2a 0x364170828b0686)))) (q (q (q (w 0x38c2da473981f2 0x122a071c60d0922 0x13dc162873b9066 0xd641ab80330f2b) (w 0xf3c38483950732 0x180c29285270a32 0x11823f2c3150bfa 0x10bc39d48079066)) (q (w 0x120242cc4050c12 0x216425d842f1002 0x4b429b84d109fa 0x14642a98569100e) (w 0xf7c2fe86030a3a 0x12061db83590756 0x14443848859090d 0xae4019873909ee))) (q (q (w 0xd6424083950732 0x180c1d583bb076e 0x1ce63f283150bfa 0xbbc27d846d0f1d) (w 0x13e425d812d088e 0xcc15d850b09ea 0x180c1ca83990586 0x111c39d42c38bfa)) (q (w 0x1ff4268882085df 0x13d61ef86090976 0x14642a9856905de 0xc5439c82c30a3a) (w 0x9e2161c60d07be 0xcc19e833f0026 0xd641ab879484f3 0xe541cc803304f2))))) (q (q (q (q (w 0x149c28785190e12 0x17342fe86030a4a 0x18341ef83150c02 0x25c03387e884f3) (w 0x121419a80d101ae 0x158427a8443061e 0xa2407185690a1e 0xcc27b82c1058a)) (q (w 0xe541cc85990572 0x120407c835906ba 0x9e41d583bb076e 0x180c302860d10ce) (w 0xba418a86010bfa 0xe2426585ff0586 0x20cc3ed40e38c02 0x147437d833d07ce))) (q (q (w 0x150a13cc315072a 0xb0e2fe86031066 0xeec16182c90e75 0x17ec3f580f48587) (w 0x115422c841110d2 0x25c419848b085a 0x3e440383e70686 0x15a413c83590586)) (q (w 0xc8437d85530a4e 0xa2428e87210a32 0x1f9c15c82bd072a 0xc54302860d10ba) (w 0x17fc303843b0d16 0x124411c85f884f3 0xa3423384f7058a 0xc842fe860307ce)))) (q (q (q (w 0x181417e82f70512 0xd643ca42398066 0xe640198239067a 0x14642b08709072a) (w 0x180c29285270a1e 0xa2419083150bfa 0x8e630282fd05ee 0x4342fd881d090d)) (q (w 0x8e4306428d81f2 0xc0c2be828d0776 0x181c345827905d2 0xe2426585ff01c6) (w 0xd7440c40e38c02 0x12dc01c82e48473 0x214a01cc2970dd2 0xe5418883530032))) (q (q (w 0x1a641dc85250a32 0xaf415f86970b32 0xa5c37482e50572 0xa3a13cc3550c0a) (w 0xa3619f833d0026 0x112c23c846b0c19 0xf3c292855b076e 0x9e42ff828f862a)) (q (w 0x38c305860106aa 0xe404283508587 0xa3a01cc813052e 0xb0c01c85ff0e96) (w 0xe6071860b0c02 0x11ac23c84450915 0xb0e18a8496851f 0x1c24348828f0c19)))))) (q (q (q (q (q (w 0xd541db85270a52 0xbbe17486090c16 0xc64027842505cd 0xa5440f86a30ea2) (w 0x13e3028813052e 0x17fc3a583150a05 0xe417482ef009e 0x18042e685fd07be)) (q (w 0xe6345860901c6 0x14fc306846b02d5 0x1c2434884410a76 0xba41db85270a52) (w 0xf7c221835504f2 0x122c1628836809f 0x11843ed85530ade 0x12ec29f84d1025a))) (q (q (w 0x5ae306846b0882 0xf7c02788130622 0x20443c9404f8886 0x149c41c852884f3) (w 0x1a6419ac3b905df 0x18140c786970b32 0x1b9a1c4c46b06aa 0x1f3c0ed81e90412)) (q (w 0xf842fd845708c6 0x10b4121824907fa 0x1a44245848f08f2 0xcb419785610e12) (w 0xa2429285270a52 0xba415682f7076e 0x17e4306846b0712 0x181c30583550c0a)))) (q (q (q (w 0x9fc148881e8413 0x1ecc20f87988523 0xcbe1048605031e 0x166405188290805) (w 0xa2435280f90d32 0x1814306832f05ee 0xdc17140a38412 0x82414880a2865f)) (q (w 0x9e2027c60b009e 0x158441340a38ab6 0xc5423580a30a1e 0x110c0b5860d0413) (w 0x13c2ff874b062a 0x38c30586010072 0x1c24348828e8073 0x13e1db85270a52))) (q (q (w 0x38e23f844d04c9 0xee20b5c7a108c5 0x9ec28042798d36 0x122c3b18478851f) (w 0x11ac02784470896 0x143c28c82c2809f 0xc541e743898a4a 0x110616887ae8757)) (q (w 0xbe2226c2bf05c5 0xb4c22a42f9857a 0xb4e17b84050dd2 0x1dfa240c2bd05c1) (w 0x9f42e7449785ee 0x13d601e80f28997 0xe241dc44f985ce 0x13ee03280288713))))) (q (q (q (q (w 0x204a14dc29b05cd 0x140614b8351010a 0x140e04480810fa5 0xe601c87e10c01) (w 0x142e1f982b30d45 0xa2229dc16d02c1 0xc5419f42d985b2 0xa5c34b883c8afb)) (q (w 0x173e18a833c8b9b 0x3c2300c46b0de9 0xa2c3dd4603815e 0x1a6615e86e88c0f) (w 0x1a2a34dc2bd05c5 0xbec1b982970f66 0x1a963028039064e 0x1284390845f0bf1))) (q (q (w 0x173c2b485170a22 0x1a942ff8315079e 0x9f40a582db0516 0xf1c1e283550766) (w 0x181401c832705f6 0x1b9e2da860d0752 0xbec37ac6990d15 0x1ce63028039064e)) (q (w 0x1ce424084350d49 0xc9c17d83710f6a 0x1a6a352c6050072 0x11641c1874300a6) (w 0x11ac0d9842d0c16 0x1ccc24782630922 0xf3c2fd84e90ad2 0x1a942ff83150232)))) (q (q (q (w 0xe419382fb06aa 0x16d430683a90c0a 0x63a1e7c6e701f2 0x181401c832705f6) (w 0xbec1e783c10766 0x63e01c8605064e 0x152406e86df047d 0xfac21585f902ee)) (q (w 0x18242a6860b090e 0x9f43f382e10fe6 0xf3c1e083b305a2 0x1ccc302832705f6) (w 0x1b9c18a81190bf6 0x63c2ff85b50c1a 0x6cc36d45498072 0x152442d84590c16))) (q (q (w 0x63c3f381190bf6 0xecc13e87f305a2 0x1b9c07c83cf0782 0x181401c832705f6) (w 0xa2201cc60d0b6a 0xb6c22a418f8662 0x26428d43278512 0xb6c40a84ce879f)) (q (w 0x10141f942d185a2 0xee424d8526899f 0x146e19684748937 0x40c42045498906) (w 0x29c07a454d875a 0x181602980f48bf3 0x18261dc87530a51 0x1a9615981730831))))))) (q (q (q (q (q (q (w 0x4ba36dc0dd0731 0x48a373c01f010a 0xe8c2db473380da 0x1cee02c85d28e73) (w 0xe223a5c3a110e1 0x1d425447538742 0x624062832303f6 0x3ac074839902d2)) (q (w 0x12d428c826104c6 0x91c297852509e6 0xb2c19184c0818b 0x3ac07481690312) (w 0xb2e18a87d88313 0x1882191c43d0d95 0x2a42cd44a9846a 0x1d8e01d81308983))) (q (q (w 0x1dfe1d086d310c9 0x188438283690981 0x94424844c1876a 0x1e4e3f188648f1f) (w 0x210a3cac46b0c41 0x124a3ccc369046a 0xe5a3d7c1b5036e 0x4e21cbc3bb0dba)) (q (w 0x1a3a0dac1b5036e 0x2c2e941b7857a 0xb92347c61b001a 0xe9414747cf8646) (w 0x143c161828d074e 0x14ea146c3150a32 0x187a147c01b0352 0xfe4147845b0646)))) (q (q (q (w 0xacc15682e50c3a 0x1b2c35443a58552 0x10fc154827f0c36 0x10fc36543a5874a) (w 0x9442a643a78c3a 0x11ac1d083348a77 0x1f661d187d8866b 0xa32347c0070d1d)) (q (w 0x28e23580a30412 0x42c2bf883f0c21 0x185434b859b0212 0x11e41fe82a30146) (w 0x122c1db856f0d22 0x186c1d0833505de 0xd5430c85d10c26 0xeac2b440a388d6))) (q (q (w 0xea42db42098916 0x1ed430a8209051b 0x188c23580a30c2e 0xd5430d842d086a) (w 0x9c04880c88413 0x12e404b845f046e 0x7e41a985430256 0x118c18883170626)) (q (w 0x1334253812d08c2 0x20dc29f8541097e 0x1ed41ba82c10b36 0x18642e886130c36) (w 0x123c245818b06aa 0x1a642e6402788d6 0x7842bf81090b36 0x92430b8611066a))))) (q (q (q (q (w 0x1c24146848f004e 0x12b425085190ac2 0x11e42b1855b0aba 0x11643d983fd07be) (w 0x11dc104846b08aa 0x110c1d283550c36 0x2152013c60f0c46 0x186c01386210902)) (q (w 0x115420283a6804f 0x24617082e5083e 0xf241fd828f05c9 0x11e42ad856108c2) (w 0x115422c87b307fa 0x244310820908d6 0x188c0138615062a 0x9e1d283550c36))) (q (q (w 0xe22048c1d304dd 0x1f3c30f40c98e72 0x75c0d64027804e 0x188c3bf860e8257) (w 0x6cc0ea8611021a 0x10a40d641f985d2 0x18c37881f90413 0xc0c2bf82ff0c2e)) (q (w 0x1cec3c141f9804e 0xd4c05b80b10ba6 0x143c28c82c30c2a 0x188c1d083b70a4a) (w 0x184c0fc85f7087e 0x185c17483550ba2 0xbdc144832505fe 0x7e630d83a5004e)))) (q (q (q (w 0x18442cd810b0efd 0x1a8c0d981d30702 0x1094311860f035a 0xe941da830f0852) (w 0x10ec30e802705d2 0xa0c21e85f705ce 0x7e430f83230d52 0x1f341ce42378c36)) (q (w 0x3d418a80d9012e 0x1ed41df861501e6 0xa0c15c82370c2e 0x187c19186a905ce) (w 0x9c1aa861b03f2 0x7e622881ac804f 0xb9a11bc43d0bed 0x5940d8428d80b6))) (q (q (w 0xa8e0bf828f8f1a 0x16da160c3a1076d 0x1c2428b84a108be 0xb0e2e785110e42) (w 0xbbe013828b06aa 0x187414b82c30c29 0x188c013828b06aa 0xdcc3d942c38c1e)) (q (w 0xc5e17f84cb086a 0xc5c3da82ef0c29 0x183c31183a50c36 0xb0c21d861f07be) (w 0x1ecc21680a2862f 0x28e31083a50c36 0x9241fe87650c21 0x1c24348848f08f2)))))) (q (q (q (q (q (w 0xa3c29385290842 0x28c17482df0582 0x215414c862108d6 0xd5430d82ef0c2a) (w 0x187c1ef860f004e 0xb0c21f85f70876 0x188c18b86170742 0x10ac0d38458804f)) (q (w 0xaf417b843505c6 0xf3430f85f7004e 0xb0c1ef843b087e 0x173c18a8724804f) (w 0xdf442f83828147 0xb0e0eb81ae8583 0xb92177c2490c01 0xc9418d431780c6))) (q (q (w 0xee436e83948637 0xe3413f83908647 0xe3630d868e866b 0x187a1c8c3010789) (w 0xf1a11bc1d3046e 0xadc18443a5804e 0x592039c07302ea 0x454137430982de)) (q (w 0x1494287857c874f 0x129e0f68462876f 0x12b6243886f0909 0xd4225cc2fd05c1) (w 0x178a1a5c34b0dce 0x20c09944cd816e 0x150635382e48a7f 0x150e14c87b70de2)))) (q (q (q (w 0x8722e6c2970e91 0x4bc0d845f782b6 0x2dc2a146198262 0x754091454380c6) (w 0x13e602c84f88d1f 0xfcc1fd816f02c1 0x1a9e0f6820c8d33 0x2c436ec50301e1)) (q (w 0x1c6638c823c8dcf 0x1c962d080b10b2d 0x1a6239cc29707f5 0x7d410d4699852e) (w 0x1cee10e81630282 0x19da3b2c1ed08c9 0xf3421547838e8a 0xf64237866e8f6f))) (q (q (w 0x15043e947cd87ae 0x78a2a0c2970f56 0x6c10e47cf8606 0x6e443247db8e76) (w 0x2d405786c88fc3 0xc00480bc8fc7 0x1fa63f180f68fcb 0x87410c80b50a7d)) (q (w 0x1fce20283f48fd7 0x50409f816d0ef5 0x86c10c80b502c6 0x200617e829e8ef7) (w 0xf123aac05f0ea9 0x1d1c43e48078882 0x2076155829e9033 0xa7a40fc1ff03e9))))) (q (q (q (q (w 0x103c22a48218552 0x20ce1d683b89053 0x18bc00580070bad 0x29402e80f4906f) (w 0x4c409781aa9073 0x206a41ec00b000e 0x206e0d681ab006a 0x20f241bc00d106d)) (q (w 0x342ed483d801a 0x20fe31f80070016 0x4f2429c05d0bb5 0x1e7242cc05700ba) (w 0x21a618a886788d6 0x11f2429c05710a5 0xc543ce427984f2 0xe841d185ca90df))) (q (q (w 0x21de08980f490e3 0x21f62e483690b25 0x3a43fc08b03e9 0x220602e805100ae) (w 0x87a02ec05d01ed 0xc64144488382b2 0xf0c3df83b28633 0x144e289857c910b)) (q (w 0x221e13e827f0765 0x1f0a3a6c8710e99 0xc2c14447c3910e 0x7c0d74307860e) (w 0x222629f830b8032 0x120c24282b30ffd 0x9fc3ff84869117 0x22364458475065a)))) (q (q (q (w 0xf02447c40508ad 0x3743b34305860a 0x22461d083b88ecf 0x1562449c40d07e9) (w 0x101c144455986c2 0x1541714895886a 0xd842ce48978602 0xd842cd48998c6a)) (q (w 0xc5436d489b8c42 0xc011834a913b 0xd6c1b085a2913f 0x16b41ae866a9143) (w 0xda42d048a19142 0xabc0c748a38cae 0x63e1e387bf0786 0x6b23dfc20310fd))) (q (q (w 0x21fe157841508a6 0x1982452c3150739 0x862451c8a11146 0xdc0d548a78406) (w 0x22a604181f4806f 0xa2455c21d0432 0xdc0d748ad8562 0x9f41c286d6806f)) (q (w 0x120c19688188daf 0x5bc0d74819890e 0x21fc17248af82e6 0x121c451481d903a) (w 0x132428648b186aa 0x22ce3da83c68a1b 0x1b8e12381050dc5 0x174e04f80a50ba5))))))))) (q (q (q (q (q (q (q (q (w 0x1ffa18dc3450635 0x2e43f1434587b2 0x174e05385d28fc7 0x20a2299c00d0a65) (w 0x2ec44142fd85fa 0x1fa635a87e88fff 0x52a414c3db1129 0x9cc27b414b8506)) (q (w 0x63e1ec818e89ef 0xffa441c7451115 0xddc14843d187a2 0x1e66085879887ff) (w 0x31240ec78d1039 0x18bc41b40c581ba 0xe8c06e82ca906f 0x1bf600186fc8597))) (q (q (w 0x222e01183ef0611 0x1f2244ac3830909 0x200437848b5815e 0x7fc10d48018f62) (w 0x22e604381f4916f 0x22ee0fa800502c5 0x22f61ec83db08ad 0x1400c881f042d)) (q (w 0x23060ad8882917f 0x87410c8083103d 0x230e07f85ba903f 0x1062462c03b1035) (w 0x3220cc3f5108a 0x211c3014845916a 0x1b842ba48c7815e 0x29c07846e18736)))) (q (q (q (w 0x232e0ab88aa9193 0x23363f58159025d 0x233e05780b50c31 0x1aca468c2070905) (w 0x80c10d46b380a2 0x9442ba48d38906 0x235e006861891ab 0x5660ac80b5042d)) (q (w 0x1c005800d0a59 0x2d410e48d98cee 0x2376057884691b7 0x1dae00182bf0ed5) (w 0x233446788dd0e29 0x15f432b48dd80c6 0x2386235866291bf 0x12123a8c7510715))) (q (q (w 0x152424348e386da 0x2396056821a8a93 0x1c005800d0269 0x56c20c48e787ae) (w 0x23ae006812e91d3 0x11ac34148ed8016 0x226e44d861491df 0xb9214dc0610535)) (q (w 0xa2c3cd48f18046 0x6c00c821c8f37 0xabc156848691e7 0xabe059821a855b) (w 0x15d247ac15b0431 0x10442a4454f8a9e 0x23e6206854891ef 0x9bc1e1817100f5))))) (q (q (q (q (w 0x2e42fb411f823e 0x23f62b5826291f7 0x1c9619c80b70e49 0x86238fc43d0e3d) (w 0x101442748ff83e6 0x240e21f85049203 0x3a482c43f0cb9 0x15da483c5230206)) (q (w 0x3a484c10301fe 0x1c282490b8016 0x2436337800b001a 0x98a487c30308b5) (w 0xc40bd49118376 0x1d92489c23b047a 0xe4c2474765862a 0x1544384823d08ca))) (q (q (w 0x63c243439389be 0x44c0c7c387090a 0xac403380288aa3 0x1e7c0de864280cf) (w 0xac601b87ea837b 0x3ca095c0510255 0xecc18249158232 0x196c3dd82890552)) (q (w 0x13f417683ba860b 0x8c42b881390d9e 0xd941b1875d091e 0x94c2b34139821a) (w 0x159e0ae87fa8463 0x12620a8c01102a1 0x129a112c22d044a 0x14407944a791c2)))) (q (q (q (w 0x1fee0bf81ac8f77 0xeea48bc8ff1155 0x16c0d649198742 0x24761d0875c9237) (w 0x224a48fc4050905 0x9fc182489382aa 0xf1a13fc2ff0fce 0xe7c3cb43058602)) (q (w 0x2384300875d06aa 0x25c06c87148fcf 0x1bcc26e8775047a 0xba43d8492183da) (w 0x1b3c3ea83bb0572 0x1f1411e84e30a3e 0x44c1e347d58742 0x16fa492c2ff1247))) (q (q (w 0x1442c289278202 0x24ae01d86c89253 0x24aa496c8390b41 0x24ae04081ad0616) (w 0x924130892109d1 0x195c12487d49243 0x1c0411485a10aa2 0x18540f6863b1242)) (q (w 0x8a449686c88fab 0x135c0d887750076 0x8f438d84e1029a 0x3cc04b80d90102) (w 0x1f5407c892901ea 0x185431d824903da 0x9442df47d58c52 0x5dc0a687709243)))))) (q (q (q (q (q (w 0x10ca3b8c1ad035e 0x944070871b029a 0x3d42df8097013e 0x18a408886c70f8a) (w 0x14c42df492d80c6 0x2462497c1ed0942 0x109c0d8491985e6 0x2f4010801f07f6)) (q (w 0x195c08c87c10d76 0x24b4497852f1232 0x197c21d865d00c6 0x1f540e9858503aa) (w 0x24be314861503da 0x135c1dc80c30d4d 0x8ec27184e10d9e 0x6bc3b88177029a))) (q (q (w 0xeb41288063035a 0x44432b85bf0b42 0x18a413781ed0232 0x30e49787d50c2a) (w 0x3d404087e501c1 0x3e4031892d01e6 0x18543ea81ed0186 0xbd41c240c38c52)) (q (w 0x1f560ff87168ee3 0x34406680170569 0x10ec32e4017840a 0x24b61d186da8fcb) (w 0x1e02497c857090d 0x24ac0794931814a 0x36438e492b81ea 0xf141bf83069267)))) (q (q (q (w 0x137438e43078786 0x161249ac26309d2 0x1dcc353493783ae 0x9ba3b9c14d07fa) (w 0x30c33149398222 0x24ee1d088748187 0x10f421f865f0cba 0x205420d8872927b)) (q (w 0x197439682ff0582 0x196c21e843f0cbe 0x4142df48738bfe 0x198c470891c927f) (w 0x18a433182490cae 0x1c0448ec657127e 0x24f24a0c63b0cc2 0x25042ff893d927e))) (q (q (w 0x198c06186290cae 0xe7c24e49418c76 0x3e41e383c506aa 0x198438088e10fce) (w 0x127617f86630c76 0x127439682c110b5 0x10f421f865f0cba 0xa2224ec5ff0cb6)) (q (w 0x1c0622c874705b6 0x2502039c07308b9 0x30c31d8249093a 0xf2a22ec6290cc6) (w 0x156c23e847b06ca 0x14f409684a70ac2 0x177c32c84990a72 0x198c126824f087e))))) (q (q (q (q (w 0x53c106424d91c2 0xd54408414f845a 0xe7c216879708aa 0x1a442b48575091a) (w 0xbfc11d84e109ba 0x16fc451853a845b 0x195c08a81110b0a 0x139434e87748797)) (q (w 0x1b2404f85a1045e 0x3cc04b801900b2 0x894126449d81e2 0x14e41d08575049e) (w 0x15a40a784a7025a 0x138426e84d70aa6 0x7b433185df0cb2 0x248438e4225887e))) (q (q (w 0x195c24e80d9044a 0x198c33088e10796 0x18a406185ff0c2a 0xe84247422588ba) (w 0x197c48f865c849b 0x123c21e843f08d2 0x197a1e5c4dd0ad2 0xe841e5449d887a)) (q (w 0x248432b87c50e3a 0x17fc30a8629044a 0xf1a112c6630186 0x12fc09643cb8706) (w 0x7dc0a784a70926 0x15a42f084db0ac2 0x15d40ef81db0ae6 0xf140bc839f0e02)))) (q (q (q (w 0xbfc361822d101a 0x196c32c843d0cbe 0x238433181ed0bbe 0x198430a843f0232) (w 0x53c4908662829f 0x18a422e822510e6 0x1e42061c0c30bfe 0x10f42ff414f8f96)) (q (w 0x45c18683c483ef 0x8b60908390844b 0xf021c8c32b0e01 0xbfc22d43c186aa) (w 0x124e48e866088bb 0x16142a681bf0271 0x16fc1d0810f11fa 0x1924031893f01ea))) (q (q (w 0x92432b85df0cb2 0x4e606180a70c52 0x23f40f4819f0475 0x4e42ff893f0436) (w 0xe842ba85730942 0x8cc2d088e1014e 0x30c3308493046a 0x18a433182490cae)) (q (w 0x56c15f88008273 0x211446680030866 0x30c32d81cb03a2 0x8ce0be870c83a3) (w 0x211442c87fb1199 0x8cc15881530bc2 0x17fc061865b03a2 0x8ce0ad87e483a3))))))) (q (q (q (q (q (q (w 0x1464384845f0b7d 0x124e27484eb09ba 0xba43d882bf11b9 0x195c06186290efe) (w 0x8cc15844a78cc6 0x17fc06184a70366 0x22220e8c1d10cbe 0x56c2fb8219006e)) (q (w 0x18a449e81d08467 0x18ec09c86630cae 0x220c101888c8273 0x18ec49f813883a3) (w 0x28436441398cae 0x54e0a988aa8563 0xae43e283a90dc1 0xbfc26585bf04fe))) (q (q (w 0x18ec31482490272 0x10ec32f44a78cc6 0x129e330865d094e 0x7a410f84330fc5) (w 0x30c0ad86290726 0x6cc119421f89d6 0x238410f439390ca 0x129c1c986610cc6)) (q (w 0x18ec31486630492 0x20a210fc5ff0186 0x116422d811d101a 0x161411a830d0b42) (w 0x21943f082610366 0x10f432f82490926 0x18a43318139120a 0x87e10f86610c76)))) (q (q (q (w 0x129e4068701078d 0x135e331849310c9 0x132c22c841f04fd 0x4e426b81b305fe) (w 0x121a13fc6290c76 0x9fc160c4050582 0x87e10f81390cb6 0x10ec32e84930725)) (q (w 0x18a4331821f0cbe 0x127213fc0c30c76 0x87e13f85ff043e 0xc1a13fc0a710ed) (w 0x249c49b411d823a 0x168442f8384860f 0x97c23c823507fa 0x15cc2b784f30d22))) (q (q (w 0x92432d88e1091e 0x18a433083550cc6 0xf14361880d073e 0x87c09c80f905fe) (w 0xb441c143938c76 0x1b0c17f83c50726 0x87c07c81390cb6 0xdfc08385a085a3)) (q (w 0x8941e188490b0a 0x24aa112c0f90cb6 0xc1e07c8929060e 0x6e42c2830d094d) (w 0x196c11283070bfe 0x87c16881b301f2 0x16fa112c63b0272 0x474168c5a101fa))))) (q (q (q (q (w 0x87c32d89270b0a 0x18ea08ec63b0272 0xdfe10f8307924e 0x4e4053805310ed) (w 0x15ac12f43938186 0x16141c985a1046a 0x18ec314824906fe 0x1544168437f873e)) (q (w 0x17fc494892a85a3 0x19841bf81b30376 0x4e431d811d05a2 0x89432f821f01f2) (w 0x5c10b411d8cc6 0x115a00bc1ff0282 0x7543f841399032 0x8ac13041bb880a))) (q (q (w 0x89611585b6843f 0x1e12168c3a10d09 0xc5423241b98372 0x18603081b086ff) (w 0x6d427e82c90921 0x10ec2e341b58442 0x9d41a143938b8a 0x6bc01c446584e2)) (q (w 0x127602d878c8927 0x4e2253c43f0cfd 0x64c44744d78822 0x1c5c01c44e18332) (w 0x14ee1ad83b889cb 0xa226bc1df09ad 0x10f401c42b7856e 0xfe620683f88a7b)))) (q (q (q (w 0x144a206c35d0b3d 0x7240d645138742 0x15ae21e85aa8a9b 0x12a63bc84a90b35) (w 0x177e3bc87a30b3d 0x190a2ffc6ff0071 0x5b44274615887a 0x196e14585ce8cb3)) (q (w 0x862064c6130191 0x68c1204661825e 0x8ac42141a38426 0x10fc333469d86b6) (w 0x1b861d087ec8d93 0x122c24782c91049 0x1d1e21b88148e03 0x1e16003800d1215))) (q (q (w 0x37a330c1330cc1 0x15e2000c001095e 0x11fa06fc105021a 0x33a257c22b06b6) (w 0x1722067c32b0666 0x8ac46c4225844a 0x34291438d871a 0x2052006c00b000e)) (q (w 0xc5423347a3886a 0x1f2e1e487c583da 0x190238cc1ed0e31 0xe8c2dd47e3887e) (w 0x196e1aa865a8fcf 0xe0442b84970f45 0x115a1c0c405090e 0x5140f247a38332)))))) (q (q (q (q (q (w 0x46c3fa41458282 0x141421d850883cb 0x204621e85088fdb 0x19ca40cc43d0cd1) (w 0x5cc2a44825887a 0xda431a41738282 0x1e162c487849053 0x24242c981090af1)) (q (w 0x16bc1b486849087 0x20a6414859c9093 0x21662d7835d0cc5 0x16a226bc14309ad) (w 0x3fc2e3487386ba 0x11c41c548898b56 0x14ce3c1853291b3 0x19fc2f3864f0ea5))) (q (q (w 0xd4a3c1c43f0ea7 0x2ec09a48e187de 0x12c3d548fd8166 0x24264698548920b) (w 0x1a8a3f2c7e50cbd 0xa5c3e6850b052a 0x23c439d429587be 0x232a285c21d0fb6)) (q (w 0x66c34546a38282 0x232e0a088f68fb7 0x1a02478c29706a1 0x1c47548f7887a) (w 0x5b413448eb8016 0xc72485c2190fe2 0x1efe04587bf11c6 0x9a23e4c0a10f91)))) (q (q (q (w 0x142a471c145040e 0x2234455491d88a6 0x22ec455488d8e8a 0xdec43148bb8fe2) (w 0x362e1800c90c7 0xc47980e10fd1 0x1e4420d84ce8fd3 0x2e41c582ad0552)) (q (w 0x101448f8909065a 0xafc33042ad90b6 0x16fc22f8662899f 0x25c2be49218c52) (w 0x4942738388924f 0x16424b82e2824b 0x5241008337024a 0xc7c26781f508e6))) (q (q (w 0x17943268388824b 0x125c22c41f5908a 0xcdc0a381db086e 0x1fc04583dd03ea) (w 0x249c10d8125116a 0x143c28c87091242 0x14bc29285270942 0xf7c45183350772)) (q (w 0xebc3a686a310a2 0xc7203fc3b5055a 0x1f4c1a883250116 0x49605c821b052e) (w 0x142a03fc84300fe 0x1e0c49041f58172 0x149428c852f0942 0x1d341dc85270e12))))) (q (q (q (q (w 0x114c0fa8201876a 0x9a4242848306aa 0x22d40ff84731086 0x66c46588bb0fe2) (w 0x228c10041f580fe 0x22d43f44201876a 0x87419c88bb02c6 0x210c3be82010172)) (q (w 0x1fe03f819b03ea 0x7d62d5835d0cbd 0x8062ce835d0c51 0xab62c9835d0b7d) (w 0x23820c0c7890301 0x86c10e89090f7e 0x17ac1c4431d8172 0x1c24490843d0ca2))) (q (q (w 0x149429384a10a32 0x1d34192c3b90a5e 0x7a42984335876a 0xeec36680ed0436) (w 0x15cc2b884a10d9e 0x8044218251091e 0x238c45583ef055a 0x2164458848508d2)) (q (w 0x210c18e833506aa 0x1fc351883107be 0xc761da874d0336 0xc7409288a30649) (w 0x1fc1da83df0e9a 0x1fc0cd868b1086 0x19840af87ea80ff 0xcd602384f4863b)))) (q (q (q (w 0x10aa19bc0b50099 0xa0c3308439066a 0x2e420583ed0716 0x22dc3bd84850906) (w 0x6040ff8737040e 0x9bc0ec81e104b2 0x454463833704d6 0xc9421e8888866f)) (q (w 0xf7c1da874d1146 0x7fc45b877b0172 0x9bc0ec81e104b2 0x1fc19b811504d6) (w 0x12f203fc19b076a 0x444135826f002e 0x29c07a8053014e 0x150203fc07f0222))) (q (q (w 0x1e8c136432580b2 0x140c389426d83b6 0x2e407880f5006a 0x19e00a8066866f) (w 0x1c920dec19b0379 0xa1442f438b8152 0xfb600d88be87bb 0x6ea25ec14111f1)) (q (w 0x22f43a041bb8822 0x142e1e9882289eb 0x4e20e8c74503a1 0x4443624139917a) (w 0x193608c87c08bcb 0xe42140c2810dad 0xe8c2bc4391917a 0x1b5e06e87d88d9b)))))))) (q (q (q (q (q (q (q (w 0x2062392c43b0ccd 0x464364474180fe 0x21bc315477b80fe 0x19b423586570b82) (w 0x19ac03f81190f13 0x1e223d1c07f0232 0x1efe03f866b00fe 0x199c33481bb111d)) (q (w 0x10fc21e81e9085a 0x15a424185310f1e 0x148428c84690942 0x1d3418a86db0f3a) (w 0x1fc315866d0b82 0x46403f86570f46 0xc76463831c8f47 0x1b223e0c6a31061))) (q (q (w 0x20341c747d380fe 0x2d43c0438f878e 0x1fa644c86288fb3 0x1e8c3ed819b0f81) (w 0x21dc032826e9047 0x172a032c0a700fa 0xea42dc484581ba 0x1f0c180838e90bf)) (q (w 0x1e8c3df882300ca 0x5403280289047 0x29c140807d10ee 0xfb435d40658daa) (w 0xbfc1c7407d816a 0x1e8c41180650f86 0x52c44a40658f7e 0x1fc424183ef0e8a)))) (q (q (q (w 0x9640ff82070e6e 0x9ac0c9819b0e82 0x1943d1826f02e6 0x81c0dd84828297) (w 0x101445d41bb83fe 0x5cc0a581bb0a92 0x66c032826b04de 0x119432440658f46)) (q (w 0x5ce06e85c48297 0x6ee03281cd0071 0xfb6340843b0cf9 0x9a409f814104b1) (w 0x1c9433441bb8376 0x1c9621d875288cb 0x1a0c2e388d50c65 0xee429387090e4a))) (q (q (w 0xd6c31547258e9a 0x1c943f246298c52 0x1c941ad87e48e4b 0x1d0643485c08e4b) (w 0x3e4392c7250f11 0x16c09a475387da 0x71c47388f311fe 0x106421386ff0356)) (q (w 0xe43a9878982b6 0x6ee08c81bb00ca 0xe23a9c15b103d 0x13940dd47a38466) (w 0x108c40044e580ca 0xe438680650072 0x19401c815900ca 0x13d40cc82590faa))))) (q (q (q (q (w 0x1df4032803904ce 0xe43a981bb09ca 0x1c920acc4e500ca 0x74c1f684651086) (w 0xf5c295826a8377 0x5a133c1cd11d2 0x6ec1358259014e 0x9bc0e981c704ce)) (q (w 0x5e0ac80650072 0x18c326876b0c31 0xe4133826b00fa 0x5e0ac801700ca) (w 0x35a03ec05b0ed5 0x9ba06bc3c7115a 0x9ba00bc159002e 0x71e01c81bb83aa))) (q (q (w 0x5e0328159002e 0x196336835b0cc5 0x20cc350811b0d19 0x171408c8667109a) (w 0x17020acc0f90c62 0x5dc11f442390fa 0x69c17144e5835a 0x10ec31841a78f6e)) (q (w 0xae4215452b8c66 0x5641cd8177085a 0x128428c86cf047e 0x123c2b985690ae2) (w 0x5cc23582510752 0x14ac1e6843b0b8a 0x1edc37582e282b3 0x1ffc0d481a5099e)))) (q (q (q (w 0x9640ff82af0fe2 0x9bc40f819302da 0xaea0d4c01704d6 0x6140bd82c70a1a) (w 0x3ac11f839b005e 0x15a425a84a10a32 0xea406e848f0ae6 0x19ec2e38251087e)) (q (w 0x6a407c815911de 0x10ec33f41598a56 0x15d20acc1590d06 0x5040a941a990be) (w 0x123e1d0804e82a7 0x198e21d86670d1a 0xfb2375c43b1219 0x1e2429e415982b2))) (q (q (w 0x19a2351c1590d46 0x23ec01c807f0232 0x1a8e0ac80170d46 0xa54267890511f9) (w 0x57c0ff88b7055e 0x64c3e0881f04b2 0x56400b826b04de 0x214419b415f8d46)) (q (w 0x57c133826e84b3 0x19b20acc1590d46 0xe20afc60d00fe 0xf741d942678ef6) (w 0x1f0c1b583c5082e 0x56436a86c305fe 0xe413380170fa6 0xcde21f890c84cf)))))) (q (q (q (q (q (w 0x170423585b30f39 0x2e408c862b02be 0xe403f8267002e 0xf761d488d482bf) (w 0x182c03f81190cd5 0x5c133825902be 0x18c21081ac82bf 0x7543be84f503aa)) (q (w 0x1ce212cc15902be 0x9640ad81ab084e 0x5c0ac815f03aa 0x5663bb87f0802f) (w 0x1a0432f835b0cd1 0x966314863482bf 0x1fea0e6c1cd04dd 0x4242c142678092))) (q (q (w 0x190421d86428213 0x214c0868880899f 0x182e085859689eb 0x1d3a306c43b0b51) (w 0x6b43db82e3032a 0x18a60bf82bf00b6 0x198e21d86630cfd 0x16ac12483a10f31)) (q (w 0x14ac26786630d06 0x3d2331c017076a 0x13d607c80a709ea 0x19fa351c0510fbd) (w 0x2102247c43b091e 0x4142e347258742 0x1a0c47782490e4a 0x5c29584cf091e)))) (q (q (q (w 0x1c4c04588e4891f 0x2b41aa834d0c52 0x123c1ad811d0cc6 0xac2045c68b002e) (w 0x12c22642b1815a 0x426084859e8097 0x123e07c88c90f7a 0x167a331c8c90b2d)) (q (w 0x3d42dd80a701fe 0x472389c03501f2 0x1d4e1aa835b069a 0xac604082b10b2d) (w 0x165a3bbc0a70b25 0x38a3bdc081014e 0x14bc29484f30d22 0x113c22585ec81c7))) (q (q (w 0x198a071c0e3077a 0xad4066444b8216 0x4142e242b581a2 0x13d430545ed8c82) (w 0x2bc38a44f58bb6 0x139625084e48c17 0xcba045c08b07d9 0xe84304432f807e)) (q (w 0x198e1ad87828c13 0x1cea3c1c039023a 0x2400b87830172 0xb8c0fc842a8f07) (w 0x1e0c0bf82bf00b6 0x1c920fcc08b079a 0x19fc1e6c46b0492 0xe421f86410c62))))) (q (q (q (q (w 0x2cc2bd87528f07 0x4743c1843f0a0a 0x5c01c81f90cc6 0x175c1e686e48af7) (w 0xf840b545d78bb6 0x14a42b0869108f2 0xe8423583b90a4a 0xf86318863702d7)) (q (w 0x15ec0fc860b0cc1 0x182e21f80388af7 0x5ae320816b0c8d 0xe21e6c3cd07c1) (w 0x19fc21f83e191ba 0x175c040816b079a 0x5ae2bd801703f2 0xac43a980890cc1))) (q (q (w 0x7e40b5835b06d2 0x126a0b5c57b002e 0x42c2bb41f984a2 0x29c3de82b1821a) (w 0x176a1e6c0f9091e 0x180c07883cd0896 0xf360b5801701f2 0x3d4082810b0eed)) (q (w 0x112e07c80350e26 0x42c007877b0c09 0x112c07c85db021a 0x4340298578801f) (w 0x20407a87e3020a 0x5c0b580f9001e 0x12a007c3cd0072 0x414291404b8606)))) (q (q (q (w 0x40c2c1448f8bb6 0x1442bdc0df0b76 0x112c27a808101ea 0x5ac00b83cd01f2) (w 0x1e8411e400f801e 0x18c30c416b89c6 0x1ea418c87a6879b 0x112e2b0876e8633)) (q (w 0x13d61ec83db08a9 0x1ce2226c0590899 0xa5c280834b026a 0x14063ad848c8697) (w 0x1ed22ebc2bd0f69 0x175c37487b3086a 0xd2a331c79706e2 0x12de25b86e9057e))) (q (q (w 0x1322bbc1010aed 0x41c2bc404d816e 0x15dc2c9457981fa 0x4bc09d84188aef) (w 0x4ee3aa81350eaa 0x212a20cc2570eb1 0x44c1e142998532 0x1d4e08c83c28e27)) (q (w 0x1aea3acc0590a11 0x7f205ec64d017a 0x3da046c08d03d6 0x7f605b81eb80be) (w 0x15da2f4c2770bd1 0x177c30845778af2 0x7400c83508af3 0x168c0838586803b))))))) (q (q (q (q (q (q (w 0xb6c3d941078562 0x6440c042b185ae 0xb5e0e1858a8303 0x41e08381090c79) (w 0xfe2084c6af0c85 0xcc424242db82aa 0x171c08286688663 0x1046208845487f3)) (q (w 0xf761ee87690a61 0xe22efc1ad0071 0x94438d46af83aa 0x171412886308d77) (w 0x1fc40ff88ba8e37 0x6e00d81648eb7 0xd2a3b4c6df0db5 0x6cc3d1401d803a))) (q (q (w 0x12123bbc2631222 0x2cc39e477b914e 0x1b4636887568167 0x87239ec437111d) (w 0xd4424382ab068a 0x121c00b478386f6 0x2600488c48f13 0x3c2244c489002d)) (q (w 0x16c09947998222 0x4ce007864480b7 0x144628887210729 0x176a1fdc15b07f5) (w 0x235a3d0c0b70162 0x132a003c00b000e 0xbf424b8289102a 0x6cc38687428017)))) (q (q (q (w 0x1e8e0f6863285fb 0x18423d3c1b10071 0x8fa3d4c59f0132 0x15e20c5c18b030e) (w 0x6fc24c44a98952 0x15e621f8630837f 0x5ea3d2c6fd0f49 0x153215dc2bb0a1a)) (q (w 0x1fd408e450d82fa 0x74c0fb454d81f2 0x3e42a6865f04de 0x40c2df41f7823a) (w 0x15360fb85850cae 0x16fc07d84890b41 0x30c2a681f70b0a 0x7de0fb8585060e))) (q (q (w 0x6aa183c40908b5 0xe6a00dc1ad0036 0xff434a41ad8746 0x102622c84550366) (w 0x4e2244c22f04f1 0xd6427f4139880a 0x156c3e8454d86ae 0xedc1de458589d2)) (q (w 0x10ec30e43b786ba 0x3740d645a18c3e 0xe461c883c4835b 0x110232bc0270785) (w 0xaa617182e50552 0xe6234ac40b090d 0x1240f347bd905a 0xc12024c0370362))))) (q (q (q (q (w 0xc5428847bf8552 0x8ac31245118b9e 0xfac21547c18c6a 0x1f5c01d887e87d7) (w 0x1ad403e47d180c6 0x50403188dd0fa2 0x18c21482e28fa3 0x222c21482e68fa7)) (q (w 0x18c3e98453035e 0x21fc44583168fa7 0x10143e887d30362 0xeda3e9c14100c6) (w 0x1f56315859d0132 0x120c0a082b30829 0x10d40054415911a 0x25c1aa88f08017))) (q (q (w 0x98c36c824c8faf 0xb941df87488db3 0x7d60fa8668877f 0x22f21a3c347053d) (w 0x56c3dc47df83aa 0xd0604c83408fcb 0x20407a47fb86ba 0x1f23ffc0630d8e)) (q (w 0x18c05c88cf0fca 0x208419686a88fcb 0x18c3e887890906 0x5c46e80030e8a) (w 0x74c00486c68d53 0x17dc0e84821822a 0x208e00b821d0436 0x2304416c2071119)))) (q (q (q (w 0x5c1198269103e 0x223405c86a89083 0x1d42354c01702b6 0xa5c098832f0232) (w 0x32c0d883bf0042 0x32c00c805a8197 0x80c24184150566 0x22ac041826b0ef6)) (q (w 0x5c3548219103e 0x16e411884103a6 0x32e17382cf05c9 0x121424183ef077d) (w 0x21bc39642cf802e 0x1c2c2e38633077f 0xa241948813087a 0x1e2420583ef0196))) (q (q (w 0x9ac16784690a36 0xf7c476819303b2 0x5c3a2815902da 0x76610a801f0072) (w 0x171c31983bf0d05 0xa241948813087a 0x102c1f784690196 0xe43a28789090a)) (q (w 0xb3a194c01707be 0x19a4090837d08ea 0xe403f83290a7a 0x76600b81d904de) (w 0x7643f8816f0a91 0x20c20b7c215002e 0x7660a088e3059e 0x48418087bf0459)))))) (q (q (q (q (q (w 0x58c0ec843d0cd2 0x5c3a2816f0282 0x5be00f803900fe 0x55e0ab80ed1061) (w 0x55c485882d1105 0x1a41354157842a 0x48440c406984d2 0x2062167c07f03b3)) (q (w 0x1ac1708441078a 0xacc1f782cf04de 0x58c10388d1090a 0xe403f87450282) (w 0x5bc0ab8069003e 0x64c476406b802e 0x1ac16781dd04de 0x7c0b7815700d2))) (q (q (w 0x1a601c80170e8a 0x1fc0ec881f04d5 0x9a40a288aa80d7 0x207c01c806900d6) (w 0x5b4418406980d2 0x10f4319406b84de 0xc044068734828b 0x46403541218242)) (q (w 0x242420583ef0242 0x86c10e874503a2 0x1812034c01700d2 0x1a440c406b822a) (w 0x16e02d803900fe 0x236c076834705c9 0x1fe39b826a80d3 0x1fc13781db0a65)))) (q (q (q (w 0x9a4229806880ff 0x103c03f88a90e6e 0x11cc48f84850906 0x11dc10c821d0106) (w 0x2472034c05b002e 0x7cc10188d3123e 0x1134330407f842a 0x11c40578745092e)) (q (w 0x86c0ac801f123e 0x247c3f8407f80fe 0x1fc13481ff040e 0x7c27088ec80ff) (w 0x1d6a041c21b0fe2 0x9a4041853309c2 0x23aa041c74508ee 0x1fc3a2808303b6))) (q (q (w 0x1a602d8069002e 0x1a403fc4d7002d 0x1f44468406980b6 0x5c0ea82330e2e) (w 0x116416e87b6802f 0x20f40c8878b0332 0x8cc38b88bd002e 0x16c034807f03aa)) (q (w 0x16e1f78344802f 0x1eca034c2ff09e9 0xbfc331407f89ea 0x236125808c8107) (w 0x1312090c27d0561 0x9740da41298252 0xc0402982e282af 0x3e23b800e82b3))))) (q (q (q (q (w 0x482046c2230119 0x2b43c14121850a 0x176052805c815b 0xb8a0b6c70d0071) (w 0x17020b7c68905b2 0x664039419181ba 0xaac02d4073832e 0x167411a863480b7)) (q (w 0x6e0be801a8327 0x1a020cbc7c10c1d 0x66630f86430456 0x18da0dac22b10c1) (w 0x74639785b904ae 0x1cfa0ecc2490f25 0x77600980790066 0xc120f9c35d0a25))) (q (q (w 0x1f0c1808159100e 0xe7436f824083ff 0x5dc312831503da 0x7c05b81b10c76) (w 0x1bc427c82b90bb6 0x184407980d90ffe 0x6c603180f50fca 0x5340f686bb0c8d)) (q (w 0x176c21986250b76 0x1f9430881b10042 0x25c07980d90ffe 0x1c0a0d8c06301ea) (w 0x6540f3420383d2 0x856031878d0f6e 0x79c0a088b9042d 0x1b410a817d034a)))) (q (q (q (w 0x5c03180f50e2a 0x240118130834b 0x8e031870d035e 0x85604486fd0fd9) (w 0x1f414780b90349 0xc01d844d057e 0x2240318023042a 0xcac34383268047)) (q (w 0x47400b80c280fb 0x18f40808586823b 0x3d20d2c57b0b82 0x5607c80a5002a) (w 0x12210ac4350821 0x60c094404982fe 0x60e11e823b0062 0x1c720c4c2a10311))) (q (q (w 0x7b41ee42178dbe 0x8761b986c28433 0xb5a111c3550b9d 0x147c0b542338876) (w 0x9061b0858482d7 0x1c72125c1df060d 0x21418f42699016 0x7b435f85b684fb)) (q (w 0xaae230876f0792 0x171401c82970129 0x16ea04ac43b087a 0x8bc11a85b7002e) (w 0x15f439186da8563 0xac42c942cf862a 0x2e141800a8563 0x164c2d181050b3d)))))))))) (q (q (q (w 0xb6607e85c085af 0x4ac41c809f0ec5 0xada095c6a30f76 0xafc146417582ea) (w 0xade1a58297051b 0x8ea16ec46b0ec9 0x7aa183c52f0942 0x148445240b5816a)) (q (w 0x105c15986c2864f 0xd6c19e42b38826 0xc00288cc8653 0xc07080b48657) (w 0x643b640b5800a 0xd163a288548033 0x10ec01c815b0b89 0xadc2e24347887a))) (q (q (w 0xcec225437d8876 0xdf21dfc4d309d2 0x16d42e288f10156 0x16fc055c43d0876) (w 0x17241aa842306b6 0x17043a6804f0b82 0xdd405543ef8b92 0x1e400980008157)) (q (w 0x173c1cc82ab0066 0xdfc18a83950afa 0x14642b080ab0b7e 0x16d424585690a1e) (w 0xac41fe843d088a 0x16f42d8847d08f2 0x188d6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,7626758007277867509430171837595676),(3,8412526041763293757582),(4,96768768565387),(5,1121528813668974797),(6,98967590600732),(7,1035928528602734689),(10,84121834545185),(11,1581239),(12,13959880839),(13,8486322025807343886504),(14,1040450275607961738),(17,8855473099306712817819),(19,14564114486),(27,96768768655499),(28,1425454),(36,72542633514826559015665803),(37,16174424203),(38,118208238592135),(39,4612231016111217016920),(45,131957033328807),(46,96217603448967),(48,96218677297287),(50,1008923972597653593),(51,114910240563337),(52,16175112417),(53,12953239697),(57,596749970051835241733584781457),(61,8154433764212744593544),(62,8892375604000712237256),(63,9150670557827942711496),(65,9150670553429560754391),(69,9150666050926625734753),(70,126034796605192810220724249),(72,106114617442449),(74,1044953323331788828),(81,414379550068752410),(85,1013428123926929436),(86,9187559539076192723097),(89,972895731307700371),(90,1499271),(94,68009973429081232607658118),(97,14362787926),(98,7159938205905474400056364501303325),(100,450641005487343308006477807648),(101,13758939278),(103,8154420235271450837128),(106,8892357587952868188320),(107,557138305871506982509401473158),(111,79171347292193),(113,36574175444400737622622240),(131,1008911879848984609),(132,1080969471201878075),(142,1753174),(143,1013428676367556761),(144,1117025214175879373),(146,15503909047),(148,30225064158939170161885194),(149,1085463728202391697),(150,23757373539),(151,91819019944070),(152,94018043199622),(153,74961887183172657987985472),(154,124804368777350),(156,136905372786864),(157,9150666051478059368586),(158,99515601338502),(162,16106602543),(165,188030850195478),(167,1085497268072161446),(168,10847144907794660253719),(169,12282355881),(171,284361177655804617240852458975203837999482091549876258),(172,15101149329),(175,9150666047630171045977),(176,819750800968704134),(177,1035923583082487942),(178,1035927981128999046),(181,12802864628353636720666),(182,11812552750),(183,1067478470241108110),(185,126450682781723),(186,128102769434758),(189,1342097980676988938),(192,103915527168160),(193,6368924221690545833409223779008552),(196,25942769225122153660669548427196984680334556897306),(197,1414190210337841178),(199,136904298463385),(200,123151745245211),(201,1116976274834145337),(203,1116998272918437945),(204,9150666030035837517881),(209,777520038599202472565867233302),(210,123158188392481),(211,8707899145067970306223),(212,1711436585998188602),(214,1558298802350678045),(216,105564861628480),(218,96718677800160054364004384),(219,13758750865),(220,96718529974000387191210001),(221,132504104591520),(222,1080969473349263407),(223,1012665177679242374300435759121),(226,2271877479334687806636249575604240),(227,132504104468526),(230,106114617516192),(232,532541),(236,37782916774043986778521632),(238,22972357904072624123895831),(242,132504104411281),(245,10335993991),(248,1639371844329504812),(249,4612122915422146338838),(250,8855446079355061403737),(251,14362001441),(252,309521583406471141105158324253),(254,14429667463),(255,125359426371729),(256,963853889651286074),(257,1040432130981806131),(260,111612242813070),(266,1121528812326723753),(267,1562782060006268954),(268,563016477834666013),(270,1121528813467656352),(271,11806461178467179749408),(273,188031051685958),(274,1116992767508553756),(278,123709823656081),(280,123617277192009961460531234),(281,1035907086716248113),(283,8855306450176104865846),(284,12618009843415447429145),(288,1020135437826175645975857856537),(293,1085494517749522601),(294,1711436585662947388),(300,1117015867252219962),(303,11806479192865622130736),(307,96768768483467),(308,11585424569778664038426),(310,1085495066498539680),(316,36574286124867380446691360),(317,14499591248083033849922),(318,14363025559),(319,123707340300430),(320,1085491218744606873),(326,13288988811),(327,8486322025257252274310),(328,14497276105),(330,1117024664487215319),(332,14497276039),(333,127007150432391),(334,127008090284167),(337,8486322025255373201542),(338,128452205653182433972502536),(339,132506990485703),(340,1026942225639669902),(342,963853889651286044),(343,118209782366355),(344,83571004350492),(345,9150634525732052992160),(346,50780788071051228687237254),(347,1040450275608223878),(349,2804242894467625213962),(352,1121528813870416097),(353,1085463728604979342),(357,3579064714899577110557),(359,3394597274162481569814),(360,136347495702621),(361,1121528813870309581),(363,1008911879848075288),(364,1008859097451470873),(365,1121523314097250473),(366,13651153631024781942839),(375,37783396371375504717447200),(380,13758505102),(381,125359426797777),(382,1080957378721488945),(386,123709554950289),(387,1589803657770450986),(388,1049465169229701254),(389,96768768532615),(395,13960265903),(396,8412728725738905321619),(397,14564352151),(398,127005875241098),(401,3579082729849386254368),(402,1040456872677785739),(403,237500350677018),(404,12618117935304398225478),(405,12282355847),(407,13960044683),(408,136904030486741),(410,111611168825483),(411,1035926881885814831),(416,12617969311017995788313),(418,136903762043084),(419,100616522047516),(421,1040450275607920774),(446,7969961809978671898652),(447,203417436479538),(448,1121528813870416025),(449,1121521666642092236),(450,1026944424662892697),(452,252569087859940504999859339296),(453,118207634554904),(454,74960116241692341310070841),(455,74961702814824861019668632),(456,8892344072755133939872),(457,16108011548),(459,29319845695903474919931930),(466,1013424277582774326),(467,12953452689),(469,1860101001488040023),(471,1835229),(472,12987016787981636993041),(475,3579060207449847046166),(479,436943330768311068062866956005191537016864),(480,123709823778905),(485,9187505493131415617696),(486,96217066455174),(487,27808503850348464511860761),(488,2454431560583041301546289728946210),(494,563016477834625053),(496,12282052654),(501,8707912668511236317354),(502,136355549855864),(503,1117015861279727644),(508,1080987063387955233),(509,1040455772025577647),(511,16711868617),(513,118761685926041),(516,596758433233301089616807788576),(518,7084234324780115484736),(523,1117020816129196200),(524,37783396389389903025405981),(537,11745411211),(540,131957301805228),(544,1026942225639629000),(550,1704075),(558,132506722246832),(559,14021083914122044071965),(562,131956832206944),(567,127558852821207),(570,16443408564),(576,13960323270),(580,299616551934913580619228512281),(583,7084207325725359611937),(585,96768164479022),(586,14942159955973048975366),(587,132506453704913),(588,15089887040847405711394),(589,37783396411922746716946464),(590,96218677321867),(591,1932097572630560800),(592,3547451),(593,1445687919737495574),(595,15436054575),(596,1116998272919207993),(597,3514649),(598,9187559539076260069576),(599,113643491624268673533354039),(600,3416349),(601,3514653),(602,3547421),(603,127008090284240),(604,132504708784326),(605,215511796072494),(606,16711999657),(607,3187043),(608,9150404798711757217846),(612,3350827),(613,126458200195277),(614,8265109701964690702432),(615,131956831944768),(616,3219811),(617,37781330205429911982964758),(619,136905372475561),(621,3547447),(622,3383611),(623,3416379),(626,130872714015405558066536474),(627,80273610948675),(633,3547457),(635,3689727158897085054986),(636,13288865931),(637,7379494858986439647366),(638,14942313105852063088706),(639,15052993570294320398402),(640,37783211994006760236449824),(641,127008022683795),(642,1035908187906162790),(643,132505110650929),(644,1080944184179867760),(645,33853944717761840547381292),(646,96218878451854),(647,3383639),(648,414379550068785222),(649,4612122915975593197590),(650,3514711),(652,3383643),(655,3514715),(657,80273610948636),(661,16108011578),(662,1116972981198831736),(664,1414199006430904349),(666,11806208973589243494429),(669,12987052816778924843040),(671,98416425255046),(672,1040456872677785742),(673,125358755405959),(675,10738679953),(676,16712007860),(677,12953485472),(678,123314123386405015691821122),(679,1670904189352116284),(680,16711950489),(681,3449203),(684,4464634531228745654297),(687,213860112490506),(688,3383667),(690,1950089428668399638),(691,127008761045127),(693,131951596265496),(694,563009332015751197),(698,1711436585998450748),(699,83572547919905),(700,15435513903),(702,188022394642454),(715,684627416971264024),(720,131956831862838),(729,127008022642771),(742,72544072581565432267407502),(743,188022394642502),(745,84122774093878),(747,1026944424662982859),(750,5050916748228279694518374927663136),(751,96768432914478),(752,963869287847886934),(753,1008886590141939808),(754,118210453250190),(756,3763581666092763922438),(758,1035933474257379361),(760,596758433233301074223644999712),(762,98967590600828),(763,127005875363990),(764,100616052613262),(767,1040432130646196270),(768,37783396371375504784556064),(769,100616052621459),(770,10738647185),(771,132506252296263),(772,4612231007314519719968),(773,1425511),(774,126454038667288),(778,131954280759343),(780,788210208669253766),(788,131956831805579),(806,123708011339918),(811,1013430874652540982),(812,70126220951324129169359015),(813,188031052603479),(816,100615112966278),(835,125359158403281),(837,16108011694),(838,9150621011629736509529),(839,72846045570359781772951696),(840,3449209),(841,3088705),(842,136904701575369),(843,1026940026482163865),(844,8523413693779313803398),(845,13960323214),(846,299610809352780439751368302624),(847,2892091),(848,8855473062466563088465),(849,96217536315537),(850,1117024664621359281),(851,1396148323836420134),(853,100617059221639),(854,131948912320605),(855,132504104607790),(856,896295497529737232),(857,123706803404945),(858,118209782169742),(859,11437526296992653131814),(860,2629947),(862,132506990739681),(863,1044962122311065775),(864,37782916796576829731733536),(865,132506252411040),(866,118208238657678),(867,11745362074),(868,126458870366255),(869,100065155137582),(870,79171347521552),(871,3514721),(872,240186966941167111731060932625),(873,1445708812874547232),(874,132504104542368),(875,3579064712150798041117),(876,37783211944467164335308832),(877,1558296054108479517),(878,1040449722161217683),(880,1585386374235430944),(881,29319845686888028321480733),(882,80273610948732),(883,127008022724755),(884,127008023118026),(885,1035926881885814897),(886,29319845722916825407553568),(887,123154899664942),(888,13557612719),(889,3383607),(890,1080982122029228206),(891,104883207119021259148984352),(892,2629943),(893,3449175),(894,1269895),(895,1040432130981970062),(896,63140865388219903148654454255768895554),(897,1040432131183337622),(898,9150593984536427307062),(899,2892119),(900,3416445),(902,11812593834),(903,8486322025257252348046),(904,96218006110347),(905,123709823844505),(906,11745312918),(908,2213875032013177929754),(909,126452226637885),(910,1414163272303042586),(911,83572481204248),(912,3416411),(914,4612208489316382900256),(915,1121524408642306150),(916,190221686333466),(917,123709084893296),(919,4362575931),(920,123708816875680),(921,8265082702908995412120),(922,68917073707744515891708064),(924,127008761372838),(925,8486326528305781686406),(926,1121528813869990061),(927,2804242887868810346502),(928,8264704361502197080123),(929,1080959577744744497),(930,2040037),(931,1121528813870252205),(932,8855446081007416115342),(933,37782510927659966658904096),(934,1835101),(935,131957301846188),(937,123709823844545),(938,15503851655),(939,11806208971939372072977),(940,1080944184515412080),(942,37783211921949166198521888),(943,13872514559909296537625),(944,3039543),(947,19647258443769737266855965),(948,1418684465659994141),(949,126458199654539),(951,1666400589724663858),(952,1026944424662933657),(953,70426090750056705800208439),(954,1396148323836420118),(955,96722588789153246367678496),(956,1116976274834137143),(958,16174817449),(959,37782510891631169639940128),(960,10738647175),(962,810742502202146832),(963,1666385743700254775),(967,14020088505352482938909),(968,1085497268072218825),(970,1116992771535577142),(971,132506252443864),(972,106113208098966),(973,1040455769877454919),(974,563013730599133213),(975,1080943079768596527),(976,968379483135492160),(977,131948911976499),(978,1368199),(979,93469629595694),(980,7084369463005371957271),(981,127008023068814),(982,864759852227338299),(983,117269494144196338226946082),(984,13960298671),(986,1026944424662982860),(987,129757808771242),(988,96218408665227),(989,96218006110353),(990,12766119794734088814618),(994,1666385744035799095),(995,15235342503),(996,100617461899411),(997,1666456662535790647),(998,15369691238),(999,72845492235592665281167528),(1001,1121528814004248751),(1002,67705454100474793426346016),(1003,127008022142999),(1004,12282232967),(1005,16108011567),(1006,3394597274164025049110),(1007,132506520658095),(1008,96718677547955175890878481),(1009,126456722620463),(1010,12282355863),(1011,105559626588224),(1012,1117010365533331514),(1013,12282282122),(1014,1080990364205138054),(1015,1121520016703463627),(1017,1121528813870399654),(1018,132504104468625),(1019,29319845722916825407553565),(1020,136904701575337),(1021,12618009843414642122777),(1022,1121530463808970968),(1023,11745362067),(1024,8892366589103600689286),(1025,29319845722928921377816598),(1026,123709555318977),(1028,1697892797673570336),(1030,123709354016928),(1031,132506990280809),(1032,1080944184179867695),(1033,127008090284242),(1034,1121528814205984976),(1035,36574286079816538886766617),(1036,131956428505135),(1037,792729753094414482),(1038,70428415458692594754764934),(1040,106114617319563),(1042,16108003375),(1043,111838256409773803523727442),(1044,1116976276981882938),(1045,123709487784078),(1047,4021727996733640753158),(1049,12987070831177165439005),(1050,14020647011082119643196),(1051,98967590600762),(1052,96218006102151),(1053,1085473625686147217),(1055,864790096045736000),(1057,83572548182049),(1058,8321982491),(1059,100615717044371),(1060,1116976278793887833),(1063,8560329705972183711912),(1064,15503646855),(1067,1121521666105114777),(1068,963853891463290969),(1069,136905372786904),(1070,136905372664009),(1071,8389369914),(1072,11806479192865622130720),(1073,1121523315238166681),(1074,11806479192865622065184),(1075,563016479378202653),(1076,563016479713746973),(1077,136905372663977),(1078,7084346957107501006992),(1080,794717),(1081,8486186877131357364311),(1082,5050916748228279694518374927654944),(1083,123705327009934),(1084,118761685950611),(1085,13960265873),(1086,1116976276981882908),(1090,123709555376288),(1091,1810633),(1092,1080947480969617441),(1093,128106460790951),(1095,1121528814205984944),(1096,1585335794821431328),(1097,1121523315976298665),(1099,123708615549073),(1101,9150548930945954291766),(1102,1558296054444023837),(1103,118761685573767),(1104,1117015863091470423),(1105,1117015867252736089),(1111,128104850071694),(1113,8412728725739174199456),(1118,16175112368),(1121,864744459064320025),(1124,100616052621465),(1127,824254949210833034),(1128,136904768463029),(1132,616568194535689516738900566168),(1135,12618581870388051640342),(1139,124806650757288),(1141,1026919682631073959),(1143,131949516464240),(1144,127008090284182),(1146,127005875388591),(1147,136355548954671),(1152,75264524642109965081100456),(1153,1035908187906162735),(1155,5387097863744826122273),(1156,136904768413846),(1158,1035926881885814886),(1159,132506721845393),(1161,94911671369464737698267180),(1162,123708011397262),(1163,12282282131),(1164,12987070839973862440977),(1165,96768768688267),(1167,136905574195431),(1169,123709555343513),(1170,132506252411033),(1174,1558298802887548957),(1175,1121523865866567833),(1176,10738671751),(1177,1414215499172503607),(1178,19647258443769187041280026),(1180,12953452697),(1181,616566985867709923645450575904)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2360860,get4 s2360860 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2360860 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15f42e781dd0731 0x16fc1bf8315072a 0xbec37440138b62 0xc4440985d706d6) (w 0x4c14a83c908c2 0x1584384848b085e 0x156c2ae850f0a32 0x110c2e183930002)) (q (w 0x62e4846b07de 0x16d42e1854306f9 0x127406b4013887a 0xf0c291833302fe) (w 0x44c43b80a5013e 0x170c18082fb00c6 0xd842c9843d0b6a 0xfbc1aa80130b7e))) (q (q (w 0x164c49180010b92 0xd5400985bf06c2 0x600085c907de 0x109c1be86a50355) (w 0x16d41a380950656 0x17142218295087a 0x1f5c23e40138876 0x158426d855b0eea)) (q (w 0x16e40f684630aae 0xac41e480130b6e 0x110c2e480ab052a 0x164a009c43b0b8a) (w 0x44c019c2b10ebe 0x16fa03cc5610ab6 0x1dc4019409585ba 0x1e42ad83c3078a)))) (q (q (q (w 0x16fc2e180950ac2 0x3e406c86c68067 0x13cc2508777047a 0x23d203cc37f0aae) (w 0x16d4235807903d2 0x16ec21d85c5087a 0x5c2dd81d1002e 0x16fc2dc80330b6e)) (q (w 0xfbc000839f0026 0x1b02000c5c908d6 0x14b2009c449089e 0x1502019c0b70162) (w 0x239c3f9407980a6 0x32c144409591d6 0x199a055c2970f9a 0x45c3dd40cb90e6))) (q (q (w 0x6ae08988c881af 0x1bec07480c10685 0xe64290851d096a 0x3da051c3150146) (w 0xd4a060c0b70dfa 0x10741fb40ed81da 0x30602f80c083bb 0x42c11a83690da1)) (q (w 0xaae1c886c2852b 0xac60d782c30d1d 0x1512108c22f0421 0x10c0bd81f10992) (w 0x3ac2488185005a 0xb402182ba82f7 0x3ac11f839b030a 0xb625884df0e42))))) (q (q (q (q (w 0xf1a021c3610681 0x75449c41858552 0x6bc44582e483e3 0x654228874e8553) (w 0x1bc43d887c70856 0xaa6154845a832b 0x120215dc2930971 0x21c38a42c385ea)) (q (w 0x2144219853f0cc2 0x5c2fd88f502b6 0xcae221843d099e 0x1ed415e86e90c19) (w 0x48404143338b4e 0x20c19985aa8107 0xdcc17d82bd0dd2 0x20e1b585a70f6a))) (q (q (w 0x15b406e86f70735 0x164a17dc2490752 0x16bc2cd85ad0432 0x6cc22e43338b3a) (w 0x54c1318291082e 0x10fc2b9803909e6 0x20c36180f90aea 0x167c12485ad0b52)) (q (w 0x16742d78333002e 0x54e0418797073e 0x1e5a148c43f0b31 0xa42199c0830662) (w 0xccc14487ef0f62 0x16a40a982ff10ba 0x12da0a9c0830b4e 0x20c0a9829185fe)))) (q (q (q (w 0x16a415b803882a7 0x20c001843b087a 0x16aa15bc1530b56 0xe2c07b81530e3e) (w 0x54c2b54333856e 0x165c14e80228683 0xe41a8834d0112 0x20c15b838b0682)) (q (w 0x20d2011c1530666 0x75c48741538492 0xd5424388a0853b 0x96e12d82d6856f) (w 0x7b4353819d0475 0x10f402585aa833b 0x16640e9881a8667 0x11c079803b0666))) (q (q (w 0x1812023c04d0b2e 0x167c07c80470162 0x26430f404784b6 0x10fc30e404d8b56) (w 0xee21a0c0390667 0x237a1a1c3b10d9a 0x1b0a1a3c5a30132 0xbfc171435186aa)) (q (w 0xda632c83f486a7 0xdae32680e11229 0xd541b9857d0185 0xa1414383b286fb) (w 0xcfa116c1ff045a 0x42e3428586aa 0x7b411081828003 0x424319416982d2)))))) (q (q (q (q (q (w 0x2b643180ac8307 0x3d4143c0530349 0x18c2a0433f81f2 0x4e60ea81388717) (w 0x1c521c8c1d50e19 0x8ac20c43938162 0xfbe3b485308763 0xfde3d0863f0715)) (q (w 0x16ea192c63f0649 0x137c31286470a62 0xc9404b821309aa 0x10cc0a6862503da) (w 0x15c151432587ee 0x139429740038006 0x15e37683b90366 0x1eac1e6803f0e19))) (q (q (w 0x1a7c1dd403f80c6 0x1b5c06283ba8547 0x19ac32285c90746 0xfde31a86750bde) (w 0x1722056c0ad0115 0x242205c66b125a 0x42c12d40918236 0x46408984a88237)) (q (w 0x73c02881ae881f 0x9c402415582aa 0xe9c0f28236839f 0x166c081857f03cb) (w 0x16dc0e7861701fe 0x185c07c8656839f 0x16dc0f2859b01fe 0x185c1c2871283cb)))) (q (q (q (w 0x15fc07d81030b36 0x73c2db861b03ca 0x8b20f2c3af039f 0x1ea116c1e501f2) (w 0x186c343811f0052 0x21dc44380a501f2 0x8b42bf80fb0b36 0xe942db81cf03ca)) (q (w 0x792014c0f903ca 0x174a03dc0f9074a 0x19c44280cf00b2 0x1ec3438029023e) (w 0x15fc07d859b0c36 0x16dc0e781e5045a 0x3e40ff402981f2 0x41430b81010afe))) (q (q (w 0x186c2db80290c22 0x16e4082862a8053 0x72c48040678c4a 0x11ea03dc13f111e) (w 0x1722052c22b1012 0x157c25240cf81ba 0x1d41898229011e 0x14d4163802f03f6)) (q (w 0x3ac07486db0736 0x1374259851f09d2 0x374123823d09c6 0x544106402f83da) (w 0x2c42664075841e 0x3a608582d8811f 0xb5c07488c30c79 0x23e047806a81d3))))) (q (q (q (q (w 0x363c281030019 0x47e2dc81030b01 0x1f720a8c3750609 0x17b433341cf862a) (w 0x163c08085c883cb 0x836457800683f7 0x1f12116c46b0ab1 0xb7211bc6a70ec2)) (q (w 0x127c2aa42c78a9e 0x18cc36b85c685b3 0x85e10b892c860b 0x18cc2e3861f0306) (w 0x1b3c1dc83468737 0xc5411c43478a2a 0xebe168866a874b 0x10cc0bf803d0329))) (q (q (w 0xad4040841181c2 0x244135854b040a 0xe40e6883904de 0x7443d686468123) (w 0x104e1d48728839b 0x14643ca856902a5 0x10561d484130f3a 0x19ca20bc2490cf1)) (q (w 0xf6c1ec843b0d7a 0x5240a1890d0833 0xc340f14423828e 0x51c0a18455117a) (w 0xe441283db07b2 0xf641eb84230d7e 0x5243a2838c83c7 0x19ba186c1470286)))) (q (q (q (w 0xf641eb841907ea 0xfd61ba8402871b 0x18bc06c84170e31 0x20fc18680f90d8e) (w 0x53430d81470292 0x1064337884f071a 0x50c0f183d707b2 0x1a9c37c821e8807)) (q (w 0xc3430d862f082e 0x19dc0a38149107e 0x78c1c6814d0e8a 0x1dfa0f1c4030286) (w 0x6cc0eb8589021a 0xf6422a88bd05d2 0x78c332883f07b6 0x5240a381430bea))) (q (q (w 0x1f3c45e430d8c5e 0xf640a3814308aa 0x38a186c30d07b6 0x1aaa1edc22b06b6) (w 0xc3441240bb8176 0x1bac33944038072 0x51c0a48143061a 0xc541f785c2861b)) (q (w 0xe843e684178bc2 0x100c35f861b03da 0x78c33283d907ae 0x51c0a185f50c5e) (w 0x78e18683df0292 0x52401c884f066d 0xf640a3814307ae 0x78a186c1e3002e))))))) (q (q (q (q (q (q (w 0x11bc20b43378fbe 0x19cc21d866f0742 0xf641eb830d066e 0x50c0a481470bea) (w 0x78c00b861b03da 0x1a441241438c5e 0x2f2034c1430cca 0x19bc3e6815d0122)) (q (w 0x18c3638419071a 0x46400b80690072 0x1a60a1866503c6 0x9f205ec74304c5) (w 0x19434241438692 0x7340e8862480cb 0x5260ea8208828f 0x14120e6c7e50071))) (q (q (w 0x2dc1a583cd0c16 0x21415f831b04fa 0x16400e890283c7 0xe418f80b705ce) (w 0x78c18d81430de2 0x1a4144401d810a 0x50e0348696810b 0x1ed20f1c0690e69)) (q (w 0x1a41c1427d80d2 0xc3603483848513 0x215a06ac06901a9 0x1a42a1431b80d2) (w 0xcde0348540863f 0x11021a4c069092d 0x1a41c0434b80d2 0xc6603483188703)))) (q (q (q (w 0x1a1c1c0690bad 0x1a4459400780d2 0x5be034816e870b 0x1f21c6c069125d) (w 0x1a40ff407d80d2 0xb0603482c083ff 0x612005c0690015 0x1a404a418580d2)) (q (w 0x1e60348078812b 0xe2a1e5c0690795 0x1a4106438b80d2 0x83604c821080d3) (w 0x76409801d11e1 0xfe1c580b1007d 0xb4c108c3450039 0x9d413b878685a7))) (q (q (w 0xc8e1d0832287af 0x128432a85310b79 0x189c0f683d70aae 0xf6621f864e87af) (w 0x100e328843d0bf9 0xca220bc3730039 0xe72194c27504e2 0x9f220cc71501b2)) (q (w 0x3742de42c38586 0xe7613a8273073a 0x108e19487070a75 0xc8a0a9c6e102a5) (w 0x193c00e865506aa 0x9cc03185fd087e 0x184c05c833704ea 0x108c329432387ae))))) (q (q (q (q (w 0x194432a83ad0bba 0x18e408285fd087a 0x108e1eb8613002e 0xec3888733065d) (w 0x1bfc46780a7006e 0x108c031870302b6 0x16f408283230c92 0xf5c30980170c72)) (q (w 0x1f9410d40378c96 0xf5c309843f0bfa 0xdc12b8654865f 0x18e42de832f0c9e) (w 0xde1eb8613002e 0x194c2fb885b0805 0xcf4194809706aa 0x9d413886490296))) (q (q (w 0x95e19183d70c26 0x10fc2fe87e50831 0x145428f82570c9e 0xdc0f484670aaa) (w 0x9dc13985bd020a 0x184c00b863904ea 0x16f201bc64b07ae 0x194c13a865510ce)) (q (w 0x95e01b86270582 0x1942138c3830dd1 0xf642fe843d04ae 0x25c10142578bfa) (w 0x1bec2a9814b08ce 0xfec14b839d0a3a 0xf5c309827504ee 0x18c12b414b84ae)))) (q (q (q (w 0x52c21386ff0407 0x189c12b83d70c26 0x1154157881c8297 0xafc20f842909ce) (w 0x194417f820305c6 0x154c233843b03d2 0x9dc05a839d0a3a 0x184c12b803704ea)) (q (w 0x52c327862707ae 0xa4c15e8084806f 0x80e23880848297 0x95e05b80b10dc9) (w 0x18ca00dc13f0035 0x190c30f8681036a 0x32c32e413f8d06 0x7e61d681f88197))) (q (q (w 0xe6a139c4a30a69 0x44c2e3866901ba 0xc5404f879901e2 0x3ba13ac6330cbe) (w 0x1c52077c10f00a6 0x23c43454277813e 0x1ab41dc42af813e 0x4343ab84f10d9e)) (q (w 0xdd41bd86690332 0x3bc2c682af06aa 0x190c13a82770072 0x1fda086c09f0f32) (w 0x171c32183550306 0x23c405641998d5a 0x2b633480050332 0xc5431983ef0d05)))))) (q (q (q (q (q (w 0x2b432f821b03d2 0x1e6432187150e86 0x171c301810f013e 0x4340d586690d5a) (w 0x43604f8847015b 0x6662e383a90d05 0x7b40d5c31507dd 0x140c34541e98c66)) (q (w 0x1ffc34181e90cbe 0x187c05685c70226 0x163213ac199021a 0xfe4081864300d6) (w 0x1a2a13bc6690b8e 0x18ca157c5e500c6 0x190c30f85c7005e 0x9d413b8199055e))) (q (q (w 0x197c0568503013e 0x5dc17e402f821a 0xbc0f48682815b 0x664086861f0b8e) (w 0x21ec406814a805f 0x436345830102b2 0x4320ccc11701ae 0x45c0cc80810d66)) (q (w 0x7d444483048103 0xc5401780810cd2 0x48c30140818cbe 0x19a40fa8304821b) (w 0x163407d865f062a 0x6662e3802f0b56 0x14640f4c4130d05 0x190c38a80bd09d2)))) (q (q (q (w 0x18cc0c180dd002e 0x3ec32f8017015e 0x171c01785ab0b1a 0x8a413940bd8102) (w 0x145414283c284eb 0x1dd41e784d9073e 0xe7c3a94277862a 0x145428f837d0732)) (q (w 0x1a04121871d09c6 0x46413b822f04d6 0x3ec06e82750c86 0x90e18a861f0b1a) (w 0x66405e804d0c66 0x16ac32f85c70102 0x264121404d805e 0x2b411f40bd8416))) (q (q (w 0x2b627984a104c6 0x60c056852103d1 0x2f430f80170c86 0x66402680d90c66) (w 0x171c040858d01f6 0x13601785ab0cbe 0xbd434d80630de9 0x432040c0b10632)) (q (w 0x14c031868b0a06 0x5c0268081005e 0x48c0db8344815b 0x224345808b069a) (w 0x2b407a80f7066e 0xbc00280810cd2 0x1602680170162 0x171c0c182290ecd))))) (q (q (q (q (w 0x18cc07c81190c86 0xe8436988608103 0x1b3c370834c8117 0xfbc298831109c6) (w 0x19a42e386ad0d06 0xbc2d581ed0102 0x1430f804d0162 0x1b74345400581f2)) (q (w 0x2c431980050ffe 0xdc24a4005809a 0x13601b84fc805f 0x9ea040c03709fd) (w 0xdc1c440ad806e 0x3de01b83d0817b 0x55a086c0370a15 0xdc3804123806e))) (q (q (w 0x60e01b854c82af 0xcaa01bc0370311 0xed408d4189802e 0x66619c83468237) (w 0x1d720c4c1890c85 0xcb448f41e9875a 0x17d2121c293010a 0x90c3fe886b08e2)) (q (w 0x90e3a38293010a 0x90c1f9841d05c1 0xf7c3418727102a 0x121434a82028487) (w 0x6160c283c484eb 0x65400442778e56 0x8ec018823c8013 0x93c0c584908063)))) (q (q (q (w 0x8f605f88428317 0x2084035801f0799 0x3fc07c85bb0ffe 0x6c200fc23d0216) (w 0x3e402881af03a6 0x2fc085801f1086 0x1c40398044803f 0x78441d804b05f2)) (q (w 0x3e444480530606 0x7c01c843d017e 0x210c1da80bf01d2 0xa2c401401f817e) (w 0x13e41ad874d05d2 0x2a448380c3089a 0xad42e48097013e 0x3e42e28931123e))) (q (q (w 0x163a022c843076a 0x162c2c8891f0432 0x81408f80450206 0x76c21f800d040e) (w 0x7c4137826b0072 0x5c01480f90daa 0x243dc400d9086 0x1b1c483803d0076)) (q (w 0xe403189310ffe 0x210c07c858d087a 0x2443634009801a 0x40c2e3843d0072) (w 0x3e4421800d0012 0x10f40d880388013 0x240d2400d8c86 0x27c3514009876a)))))))) (q (q (q (q (q (q (q (w 0xcd40ca82668077 0x1c09e843302fe 0x1ffc28681551072 0x341fc843d0072) (w 0xed400f82d701f2 0x3d2003c00900a6 0x3e4025848f013e 0x1d541da801f05ae)) (q (w 0x24003830300a6 0x11604b8212800f 0xe2039c7a30c3d 0xf8c23140918bee) (w 0x1c7435c821e817f 0x47e271826881ff 0x18d441484890b39 0xed40238842827b))) (q (q (w 0x8c2d1401f803e 0xe9c0f08818808f 0x3ec2c388210072 0x23c00f80470b82) (w 0x11c2e080fb0b0e 0x14c1b5408f803e 0xcd40ac4155811e 0x55604780f902aa)) (q (w 0xa5c0d7c4810709 0x6c62e385c505fe 0x163435882ff035d 0x10f421f81b101f6) (w 0xaca0d7c0f90672 0x1f41a581df0dd2 0x354155837106e6 0x11a06ac2ff0d86)))) (q (q (q (w 0x554047801f035e 0x1ffc31483cc803f 0x3e406a801d0182 0x11e00f8039011e) (w 0x3e4023873104f9 0x7e00f8039011e 0x13ea000c0010b95 0x3440668379002a)) (q (w 0x1b14137826b040a 0x7c0a080a901f2 0x5407c854a802b 0x7e0c0826a802b) (w 0x11e05b80f90f01 0x15dc2c180fb0b75 0x3d400a8286811f 0x5407480a901f2))) (q (q (w 0x1c40b8802a816f 0x23c011402b80de 0xdd404780828047 0x54011406f802a) (w 0x3e403783c6802b 0x22416f834e8047 0x20ac078803501c2 0x8c03780150152)) (q (w 0x54200ac0b701f2 0xb54015402381f2 0x11c07c837104fa 0x3e40298159078e) (w 0x5405b83010046 0x8e0eb8038802b 0xe2015c17b047d 0xc2424340358ffe))))) (q (q (q (q (w 0x1c72023c017113e 0x137c06380e501ce 0x1dd426c84d50956 0x1c60e5803880df) (w 0x2f2041c2db0071 0xe8418a846b104e 0x224429285610a1e 0x23e28986368113)) (q (w 0x2de48f88d910b5 0x5a2063c08f0c55 0x101414e40cd84ba 0x1c9412485d881a3) (w 0x3961ad846b0112 0x3fa073c35b0111 0x92438e40f1848e 0x3ee32286210d0a))) (q (q (w 0xec20a0c24901fd 0x9c4148415190be 0xe8405e415585fe 0x1754315825902b3) (w 0x219c2dd4169823a 0x50c1a4848082e3 0x1ce20a1c5af06de 0x1a4c23c412f825e)) (q (w 0x11540d983fd10ca 0x11e20bdc46b08b2 0x13cc34888650a0e 0x10b424685730ade) (w 0x5ee235824902f6 0x1ce423783550ee5 0x7412c4181803a 0x7408e41af86aa)))) (q (q (q (w 0x52a0d8c35506b6 0x38c315414b8642 0x72e0d78635032e 0x74e00e82970585) (w 0x74013822b0301 0x72e0e586328303 0x56e0ad89170cc1 0x22205dc0bb001d)) (q (w 0x2262ea811d04b2 0x14a4348880f08f5 0x122c0ab842d0776 0x9e41b283630886) (w 0xbb40e241d78742 0xeec23d840101ee 0x15c42b786cf0d22 0x10fc22181b303ae))) (q (q (w 0x3de1d0827906c6 0x1c2436781570775 0x3dc13284eb09e2 0x94c12a836306ca) (w 0x2ec0cb875d04f2 0x18b422183a10112 0x10fc01c846b0baa 0x42429540bb8c62)) (q (w 0x3dc21d85c481ef 0xf040bd40f7848e 0x55e150810c8213 0x12320e2c2190b75) (w 0x9920ebc3d507a6 0x21720e0c2270382 0x9c42d41df86ee 0x4be09a812e83c3)))))) (q (q (q (q (q (w 0xf7c00e836d0155 0x19b410c85c08157 0x1ab433441358cd6 0x8161d483ee83e3) (w 0x171c3418207862a 0xc0c02a82a8847b 0x8341f4804280ab 0x1f12021c43b0b56)) (q (w 0x18ca106c09d0bd2 0x8fe2c086371232 0x93e3ff80030799 0x1b1c3ff800301c1) (w 0x95600b868b04a7 0x1b1c3ff841104dd 0x30427c850884b3 0xfbc2e3425d852e))) (q (q (w 0x97408e831504cf 0x1a0c31980730742 0xe421e80050cd2 0x95612a801704b2) (w 0x93c0ea830b01e9 0x55a12ec01700c6 0xeec3c782cd031a 0x1b3c2b480eb0772)) (q (w 0x138c26e83130966 0x1c6c0b9853107de 0x6361d086310b8a 0x199c134c63103da) (w 0x97401c843f0cfe 0x4ba137c2550886 0x4be14b84f90dce 0x17cc03288710179)))) (q (q (q (w 0x17d4238834880cb 0x2c13684830486 0x110c03284bd080a 0x39a032c12f07be) (w 0x7b41f785c90b62 0x4743a6831502d2 0x53c101809481cf 0x58413684830836)) (q (w 0x12f420289010016 0x39c032414f802e 0x196097811d07be 0x53c03281350c55) (w 0x95413781bb025e 0x136c25081a280cb 0xae43ea81ed064e 0x3cc17382e901b2))) (q (q (w 0x8400c811d012e 0x304498878100be 0x9540dd803900ca 0x97400b83408043) (w 0x166a032c02104aa 0xd74202800b071a 0x188c1d080bd0e0a 0xf7c12a86170ba2)) (q (w 0x84013801d023a 0x14b2010c065002e 0xd6c0fc40659072 0x3ce06c87bc81cf) (w 0x9b404a88d104d5 0x192097c6d5080a 0xeb402740658006 0x20a431986370c6a))))) (q (q (q (q (w 0xd5400e868c809f 0x128422f867e829f 0x1c2429285190a5e 0x173400e41698a4e) (w 0x40a7834302d2 0x146444e41a38876 0x47445183430a4a 0x10f401c80630346)) (q (w 0x68e000804f10e2 0x68c34082190d05 0x2aa027c001009e 0x1f5408e80ab87fe) (w 0x68e295858105e6 0x1a842e281690775 0x6ac42c416990e2 0x2f20ddc871055a))) (q (q (w 0x146444e81f98b62 0x4740dd83430a4a 0x68c0f681690156 0x10f421d803900c6) (w 0xd9c27b416990e2 0x20cc3c782cd0082 0x1b3c2b480eb035a 0x138c26e84b30a3e)) (q (w 0xfbc06e85310626 0x16342e3868304a2 0x18cc33880730b56 0x5c438804f02d2) (w 0x10601081150222 0x10f408e86ef0155 0xfbc335831508ca 0x7b4336874d0432)))) (q (q (q (w 0x10431586690b82 0x13e3d880388083 0x472075c35d0179 0xa8a08ac2d30356) (w 0x5dc154823b05d2 0xe40ea870d00c6 0x7b421f83ad04a2 0x20a4346884910fa)) (q (w 0x840888041002e 0xeb4235813c82d3 0x4f631b85b90c6a 0x8bc23f83e50d4d) (w 0x136c2d7867f0d0a 0x68e29486910a5e 0x47c09880d90725 0xe40ea80030e1a))) (q (q (w 0x1b3c0d1818d087e 0x4f40f68443002e 0x21c41dc411f8182 0xf9c2e7411f823e) (w 0x1554287818d0f8a 0xee40cc85250346 0x5a408f811d10e2 0x4f40f680410886)) (q (w 0x164a08fc0210222 0x18c158413188be 0x10fc0d1c03902d3 0x4441008631008e) (w 0x63433f41ab86aa 0x11c0b48039087e 0x472023c1110886 0x6ac0f680470376))))))) (q (q (q (q (q (q (w 0x84088804106aa 0x9a433f4047823e 0x5940b48039087e 0x110c00b84d70182) (w 0x47c01081110082 0x167404c808e823f 0x6ae1d285ae811f 0x2643fd83e90425)) (q (w 0x14640d5818d0262 0x136427185710a1e 0x21c41dc81990a4a 0x47c08e808f03da) (w 0x4440208443008e 0x75401f40478042 0x1eac18880ec807f 0x1a641e4842508ce))) (q (q (w 0xee42928561007e 0xa5c0a780c110e2 0xfe1ef8111002e 0x47445182cb03f1) (w 0x44409e81ed007e 0x84023887107be 0x2dc04a403f8082 0x106c15d888f03b6)) (q (w 0x12f4169884f084a 0x5c01f84050272 0x10402380210222 0x11e0a788a2807f) (w 0x5a43be87a502c9 0x44400b843f0072 0x2fc23d408f8cce 0x2560f6846b0d4e)))) (q (q (q (w 0x2de31582190cd5 0x19b405b874d0229 0x18ac2e0808f03da 0xfe0108041007e) (w 0x1a2c08c801704a5 0x18d422f86848083 0xf1426583b2811f 0x46417f80d5101a)) (q (w 0xbfc00583ca816f 0x30608c821d017f 0x1cc34183dd0001 0xe421e86330d02) (w 0x35608c801704b2 0xe2076c19b02c1 0x5f401c411582fe 0x4c60ae8038823f))) (q (q (w 0xe2028c0510071 0x72401c406380c6 0x4f60cd81628273 0xe20a7c70f0071) (w 0x10cc01c415d8de2 0x58e0db803882c3 0x1cea0b2c28f0071 0xc7c01c41698336)) (q (w 0x5fe30c803882fb 0xe20c6c8390071 0x1c5401c41ad912e 0x6ee18b8038836f) (w 0xe20e4c8010071 0x18401c41d5893a 0x69e0d3803880c3 0xe20edc6290071))))) (q (q (q (q (w 0x224c01c41f98412 0x8260cd886c8407 0xe2109c6c70071 0x246c01c42198fa6) (w 0x17602e8038843b 0xe2024c0490071 0x35c01c412b8256 0x8be0cd836881af)) (q (w 0xe20cac1950071 0x1a401c42518552 0x5260a4803880d3 0xe202bc0570071) (w 0x159c01c42558716 0x9ae146803884d3 0xe2136c3250071 0xf3401c40038006))) (q (q (w 0x6e00d803884df 0xe2068c0d10071 0xec01c42718e62 0x7e0cd801e8077) (w 0xe202ac0550071 0xe4401c406580ca 0x56e0ad80388337 0xe2127c24f0071)) (q (w 0x97401c42798536 0x96612c803884bb 0x7da01cc2530071 0x5c01c41f7802a) (w 0x94e3ed803f01f2 0x97213dc0590ed5 0xfc07c8253087e 0x162c08185c484bb)))) (q (q (q (w 0x3e43fa825d0cce 0x962081c253007e 0x22129c03f01f2 0x7c40e7425d8fea) (w 0x151c03580d9012e 0x3e4334815f0012 0x10f401f81f7002a 0x974315406b84a6)) (q (w 0x2409a41cf81f2 0x3e403581cf0fea 0xe841334009807e 0x19a40398683062a) (w 0x24097843d0c66 0xfc0fb80f9002e 0x115a004c2530206 0x52417384211116))) (q (q (w 0x1b2c0d1819b0d5e 0x5c30e85a1087e 0x3ac061403f8222 0x9c01f83df003a) (w 0xe8c088859b0ba2 0xa401085b70c2e 0x962004c009002e 0x4643198021887a)) (q (w 0x354004403f8012 0x106020800880d7 0x1ce004811904b1 0x105c06182070b8d) (w 0x5c039843d0d06 0x7b403580090082 0x2dc004403f807e 0xfaa039c03f00d7)))))) (q (q (q (q (q (w 0x1f41a581e3086a 0xf143618281061a 0x77203ec2ff101a 0x101c15d87910526) (w 0x7c076807d071e 0xbfc0e387550496 0x2408c801703a6 0x30401f8073003f)) (q (w 0x10201fc009007e 0x8430f404180d6 0x5c01f81190043 0x7e020801f0012) (w 0x7c08c812f0041 0xfc00b80090082 0x30a00bc4cf0013 0x174379850f0086))) (q (q (w 0x98406c84e903fa 0x3dc115820b01fe 0x2421d80050fda 0x3dc07f401f8fb6) (w 0x1a3405481b701b2 0x19ec1ed80e30186 0x1f6c2328003003e 0x8ac10580090a56)) (q (w 0x93c498811a803f 0x8607c87db08ca 0xfb41058017003e 0x25c06c81b6803f) (w 0x1060c6824e807f 0x42c12d812b01bd 0x714323404381f2 0x1ce004862500d7)))) (q (q (q (w 0x1cbc139803f01fd 0x18dc01fc22b0b96 0x1cbc3a6869c80fb 0x1f603e80728153) (w 0x1cc00f80090175 0x11ac12640b780fa 0x6d412484eb0e12 0x1cc03e80b70177)) (q (w 0x129c05d857880fb 0x25203ec07300fa 0x13b437985610d22 0x199c33681b509d2) (w 0x1cc115807d0c56 0x9241d082c680fb 0x10c0fb84a70af2 0x1ce00f807d00e6))) (q (q (w 0x3a407c812b0349 0x1cc333843f016f 0x1ce00f800900fa 0x13740db80d901f5) (w 0x1a14124826109d2 0x1f600180330c8a 0x12cc36780370775 0xb4407d893509c6)) (q (w 0x17bc0db80d90b92 0xcc34282490cea 0x10c061807d0006 0x82c31a866b003e) (w 0xde00480730c8a 0x6dc06c82d100ad 0x30c019803700c6 0xc34286350492))))) (q (q (q (q (w 0x1cc322866b0086 0xce004820b003e 0xb2408680cf0315 0x224424882a106ae) (w 0x1c2436783af0116 0x13a427584f109ba 0x1a14124866b04c2 0x19601a8064806f)) (q (w 0xbb443281bf0305 0x31401683bb09d6 0x194087858f019e 0x19ac10585c905a2) (w 0x1a1412486750bde 0xb44067805680cb 0x89c110806500c6 0x10c01980370ef2))) (q (q (w 0x924335801f0886 0x1cc32286850c6a 0x1cc33e843f0012 0xce0c38128803f) (w 0x17140b983a90059 0x1a0a016c67f0b16 0x45c016843b012a 0x1bcc2b086910072)) (q (w 0x87c27484eb09da 0x14ac267822b03a2 0xb610580090fb6 0x15b421682a700fd) (w 0xd4c0dd82b90b76 0x189432382ff00c6 0x7440d440378012 0x6cc13284eb0e12)))) (q (q (q (w 0x18dc17f806304a2 0x9da021c22b0416 0x18c0c2405780c6 0xea4015406585fe) (w 0x110c095858b02e6 0x59c019402b8b8a 0x8ec28080a5011a 0x7b423586a70062)) (q (w 0x13a426e86f30456 0x87c275870903ae 0x171401580338b52 0x1374379822b012a) (w 0x1c2425884e90ac2 0x87c276869109d6 0x1712015c44300ae 0x1bcc11580950066))) (q (q (w 0x13b434884e90ac2 0xac089803f043e 0xb401b804303a2 0x4841d9402b803e) (w 0xb617f83c5101a 0x190431881730281 0x10fc33f8009087e 0x82c01c402b8056)) (q (w 0x192019c02b01f2 0x1f6c019403781f2 0x10e00487e28067 0xcc01580f90059) (w 0xce1f6802b803e 0x13c15c82fb0b91 0x1a1401b864505fe 0xac0048635003e))))))))) (q (q (q (q (q (q (q (q (w 0xac33e843f0066 0x8cc0b98934803f 0x764223877e8057 0x19fc12483a10026) (w 0x24cc0db40338876 0x134c274809709ba 0x17202bc24910c2 0x15c11485ab01c2)) (q (w 0xcc34180050fda 0x14ac0018465099e 0xce3ed820b0012 0x82032c00900cd) (w 0x8601980170416 0x12b405882830631 0xdcc14c83ff04de 0xae21d802a8067))) (q (q (w 0xac34182050b8d 0x51c01c8315022e 0x8400480330186 0x82c0018017003e) (w 0xe200bc52b03da 0x1f6c105801701f2 0x8620e82e2802f 0xbdc15e81a708b1)) (q (w 0x1c400d402b886a 0x1b3c2b481528037 0xe5a019c4e309ba 0x7240dd82b905d2) (w 0xe606c86fd053e 0x6dc02e809f04dd 0x26406340398072 0x82c061859d0402)))) (q (q (q (w 0x2642b2405d8c56 0x6ac2d785170452 0x172c422821680cf 0x243368315028e) (w 0x9bc43c808480e3 0x1ce0be81df068a 0xe2038c0710c6d 0xe8418a831b10ba)) (q (w 0x30c038862b00ba 0x6da01cc20b00e6 0x8ec06c8177029e 0x16ec01982490e3a) (w 0x814031820b0742 0x8142e081ed062a 0x1c401c81ed062a 0xc01580730186))) (q (q (w 0x7c00b820b0012 0xb2423681568007 0x1dfc36c86ed03b2 0xcc11d819f02f2) (w 0x19fc0f682490742 0x10fc31886410cce 0x5c22180090006 0x1040834003803e)) (q (w 0x8c02a403381f2 0x10fc0f240238066 0x2410580170046 0xcc404240038006) (w 0xac144879710ba 0x8e00f80170006 0x6600c86fd03d5 0xae07c8015017d))))) (q (q (q (q (w 0x1c62019c3871249 0x16a449a82290342 0xcc21f864102e6 0x8c00481470af2) (w 0x7c00b80030056 0x5e087812a8007 0x7e114809909a5 0x8e00481cb0c49)) (q (w 0x5f412a80b102fd 0xce14b826b00c6 0x18f41ad87e70179 0x24d201cc5d90c8a) (w 0x33c1fb8247089e 0x240d8815f0b92 0x10610580c3062a 0xc1436b83db0b91))) (q (q (w 0x82c06183150082 0x17040c880f08083 0x30c01c80410cd6 0x82c001802307be) (w 0x8e00180330012 0xce01181d30005 0x18d42dc81510c6d 0xb3a01cc0090c4a)) (q (w 0x1ea42dd836100de 0x34089840f0b3e 0x10610580c30c8a 0x9e4098842900c1) (w 0xfa02ac03504de 0xfe02b868500ae 0xc5411282050d09 0x7b4020803f0456)))) (q (q (q (w 0x30c01180090072 0x872011c20b0066 0xf408a8161032a 0xc10980550067) (w 0x244a011c02301f2 0x130c2638075026e 0x7a42dc402f805e 0x65c31b846b028e)) (q (w 0x82c31586350c4a 0x39c061403d8012 0x18f42dd826d0c8e 0x24001820b0c8a) (w 0xefc177403f807a 0x4403b802e8083 0x1a9c3ba8031024e 0x3fc27486f309ba))) (q (q (w 0x8ac0a38011843e 0x7b4004800307be 0x332017c03f007a 0x15637183bb0d3e) (w 0x13c0dd814b0159 0xba417682f10976 0x1de400b858f00aa 0x172434282d100ae)) (q (w 0xfc01786750cd6 0x110c00183df007a 0x1c31e40178046 0x2405b8016805f) (w 0x8ac00840178046 0xc1ef814700d6 0x46004803903da 0x137428c8709011d)))))) (q (q (q (q (q (w 0x91c13084e909d6 0xe400886450b92 0xfd4061403d8012 0x1de41028311062a) (w 0x19142e48685007a 0x82c01c81ed0022 0x1642008c0170012 0x4201cc5cb0202)) (q (w 0x460118017006e 0x18540084017828a 0x16409d40238012 0x1b3c1de874905d2) (w 0x13c40d8801d052e 0x1400481bd04ca 0x25c03c40378cd2 0xc01b85c704e6))) (q (q (w 0x8c00b843d0456 0x5343cd40378022 0x1adc19e87cb095e 0x1bcc28785610d22) (w 0x8da01ec4e909da 0x1ebc25f812d0342 0xf410f8265048a 0x8ac0f683df062a)) (q (w 0x19a401b80c302be 0x82c21e85eb0ce2 0x8c00b80030022 0x4fa01bc01111ee) (w 0x74c06186830082 0x44105822b087a 0x5c0f680090006 0x4447b8023006e)))) (q (q (q (w 0xf60038818806f 0x136c250819d04bd 0xdfa01fc24909e6 0x1a0c477803f0aae) (w 0x8ac00b81ed087a 0x8c01b81f70022 0x191200bc01111ee 0x8e004862500d6)) (q (w 0x18ac0d786090c6d 0xde0048635032e 0x113423382570b65 0xa5427482e90ac2) (w 0xc0c43d40418372 0x19b40a180410b22 0x6041aa83c905de 0x7b4105801d052e))) (q (q (w 0x2a433640418456 0x1dba02ac20b0186 0x134c01f833b0aae 0x104061805505de) (w 0x7b4001820b0456 0x67c18340418022 0x741aa874b1122 0xc410640558492)) (q (w 0x13a404d855709ba 0x7b443084d3007e 0x10c40ec40318492 0x12fc02684990f5e) (w 0xeea026c5370a72 0x1b3c2b488650246 0x155c2aa856109e6 0x884026812d0f8a))))) (q (q (q (q (w 0xd5c1ac8031044e 0x30c1d78031817a 0x19d4335868500aa 0xdc0f680410bde) (w 0x5c00183df0416 0x249201bc0110046 0x10242ce8435061a 0xc5431b846b045a)) (q (w 0x82c0e982ff0186 0x8ac00b80370006 0x211407f40418046 0x1d72026c009028e) (w 0x11ac1248109073e 0x8ac02082ff009a 0x8e01b8023002e 0x1a1418a82050b91))) (q (q (w 0x18d40f681d30186 0xc10580370046 0x24003862a8047 0xfc2ab82dc806f) (w 0x7dc11580070cda 0x8c0088037005e 0x19aa017c0090006 0x24001802f000e)) (q (w 0xeac2ad402f8046 0xd541cf846b08fa 0xbfc36183c50c6e 0x241058635032e) (w 0xbc01181f701f2 0x14c01c4037802e 0xe607c844304ee 0xfc2b1835108f9)))) (q (q (q (w 0x1ac115803908d6 0x14c0fd403981f2 0xe432282ff030a 0x8c07c802f006e) (w 0x460088009002e 0x5e041865b0ff1 0x8e00487cb0c49 0x98a017c03504dd)) (q (w 0xbac22780810462 0x2f41dd835906ae 0xb9a01bc3a10382 0x9d441b40398516) (w 0x8e42ce831b002e 0x18ac10880c3062a 0x5e00180110416 0x9ac02483f10855))) (q (q (w 0xfe08a81d5057e 0x13cc2928065006d 0x18dc00b85170a1e 0x18b431286330c56) (w 0x30c1ef80090baa 0x82c00180110422 0x16c15b8510802f 0xec172874d0516)) (q (w 0x5b401a81e700da 0x9a4031826f0f4e 0xae421284290406 0x82c00882110186) (w 0x240018439007e 0x106033866c806f 0x8ec15b819909c5 0x177c249817700b6))))))) (q (q (q (q (q (q (w 0xec03681470e9a 0x9bc149830f006a 0x30c0ae8063009e 0xfc10580110422) (w 0x5c0f680090872 0x5e001803704f2 0x9e400b80f9005d 0xc004803f006e)) (q (w 0x51c13140178872 0x8fc0e1852f09e6 0x1894319862b0b02 0x1454111402f8012) (w 0x8ec44584e3090e 0x10ac0f381770926 0x1e9a01bc28b0406 0x92401b842707e2))) (q (q (w 0x1c418a82050b76 0x574055816f0186 0x2401781ed00c6 0x58c14180110416) (w 0x6940018017057a 0x5e00b800902c6 0x1d62018c3a10061 0xc406180ab00be)) (q (w 0x19c432180050d06 0x20640a2843d0bd6 0xc1ef820b0012 0xc004803d0022) (w 0x216a00bc017006f 0x2c02e803b8636 0x4400b803d85a6 0x75c066403f8006)))) (q (q (q (w 0x16ec02b824910ca 0x158427984a10ad2 0x134409687c50aae 0x1c418a82050976) (w 0xf7c004803f03da 0x4416980c30886 0x6941058003002e 0x5c001800901a2)) (q (w 0x10432340498022 0x167c3d481f2809b 0x1654018404f8c7a 0x13c00f85a30b4a) (w 0x30c0f6803b009a 0x24169800b007e 0x4400b83df0416 0x2052018c0490006))) (q (q (w 0xc0c029822f0042 0x2c01d8107121e 0x1240188015080a 0xc1058009002e) (w 0x9b400140178022 0x8142dd40218012 0x840618031862a 0x24312864703da)) (q (w 0x4e40b640218416 0xbe00b811f005e 0x4400180630155 0x1bcc02281b6807f) (w 0x219449a84e901b2 0x1e9c12481b3029a 0x30c031807102da 0x8401781ed007e))))) (q (q (q (q (w 0xdc00b820b023e 0xc008803d0043 0x8c1d082d8805f 0x8e004863d0c8e) (w 0xde0f6803b0081 0x1f1201dc74d10e9 0xdc43284e90ac2 0x30c1e4802f0046)) (q (w 0x2c174807b0366 0x1d1c21b873d05a6 0xc008820b0042 0x8142e04017802e) (w 0x7b4003866d062a 0x7dc001800900ca 0x15442ce4007802e 0x27406d882e802f))) (q (q (w 0x1ca41ca84910136 0x1bcc28c8709041e 0xc5413084e909d6 0x189411480168043) (w 0xd7c2ce40178012 0x44c1458025054a 0xb9c39f84f70b02 0x111422380d70426)) (q (w 0x36406d82b9058a 0x1c2439483950922 0x13bc23681ef0a32 0x1d7401084e909d6) (w 0x217c2dc801704c2 0x18dc18a8063028e 0x175431686250c66 0x1c20b80c30012)))) (q (q (q (w 0x5e10580030022 0x191a010c1ad0b21 0x7e401040238062 0x211449a81b30386) (w 0x81c2c940218d06 0x8c010801f0aa2 0x5c0f68063028e 0x1c20b80c30012)) (q (w 0x5e10580030022 0x10f411e401f828a 0x30c00b801f03da 0xc0088007082e) (w 0x222c24340178416 0xa24070826b02c2 0x7e13880350426 0x7fc2e381010b19))) (q (q (w 0x3e4006801f087a 0x440038009002e 0x4400182c10416 0x1440d24003800e) (w 0x76422386e2800f 0x3612483ad0026 0x188a008c0030b41 0x9c00e80c301ca)) (q (w 0x2430786170c42 0x73404840138006 0x440ed83e0802f 0x16dc00686228023) (w 0x17fc08a815a801b 0x187c0068616803f 0xc00486110c1e 0x3405a801e801b)))))) (q (q (q (q (q (w 0x3d2006c01100c6 0x24003801f839a 0xc006802901f2 0xa4031801e800f) (w 0x37420a400d81f2 0x4740138623062a 0x24308801103a6 0xc00385b70c1e)) (q (w 0x6da003c011002e 0x15a4260851901e6 0x3942ba849b0186 0x183c12480270c42) (w 0xe8400180090c22 0x121c10c80688023 0x9c03180070022 0x10a40b240118006))) (q (q (w 0x185c17f83530032 0x18c311801b0022 0x1a008c0070006 0x5e008800303c2) (w 0xbfc492889b02f5 0x188c0138013003a 0x1c00880170c42 0xc30780090c22)) (q (w 0xd140598084800f 0x24c069401183be 0x2842a4847502ea 0x4e18d84850f92) (w 0x7340db803307c1 0x18ac0448636802f 0x1d0433640198c6a 0x5c003401b8cd6)))) (q (q (q (w 0x1f6c003c003001a 0x86c0438168801b 0xcca00bc0b90d6a 0x1a00fc0070006) (w 0x8d42d440218086 0xd541cf89250eba 0x924235817b0212 0x3c33382ff0cfe)) (q (w 0x1c21f86310cfa 0x86010801f001a 0x8601080b5003d 0x4cc00781050b91) (w 0x178c057833e801f 0x3c01680f90fb2 0x34004827b0fb2 0x84014801501f2))) (q (q (w 0x10f4003400f8006 0x1a00ac0030c3e 0x240c44021828a 0x74064811c8047) (w 0x6c42e883df004e 0x185c0018621001e 0x494007401d8006 0x17cc3a680bc804b)) (q (w 0x6c4012811d07be 0x24072801d001e 0x740128019023a 0x9400c811d0036) (w 0x33c0b5401b803a 0x2f402380a70816 0x1a1416883150492 0x6c32285ef0cd6))))) (q (q (q (q (w 0x24012811d0032 0x66007801d07be 0x103c311889b05dd 0x10f430f86c3124a) (w 0x243088007004e 0x3c00c81d30c1e 0x16413f401b8006 0x7600285090b56)) (q (w 0x23bc00e8249102d 0x514011843d0d06 0x6400381d3023a 0x9600d800f10a2) (w 0x9e1aa89250fd1 0xbfc22681130639 0x9c0c98600805b 0x6400486250c6e))) (q (q (w 0x191c18a8170804f 0x16bc4348592805f 0x107c30385ce8063 0xd8412085f10a1e) (w 0x9c0178031046a 0x55408e802d028e 0x64004802505fe 0x104a00dc00f0036)) (q (w 0x2bc2e480cf02d6 0xbfc428844d0a5a 0x47421e82490d02 0x6400381d30d0a) (w 0x3c00486450c6a 0x66001801b0c42 0x69407480a70c09 0x10f400e401b81f2)))) (q (q (q (w 0x1f64003802301fa 0xa400d80f90002 0x600480030032 0x417f844d0639) (w 0xc014801b01f2 0x6004800f0032 0x1e7c0fa810f0bf1 0x1a0c1d0877f017a)) (q (w 0xba408e843d0bd6 0xafc22680590f56 0xf7c01180211022 0x540038819016a) (w 0x10f4002400f801a 0x188a007c007001e 0x400383331276 0xc30780090c22))) (q (q (w 0x6600780030c2e 0x1c00482d30fc5 0x1032011c001001e 0x10fc32080bd0702) (w 0x191c1d08023023a 0x3c00380090bb2 0x8243db40238002 0x10d417b821508b2)) (q (w 0x5a40298011057a 0x2416980b9002e 0x4600080b5000e 0x32c04380ef0025) (w 0x2bc1d080bd0436 0x10fc2f385050016 0x2d4003827b094e 0x3c00c8011023a)))))))) (q (q (q (q (w 0x8040ac40138002 0x5e08e85d50c6e 0xba41db80971211 0x101422185af0486) (w 0xe0400580170076 0x474011801307be 0x400780190022 0x1c2422f85c08027)) (q (w 0x13a427584dd0a32 0x178c02585870fc2 0x5c0578908802f 0x18f433686c9080a) (w 0x1c00480130c56 0x400c80b5001e 0x21ac09e87ea801f 0x1134008800b0512))) (q (q (w 0x7c05a82ff000e 0x2e007800d0002 0x16415f80390145 0x171c28480dd0752) (w 0x10f4002801d0d06 0x2d40038009028e 0x105c08e80150042 0x16000800f0016)) (q (w 0x400582c1001d 0x63c2bb4005800a 0x6c0c480f903fe 0x400280030052) (w 0xa400d802b0012 0xc0048001000a 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h45 h55 h57 h59 h61 h78 h79 h92 h95 h97 h103 h109 h117 h123 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u103 (R u79 Z2428 79) 103) 127)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have good : Claims4 f s2360860 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1322 82),Z2656,Z4025⟩,⟨(R u65 Z443 65),(R u98 Z1737 98),(R (R Z3118 u123 123) u128 128),Z4163⟩,⟨Z791,(R u103 Z2046 103),Z3644,Z791⟩,⟨(R Z1070 u93 93),Z2265,(R Z3902 u93 93),(R Z1070 u93 93)⟩⟩,⟨⟨(R u65 Z129 65),Z1395,(R u125 (R u117 Z2735 117) 125),Z4048⟩,⟨Z541,(R u34 Z1810 34),Z3339,Z541⟩,⟨Z823,Z2117,Z3741,Z823⟩,⟨(R u55 Z1136 55),(R u45 Z2332 45),Z3929,(R u55 Z1136 55)⟩⟩,⟨⟨Z249,(R (R Z1473 u31 31) u61 61),(R u55 (R (R Z2829 u39 39) u53 53) 55),Z4073⟩,⟨Z569,Z1905,Z3496,Z569⟩,⟨(R u82 Z907 82),(R (R Z2195 u47 47) u59 59),Z3813,(R u82 Z907 82)⟩,⟨Z1200,(R (R Z2482 u111 111) u128 128),(R Z3952 u78 78),Z1200⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z1629 u31 31) u64 64),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4122⟩,⟨(R (R (R Z669 u78 78) u93 93) u109 109),(R (R (R u103 Z2005 103) u111 111) u119 119),Z3593,(R (R (R Z669 u78 78) u93 93) u109 109)⟩,⟨Z964,Z2233,Z3861,Z964⟩,⟨Z1228,(R u55 Z2595 55),Z3996,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1337 u92 92),Z2680,Z4030⟩,⟨(R u65 Z450 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3123 u92 92) u128 128),(R u65 Z450 65)⟩,⟨Z795,Z2054,Z3663,Z795⟩,⟨(R u18 Z1088 18),Z2269,Z3911,(R u18 Z1088 18)⟩⟩,⟨⟨(R Z190 u66 66),Z1400,(R u125 (R u117 Z2746 117) 125),(R Z4054 u93 93)⟩,⟨(R u79 Z545 79),(R u98 Z1827 98),Z3417,(R u79 Z545 79)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2151 98),Z3760,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1161,(R u45 Z2339 45),Z3934,Z1161⟩⟩,⟨⟨Z329,Z1504,(R u55 Z2863 55),Z4081⟩,⟨Z589,(R u34 Z1917 34),Z3525,Z589⟩,⟨(R u82 Z914 82),Z2211,Z3820,(R u82 Z914 82)⟩,⟨Z1211,Z2488,(R Z3959 u78 78),Z1211⟩⟩,⟨⟨Z387,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2965,Z4137⟩,⟨Z694,Z2011,Z3614,Z694⟩,⟨(R u18 Z981 18),Z2242,Z3873,(R u18 Z981 18)⟩,⟨Z1235,(R u55 Z2613 55),Z4006,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1366 u31 31) u59 59),Z2691,Z4035⟩,⟨(R Z484 u2 2),(R u103 Z1777 103),(R (R Z3201 u61 61) u64 64),(R Z484 u2 2)⟩,⟨(R u79 Z809 79),Z2064,Z3718,(R u79 Z809 79)⟩,⟨(R u82 Z1107 82),Z2274,(R Z3917 u126 126),(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1407,Z2773,(R Z4059 u93 93)⟩,⟨(R u79 Z551 79),(R u98 Z1838 98),Z3452,(R u79 Z551 79)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2160 98),Z3765,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R Z2379 u78 78) u109 109) u126 126),(R Z3941 u78 78),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z334 79),Z1510,Z2901,Z4095⟩,⟨(R Z614 u92 92),(R u98 Z1936 98),Z3564,(R Z614 u92 92)⟩,⟨Z940,(R (R Z2221 u111 111) u123 123),Z3835,Z940⟩,⟨Z1215,(R u34 (R u18 Z2557 18) 34),Z3983,Z1215⟩⟩,⟨⟨Z403,(R u34 (R u1 Z1663 1) 34),Z3007,Z4145⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z2029,Z3618,(R (R (R u79 Z773 79) u95 95) u111 111)⟩,⟨(R u82 Z1008 82),Z2254,Z3878,(R u82 Z1008 82)⟩,⟨Z1256,Z2636,Z4014,Z1256⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2699,Z4042⟩,⟨Z522,(R u103 Z1790 103),Z3328,Z522⟩,⟨(R u79 Z813 79),Z2094,Z3733,(R u79 Z813 79)⟩,⟨(R u82 Z1120 82),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3922,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1453,(R Z2805 u126 126),Z4065⟩,⟨(R u79 Z557 79),Z1852,Z3489,(R u79 Z557 79)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2170,Z3774,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1190,(R (R Z2458 u47 47) u64 64),(R (R Z3945 u78 78) u93 93),Z1190⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R (R (R Z1551 u78 78) u93 93) u126 126),(R (R Z2909 u119 119) u128 128),Z4116⟩,⟨Z618,(R u98 Z1943 98),Z3578,Z618⟩,⟨Z960,Z2228,Z3854,Z960⟩,⟨Z1222,(R u98 (R u82 Z2583 82) 98),Z3987,Z1222⟩⟩,⟨⟨(R u1 Z420 1),(R u34 Z1719 34),(R (R Z3092 u59 59) u64 64),(R Z4152 u126 126)⟩,⟨Z777,(R u103 Z2041 103),Z3633,Z777⟩,⟨Z1025,Z2258,(R Z3896 u78 78),Z1025⟩,⟨(R u18 Z1293 18),(R (R Z2645 u119 119) u123 123),(R Z4018 u93 93),(R u18 Z1293 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1323 82),Z2670,Z4026⟩,⟨(R u65 Z446 65),(R u98 Z1739 98),(R (R (R Z3119 u92 92) u123 123) u128 128),(R Z4164 u126 126)⟩,⟨Z792,(R u103 Z2047 103),Z3651,Z792⟩,⟨(R u18 Z1077 18),Z2266,Z3903,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1397,(R u117 Z2736 117),(R Z4049 u126 126)⟩,⟨Z542,(R u34 Z1811 34),Z3341,Z542⟩,⟨(R Z829 u78 78),(R u34 Z2132 34),Z3756,(R Z829 u78 78)⟩,⟨(R u55 Z1142 55),(R u45 Z2333 45),Z3931,(R u55 Z1142 55)⟩⟩,⟨⟨Z262,Z1500,Z2859,Z4075⟩,⟨Z575,(R u34 Z1906 34),Z3505,Z575⟩,⟨(R u82 Z909 82),(R (R Z2196 u47 47) u59 59),Z3816,(R u82 Z909 82)⟩,⟨Z1202,(R (R Z2484 u111 111) u128 128),(R Z3954 u78 78),Z1202⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R (R Z1630 u31 31) u64 64),(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z4123 u126 126)⟩,⟨Z674,(R (R (R u103 Z2008 103) u111 111) u119 119),Z3595,Z674⟩,⟨Z966,Z2235,Z3864,Z966⟩,⟨Z1229,Z2598,Z4000,Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1341,Z2681,Z4032⟩,⟨(R u65 Z452 65),Z1746,(R (R Z3198 u61 61) u64 64),(R u65 Z452 65)⟩,⟨Z796,Z2055,Z3665,Z796⟩,⟨(R u18 Z1094 18),Z2271,Z3912,(R u18 Z1094 18)⟩⟩,⟨⟨(R Z191 u66 66),Z1401,(R (R u117 Z2749 117) u119 119),(R Z4056 u93 93)⟩,⟨Z547,(R u98 Z1828 98),Z3437,Z547⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2154 98),Z3762,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2341,Z3936,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u103 Z330 103),Z1506,(R u55 Z2865 55),Z4085⟩,⟨Z598,(R u34 Z1918 34),Z3546,Z598⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2217 u111 111) u123 123),Z3823,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1212,(R Z2511 u53 53),(R (R Z3960 u78 78) u126 126),Z1212⟩⟩,⟨⟨Z389,(R (R (R Z1655 u92 92) u95 95) u128 128),(R u57 Z2966 57),Z4139⟩,⟨Z695,Z2025,Z3615,Z695⟩,⟨(R u18 Z985 18),Z2250,Z3874,(R u18 Z985 18)⟩,⟨Z1236,Z2623,Z4009,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1367 u31 31) u59 59),Z2695,Z4036⟩,⟨Z489,(R u103 Z1778 103),Z3321,Z489⟩,⟨(R u79 Z810 79),(R u57 (R u45 Z2070 45) 57),Z3719,(R u79 Z810 79)⟩,⟨(R u82 Z1113 82),(R u45 Z2283 45),(R Z3918 u78 78),(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1412,(R Z2776 u53 53),(R Z4061 u93 93)⟩,⟨Z554,(R u98 Z1839 98),Z3456,Z554⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2161 98),Z3767,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1182,(R (R (R Z2380 u78 78) u109 109) u126 126),(R Z3942 u78 78),Z1182⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z1513,Z2904,Z4099⟩,⟨(R Z615 u92 92),(R u98 Z1937 98),Z3572,(R Z615 u92 92)⟩,⟨Z948,(R (R Z2222 u111 111) u123 123),Z3837,Z948⟩,⟨Z1216,(R u34 (R u18 Z2560 18) 34),Z3984,Z1216⟩⟩,⟨⟨Z405,(R u34 (R u1 Z1666 1) 34),(R (R Z3013 u121 121) u126 126),Z4146⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z2031,Z3619,(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨(R u82 Z1009 82),Z2255,Z3879,(R u82 Z1009 82)⟩,⟨Z1264,(R (R Z2641 u119 119) u123 123),(R Z4015 u126 126),Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z1390 u92 92) u95 95) u123 123),(R u125 (R u117 Z2731 117) 125),Z4043⟩,⟨Z528,(R u103 Z1791 103),Z3331,Z528⟩,⟨Z820,(R (R Z2112 u97 97) u109 109),Z3735,Z820⟩,⟨Z1129,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3923,Z1129⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1469 u31 31) u61 61),(R u63 (R u55 Z2811 55) 63),Z4068⟩,⟨Z558,(R (R Z1875 u39 39) u53 53),Z3491,Z558⟩,⟨(R u82 Z901 82),Z2174,Z3793,(R u82 Z901 82)⟩,⟨Z1191,(R (R Z2459 u47 47) u64 64),(R Z3946 u78 78),Z1191⟩⟩,⟨⟨(R u103 Z342 103),Z1606,(R (R Z2910 u119 119) u128 128),Z4117⟩,⟨(R u45 Z627 45),(R u98 Z1948 98),Z3579,(R u45 Z627 45)⟩,⟨Z961,Z2229,Z3858,Z961⟩,⟨Z1223,(R u98 (R u82 Z2586 82) 98),Z3988,Z1223⟩⟩,⟨⟨(R u65 Z434 65),(R u34 (R Z1729 u2 2) 34),(R (R Z3093 u59 59) u64 64),Z4154⟩,⟨Z788,(R u103 Z2042 103),Z3635,Z788⟩,⟨(R Z1046 u53 53),Z2259,Z3899,(R Z1046 u53 53)⟩,⟨(R u18 Z1302 18),(R (R Z2646 u119 119) u123 123),Z4019,(R u18 Z1302 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1331 82),Z2678,Z4027⟩,⟨(R u65 Z447 65),(R u98 Z1740 98),(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z4167 u126 126)⟩,⟨Z793,Z2051,Z3656,Z793⟩,⟨(R u18 Z1082 18),Z2267,Z3907,(R u18 Z1082 18)⟩⟩,⟨⟨Z148,Z1398,(R u125 (R u117 Z2743 117) 125),(R Z4050 u93 93)⟩,⟨(R u79 Z543 79),Z1824,Z3412,(R u79 Z543 79)⟩,⟨Z830,(R u98 Z2145 98),Z3758,Z830⟩,⟨Z1156,(R u45 Z2335 45),Z3932,Z1156⟩⟩,⟨⟨(R (R Z298 u66 66) u78 78),Z1501,(R u55 Z2860 55),Z4077⟩,⟨Z581,(R u34 Z1911 34),Z3521,Z581⟩,⟨(R u82 Z910 82),Z2200,Z3817,(R u82 Z910 82)⟩,⟨Z1205,(R (R Z2485 u111 111) u128 128),(R Z3955 u78 78),Z1205⟩⟩,⟨⟨Z385,(R (R Z1631 u31 31) u64 64),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4134⟩,⟨Z678,(R (R (R u103 Z2009 103) u111 111) u119 119),Z3596,Z678⟩,⟨Z967,Z2240,Z3866,Z967⟩,⟨Z1231,(R u55 Z2601 55),Z4002,Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1363 u31 31) u59 59),Z2682,(R Z4033 u126 126)⟩,⟨Z471,Z1754,(R (R Z3199 u61 61) u64 64),Z471⟩,⟨Z797,Z2057,Z3670,Z797⟩,⟨(R u18 Z1095 18),Z2272,Z3914,(R u18 Z1095 18)⟩⟩,⟨⟨(R u1 Z200 1),Z1403,Z2753,(R Z4057 u93 93)⟩,⟨Z548,(R u98 Z1836 98),Z3439,Z548⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2157 98),Z3763,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2345,Z3938,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z331 79),Z1507,(R u55 Z2866 55),Z4088⟩,⟨(R Z612 u92 92),(R u34 Z1924 34),Z3553,(R Z612 u92 92)⟩,⟨Z917,(R (R Z2219 u111 111) u123 123),Z3830,Z917⟩,⟨Z1213,(R (R Z2538 u97 97) u121 121),Z3981,Z1213⟩⟩,⟨⟨Z399,(R (R Z1656 u95 95) u128 128),(R u57 Z2971 57),(R Z4140 u126 126)⟩,⟨(R u79 Z755 79),Z2026,Z3616,(R u79 Z755 79)⟩,⟨(R u82 Z997 82),Z2252,Z3875,(R u82 Z997 82)⟩,⟨(R u57 Z1248 57),Z2624,Z4010,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1381,Z2696,Z4039⟩,⟨(R (R Z510 u66 66) u78 78),Z1780,Z3325,(R (R Z510 u66 66) u78 78)⟩,⟨(R u79 Z811 79),(R u57 (R u45 Z2076 45) 57),Z3722,(R u79 Z811 79)⟩,⟨(R u82 Z1115 82),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3920,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1413,(R u117 Z2782 117),(R Z4063 u93 93)⟩,⟨(R u79 Z555 79),(R u98 Z1840 98),Z3458,(R u79 Z555 79)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2163 98),Z3769,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1184,Z2435,(R Z3943 u78 78),Z1184⟩⟩,⟨⟨(R u103 Z336 103),Z1515,(R (R Z2906 u119 119) u128 128),(R Z4101 u126 126)⟩,⟨(R Z616 u92 92),(R u98 Z1938 98),Z3574,(R Z616 u92 92)⟩,⟨Z950,Z2223,Z3840,Z950⟩,⟨Z1217,(R u34 (R u18 Z2561 18) 34),(R Z3985 u93 93),Z1217⟩⟩,⟨⟨(R u1 Z415 1),(R u34 (R u1 Z1668 1) 34),(R (R Z3016 u121 121) u126 126),Z4149⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u103 Z2039 103),Z3620,(R (R (R u79 Z775 79) u95 95) u111 111)⟩,⟨(R u82 Z1012 82),Z2256,Z3881,(R u82 Z1012 82)⟩,⟨(R (R Z1286 u93 93) u121 121),(R (R Z2642 u119 119) u123 123),(R Z4016 u126 126),(R (R Z1286 u93 93) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z1392 u92 92) u95 95) u123 123),(R u117 Z2732 117),Z4044⟩,⟨Z532,Z1792,Z3333,Z532⟩,⟨Z821,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3737,Z821⟩,⟨Z1130,(R (R (R u45 Z2302 45) u47 47) u61 61),(R Z3924 u93 93),Z1130⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1470 u31 31) u61 61),(R u63 (R u55 Z2815 55) 63),Z4070⟩,⟨Z562,(R u117 (R u103 Z1881 103) 117),Z3493,Z562⟩,⟨(R u82 Z903 82),(R (R Z2191 u47 47) u59 59),Z3800,(R u82 Z903 82)⟩,⟨Z1192,(R (R Z2460 u47 47) u64 64),(R Z3947 u78 78),Z1192⟩⟩,⟨⟨(R u79 Z343 79),Z1617,(R Z2911 u128 128),Z4118⟩,⟨(R u45 Z628 45),(R u103 Z1988 103),Z3589,(R u45 Z628 45)⟩,⟨Z962,Z2230,Z3859,Z962⟩,⟨Z1225,(R u98 (R u82 Z2587 82) 98),Z3991,Z1225⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1735 98),(R (R Z3094 u59 59) u64 64),Z4156⟩,⟨Z789,(R u103 Z2043 103),Z3639,Z789⟩,⟨(R u117 Z1053 117),Z2261,Z3900,(R u117 Z1053 117)⟩,⟨Z1311,Z2647,Z4020,Z1311⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1332 82),Z2679,Z4028⟩,⟨(R u65 Z449 65),(R u98 Z1742 98),(R (R (R Z3122 u92 92) u123 123) u128 128),(R u65 Z449 65)⟩,⟨Z794,Z2052,Z3661,Z794⟩,⟨(R u18 Z1083 18),Z2268,Z3909,(R u18 Z1083 18)⟩⟩,⟨⟨Z161,Z1399,(R u125 (R u117 Z2744 117) 125),(R Z4051 u93 93)⟩,⟨(R u79 Z544 79),(R u98 Z1826 98),Z3415,(R u79 Z544 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2148 98),Z3759,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1158,(R u45 Z2337 45),Z3933,Z1158⟩⟩,⟨⟨(R u79 Z328 79),Z1503,(R u55 Z2862 55),(R Z4078 u126 126)⟩,⟨Z588,(R u34 Z1912 34),Z3524,Z588⟩,⟨(R u82 Z912 82),Z2205,Z3818,(R u82 Z912 82)⟩,⟨Z1210,(R (R Z2486 u111 111) u128 128),(R Z3957 u78 78),Z1210⟩⟩,⟨⟨Z386,Z1646,(R (R (R u57 Z2938 57) u59 59) u61 61),Z4135⟩,⟨Z690,(R (R (R u103 Z2010 103) u111 111) u119 119),Z3613,Z690⟩,⟨(R u18 Z974 18),Z2241,Z3868,(R u18 Z974 18)⟩,⟨Z1234,(R u55 Z2606 55),Z4005,Z1234⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1364 u31 31) u59 59),Z2690,(R Z4034 u93 93)⟩,⟨(R Z483 u2 2),(R Z1769 u39 39),(R (R Z3200 u61 61) u64 64),(R Z483 u2 2)⟩,⟨(R u79 Z808 79),Z2063,Z3716,(R u79 Z808 79)⟩,⟨(R u82 Z1103 82),Z2273,Z3916,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z201 1),Z1404,Z2767,(R Z4058 u93 93)⟩,⟨(R u79 Z550 79),(R u98 Z1837 98),Z3445,(R u79 Z550 79)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2158 98),Z3764,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R Z2378 u78 78) u109 109) u126 126),(R Z3939 u126 126),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u103 Z333 103),Z1509,(R u55 Z2869 55),Z4091⟩,⟨Z613,(R u98 Z1932 98),Z3560,Z613⟩,⟨Z922,(R Z2220 u123 123),Z3833,Z922⟩,⟨Z1214,(R u34 (R u18 Z2551 18) 34),Z3982,Z1214⟩⟩,⟨⟨Z401,(R (R (R Z1657 u92 92) u95 95) u128 128),(R u57 Z2972 57),Z4142⟩,⟨(R (R u79 Z772 79) u111 111),Z2028,Z3617,(R (R u79 Z772 79) u111 111)⟩,⟨(R u82 Z1000 82),Z2253,Z3876,(R u82 Z1000 82)⟩,⟨(R u57 Z1251 57),Z2630,Z4013,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1388 u92 92) u95 95),Z2697,Z4041⟩,⟨Z512,(R u103 Z1789 103),Z3327,Z512⟩,⟨(R u79 Z812 79),(R u57 (R u45 Z2083 45) 57),Z3724,(R u79 Z812 79)⟩,⟨(R u82 Z1119 82),(R (R u45 Z2298 45) u47 47),Z3921,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1414,(R u117 Z2783 117),(R (R Z4064 u93 93) u126 126)⟩,⟨(R u79 Z556 79),(R u98 Z1841 98),Z3488,(R u79 Z556 79)⟩,⟨(R u18 Z890 18),Z2166,Z3773,(R u18 Z890 18)⟩,⟨Z1187,(R (R Z2456 u47 47) u64 64),(R Z3944 u78 78),Z1187⟩⟩,⟨⟨(R u79 Z340 79),Z1516,(R (R Z2907 u119 119) u128 128),Z4115⟩,⟨(R Z617 u92 92),(R u98 Z1942 98),Z3575,(R Z617 u92 92)⟩,⟨Z952,Z2224,Z3841,Z952⟩,⟨Z1218,(R u98 (R u82 Z2577 82) 98),(R Z3986 u93 93),Z1218⟩⟩,⟨⟨(R u1 Z417 1),(R u34 (R u1 Z1669 1) 34),Z3071,Z4150⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u103 Z2040 103),Z3632,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1023,Z2257,Z3895,Z1023⟩,⟨Z1288,(R Z2643 u119 119),Z4017,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1393 u95 95) u123 123),(R u125 (R u117 Z2734 117) 125),Z4046⟩,⟨(R u79 Z539 79),(R Z1796 u97 97),Z3337,(R u79 Z539 79)⟩,⟨Z822,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3739,Z822⟩,⟨(R u55 Z1133 55),Z2329,Z3925,(R u55 Z1133 55)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1471 u31 31) u61 61),(R u63 (R u55 Z2824 55) 63),Z4072⟩,⟨Z565,(R u117 (R u103 Z1894 103) 117),Z3495,Z565⟩,⟨(R u82 Z906 82),(R (R Z2193 u47 47) u59 59),Z3810,(R u82 Z906 82)⟩,⟨Z1196,Z2479,(R Z3950 u78 78),Z1196⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R (R Z1628 u31 31) u64 64),(R u57 Z2922 57),Z4120⟩,⟨(R Z639 u15 15),(R u103 Z1991 103),Z3591,(R Z639 u15 15)⟩,⟨Z963,Z2232,Z3860,Z963⟩,⟨Z1226,Z2594,Z3995,Z1226⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1736 98),(R (R Z3096 u59 59) u64 64),(R Z4157 u126 126)⟩,⟨Z790,(R u103 Z2045 103),Z3641,Z790⟩,⟨(R u117 Z1065 117),Z2262,Z3901,(R u117 Z1065 117)⟩,⟨(R u82 Z1319 82),Z2655,Z4023,(R u82 Z1319 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
