import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2520105 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 102816619602099) (lf 53332287348761) (lf 3375425)) (node (lf 116560313385109) (lf 1548349) (lf 8265136760400524181660) (lf 3375473)) (node (lf 6509830173) (lf 14564270279) (lf 59930565173323) (lf 10469269532)) (node (lf 58827831894059) (lf 6510223433) (lf 778303) (lf 15704342595))) (node (node (lf 900812294652559497) (lf 1499191) (lf 1794139) (lf 3244363)) (node (lf 14429905047) (lf 516155) (lf 12986944728738332016672) (lf 3449251)) (node (lf 352291) (lf 129206509478091) (lf 110016824868412175078228012) (lf 12482723875)) (node (lf 7315234859) (lf 6107603027) (lf 3383707) (lf 138552827412566))) (node (node (lf 1215997189231337482) (lf 3825655849) (lf 120960977551514) (lf 3473751)) (node (lf 50031738707987) (lf 614467) (lf 827491) (lf 3473791)) (node (lf 56628540203047) (lf 13758980237) (lf 203417436569682) (lf 11677769774)) (node (lf 11142112669538808283150) (lf 14564368595) (lf 3227941) (lf 16912449637))) (node (node (lf 114909770817673) (lf 101716906541208) (lf 105180088500219139439820828) (lf 3490145)) (node (lf 8117414157133615939732) (lf 12027736550504451858498) (lf 127558852821190) (lf 138548129792016)) (node (lf 7046897705) (lf 114912858300559) (lf 7047159865) (lf 12482797626)) (node (lf 97318524526737) (lf 12617996333166656897046) (lf 3457327) (lf 97318524526737)))) (node (node (node (lf 1630345) (lf 3825639475) (lf 5973385241) (lf 3506497)) (node (lf 47832447000599) (lf 8389107771) (lf 6376087639) (lf 3482023)) (node (lf 10805813401) (lf 15638077641) (lf 1630361895557480490) (lf 10469531676)) (node (lf 90068884478223274941366282) (lf 123709085573325) (lf 3162371) (lf 123159127523406))) (node (node (lf 5033287691) (lf 11437260579666835947542) (lf 51133398278171) (lf 3440975)) (node (lf 84628054252200188107210760) (lf 4228341807) (lf 15101304993) (lf 3219847)) (node (lf 10773348927599370633250) (lf 128656686547147) (lf 1135037413930598604) (lf 15033172003)) (node (lf 11879686315) (lf 6107586579) (lf 3490065) (lf 126458467762266))) (node (node (lf 13892722831) (lf 3825639449) (lf 53332555817045) (lf 3440987)) (node (lf 12550643867) (lf 1679561) (lf 1876195) (lf 85771570872336)) (node (lf 100617059377319) (lf 8707854109071898132620) (lf 2007157) (lf 138550143057966)) (node (lf 96768768688270) (lf 14832836821) (lf 3162407) (lf 138554169589866))) (node (node (lf 3422724115) (lf 32439015923739) (lf 139103322218715) (lf 3309923)) (node (lf 10805764239) (lf 127008023060679) (lf 127008761233574) (lf 100065759117336)) (node (lf 12416524455) (lf 114363102478478) (lf 206715166064696) (lf 123157785346106)) (node (lf 97318457376912) (lf 119311441748119) (lf 3391797) (lf 97318457376912)))) (node (node (node (lf 1368215) (lf 3825639445) (lf 123709622509781) (lf 3195205)) (node (lf 12282175639) (lf 4094074909) (lf 1843297) (lf 3391859)) (node (lf 15100813465) (lf 50033081294923) (lf 129758144315562) (lf 123155772080156)) (node (lf 129205167038635) (lf 123709085573265) (lf 3260675) (lf 128656685744206))) (node (node (lf 15944059559947) (lf 828762948696850582) (lf 12765570287955625000986) (lf 3244369)) (node (lf 7969714099905612644488) (lf 4094042145) (lf 15101206689) (lf 3441021)) (node (lf 1482925) (lf 6241755211) (lf 7047094321) (lf 16912449571)) (node (lf 11879686285) (lf 14631469267) (lf 3424537) (lf 15369764960))) (node (node (lf 1433743) (lf 466969) (lf 68725718605909) (lf 3244381)) (node (lf 119859250954395) (lf 1876173) (lf 1892455) (lf 9664225296)) (node (lf 12282355879) (lf 52232104534087) (lf 8389566549) (lf 117659958689846)) (node (lf 3288719401) (lf 48934106587207) (lf 3424553) (lf 3288719401))) (node (node (lf 5570224147) (lf 11584825526706189451290) (lf 139103053766861) (lf 3424615)) (node (lf 10738679950) (lf 14430101703) (lf 7047274537) (lf 117657945423896)) (node (lf 12416524425) (lf 5436465229) (lf 68726792364093) (lf 128655343566906)) (node (lf 3691421747) (lf 118761685926038) (lf 3522871) (lf 3691421747)))) (node (node (node (lf 22541666230281) (lf 12685058227) (lf 119311441666201) (lf 3342661)) (node (lf 118209782161559) (lf 8389107741) (lf 53332287299617) (lf 3252619)) (node (lf 123705863938193) (lf 58829979607051) (lf 7315742797) (lf 128653330300956)) (node (lf 128655344107691) (lf 1008921229187940496) (lf 3416479) (lf 14362124374))) (node (node (lf 112161729937549) (lf 101167352037526) (lf 121510733373595) (lf 3277139)) (node (lf 1269787) (lf 1441185969645944864) (lf 106993846205060452603936802) (lf 3359103)) (node (lf 1368103) (lf 7315628109) (lf 202317119488048) (lf 113261375242286)) (node (lf 25841409253391) (lf 6241820755) (lf 3490077) (lf 15435874405))) (node (node (lf 1187857) (lf 833265998702641304) (lf 68725987057741) (lf 3375457)) (node (lf 51131384602653) (lf 47834058006599) (lf 1612345848116297766) (lf 123154966773776)) (node (lf 1384489) (lf 12322848423588720623630) (lf 68727329169461) (lf 15369420854)) (node (lf 401453) (lf 52232641470487) (lf 3326251) (lf 401453))) (node (node (lf 46732801122323) (lf 103366643826858) (lf 123709890928797) (lf 3457387)) (node (lf 18143888220177) (lf 5973286983) (lf 128108541542600) (lf 15369175064)) (node (lf 32438747504683) (lf 53331750412305) (lf 1711436585126035516) (lf 14630469699)) (node (lf 3959873587) (lf 1777753) (lf 3473723) (lf 3959873587))))) (node (node (node (node (lf 1171593) (lf 12215287987) (lf 5973401673) (lf 3408193)) (node (lf 116560313417877) (lf 4094124085) (lf 6510338139) (lf 3408241)) (node (lf 2214797329) (lf 15638012103) (lf 1630362445917470794) (lf 95667980976156)) (node (lf 58827026554891) (lf 5436416017) (lf 25636356158) (lf 16912449603))) (node (node (lf 5033271307) (lf 31339772796951) (lf 52233044189267) (lf 3342667)) (node (lf 1253401) (lf 516151) (lf 15101305049) (lf 3473785)) (node (lf 417827) (lf 129207314784459) (lf 139104127639757) (lf 13825064995)) (node (lf 4094042157) (lf 6107619411) (lf 3211529) (lf 123159932829786))) (node (node (lf 1216014781417381898) (lf 3825655833) (lf 990912328639266970) (lf 3490135)) (node (lf 50031738707979) (lf 680003) (lf 860261) (lf 3506559)) (node (lf 10846928735012546469922) (lf 14832771277) (lf 203417436569650) (lf 15369355310)) (node (lf 97318524510351) (lf 14832804051) (lf 3260709) (lf 16913309820))) (node (node (lf 114910844690577) (lf 1531963) (lf 105181121517887267174711324) (lf 3514795)) (node (lf 8117414155484147122316) (lf 118211393167559) (lf 127558852821158) (lf 85772107743256)) (node (lf 7046766601) (lf 114912858267791) (lf 206715971502168) (lf 113262180548666)) (node (lf 97318524493969) (lf 12617996333166656798742) (lf 3506479) (lf 97318524493969)))) (node (node (node (lf 1237135) (lf 4094074931) (lf 6510288969) (lf 3522881)) (node (lf 47832446984211) (lf 68723570860085) (lf 6376087631) (lf 3506545)) (node (lf 10805813393) (lf 14027399305) (lf 129207851638955) (lf 113260167282716)) (node (lf 90068884532266470469812234) (lf 114912858316945) (lf 3187075) (lf 13825253454))) (node (node (lf 2885902347) (lf 11437260579666835849238) (lf 52232909905995) (lf 3457359)) (node (lf 119307817394313) (lf 4228309039) (lf 15101272273) (lf 3375485)) (node (lf 1417385) (lf 128657491853515) (lf 1135037413527748780) (lf 1876003)) (node (lf 12684992683) (lf 102157552558725185994768402) (lf 3522833) (lf 128657491050586))) (node (node (lf 11745239183) (lf 466997) (lf 53332555817037) (lf 3473755)) (node (lf 14698127515) (lf 1745097) (lf 1908965) (lf 95667175669776)) (node (lf 127005338443943) (lf 1695823) (lf 1024117) (lf 102266795671606)) (node (lf 96768768655502) (lf 14832803989) (lf 3211559) (lf 96768768655502))) (node (node (lf 5570207763) (lf 11584834534455804051498) (lf 123709890977949) (lf 3342691)) (node (lf 10403111055) (lf 14430052551) (lf 1908841) (lf 102264782405656)) (node (lf 15637749927) (lf 114363102445710) (lf 2072701) (lf 12483076154)) (node (lf 97318323159184) (lf 119311441649815) (lf 3359031) (lf 97318323159184)))) (node (node (node (lf 1630359) (lf 7852236853) (lf 119311441764505) (lf 3227973)) (node (lf 14429659287) (lf 8389107765) (lf 53332555800657) (lf 3424627)) (node (lf 15100813457) (lf 58829979639883) (lf 129207784521898) (lf 10469810204)) (node (lf 129205167055019) (lf 123709085556881) (lf 3293443) (lf 138552290541646))) (node (node (lf 24740957921293) (lf 101167352135846) (lf 12765570287955624935450) (lf 3293521)) (node (lf 7969822190145161576596) (lf 3825606689) (lf 1013430876934635680) (lf 3473789)) (node (lf 1876141) (lf 7315497035) (lf 202317388120144) (lf 100067235512366)) (node (lf 15906250925) (lf 14631485651) (lf 3522841) (lf 126458870415456))) (node (node (lf 1695887) (lf 3825541145) (lf 68725718605901) (lf 3342685)) (node (lf 1286173) (lf 1876181) (lf 57731273482279) (lf 113259361976336)) (node (lf 127005875364007) (lf 52232104534031) (lf 8389566549) (lf 119858981978166)) (node (lf 3288719377) (lf 48934106587159) (lf 3162411) (lf 3288719377))) (node (node (lf 3422773267) (lf 11584834533905444192282) (lf 121510733389981) (lf 3457383)) (node (lf 10738647182) (lf 15503843527) (lf 7047274537) (lf 119856968712216)) (node (lf 15637881001) (lf 53331750412361) (lf 1711436585663037532) (lf 138550948364346)) (node (lf 32439150206995) (lf 972895731106496662) (lf 3359035) (lf 32439150206995)))) (node (node (node (lf 40133852274697) (lf 12148170901) (lf 123709622493337) (lf 3211591)) (node (lf 1499287) (lf 95509714816837451367415836) (lf 12986944728738600517712) (lf 3375481)) (node (lf 123705863905425) (lf 99739700883462732043010058) (lf 7315742765) (lf 138548935098396)) (node (lf 1417261) (lf 1728595) (lf 3449251) (lf 15369683030))) (node (node (lf 112161730035853) (lf 100617260679318) (lf 120410684874907) (lf 3359063)) (node (lf 50029725442067) (lf 1441185969377509408) (lf 15436906723) (lf 3383707)) (node (lf 30239724216359) (lf 14027432139) (lf 7852548179) (lf 117659421818926)) (node (lf 11142112670088899674150) (lf 7852433491) (lf 3522845) (lf 15436914790))) (node (node (lf 44532435656719) (lf 101717040857256) (lf 53332555702301) (lf 3408225)) (node (lf 85837127663781805736280084) (lf 56630151028807) (lf 1612345848116068390) (lf 15369109520)) (node (lf 3288670247) (lf 12322848423588720590862) (lf 7852597337) (lf 126456051843126)) (node (lf 3288670225) (lf 47834326425623) (lf 3359023) (lf 3288670225))) (node (node (lf 29139004497941) (lf 103366643826842) (lf 139103322218701) (lf 3244397)) (node (lf 2214830105) (lf 5973352521) (lf 128108541542568) (lf 126454038577176)) (node (lf 58827026571307) (lf 5436465169) (lf 14020088509751603462204) (lf 15033172035)) (node (lf 3691405331) (lf 5973401685) (lf 3522875) (lf 3691405331))))) (node (node (node (node (lf 1237129) (lf 12483723443) (lf 5973401625) (lf 3440961)) (node (lf 1237015) (lf 4094124077) (lf 6510338135) (lf 3441009)) (node (lf 6509830169) (lf 13490512009) (lf 1630362445917470762) (lf 100066027552796)) (node (lf 58827831861259) (lf 6510223377) (lf 2072801) (lf 117661569302606))) (node (node (lf 1812062219) (lf 30239992635415) (lf 52233044189259) (lf 3359055)) (node (lf 48929945346069) (lf 516143) (lf 15101305041) (lf 3539321)) (node (lf 811043) (lf 129207314800843) (lf 139104127639725) (lf 14362001443)) (node (lf 7315267629) (lf 50033618214931) (lf 3211535) (lf 14630559834))) (node (node (lf 1187983) (lf 466999) (lf 120410617757850) (lf 3359067)) (node (lf 10404224881745549475850) (lf 811075) (lf 893029) (lf 3539327)) (node (lf 10847144907794660253730) (lf 15906513101) (lf 203417436438578) (lf 126455514972206)) (node (lf 792729753094504590) (lf 16443416787) (lf 3309861) (lf 128658296356966))) (node (node (lf 7674566190327676371080) (lf 33539064487979) (lf 123709890978005) (lf 3539297)) (node (lf 10805797015) (lf 127007486189767) (lf 1044962122311188646) (lf 10200834072)) (node (lf 89464347826477860678582280) (lf 114363102478534) (lf 206715971502136) (lf 117660227125306)) (node (lf 97318457409704) (lf 12617996332616565440534) (lf 3522863) (lf 97318457409704)))) (node (node (node (lf 1368207) (lf 7852171315) (lf 6510288921) (lf 3547567)) (node (lf 1252030384833749010) (lf 68723570860077) (lf 6376054863) (lf 3539313)) (node (lf 15100813469) (lf 15638143177) (lf 129758144512202) (lf 117658213859356)) (node (lf 102816082665643) (lf 123709085573321) (lf 3195139) (lf 15369617486))) (node (node (lf 5033517067) (lf 11437260579116744491030) (lf 50033349713947) (lf 3490127)) (node (lf 119309428072601) (lf 4094107697) (lf 123709622460577) (lf 3391869)) (node (lf 1482921) (lf 1679437) (lf 7315726417) (lf 15435874339)) (node (lf 11611234445) (lf 120410953392339) (lf 3178773) (lf 138553095848026))) (node (node (lf 13892722831) (lf 3825541145) (lf 68725987057755) (lf 3490139)) (node (lf 120409073885339) (lf 1876169) (lf 1941733) (lf 100065222246416)) (node (lf 12282306727) (lf 52232238784587) (lf 958549) (lf 12214362166)) (node (lf 96218677297294) (lf 1761367) (lf 3309863) (lf 96218677297294))) (node (node (lf 1812127763) (lf 11584834534455804051482) (lf 139103053766869) (lf 3359079)) (node (lf 87971266216078) (lf 15503794375) (lf 860263) (lf 10201096216)) (node (lf 12416589993) (lf 113813011087502) (lf 68727329366109) (lf 15369453626)) (node (lf 1466419) (lf 118211661586583) (lf 3408183) (lf 1466419)))) (node (node (node (lf 1630375) (lf 93091568025198314593337364) (lf 123709622509769) (lf 3260741)) (node (lf 12282175639) (lf 4094009373) (lf 53332555800609) (lf 3473779)) (node (lf 88521223381137) (lf 50033081278475) (lf 1941613) (lf 15369207836)) (node (lf 102266259734699) (lf 123709085524113) (lf 3326211) (lf 119861129461846))) (node (node (lf 42333143965709) (lf 101167352135830) (lf 12765570287405265141786) (lf 3162451)) (node (lf 7969822186296669536392) (lf 1441185969646010416) (lf 1859683) (lf 3506557)) (node (lf 1876149) (lf 6241787981) (lf 202317388120112) (lf 102266258800686)) (node (lf 1433647) (lf 1744981) (lf 3244315) (lf 128657893703776))) (node (node (lf 13892968591) (lf 101717107974297) (lf 68725718605853) (lf 3211615)) (node (lf 33537319477275) (lf 125358554317000) (lf 57731273252903) (lf 117657408552976)) (node (lf 15503581351) (lf 52232104501263) (lf 8389566517) (lf 123157516910646)) (node (lf 401455) (lf 52232775721031) (lf 3244331) (lf 401455))) (node (node (lf 5570453523) (lf 103916399648923) (lf 139103053766813) (lf 3359083)) (node (lf 10335993998) (lf 15503909063) (lf 860233) (lf 123155503644696)) (node (lf 8560118009301034123400) (lf 5436465225) (lf 1711436585663037500) (lf 13825065027)) (node (lf 3959857203) (lf 118761685827734) (lf 3391803) (lf 3959857203)))) (node (node (node (lf 1188989886728896521) (lf 12685090997) (lf 123709622395033) (lf 3293511)) (node (lf 1761431) (lf 139100906021021) (lf 12986944728738600517664) (lf 3408249)) (node (lf 1008894837687255184) (lf 99740291233316286277107722) (lf 8389501005) (lf 11677319203)) (node (lf 3288703019) (lf 50033618231379) (lf 3482023) (lf 126458199326806))) (node (node (lf 1171471) (lf 1515577) (lf 120960977617098) (lf 3408215)) (node (lf 50029725442059) (lf 1441184869865881632) (lf 15705342179) (lf 3408255)) (node (lf 56628003282983) (lf 14832738507) (lf 7852548147) (lf 119858445107246)) (node (lf 11142112670088899674126) (lf 6241853525) (lf 3178789) (lf 15704342629))) (node (node (lf 82209907429036952849072140) (lf 101717040857240) (lf 68725987057693) (lf 3440993)) (node (lf 85837127663781805736280076) (lf 56630687948871) (lf 1612345298024710182) (lf 126453501706256)) (node (lf 3825541159) (lf 12322848423038629232654) (lf 7852597305) (lf 128655075131446)) (node (lf 401449) (lf 52232641372183) (lf 3408175) (lf 401449))) (node (node (lf 10182981059645553156114) (lf 103366643761306) (lf 123709890863261) (lf 3342701)) (node (lf 53328528777241) (lf 7047094345) (lf 128108407095464) (lf 128653061865496)) (node (lf 58827831877675) (lf 6510223437) (lf 16980484285) (lf 1876035)) (node (lf 3959840787) (lf 53332287348809) (lf 3277117) (lf 3959840787))))) (node (node (node (node (lf 1368201) (lf 1482805) (lf 6510288981) (lf 3473729)) (node (lf 47830433718291) (lf 4094124061) (lf 6510338127) (lf 3457393)) (node (lf 6509830161) (lf 14564335817) (lf 1630362445917274154) (lf 102265050841116)) (node (lf 90067113590792198824411146) (lf 101553310987325458780586000) (lf 2064608) (lf 119860592590926))) (node (node (lf 2885804043) (lf 11437260579666835947558) (lf 51133398278219) (lf 3408207)) (node (lf 84628054144109948558278664) (lf 4228341815) (lf 123709890896033) (lf 3187075)) (node (lf 368681) (lf 119860593524939) (lf 130307900154029) (lf 14630469667)) (node (lf 7315365933) (lf 5839151123) (lf 3244303) (lf 15369715802))) (node (node (lf 11745239183) (lf 3825655833) (lf 1810525) (lf 3391835)) (node (lf 10404368996933625331722) (lf 11953940565911115726914) (lf 958565) (lf 83572547584016)) (node (lf 10847144912192706764834) (lf 15906611405) (lf 203416228479026) (lf 128654538260526)) (node (lf 96768768688294) (lf 14295916693) (lf 3326245) (lf 138553901154406))) (node (node (lf 7674638256168252850312) (lf 33539064487963) (lf 123709890977997) (lf 3162467)) (node (lf 10805797007) (lf 13893181639) (lf 127558852591782) (lf 95667712540696)) (node (lf 11879653543) (lf 936862535504150670) (lf 206715971371064) (lf 119859250413626)) (node (lf 97318457409680) (lf 119311441748167) (lf 3162419) (lf 97318457409680)))) (node (node (node (lf 1630351) (lf 4094107701) (lf 5973286937) (lf 3178821)) (node (lf 1253527) (lf 68723570860061) (lf 12913153249393756520526) (lf 3359091)) (node (lf 10805780625) (lf 1663051) (lf 129758144512170) (lf 119857237147676)) (node (lf 129204361732267) (lf 114912858284177) (lf 3227907) (lf 126457662455886))) (node (node (lf 1155085) (lf 101717107957911) (lf 12765570287955625001034) (lf 3539279)) (node (lf 6789122479188201341064) (lf 4094107681) (lf 15101272225) (lf 3416479)) (node (lf 1876137) (lf 5436448843) (lf 7315726385) (lf 15704342563)) (node (lf 15906218155) (lf 14363033811) (lf 3277079) (lf 15033213024))) (node (node (lf 113811198713999) (lf 466985) (lf 53332555816989) (lf 3539291)) (node (lf 14698373275) (lf 1745101) (lf 2007269) (lf 102264245534736)) (node (lf 127005875314855) (lf 52232238784583) (lf 958517) (lf 113261912113206)) (node (lf 1450033) (lf 52232775721043) (lf 3326247) (lf 1450033))) (node (node (lf 3422740499) (lf 11584834534455803985946) (lf 121510733455517) (lf 3408231)) (node (lf 10738679958) (lf 127008023109831) (lf 7047274569) (lf 113259898847256)) (node (lf 15637815465) (lf 1712209) (lf 68727329366077) (lf 126456320278586)) (node (lf 32439284441139) (lf 118761685926086) (lf 3424567) (lf 32439284441139)))) (node (node (node (lf 891803995751956616) (lf 12416622771) (lf 123709622509721) (lf 3293509)) (node (lf 14429659287) (lf 8389107757) (lf 53332555735073) (lf 3506547)) (node (lf 123705863938201) (lf 58829174300683) (lf 8389501035) (lf 126454307012636)) (node (lf 128654538801323) (lf 941365585509941392) (lf 3350935) (lf 123159664394326))) (node (node (lf 94568470151309) (lf 828762948696850582) (lf 121510733439131) (lf 3195219)) (node (lf 7969822190145161576584) (lf 1441185969646010400) (lf 7181492323) (lf 3539325)) (node (lf 125356406571176) (lf 7315529805) (lf 202317387923504) (lf 11677491246)) (node (lf 26941189349415) (lf 5973385299) (lf 3277083) (lf 138553498501216))) (node (node (lf 13892968591) (lf 101717107875993) (lf 68725987057749) (lf 3318163)) (node (lf 51129505521691) (lf 1630279) (lf 1612345848116297798) (lf 119856431841296)) (node (lf 15503646887) (lf 12322848423588720623686) (lf 7852433461) (lf 12214640694)) (node (lf 3288719377) (lf 52232775720983) (lf 3309867) (lf 3288719377))) (node (node (lf 15944596496403) (lf 102816351084699) (lf 139103322218709) (lf 3391851)) (node (lf 1318945) (lf 1646665) (lf 860201) (lf 10201374744)) (node (lf 1400875) (lf 6510223439) (lf 1711436585662906428) (lf 14362001475)) (node (lf 32439284424723) (lf 118211594469526) (lf 3440955) (lf 32439284424723)))) (node (node (node (lf 10268844169) (lf 16443154581) (lf 1008925627771322520) (lf 3162443)) (node (lf 14429905047) (lf 1135011022027194524) (lf 12986944728738600452128) (lf 3424633)) (node (lf 319523) (lf 120410416455883) (lf 8389500973) (lf 12214255651)) (node (lf 4094009387) (lf 5839167571) (lf 3547567) (lf 128657222615126))) (node (node (lf 43433863553039) (lf 3825655861) (lf 120960977617050) (lf 3424599)) (node (lf 50031738724379) (lf 581699) (lf 1876069) (lf 3441023)) (node (lf 56628540153895) (lf 15906480331) (lf 7852417075) (lf 123156980039726)) (node (lf 11142112670088899641358) (lf 7852499029) (lf 3195173) (lf 15705350250))) (node (node (lf 82209907429036952849055752) (lf 101717040758936) (lf 68725718556701) (lf 3473761)) (node (lf 8117288054694580748428) (lf 12027664488512367419458) (lf 127008828350631) (lf 128652524994576)) (node (lf 3825606697) (lf 114912858300615) (lf 7852466233) (lf 138550679928886)) (node (lf 401425) (lf 12617996333166656897094) (lf 3440943) (lf 401425))) (node (node (lf 117108525703317) (lf 102816283967642) (lf 139103322218653) (lf 3285391)) (node (lf 2214830097) (lf 14027399367) (lf 1925227) (lf 138548666662936)) (node (lf 32438747488267) (lf 5436448785) (lf 1139544861982818492) (lf 15435874371)) (node (lf 92484965266054652776169490) (lf 6510288983) (lf 3350935) (lf 92484965266054652776169490))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b2a3e5c4c50a41 0xd5a3e6c1df03aa 0x13623e7c377090e 0xb523e8c11f024a) (w 0xbfc1b447d3860e 0x1f3429c47d586da 0x1f6635d866c8faf 0x18023edc4ed0f65)) (q (w 0xe2c1b447dd8d76 0x182e2cf860a8fbf 0x2e413d47e18576 0x1f96350869e8fc7) (w 0x1a8434247e78c0a 0x77c15d47e98d3e 0x1cfc0c987688fd7 0xb523f6c2a50542))) (q (q (w 0x1aec2ed44198832 0xa9415187328fdf 0x1fce350865c8fe3 0x158a3fac4a10d3e) (w 0x1ae42c147f789da 0x1aec34d47f98b42 0x166c34f85668ff7 0x1ffe35d86588ffb)) (q (w 0x1964400c6bb0d71 0x201625088038b06 0x1fdc26b87d90d35 0x1aec2f9480789da) (w 0x159c3f382ba9013 0x20362ce86729017 0x200434d480f89ba 0x1592408c5831003)))) (q (q (q (w 0x1f742ed48138d36 0x1fee3fd85ea8bb7 0x13f240ac3250879 0x2c1b5481782d6) (w 0x206e19d87d29033 0x1aec340481d86d6 0x5a410c6b9103f 0x19ea185c3610616)) (q (w 0x14842e088238d32 0x14844118612904b 0x198c2d44521858e 0x208e0c981cc8b53) (w 0x8e2413c1410375 0x75415d482982a2 0x20b636185829057 0xfd2417c2d707bd))) (q (q (w 0xa8c3a54831812e 0x12143ca48338542 0x12243d148358906 0xdb241ac8350f2e) (w 0x5cc119481d903a 0x1f5e27687d6906f 0x1cd241cc1810379 0x201241dc2a50542)) (q (w 0x20f63b2876907fe 0x128441fc5610a71 0x180432c86810576 0x210e0aa84e69083) (w 0x3ca422c39106d5 0x1a9c2f348478226 0x212604f80f48bcf 0xad2425c245044d))))) (q (q (q (q (w 0xa2c2ba484d8512 0x13dc29a484f8aaa 0xc1c1fa41d183a2 0x207c336485185fe) (w 0x15a43f485348cdb 0x1f8a429c51709da 0x202430047e38502 0x16742f081be90ab)) (q (w 0x206e1e0881a90af 0x194442cc6990c25 0x138a230c461058e 0x1abc32d485b82a6) (w 0x24c079485d8d5a 0x244049875090bf 0x15c078486181de 0x21962d086aa90c7))) (q (q (w 0x1982433c2a10571 0x21ae30488698cc6 0x1a24315486d893e 0x18b6331862c8c57) (w 0x166c2f7486f8bc6 0x1ab435786028bdf 0x1912439c2b910e3 0x21d632c86458d76)) (q (w 0x1eda43bc6af0be9 0x1aaa43cc769053a 0x12243d0487b8c8a 0x165c30c487d8f5a) (w 0xb5243fc5c7058e 0xbbc1b24881871a 0x220623388809107 0xb5235fc6bf0b05)))) (q (q (q (w 0x106223dc47b08ee 0x15c3c344138826 0x12343ca44198e7a 0x16742f048858916) (w 0x215e42b8606910f 0x2226243848d0f2d 0x222e39d84850e7d 0x1d4a446c38905a9)) (q (w 0x1e9a447c7510912 0x17aa448c79b0912 0x1f9c2b348938d76 0x225e4498600912b) (w 0x1a8431f48998456 0x18ee35d863a9137 0x178444ec6890d81 0x17922f0c1bf0b06))) (q (q (w 0x226c31445e58b3e 0x227e12287508c53 0xb52450c1530475 0xffc3a848a388e2) (w 0x18ec32c48a58eaa 0x22a635786ac914f 0x18042d085f304d9 0x1d52456c8671157)) (q (w 0x16143af48af848a 0x22ce02b81c89163 0xb1a45ac79b026d 0x1f0c09b48b78c1e) (w 0x4a42cb85c69173 0x166434885448b2f 0x22ee401849e8b8f 0x3d245ec86b0571)))))) (q (q (q (q (q (w 0x12143b248bf819e 0x18941ad48c18ed2 0x3d2461c6590b42 0x209409448c580ae) (w 0x231e43b85ec904b 0xae2464c1f904d9 0x1aec312485790ae 0x191a466c6591197)) (q (w 0x18f631e86478d5e 0x54c0e648cf8862 0x234e1d187a891a3 0x235614482870e35) (w 0x160c15c87dd0d71 0x1c5a46bc2990fbb 0x1d2246cc76f050e 0x136a46dc7030532))) (q (q (w 0x19b429c48dd89da 0x237e25b87b48cdb 0x1b0a470c21b0105 0xcec1cc46c38cc6) (w 0xc1e1b5836d060e 0x14e4471c59d0d0d 0x239e1ff873a91cb 0x1c443db84550f45)) (q (w 0x23ae35d867491d3 0xbcc1b548ed8d36 0xa3c0c0826e91df 0x97c096825c91e3) (w 0x97e0e982ba84bb 0xcaa349c6a10d25 0x23b42b248f38676 0x1aee35d868e91eb)))) (q (q (q (w 0xbc41b548f78c02 0x23ee08480ee91f3 0xcf419448fd8126 0x15da47fc43f088a) (w 0x21c415b49018a96 0xa64482c5771207 0x2196432868e920f 0x1ac2484c69b0ad1)) (q (w 0x1a7e34f85770b36 0x242e10b821d04f5 0x15cc486c8a90d39 0x22ac15b490f8aca) (w 0x1e2424587a29157 0x244e35385889223 0x245609480010b7a 0x159a0c1c17b0306))) (q (q (w 0x1abc34849178a9a 0x159c1eb82289233 0x16842cc869b0bda 0x17b62c0868f0d22) (w 0xf3c11487fb0acd 0x16042f6854507b2 0x1a44357866e8bdb 0x1a462a384dd0d1f)) (q (w 0xae21ecc3d907ba 0xa241eec1bd0bb6 0x8c22edc58103a6 0x23fdc13903da) (w 0x14122c4c58b0b12 0x1a0a2c5c5a10cea 0x4c1b546759152 0x24762a585449237))))) (q (q (q (q (w 0x662463c8c70459 0x17cc464491f8352 0x17ce43386010b42 0x17ac490c1f90451) (w 0x168615b86010b42 0xadc2f5c85504dd 0x249612287329247 0x249e3aa84870e9d)) (q (w 0x1e1a494c0cf087d 0x24464888483090e 0x24ae2c081f904e5 0x24ac2cfc59f0bf5) (w 0x24b612186f08bf7 0x12ea497c14109b9 0x14c07944bb8992 0x24ce28a850e9263))) (q (q (w 0x17b249ac32506d9 0x24de0fc85ed8a96 0x24e63c484850f09 0x24ee4448835064a) (w 0x24f61c281d70a71 0x189249fc4ed0ad1 0x207e29c8625903e 0x22aa2cec59d0c0d)) (q (w 0x24aa455c581050e 0x64c0e445f58bea 0x16762ce86869283 0x151a343c1f91155) (w 0x11b4451494383f2 0x24e2451c43d08db 0x225c11449399112 0x1a2433c4945856e)))) (q (q (q (w 0x24ac28485f90cf3 0x1a2635786768bf3 0x4724a3c59f04d5 0x14c4934949809a) (w 0x253602989109297 0x17d62ee85990be9 0x253e3d984870f1d 0x183c31ac6a70c69)) (q (w 0x187a4a8c2c70756 0xb1c18d860f0d4e 0x187e2a587928637 0x15a2440c4651101) (w 0x16043f5495389d6 0x255628b85788fd7 0x3d24abc4b106d5 0x13724acc0530022))) (q (q (w 0x19dc338850906a2 0x17742ef85990b36 0x160425b81810382 0xd4625780f28383) (w 0x19c22ccc5170a6d 0x12bc077459b8d42 0x19de23384408ce3 0x10f24adc46705a9)) (q (w 0x541fb495d88ce 0xda24b0c01112bf 0x541b3496380ae 0x12c40794965801a) (w 0x25a600a83f492cf 0xfd24b5c33d087d 0x12dc2fc481b9036 0x104420a82d48bf3))))))) (q (q (q (q (q (q (w 0x25be17883f692db 0x256a4b8c12b04c1 0x12a4077495b88ca 0x152c202856692e7) (w 0x7a409581e692eb 0x7a61b180f283cf 0x3c21b1c1ed04fd 0xd7c1f749778952)) (q (w 0x25ee1e183b092f3 0xdb2446c38d1119 0x122c3d3497d80ae 0x244c307497f8f1a) (w 0x2452307c2c70002 0x13620fbc1ef03ee 0x19b627681410cda 0x244e3a9848b0e9d))) (q (q (w 0x2606377848b0de5 0x22143c384890f09 0x21fe43f81289307 0x261636a848d0da5) (w 0x261e39c848d0e75 0x26263ce84890f51 0x262e39d84890e79 0x263637884890de5)) (q (w 0x263e3c884870f69 0x264639c84870e7d 0x128245ec8bd0939 0x198c3454993870a) (w 0x11c419184408d17 0x104e209883088e3 0xaea4cac2871159 0x111244bc229112e)))) (q (q (q (w 0x137c25d496b92d6 0x160c400856689bf 0x12724cbc54b1003 0x191c35e48039006) (w 0xc4418a860e9333 0xc2417f84e68623 0x2676194843c9337 0xada4cfc299056d)) (q (w 0x33c13d4895912a 0x142413485469343 0x268e28b850284d3 0x26961f188a70941) (w 0xe1c16388590c61 0x18c617d83b70932 0x183e1d2839d0c1d 0x216620e841b05a9))) (q (q (w 0x13b420687f50ad1 0xb541d683268feb 0x26a62268432934f 0x160a14fc585053d) (w 0x21d424e49ab8d7a 0x148c28649ad8862 0x3ca4d7c3210a47 0x26ce02689b1821e)) (q (w 0x1f7a330c68b0cc1 0x26c07a468b863e 0x13bc1c085328fbf 0x42c06480f0936b) (w 0x32c07849b7809a 0x128446683569373 0x18fc3f9849c9377 0x1fce1bb85328c7f))))) (q (q (q (q (w 0x1b2a4dec3730941 0x1b0c32149bf86f2 0x95c11c46c38b06 0x198429949c1829a) (w 0x1ab435786bc9387 0x15cc35ec5830d5b 0x186630c82c6938b 0x15d24e3c0b30dcd)) (q (w 0x227433949c98d56 0x19ce27684d70b06 0x15e244ec0990dcd 0x3dc07749cb90e2) (w 0x1ae43ff849a939b 0x190e33186428d73 0x9cc3ffc59f0d89 0x1fa429942738b06))) (q (q (w 0x18342f849cf8fee 0x160c11486c50be3 0x274e044824713a3 0x27561f7801307e1) (w 0x275e1b4800f06c9 0x1ab62c186ad0ae9 0x276629986610935 0x1b2a4edc2790e69)) (q (w 0xfe41f749dd809a 0x27861bb853693bf 0x8d2408c8110fed 0x127a4f1c2330022) (w 0xa244ed49e590ea 0x20842c149db8502 0x279e08d86e69043 0x135a4f4c7cd04a2)))) (q (q (q (w 0x46c36549eb89da 0x27be0b6823893db 0x8ea4f8c30f0a25 0x184c16349f38026) (w 0x138400a84e28c27 0x13a24fbc4eb13eb 0x205c27449f985e6 0x341b5481789c2)) (q (w 0x27f608386ca93f7 0xb54446832113ad 0x2576191895c93ff 0x1b9a30bc617058d) (w 0x3ec15b4a0184a2 0x6942904a0384a2 0x277608389dc834b 0x3ca35cc6b90b05))) (q (q (w 0x281e04e8a05808a 0x282607b81070d96 0x1932461c8c30941 0x1ffc2c1464d8cc6) (w 0x19ce33987448fff 0x1432505c8110e89 0x114c2b94a0d864e 0x1ffc1364a0f8a3a)) (q (w 0x284604f87f08fff 0x227649282511139 0xdbc1bd89ed0965 0x284e067883a93db) (w 0x121440a84650e7d 0x10c250ac73b1316 0xd5a4ccc5831332 0xbbc1f74a1785ba)))))) (q (q (q (q (q (w 0x286e16b835a9433 0x13ea50ec2430575 0x132c27c44fb8996 0x13f626584fc89f3) (w 0x14a2295c4cd0a55 0x4840c44529899a 0xb8615f82e08313 0x62a18ec2c10639)) (q (w 0x48c0ff418b8242 0x50e08f814283ff 0x61a1d5c2c30755 0x47c0a341878242) (w 0x51608f8144828f 0x12e216fc2bf05bd 0x2544e044b9824a 0x26a624189a89383))) (q (q (w 0x2132173c2e70615 0xa8c425430b8542 0x18c61618630909b 0x26920c1c1210305) (w 0xb0418849a5890a 0x26ee24389ba8623 0x26b2307c2c30c1d 0x164c00049ad8906)) (q (w 0x16562ca80008b27 0x22c6c58d0001 0x1644000458f8b1e 0x16462de81288003) (w 0x4a22dec5bf0251 0x170c09445bf8b82 0x4a62e281288b83 0x8520b2c5d102c9)))) (q (q (q (w 0x184416342158bd2 0xb1e30a82c68b87 0x160a247c655091d 0x1b042c145c58d8a) (w 0x85635782148b07 0x5922d8c6a10b61 0x198c2dc41658d42 0x16ae30685aa8b73)) (q (w 0x16ea2d9c60d0b65 0x1a9c33345bb8c1a 0x172635385c88ba3 0x18da2e9c6a70ba5) (w 0x1aa42c645e98d52 0x16f635485bc8b1b 0x163a2e1c6a90b85 0x1a642df458f8d32))) (q (q (w 0x183634c86128b7f 0x1702000c67f0001 0x19fc16345c18cfe 0x184632b861c858f) (w 0x164a309c6570c65 0x195c30b45938cae 0x173e2ff85ce8c2b 0x16522ecc5ff0bb1)) (q (w 0xb1425c45958bfe 0x132425e44b98982 0xaa615488f0897b 0x18522ffc8c11079) (w 0xf7c30bc40307f6 0xdbc1c987d68c3b 0x18de16b83648c67 0x285a32ac1110dcd))))) (q (q (q (q (w 0xab42b246578626 0x22a434d85350aea 0x160c4d587f911c6 0x199e006823a8cc7) (w 0x267a33fc287056d 0xbec43f469984a2 0x1a9e12882ba8d43 0x1802354c1ab032d)) (q (w 0x1f8c21846af8ff2 0x26ac35586470aee 0x208429b46c18ff2 0x1f8e06480e08d8b) (w 0x160a41eca190e71 0x23c63a389a30cf2 0xe4450bc7cd0a6d 0xa5c2cb4a1f86de))) (q (q (w 0x1f3446d82b89443 0xd5c16b88169447 0x20b4478862d096a 0x13d443f4a258e86) (w 0x238c29b4a2789ee 0x28ae35782ba9453 0x46437387cd04a2 0x12d44fb4a2d822e)) (q (w 0x19d633a8574945f 0x28c615d87e70ad1 0x140a519c08501d9 0x145c3624a358d12) (w 0xa2406687348d8b 0x28de4cf82b70e06 0x28dc07d80cb0e05 0xcec21e4a3784a2)))) (q (q (q (w 0x28ee17a83f69473 0xc4251ec8a90aed 0x10c42198a3f8752 0xb5c1ab4a418916) (w 0x291604880b29487 0x159411e82510dce 0x1ac43fc87e50fe2 0x12a446d85770d56)) (q (w 0xf2c1e48749088e 0x11dc3a4854b08f2 0x1d14276874305aa 0xf2c4ea898a8797) (w 0xb5423283c30792 0x182c15b43cb8e86 0x21ee43d8430948f 0xf92524ca110ff1))) (q (q (w 0x3bc16b8a4b810a 0x150405c84b5102e 0x29363a183a30862 0x293439d8a4907e1) (w 0x1aac31d86450d76 0x111c25488db0aee 0xf0c1e487490a96 0x11dc232873d08f2)) (q (w 0x11de1e5874305aa 0x1cf44c5848b1079 0x12d428a8a0c907b 0x1a4c35585410ae6) (w 0x292621886490c8a 0xf241e5883d08ed 0x1d0c16a84650786 0xc4c51a86268797)))))))) (q (q (q (q (q (q (q (w 0x1d1c25b85170cae 0x11de39e8739141a 0xa3c05f887b0aed 0x191435d8a4c817f) (w 0x26aa313c6ab0c76 0x182c15e483d947a 0xd5a51ac6b710f7 0x151251ec5330c4a)) (q (w 0x26ac360891903da 0x6bc4f88a3c8d83 0xb7450685150a56 0x1ce43a284bb09da) (w 0x19a416b861c93e3 0x150425a84b9102e 0x26ac41689190c86 0x189c2bb461d89a2))) (q (q (w 0x189e2a584550532 0x32451ec09b01dd 0x283a526c83b0fe2 0x29343fc861d0d56) (w 0x1d0c4f886270e06 0x13fc21087370e82 0x16143a4854b0746 0x238c3eb49f186de)) (q (w 0x189c2bb87450d66 0x283e2a584550532 0x324527c05301e1 0x382529c83b14a3) (w 0x94414086e700fe 0x1432070c2bb0572 0x15cc18784b50a2a 0x1aec454842f0a82)))) (q (q (q (w 0x295630086030c8a 0x38414480c90e69 0x291449240e18572 0x294439a830b047a) (w 0x38408186e700fe 0xe4436585850e92 0x294c3578a530966 0xe443e68a0f0e06)) (q (w 0xb54259836f13e2 0x16143a483cb0e86 0xaf4128865481c3 0x11540898a550f9a) (w 0x3dc086870311b6 0x16143a4854b01c2 0x21cc2bb40e18746 0x19562a584550532))) (q (q (w 0x3bc1cd80b91491 0x1aac3fc8a1107e2 0x108422a82990aee 0x109c52183ee90e7) (w 0x276c2ba49f18736 0x283428a852b035e 0x15142a081ed096a 0x15924edc7490842)) (q (w 0xa4c14b851d144e 0xfc42bb8573113a 0x18b44ed839b13e2 0x20b434d86ab1232) (w 0x1c0c52687f91356 0x1cdc3a0873910e6 0x1d0c16a83b50e3a 0xdbc2c287490a96))))) (q (q (q (q (w 0xfd2439c3cb0966 0x19520f4ca1103d2 0x6bc2954a4381fe 0x29262868513148b) (w 0xfbc50c835f0976 0x227412889c694a3 0x1f8c39a489d847a 0x1abc15a830b0502)) (q (w 0x1c0c52883c7113a 0x1b2c3e681e91486 0xb5425988730722 0x38439d83cb0e86) (w 0xaf23f1c5850e92 0x9441cd845514aa 0xfc438188db0f9a 0x284408681130dce))) (q (q (w 0x3dc3a4854b0222 0x182c34c86e690e7 0x15dc3e686b70236 0x152c22a82990caa) (w 0x28b4381465581ee 0x1f8c07b88730caa 0x38439d85850e92 0x1a6640b874481c3)) (q (w 0x29343a286270e05 0x16143a4842108ee 0x283c381447786de 0x1d2423b839114a6) (w 0x1d1223bc36f0b0a 0x198c27584ed13ea 0x152c39d84770c4f 0xe5a23bc5850e92)))) (q (q (q (w 0x28440f480f3008a 0x1f8e1898a2483d3 0x13b450f87450e72 0x7a43fc86630d02) (w 0xf2c259836f08ee 0x145c2a58529097a 0x3843a385850e92 0x1154438857a83d3)) (q (w 0x1c0c46d87cd057a 0x1b9c086811304a2 0x7a407b87490222 0x16143a4854b0a2e) (w 0x265a070c0e10e8e 0x3407941e984a2 0x7b4399823b08ef 0xf842a280850112))) (q (q (w 0x159c34d863b0d76 0x16143a482510a96 0xe8c20d86e707f2 0xb5407084110e76) (w 0x1a7c2b345298e86 0x15ee2a584550532 0x38607084af0a51 0x14a62a08a2f0ac5)) (q (w 0x1a7e3f88a131479 0x1cec30284050ff9 0x10fc46d83ad057a 0x284c128810d0a96) (w 0x3dc2c287cd0e92 0x1ff608981110dce 0x1a7a438c3250881 0xf2c3a182d50ffa)))))) (q (q (q (q (q (w 0x1fdc47689a28d3f 0x1cf23fec54b096e 0x28da34fc0e10d3e 0x25411a48738d5e) (w 0x265c11e8925113b 0x15042a183d103da 0xb743a28817096a 0x21cc1ab86e705ae)) (q (w 0x1d0c21e843f061e 0x18b435f86930a96 0x25405848ed905a 0x1cd40fc801f0e66) (w 0x14343a349c7819a 0x236c2ba85150a2e 0x271e3a4843b138e 0x1d0c16b82dd0d31))) (q (q (w 0x11044e386e68d33 0xd5c1ef830f080a 0x15142a084b50d32 0x18b4476839b078e) (w 0x20b4355889b0d26 0x1ce41cb87f90d7e 0x1d242a5874305aa 0x12dc3a2469986de)) (q (w 0x1d1c25e88f1102e 0x205418788ed86be 0x8ca4e3c743087a 0x4c1b64a0f840a) (w 0x10ec02989671423 0xc3c19288ec944b 0x289422048ed8e86 0x1d2434c89c711da)))) (q (q (q (w 0xf2c259869f0b0a 0x275234cc0e10e7a 0x27a446b48ed875a 0x18040868703133e) (w 0x275a4e3c0f70ff2 0x145c35649e98876 0x271c34c46ad8e8e 0x16143a488ed0e76)) (q (w 0x38439e874305aa 0x16143a446998d3e 0x1b9c21f8873138f 0x1a7c34c83c10836) (w 0x1d0c16a80e10e7a 0x44442f40e18796 0x1a7e04e80f28d33 0x1954381485f80a6))) (q (q (w 0x16143a4885f021a 0x1cf44c5848b0e72 0x44425946558b02 0x238c51b8a1f0dce) (w 0x15d435b86b30c16 0x32c3a388db0a2e 0x1d242c0843f142a 0x2894078485f930e)) (q (w 0x3d250ac0530966 0x12c41b589e90026 0x152c42f8053142a 0x16144768749130e) (w 0x26c07946558caa 0x285648d80f290bf 0x261c02984ab095e 0xb5407086550822))))) (q (q (q (q (w 0x2fa070c3cb0e86 0x147443f40bf88aa 0xa2444a43cb8a3e 0xe8c39d465584a2) (w 0x28961928a48943f 0x14e2516c2890fb9 0x28de15d8a2f8b3a 0x1b9a517ca2f0571)) (q (w 0x3dc08b87cd0d4e 0x3c1fb4a438232 0x1a4c3f285289493 0x4da294ca0b0d7e) (w 0x40445e4a4d8e86 0x29461bb86b8917b 0x151a529c09307e1 0x41415b4a55896a))) (q (q (w 0x14e40af856494af 0x145c2b94a5989ee 0x127c50488e694b7 0x297e1bb8a5d94a2) (w 0xe8c1f080851409 0x41c3658a090e76 0x82c15b4a618942 0x4a42a7824b0a8a)) (q (w 0x185442081d903ba 0x239c205849513e2 0x112c2248a6107f2 0x18b43fc837714be) (w 0x182c41688690c86 0x1c7435f86930b8a 0x21024f8c7410e6e 0x1c0c37381150f9a)))) (q (q (q (w 0x127c250844f081a 0x20b443489f101ee 0x4a208ac3770ff2 0xec41f749f182b6) (w 0x29861d0842e94bf 0x20c2170c2e106ad 0x2641fa4a6385ea 0xcd4198835694cb)) (q (w 0xd5c014859494cf 0xb641ef83a706b6 0x118c32886530c1a 0xf406580ec85b3) (w 0x3c2076c08501ee 0x68c2ba4463808a 0x824094851f0a6e 0x185433484b90a86))) (q (q (w 0x265c52c856309ea 0x1afc3f286930a96 0x160c47189ab1152 0x14cc2b685628ca3) (w 0x1d0427f86508adb 0x265a329c71d0e6e 0x1d1c28b85370566 0x13b42c188e30ca6)) (q (w 0x1f9422c84570ada 0x12842c188e30d7e 0x15b61bb882d10d2 0xb6419c82b30a6d) (w 0x1c7439b87410202 0x40416c465386ee 0xb6638e87370e82 0x8a4399815709cd))))))) (q (q (q (q (q (q (w 0xb5c07683e10a7e 0xcc4533870306b2 0x15a427582d908b6 0x17c439e86531002) (w 0x1afc3f2889b0b8a 0x12842c188e30c5a 0x15b41bb882d10d2 0x1d1408a873b11ce)) (q (w 0x19cc29d83de81db 0x3b426882dd0fee 0x1f9444d88e70e76 0x8d439940ed8d7e) (w 0x2142a281ed0446 0xefc1f08801047a 0x226c34980ed0772 0x3b639d88e70d7e))) (q (q (w 0x150c2a080750755 0x128222dc6bb05b3 0xa418e456d9412 0x19218ec35b06ae) (w 0xddc2b646538682 0x15b6416886901da 0x1d1251dc0a11475 0xfe420686e714c6)) (q (w 0xc7416b883094c7 0x18842498a63096e 0x101c39b87410c1a 0xfe420686e70816) (w 0x1a4c31682d908b2 0x22dc31a86bf105a 0x1cdc3a084590a96 0x1886203840b079a)))) (q (q (q (w 0x15b2418c2f507e9 0x692531c0ed14c6 0x13b429985390672 0x1cdc3a084ff034b) (w 0x29a616b83f494cf 0x29ae19c83310a05 0x14cc29c851b13e1 0xb642a7855b09b2)) (q (w 0x29ac30a88b70c6a 0x298c5338747096e 0x166c349868911c6 0x188435f89ab0b06) (w 0xf3438e87370e82 0x101c205811501da 0x1272076c56d0926 0x297208ac57710ba))) (q (q (w 0xddc076882d10d2 0x15b62a58a5a81db 0x13a2310c0cf01dd 0x27c60ab885d85da) (w 0x22f252dc95309cd 0x86410148bd850e 0x86613f827d0407 0xaea175c2eb05a9)) (q (w 0xebc4ae4a5d8c02 0x55c4924a63859e 0x20042b184eb09ce 0x1afc3f2854b1416) (w 0x14741468574924b 0x19a433586170b2e 0x15042a284b903ea 0xd5c52c82dd07a2))))) (q (q (q (q (w 0xfe420286e713da 0x152c38e87370e82 0x282c1768924851b 0x22a431688e3051a) (w 0x20b42c186930fca 0x10f418786bf1356 0x38427f854b0e76 0x20f2146c0ed0e7e)) (q (w 0x111c2358703051e 0xbb6076873f0a96 0xb2c17683af0519 0x3b439f8a6301c2) (w 0x18cc259428d8e92 0x14a430e83f90e8a 0xcb4086858311c6 0x1cdc3a0874301c2))) (q (q (w 0x13fc2a580ed0e7e 0xbb639d873d0746 0x26ac34988a913b5 0xd2c17682c90d7e) (w 0x1cf41d187490a96 0x2fc176c7030e76 0x1cf41d187490a96 0x99c2bb40bf8e76)) (q (w 0x191c45485450862 0xcb635f89ab0d26 0x1cf41d180bf088e 0x1d242a5873b051a) (w 0x145c1448574817f 0x26ac454828d8a96 0x1cd43a480bf0e8e 0x774127830a817f)))) (q (q (q (w 0x187616e83de8a53 0x1d1c25e85170c4d 0x115417646278a96 0x1cf41d186c1088e) (w 0x1cec070862714c6 0x1cfc3a4854b017e 0x28044cb42ed81da 0x10761fc841d0c4f)) (q (w 0x194418783d106ad 0x15041cd839f087a 0x138428b851d096a 0x1f5c3e687450a6e) (w 0xdbc1ca830905fe 0x1cfc38e87370e82 0x1afc349873b01da 0x160c471882d0c5a))) (q (q (w 0x1f3446b439f8a96 0x3dc08b811b0e06 0x7a620281e887a3 0xf4420e839f0965) (w 0x1cfc39d81e90dce 0x236c2bb439f81da 0x22a41cf844708d6 0x1cfc3a4854b1356)) (q (w 0x285a1cfc2ed01da 0x27b42598517072a 0x1b044ed84470e8e 0xf441cf873d0746) (w 0xb2420e81e90dce 0x1cfc1a5854b05da 0x2fc39d874901da 0x26ac45486bf0d26)))))) (q (q (q (q (q (w 0x280a05fc58311c6 0x288a0f4c70311b6 0xbb6365870301fe 0x7a617681e913cd) (w 0xf2c12781dd0569 0x15e42bb85550aa6 0x7a652181e885db 0xe7e2a583a30d81)) (q (w 0xf4618683090965 0xdc61b8851d0a65 0x105c28683450965 0x21cc2a086e7096a) (w 0xc8c4ae84410736 0x107635f86930a96 0xe6c27084b50a81 0xbfc3eb83ef0e8a))) (q (q (w 0xf44259836f072a 0x7a420e80e112da 0x160c305869311c6 0x2fc3a185c50d7e) (w 0x1d242a580ed0e7e 0xfe420b862687a3 0x110418782e087df 0x1cd409480cd0c22)) (q (w 0x13b427b84f506de 0xa2446d82970526 0x7a42ba86630966 0x22a431683ef0a2e) (w 0x17144d5882d0c16 0x1c743a083d10e8e 0x3b439f80bf079a 0x20f2170c7490a96)))) (q (q (q (w 0xb84223846b11b6 0x1d242a580ed0e7e 0x10b42138a4085c3 0xd5c27a85410742) (w 0x143416b8539096a 0xd1419d8a5f0f9a 0x1c743a082cf0726 0x297a1a2c36f0e7a)) (q (w 0x1d1a1e8c2cb05fe 0x18cc1a287450fc6 0x12cc1b783d101c2 0x191c31688e303d2) (w 0x160c1f7860b0d26 0x171435f89ab105a 0x152c076873f017e 0x7a6170873d0e92))) (q (q (w 0xd1616582e914bd 0x3841a284bb1419 0x1d1c46d851508fa 0x22a42b685770ae6) (w 0x7a422389ab07de 0x1d241a5854b05c2 0x2fe076873f017e 0x2fa0f4c3290881)) (q (w 0x2fe076873f0b0a 0x10fc077839b1495 0x11cc23782d481db 0x3c400580ee85c3) (w 0x291220ec0cb07a3 0xd1e2868513068e 0x10b62df85d50311 0xfd2237c09d1061))))) (q (q (q (q (w 0xddc24f4473813a 0x8e410b82048b7f 0x26c0ab85d58476 0x144c29381948c4f) (w 0x28441845278a1a 0xf241a187d28c67 0x1b0614482b68ca3 0x24523e9c28910cd)) (q (w 0xc8c29147e383fa 0x16442e981868a47 0x1afc3498540830f 0xb2c16780e08ba7) (w 0xe861d08a3e90e7 0x3ba30ec3a30c39 0x1b0c30e49258172 0x279e1a182d493b7))) (q (q (w 0x10bc31bc30f0c6d 0x27b631d864507be 0xf8421880851249 0x280607b86430c9a) (w 0xc6a501c2ef09c1 0x28044014a0d805a 0x652500c3a3105a 0x20641fa41af835e)) (q (w 0xb5c239481985e2 0x23ba50bc73b09ae 0xbcc1b64a2393ba 0xb2c1718a5e947f) (w 0xfd404b86e69483 0x2062522c3f9081a 0x1ce4504849d07f2 0x292e4168869017e)))) (q (q (q (w 0x292c1b78a09093d 0x282639f882d10d2 0x1102525c32513ad 0x27a6192881513d2) (w 0x152c4ee88db0229 0x27a423682e10e92 0xc941b2836905ca 0x1ce43a18a010e7a)) (q (w 0x1ae208ac73b017e 0x45608a846d86de 0x292c1b784ed13b1 0x1cf4192850d0a2a) (w 0x4543a284bb1402 0x1ce4504873b11ce 0x27ea08ac73f017e 0xc2440b46b985de))) (q (q (w 0xbbc50184e90d72 0x288c40149d98e86 0x239c23680bf0e72 0x1cfc05f873913b2) (w 0xb7a236c115097a 0x153430dc5c30c36 0x19cc505838106fa 0x276605f87370e82)) (q (w 0x146c29a819d0a09 0x136430a815d0252 0xdf42a6854f0ad2 0x1d0450584ed0702) (w 0x1a0425b871d0e6e 0x1afc2cd87f90d36 0x27763a289ab0d12 0x1fe432c89d90935))))))))) (q (q (q (q (q (q (q (q (w 0x1d142768a1693b3 0x27641fc86bf0b36 0x277424d49d9879a 0x1fe432c89d911ce) (w 0x1d1c2368745096e 0x165a08ac73f022a 0x27b2236c1d903ba 0xb5c26b449b8746)) (q (w 0x27b602980f493b3 0x19924fdc4eb09cd 0xcac44147e18fc2 0xe7c19687349107) (w 0x14cc33084a0865b 0x13a427586b906de 0x28321cfc2ef1406 0x1a244718505136a))) (q (q (w 0x12dc4d5858311e2 0x145c05f87370e82 0x14c1b646618e8e 0x1cf419282f111e3) (w 0x1ce439f8115089a 0xe7c3a249b5817e 0x1d1c25e86610a2e 0x115c05f8739136a)) (q (w 0x1cfc08a844d08b2 0x12ec2938a24873f 0xbc41b6800b1062 0x149e1928441019a) (w 0xbbc1fa801109d1 0x149c25e86610e8a 0x115c223839f07f2 0x1cf422e870308b2)))) (q (q (q (w 0x1cfc08a8749089a 0x264a1cfc0bf0e72 0x149e3fc865907fe 0xf820c2c1850a11) (w 0x190c026810b1466 0x1ce4293882d0d96 0x1cec39e80cb017e 0x32c21f839b073e)) (q (w 0x1174381873d088e 0x1cfc3a48115089a 0x1cfc1cf873b07fe 0x149e0ab89f8873f) (w 0x55c330c2f309cd 0x28061e083b0936b 0xdbc365804911f1 0x1fe432c84a11326))) (q (q (w 0x2fc39c873b0e7e 0x1cfc1778a4491f3 0x124c20581a49413 0x28243a287f90d02) (w 0x15ac39b874109fe 0x45439f873d0892 0x205a249c0bf0e72 0xfe43a182ef068a)) (q (w 0x1d1425b86729413 0x283417c861a941b 0x112422587370e82 0x282405f873f022a) (w 0x23e42498747097a 0xe7c05f87390e76 0xc3440b44938e7a 0x1241b548f989c2))))) (q (q (q (q (w 0xf7c1b786cb05ae 0x196432184a11326 0x2fc39c87f9105a 0x1cf424983a30e7e) (w 0x1cfc24983cd11ce 0xbbc19288f08927 0x23c2504c0bf0e72 0x25841d682d5063e)) (q (w 0xfd2478c2ef0e86 0xc244784a0d8022 0x12f450184e90d72 0x1ce424982ef1412) (w 0xdbc47746b9817e 0x1fe432c84a100a6 0x239c05f87390e7e 0x270a35cc73f0d72))) (q (q (w 0xdbc28684a10a2a 0x2012478c9e9064a 0x13b4478874713ba 0x111c39f80bf0e72) (w 0x1d1425d8493022a 0x24c42848f18d72 0x1d0c4f4852305aa 0x148e05f8739088e)) (q (w 0x12dc33982d71489 0x23b437385230e8e 0xe7c24988e7081a 0xfe435c84bb0e8a) (w 0x45608a88f10e7e 0x12842b485310575 0x1fe443487e50c02 0xf821cfc82d0d7e)))) (q (q (q (w 0x287c21a44938746 0xda41b5830f05de 0xb5c36183de8a47 0xf7c39d46738746) (w 0x148c16b82ef0852 0x10a6326864306d6 0x414373808f1365 0x2fc39c873f022a)) (q (w 0x45639f811513fa 0x14e2291c3a307bd 0x15b43a346b989da 0x38424d83210d56) (w 0xda417783010e76 0x1d0c439888d108a 0x10a4416449b87f2 0x21cc446854b1416))) (q (q (w 0x4543a180bf0e72 0x152c44a442987f2 0x1a2c18080e08d87 0x126c505468b908a) (w 0x2fc39c84290a96 0x12cc02483f9022a 0x4643a18873111a 0x10a608a80bf0e72)) (q (w 0x10a439e80490d15 0x1ce4439888d0966 0x4643a48743017e 0xe741e54429822a) (w 0x14d421781590496 0x1a0432681e50576 0x20b40e781b10c02 0x19c03284ed0ff2)))))) (q (q (q (q (q (w 0xc1418787450e76 0x21141b482e505c6 0x223438e87370e82 0x1d0c05f873910e6) (w 0x1ce402482f7022a 0x3842238119017e 0x10a4235873d08fa 0x282a0d8c749022a)) (q (w 0x10bc28e856f0c62 0x193429c853505da 0x73c30086810d56 0x19c27687f9105a) (w 0xb94182830f0e8a 0x1cdc3a0884506d2 0x1ce4439888d0e3a 0x45402c8743017e))) (q (q (w 0x1cf40d8804905ee 0x111c23e846b01c2 0x1ce408a81190852 0xf92033c749017e) (w 0x4661d1842f0c7a 0x12f20d8c3ef0229 0xb2440b83650642 0x94440541e58ce6)) (q (w 0x79442c86e70206 0xfe450581b10e76 0x2fc39c8873111a 0x79608a854b0e86) (w 0x1cec1d1854b0659 0x111c23e80e11482 0x21cc44681e50966 0x1b2c3a180bf0e72)))) (q (q (q (w 0x19c39e81150f9a 0x1abc52141e58e92 0x1cea0f2c11503ca 0x13841fc83b9105e) (w 0x12cc19a84610362 0x290c29b856d0e8a 0x190c27584ed09ea 0x198c30086810d56)) (q (w 0x152c25e87f9105a 0x223424887370e82 0x1d0c05f873910e6 0x4543a3851701a6) (w 0x794210846b13d2 0x21cc44680670f9a 0x1d0c05f8739022a 0x115441e40678e92))) (q (q (w 0x19c46d87030e7a 0x12ea0d8c7490a96 0xd941a380e105ca 0x1ab44f4832508ce) (w 0x223446d854b0362 0x2fc39c811510e6 0x161403387490e86 0x167c1374067822a)) (q (w 0x38604880f2817f 0x13f208ac04d01e5 0xf2a0d8c30d02de 0xe20f2c5550aa6) (w 0x94c2b442e38682 0x13d429c425389ee 0x100439d42ed8702 0xcb61e38082860b))))) (q (q (q (q (w 0x1d421a0c8af0ac9 0x1d5424280f5013a 0xfbe35c875a878f 0x12841fc88a51062) (w 0x238c3a7892706f2 0x1d5430488690c0e 0x229424289928853 0xbcc18388310ea2)) (q (w 0x1b343aa84ed0eb6 0x118617883f4860f 0x238c1c283070a71 0x1d5430488690c0e) (w 0x44408786cd0852 0x14ec26b43078572 0x229427687f707be 0xbc43ad8751090a))) (q (q (w 0x18ec1b582d705e6 0x18143f286010fb2 0x72c39944298eaa 0x47224dc1cf03aa) (w 0x23c06780f100c6 0x18c6273875a8a77 0x238c29c84eb09da 0x121445284a10cbe)) (q (w 0x128231ec7510eaa 0x3ca339c2510fc2 0x1b343748045011e 0x1a2e07b8107020a) (w 0x145428b85110eb9 0x14dc1ac830f0d5b 0x6f235cc8e30c56 0x221c35c880b82ee)))) (q (q (q (w 0x105c1fa46b98b06 0x1d4424686b8902f 0x1f34366837b102e 0x3c3a787330fe2) (w 0xf40298051008a 0x1ae2417c08f01e6 0x1d7c0ea87f106f6 0x123436687330b0a)) (q (w 0x74c345863c8d73 0x1b3435c875506f2 0x34007874f0e66 0xf40298051008a) (w 0x1abc43346b9879a 0x1a2c402483d850e 0x22962c288a48d17 0x4a2476c3a31359))) (q (q (w 0x23c60d3824f041e 0x14e43eb84eb0c61 0x40c15d860711c6 0x1d3c366825106f6) (w 0x114006800f0dd2 0x6d4073882f00a6 0x75415285850ebe 0x3c33883f48c63)) (q (w 0x1d4431886718016 0xa9434546318d72 0x1b341fc868b86f2 0x11400783f50e9e) (w 0x1d544a5800b00a6 0x18c635c87510c62 0x18ba35cc19304fd 0x144399462f90f6))))))) (q (q (q (q (q (q (w 0x13b447246318c62 0xbd4250875b0cbe 0x1f5e4ea83f707f2 0x197c0aa88e307dd) (w 0xf9c05584a1002e 0x2d2055c0f707f2 0x7ac096816d065a 0x240e681cb0352)) (q (w 0x1f5c05583f5002a 0x2ae31880f301ee 0xfe44658a1b07e9 0x1fc401f868b1082) (w 0x4740ef80ab0e66 0x3cc07b85850eaa 0x161c055c0590c62 0x13b417a875a816b))) (q (q (w 0xaf430388e30a72 0x1ba41fa829904a2 0x3dc05a8111095e 0x1d7c382863101e6) (w 0xb6c45b40b58156 0xd4018858909ba 0x37406d80690a7a 0xa3c13885770aa2)) (q (w 0x1f6445480cf0e96 0x196c3a985bb0b3e 0x12844d686650cb2 0xfe4257875508ba) (w 0x5541cd83f50eb6 0x5dc09c8961002a 0x74c39981c90396 0x2ac3af80b5039e)))) (q (q (q (w 0x1d5c38f874d0e0a 0x18c407980f70172 0x113443687d2806b 0x77c206867280d3) (w 0x4243aa86e91066 0x3dc01a810d0192 0x72a01ac63101e6 0x74c39980ab8022)) (q (w 0x1abc18540b5839e 0x1d7c3a78251091a 0x1d443188585108a 0x170c2d1801c825b) (w 0xbf41dd8163066a 0x159c05484a1093a 0x16c443483e10ad2 0x1814304863b0fca))) (q (q (w 0x1d3412882bb0c02 0x100408284850eae 0x4b43aa801d8ea2 0x1ba404e8013010a) (w 0x1d7a096c6cd011e 0x743aa858511ae 0x33c382888f01f6 0x214096874b0192)) (q (w 0x7604786e9013a 0x1d3a096c8430eb5 0x58e187831306da 0xdac1b6838b0655) (w 0x195c275812c84e3 0x4b6471862b0a72 0x115417ec8b10ea9 0x145c17e432d889e))))) (q (q (q (q (w 0x19e4096850706ee 0x1d3c19684330c96 0x1d4c3ae816304e2 0x33c0bb81930e0a) (w 0x1fc441981cd0192 0x4c3a8801d0b02 0x2e4318809d0022 0x4424d401d8d9a)) (q (w 0x72200ec01d0c62 0x1ccc137812d82ee 0x73c05c859f03aa 0x1c143a582871066) (w 0x18c400e80f30216 0x103425042fd8d9a 0xddc214874e8717 0xdbc12882b707df))) (q (q (w 0x1d5408786e90716 0xa1c41980f7108e 0x3cc08587050e96 0x19943668631003a) (w 0xdb217ec0cf05fa 0x10a64b782f10876 0xbf449384850ea2 0x18c400e88470eaa)) (q (w 0xf0440e42fd8d9a 0x168e4b782f107ea 0x9c40ea89410e65 0x5424d4271839e) (w 0x126a138c63104e2 0x58c219449b8c62 0x19640c986450eba 0xddc399838b0392)))) (q (q (q (w 0x9c43a7801503aa 0x1ba407b80b901a2 0x1c1419681cf021e 0x1d4c241849b0216) (w 0x3cc423875505fa 0x58e3668631003a 0xddc21888750715 0x168c1f8874f0736)) (q (w 0x1d641fc84010ea2 0x1d5408786e90172 0x1c1419680f7108e 0x18c400e80f30216) (w 0xccc29b42718d9a 0x94c0948615065e 0xa542b383bb05da 0x1d3412882bd0522))) (q (q (w 0x26b421987570e3e 0x182c32288e30fca 0x199432c865f0cba 0x2e41968271093a) (w 0x42c382810f0dd2 0x1b34423875502c6 0x18c400e80f301ee 0x9c61bb874e84a7)) (q (w 0x21a41c5836f07dd 0x1d2c14388670c12 0x1ba41298753019e 0x58c0858705021e) (w 0x3dc36688470eaa 0x58e318801d01e6 0x249c24285a30ea1 0x211c3aa816304a7)))))) (q (q (q (q (q (w 0x18c43ac86cd003a 0x18c43ac8252803b 0xe1424f41638922 0x168c01a874e84a7) (w 0xa4600e86310eb2 0x374011851d0c1d 0xa644d485790862 0x196c2dd86451152)) (q (w 0x1c7c12986650cb2 0x3243a540238eae 0x77c01180690e0a 0x1d4445283fd0ebe) (w 0x7405c83850522 0x23b2011c0e502c6 0x8e3a880230172 0x168c3a783790069))) (q (q (w 0x7431887590046 0x264a011c0e502c6 0x9440ef80358fc2 0x42441986e9081a) (w 0x8c22787050192 0x8e0728163003a 0x47414381df060d 0x32c3a588330e0a)) (q (w 0x3940118753019e 0x124400e80590c62 0x1d2c41988bc8047 0x2d44dc80cf0e0a) (w 0x1a6318801d01e6 0x93403e80330251 0x17c05480a70492 0x164c2c4801b0b5a)))) (q (q (q (w 0x1d3c1bc83150622 0xe941ce830f06da 0x1a43a989ad0866 0x19642d585b30c8a) (w 0x1c7c3a6849d0cca 0x2d404280b90eae 0x10042428013003a 0x23c374809d0ea2)) (q (w 0x6e318802301e6 0x32441982510069 0x7405a844f0e0a 0x2743a88401090a) (w 0x8c079808f0dd2 0x264a00dc01b0c62 0xa1c433860910d2 0x26e406787050e96))) (q (q (w 0x1214200801b0ea6 0x27404787510dd2 0x18c401180f3016a 0x13dc1e5401b803a) (w 0x2742d1402389ea 0x10ec3568536806b 0x12bc3a789d506f6 0x1d6404e80f30b46)) (q (w 0x77c2c2875f0c62 0x24fc3ad405f803a 0xdac128840505e6 0x3cc18384b10dd2) (w 0x1a6246874f0c62 0x1ccc19282a90eb9 0x4400981cd06da 0x1d44246874f00d2))))) (q (q (q (q (w 0x18143f2863100be 0x9bc0bb860711c6 0x77c3e986011012 0xa1c05c8833003a) (w 0x32c38280cf0e96 0x6c3aa85850ebe 0x20cc3e9860b0b8a 0x16143af80cf0e96)) (q (w 0x6c3aa801d03be 0xcc035891480bf 0x10c4108824f0062 0x191415e80dd01b6) (w 0x1adc355860b0b76 0x1d3419682991202 0x1d7c05c87570e3e 0x1d5400e81df0b0a))) (q (q (w 0x1a602f87530036 0x3243a588331459 0x16143af80690e0a 0x6c3aa801d03be) (w 0x244c01a888e8037 0x18c43ac805f0036 0x40c04786e88037 0x7400d80f701e6)) (q (w 0xdac138401b8c62 0x6c07a801306de 0x124424d863d0c62 0x4c00880f101ee) (w 0x18c400d80f5013a 0x154c2aa8022803b 0x238c2b385690a6e 0xdec30286070fca)))) (q (q (q (w 0x9440ef874f057a 0xdac3828299080a 0x12c4086875f0d9a 0x743aa85850226) (w 0x23c00987510dd2 0x1d5c38f874d013a 0x6c07880f701ea 0x16742cc401b8c62)) (q (w 0x92c14982b6803b 0x13a428581cc80bf 0x11e416a406982aa 0x152c2a0406b88fa) (w 0x29e127859680fb 0x72a054c44f1359 0xe8c46740b5808e 0x9442b341638a46))) (q (q (w 0x72c48f81cc8423 0x32408680f084a7 0xa4602b836a84e3 0xa5624e8875085d) (w 0x144c287833f064d 0xbb63ac81368553 0x72a032c00900c9 0x13b451842fd809e)) (q (w 0xfd2196c1d5060f 0x13a2199c0f3001e 0xf2421f438b897a 0x4e40df439d85aa) (w 0xeee0fc8542874b 0x1eda1e4c68f0a81 0x17ac43343ef9346 0x73c0bb828707fb)))))))) (q (q (q (q (q (q (q (w 0x3dc2c081cb039a 0x16040e7899488f3 0x17bc425447d81ee 0x7240bb892b0bee) (w 0x249c24dc1f908fa 0x3cc23c813902a2 0x32c3b48711013a 0x24e42c080b9019e)) (q (w 0x25122cec0511222 0x24aa2d5c5810486 0x4b60fc847d025a 0x16742d6c09d01e9) (w 0x21e22cec0511272 0xc3c29d85070a2e 0x72c009897d06d6 0x5dc3da822b0272))) (q (q (w 0x9ec35c889311d6 0xadc0f6860104fe 0x3dc2c082430b56 0x3d404786f5010a) (w 0x1442ce8769019e 0x14ec04d801a8a77 0x1da402880cf01ea 0x14ec01a88348a77)) (q (w 0xd62ce80510f62 0x14404e87b10b45 0x90c44b453b8b3a 0x72c00d81cf0b57) (w 0x7b437a89590136 0x3d413d8085011e 0xa0429d8835019e 0x16740288581006a)))) (q (q (q (w 0xaea01ac0f70ed2 0x28041fa453b9132 0x33c04e88348b63 0xd43b480f301e2) (w 0xf0c4f3403580a2 0x16ce17f84450882 0x444be893b04a5 0x6622f5c09d0026)) (q (w 0x1442f545f78256 0x183e01a82630b3a 0x12dc09683d9118d 0x25843cb858103f2) (w 0x25f4192843b0f6a 0x54400a87b30eaa 0x1c4423c813902aa 0x3d407980b90196))) (q (q (w 0xd42ce80510c1e 0xf66479836a825b 0x206c1b5460f92fa 0x18c6178896f12fa) (w 0x20d42ce80510f62 0x226415b412d825a 0x160414382430c7b 0x98c2f5812c8c97)) (q (w 0xd6028859d006a 0x144096c69f1271 0x195e0cf89148b3b 0x160423c81390935) (w 0x33c3b180b90b3a 0x27407a80cb0e16 0x244402884850f0a 0x16aa24dc035090e))))) (q (q (q (q (w 0x25ac1ce45ab8b02 0x77c00e87d2873b 0x1c2c0a884788ce7 0x33c06580e70ec6) (w 0x244401a84870172 0x167624d89270b3a 0x249c2ce80511091 0x121424387850936)) (q (w 0x54c11c449b806a 0x126c02b87de8b3b 0x1a3e0fc85aa8d17 0x18f62c082450c79) (w 0x8ac28484d30a71 0x1e7444988eb11c6 0x1fac4cd86010c0e 0x1e7c36a8399125a))) (q (q (w 0xdbc0e7806302ee 0x7341878325063e 0xf1c4be836b0396 0x2740098011011e) (w 0x3d407b80850d16 0xd4242858101e2 0x17e21e3c49b00ae 0x17e63cf875102ee)) (q (w 0x17e40e481f908f9 0x25f43ce830f064a 0x54400a81550ea2 0x1214460870d08f2) (w 0x3cc06580b9006a 0x15c1e380cf0bd6 0x10ec4be44798936 0x17ac23c82f112de)))) (q (q (q (w 0x126c02b83c7019e 0x15c04e8630878f 0xf1c3ca849b0f4e 0xd601a84850906) (w 0x3ca1e3c2430a75 0x11e641a809d129a 0x224c23ec1f9044d 0x5042c082bb0c02)) (q (w 0x17ae0c081ba8937 0x219a2fcc0fb0c95 0xfd2318c28701fe 0x192e178896f0782) (w 0x126a345c1030fd5 0x126e12181d30206 0x1ab61928053147d 0x1ecc35682f30715))) (q (q (w 0x1cfc09c84790282 0x14c42f438b806a 0x1ae41c587548d73 0x1c7e02988ee8717) (w 0x1bd23abc0531429 0x3cc042808f0bf2 0x32c3b4871100a6 0x1ae43aa8479019e)) (q (w 0x249a1c5ca4f0716 0x17e60f681f90476 0x18c4300880904da 0x3414386d903a6) (w 0x3ac3b48711008a 0x160405c80cf0196 0x3ba3ebc0350e7e 0x24e409687d7013a)))))) (q (q (q (q (q (w 0x6f2096c4790716 0x14321c5c5810bea 0x24f20d7c513035e 0x139c34a84eb11c6) (w 0x144c25a84bb0a8e 0x1ce40bb8181131e 0xe2a2fac487006a 0x175400d85f503a6)) (q (w 0xfdc1cd843b0bf2 0x114006800f0da6 0x2e406780eb0ec6 0x12143c2803d08f2) (w 0x4b424380350e72 0x13a2075c00b01de 0x11d4386438b85de 0x176c1ee87a1050e))) (q (q (w 0x10fc192879f0302 0x17d60e98581088a 0x249a075c05301d5 0x3ac07945f98d0e) (w 0x60414389228d2b 0x160405c80cf1182 0x3f401a873b01e2 0x11e41b683250f3e)) (q (w 0x3ac09684851272 0x4b4242892c81fb 0x3f44dc870c8faf 0x23c00986f10fae) (w 0x4b424280eb08f2 0xdb42d9836881d7 0x26c075875081fb 0x27434a812d090a)))) (q (q (q (w 0x16c41fb40eb8d2a 0xd40ea873e825b 0x16ce09e891488f3 0xec234ac2510659) (w 0x3943ebc96f0c96 0x12dc2a047e181d6 0x20be0fc85449037 0x3ac07284290fc1)) (q (w 0x1f8628a85108853 0x186a1b1c17706c5 0x34c08e461b857e 0x19b60eb866c908b) (w 0x16b2425c5e50375 0x280c3dd44298852 0x28722d6c4c90996 0x130448a486d83aa))) (q (q (w 0x121c3d84875858a 0xc0c1fa48798f1a 0xa1c2f94303861a 0x2e407580f70b02) (w 0x32c38880cf0ed2 0x7bc48a430d9222 0x3d423c830c8be7 0x9142fc430d8852)) (q (w 0x1424344866e8bf3 0x12dc1aa835309ba 0xd44c881390382 0x12ec01a81ae8383) (w 0x7021a9c5d502ae 0x10ec1a9898f0302 0x17540ab8961129e 0x1da43c4830d124e))))) (q (q (q (q (w 0x3d406780351322 0xff20e0c4291222 0x263c0c0828703aa 0x264407580f70b02) (w 0x12ec01a81af006a 0x121c3b185d502ae 0x2e42ea89610876 0x704243870b019e)) (q (w 0x10a448880f50196 0x860308020861b 0x1c2c07580f70bf1 0x121c3b180b90196) (w 0x249c48880cf0382 0x18621480f5061a 0x70637784870de9 0x1752030c09d00c1))) (q (q (w 0xfe4534430d801a 0x91411c892686a7 0xfe420f832d015a 0xb24006800f07ea) (w 0xd44c880f70b02 0x3a452483ad129e 0xd56488806101d6 0x104c1fc86950381)) (q (w 0x3dc2c0800f07ea 0x253c43c80351322 0xd5403080eb01d2 0x3400784e88383) (w 0xff62a5856486ab 0x12f41aa44298fca 0xfc4174839c8bf3 0xc0c16a42e987ee)))) (q (q (q (w 0x161c2fc847109ce 0xba41d6800d001e 0x39c48888790382 0x14c075806101d2) (w 0xa2415c406180c2 0xd444540e983a6 0x1f8429b41c180c2 0x1e7c471893b05d3)) (q (w 0x176c339860702ee 0x3ac07b858101d2 0x12140e081d700c2 0x82c43f40e9870a) (w 0xf1410f80808417 0xbc2fa857f01c6 0x32c08484750a2a 0x16a4386850700ba))) (q (q (w 0x178c14082870d12 0x6040de83dd0bba 0x160418783250f3e 0x11d4220402f81ee) (w 0xba43cf405d8196 0x181c0bb818111c6 0x1c34143863107ba 0x3a43d0802f00ba)) (q (w 0x3ac07b85811182 0x121403088351272 0xbe1c281c103ae 0x224c0de83630451) (w 0x227c15d86010fde 0x3dc2c0809b0ea2 0x2140e081d701d6 0x18441a80cf01ea))))))) (q (q (q (q (w 0x11041e183ae81d3 0x1214074802e843f 0xbe030893900a6 0x3a628a836f0a6d) (w 0x1e7c49d851106d2 0x181c0bb818111c6 0x1604143886707ba 0x18449c80eb01ee)) (q (w 0x3f2174c1c103aa 0x1e6c181c9391276 0xd8e0308835019e 0x7b43f7880b04fd) (w 0x160443685ab0c02 0x26c3a8439d83aa 0x3d4042839d078b 0x1c341748765019e))) (q (q (w 0x134087810b0de2 0x3ac07b802f0daa 0x70403088351272 0x33c3ef402f890a) (w 0x16ac04786f085d3 0x1aa413d81ed073b 0x21407b82e90ea2 0xe72174c0cf01ea)) (q (w 0xf1406780f5010a 0x3dc174827f03da 0x3ac01a80cf01ea 0xbc01e848506c6) (w 0x1662174c061106a 0x3a44eb4363870a 0x1e7c074c93b0a22 0x238c13781770302)))) (q (q (q (w 0x219c30086071012 0x2e4065870d050e 0x20d449c80f70b02 0x12140ea82e91182) (w 0xe7603080eb0382 0xc0e03083031069 0x134c27584e50f39 0x142429c8139096a)) (q (w 0x1fbc47588e30376 0x1bc21e2c6010c0e 0xa1c386810904a2 0xd7c1e282b90576) (w 0x60407b858106de 0xf41ce83030f3e 0xba4460879b005e 0x3ac0e0848503aa))) (q (q (w 0xf160308939061e 0x1b5424d88ef0f39 0x1c34084810b0de2 0x11c63ef8751050e) (w 0x1cc0f7851b10e9 0x141c284813b004a 0x23ac0dd826f04d6 0x219c30087ef1012)) (q (w 0xf143ef875108e2 0x3dc2c080fd061e 0x60439288351272 0xf41ce83030f3e) (w 0xba4460879b005e 0x3ac0e0848503aa 0x2f80c2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(13,1490998),(14,1445724207043969072),(16,7711639835105849180297),(17,309517956924196228995452665890),(23,15033180255),(26,15033819231),(46,139102919409821),(47,1441220604396478496),(48,15034146911),(50,7674741838959682371724),(51,95663820357678),(52,8671010157771131052174),(53,1026944424931295389),(62,203418040549458),(83,15089887043596721684514),(84,29319808829438021958082586),(85,96768768532622),(90,96768768655505),(95,15975159623998677270554),(112,100616052613262),(116,911194901571047470942768586800),(117,15033696351),(118,846817485871673477529476980806),(138,113810192122001),(140,28413151371728747976245270),(148,14905419600110310195234),(150,119861197455510),(161,1324087980348211239),(162,1324114368627277863),(163,1324114369164148775),(177,28413151371729298604474394),(178,127243279689435022388150280),(193,264949393987766175309473579026),(194,13355924648406880313355),(195,2028384577127457100133599765872650),(196,10994736874783114616842),(197,10994736881380184383498),(210,61147003087371404818831084904031780930),(215,1058470170803519662),(216,15638143153),(224,15033163822),(232,202317387653161),(242,309520374923409404246408626210),(243,11879694480),(244,8634067138824441004186),(251,2028404386284037923462673126932490),(255,11289668611578937106450),(257,12685066419),(261,16617053857906804222989030279853965346),(264,206715971371033),(266,126034796609696959604080660),(268,102816552403098),(271,986405980299935898),(297,1053944579131490446),(302,12416630936),(303,11806195461140489961489),(308,916185040805901156987932467227),(312,123707608768654),(313,3468267141473241481242),(326,208915598762043),(328,114363102445743),(330,240188780772735502628699062304),(335,1013413832088191132),(340,1058470171877425322),(355,14794739153262386675778),(364,111838108835818465202454612),(367,1468220762757857351),(368,1026942225773822109),(369,111611974123661),(371,7711671379547378729110),(373,1026938926769209543),(374,819754099772031030),(382,932341891634348177),(385,8670996658514167971935),(386,7895990143215137570841),(387,3800425630039995187232),(389,1441220604195176496),(390,102266863534223),(392,247615514018881117783834509330),(397,2028463814962558657141726528421898),(398,6775141880085588885621298107613254),(406,3800425630039995179040),(409,118761685516438),(416,13872960449809457414240),(418,1040451375187288265),(419,1135036313882042570),(424,123709621977230),(425,118207567044679),(426,15503999119),(433,13577366647034033340433),(440,1657393389329047629),(453,1040455773166624934),(463,3579091737047298670624),(464,30226503171629349320851490),(466,11142585555746422120462),(469,12470404365078758055954),(477,1666395640378646583),(483,18740379562068535241023510),(484,197370122616914),(485,2535571101611267883558907536539682),(488,1310874),(492,8634058125027915120782),(494,18740564029514220810010638),(503,109417084843002236905455690),(510,206716575481912),(521,1026938926232289433),(524,981863339888590894),(526,14698152093),(532,231455587106872),(534,2150183021712667094620374800023562),(557,124834061396675728830546004),(560,118761685901462),(561,10738679953),(566,1842027226665984034),(567,15503917271),(569,14497276102),(571,11208491158),(572,123151745540145),(573,1139536065151606984),(574,11437260581316170539046),(583,14462679751585358856270),(585,12617996334815991488534),(604,194620672491619),(605,1884387),(606,1917155),(623,15235342503),(636,15638249672),(637,15638249640),(638,15638003880),(656,2515288693821595292415957181939756),(657,12617996334815991488582),(659,127008761307319),(660,175930249535529),(661,138554371571884),(669,18740416487087378012569622),(694,208915598762076),(701,562999987106414621),(705,28454928446),(708,1751936541212688394),(709,1860046026913366058),(710,1769950939722170378),(711,1787965338231652362),(712,14315123789751604543522),(713,1823994135250616330),(714,1842008533760098314),(715,15089887040847405711394),(716,1657393389530382384),(717,3449191),(718,1040432681274695830),(719,3547451),(720,18740564079058765385826326),(721,1026938926433222798),(725,28714017582901922745229334),(726,125908511481958),(728,981902930428346518),(729,17115838850114959986196219847254360074),(732,3514653),(733,3547421),(734,14499591230488700059682),(735,12986944728738600443936),(736,14794739135668052885538),(737,14499591248083033849922),(738,28991799358),(739,229255959691314),(740,3186983),(743,3350823),(744,3187043),(745,522471439153643582),(746,102266863665302),(748,3350827),(752,3468267135425726169102),(754,3547439),(755,3186995),(756,3219795),(757,91277847263391892245962790),(758,4612113908224502456370),(759,3449143),(760,3547447),(761,16616688732438838669006218255831023626),(763,128655344099497),(765,15975308242236356247578),(767,67707741942596296788885536),(773,3547457),(774,14647165200672710262850),(775,8634058125027579388046),(776,3318087),(777,3318097),(778,14942313105852063088706),(779,14942313108601580388418),(780,15052993570294320398402),(781,30226318708691662164000839),(782,103366958029718377263194191),(783,138552290484302),(784,120409073909910),(786,3023183),(787,15503671479),(788,2810191),(789,3481935),(790,3514703),(791,1508738864276439072),(792,1441184319573041169),(793,127008090284215),(794,3187027),(795,114363101438023),(797,3383639),(798,3505151620221577199638),(799,12654903335411828588576),(801,3514711),(802,3383643),(803,3416411),(805,118211795869846),(806,3514715),(808,125359158403281),(809,62871706699349633019265160),(810,37783211903933118354292761),(811,2028404386888390116774549011972106),(816,127558852665510),(817,4612208495364770873406),(819,100617260548239),(822,3800470675931806425105),(824,123709487792271),(825,4612167947571941343249),(826,1661896989761962044),(827,1013430326440575130),(828,3481963),(831,11806195462790361382941),(835,28714165183879958476595226),(836,3416427),(837,1441204111319179281),(839,28714165179372510558494742),(840,3800470677032324710438),(841,3449203),(844,123709487784078),(847,14429716622),(848,16617155289764583561958767352223170594),(851,1441185968840507417),(852,128655545450667),(854,129208120205519),(855,21542715454),(860,13893034144),(861,3383667),(862,25569247294),(863,28186492990),(864,11806479191216354689056),(865,4612082369283483959328),(866,4612167955269932269616),(911,15503851727),(939,13960339616),(997,13429788191944845393964),(998,11678122033),(999,1504255607157899334),(1000,196819561537571),(1001,1441220604195110944),(1002,113813011112078),(1003,119861197529238),(1004,3383655),(1005,126458870440032),(1006,423372453860212768),(1007,12282183822),(1009,2028404386283927242998230869622794),(1010,3449209),(1011,3088705),(1012,3088753),(1013,1441204111319236625),(1014,1058469069210779711),(1015,3383599),(1016,12215238719),(1017,1657384043480358991),(1018,31133418946809350097993753),(1019,206715971493976),(1020,27716730942),(1021,828762946816860199),(1022,563008784206331978),(1023,3468267142023601340442),(1024,522469239727571000),(1025,3579091739248066805792),(1026,3579091737048506679328),(1027,522474188201197638),(1028,3383611),(1030,3481959),(1031,1914086473058533414),(1032,522474187932762174),(1033,226507180802104),(1034,1058466873409683663),(1035,1013428126947156118),(1036,118761685909711),(1037,1666395640982986834),(1038,8412692695292820635790),(1039,184175177629744),(1040,24763940926),(1041,1058448728514674830),(1042,2515288693821595256373964144181282),(1043,91277699689437103546294314),(1044,101167352111254),(1045,1441185969377501216),(1046,28723363902),(1047,1666395639304904759),(1048,127008090284182),(1049,12483739711),(1050,123159933796447),(1051,1049439330438029478),(1052,91277847263391892245962766),(1053,12483674175),(1054,3468267141473107181597),(1055,1657373596508954672),(1056,124522938512039454246830112),(1057,127558852591791),(1058,1008894837418754077),(1059,123705125642382),(1060,118209782169742),(1061,15975159617400802197542),(1062,170427993702438),(1063,1711436585125765173),(1064,118211527385238),(1065,4612167960218271416368),(1066,2629947),(1067,18740564029514220541575182),(1068,1026944424662892697),(1069,1044962122311065775),(1070,127008761258150),(1071,12282232974),(1072,720660613042978870),(1073,113811198836890),(1074,3121523),(1075,1441184870067208224),(1076,3514721),(1077,2892097),(1079,2744623),(1080,1058466873409659034),(1081,123709353738286),(1082,29922832695026113986052106),(1083,3416379),(1086,1135026967227105375),(1087,2028448957264014187371642338213922),(1088,8412728729038447321295),(1089,70730683825120790760251596),(1090,119861129502799),(1091,3481903),(1092,123159664386127),(1094,1026944424327389391),(1096,125908712865887),(1097,3383607),(1098,4280040975956712030240),(1101,3449175),(1102,101167352135833),(1103,117659958689849),(1104,1040432131183337622),(1105,9335079442422691348680),(1107,2892119),(1108,3416445),(1109,28714165183877209697525786),(1110,18740564079055466381180954),(1111,123157516910649),(1113,113811266068650),(1114,963869287847886934),(1115,14315123807345938333762),(1116,1135006073687965820),(1117,3579091739247529934880),(1119,120409073827982),(1120,1008923976758190138),(1121,240188780625112005494513598478),(1122,113811198787734),(1124,11584834534455804092442),(1125,3383631),(1126,2892111),(1128,1040432130981970062),(1129,1035947767908458579),(1130,138548934582331),(1131,4612109390880442679325),(1132,1035930179346415677),(1133,1135002774078464046),(1134,196819494158374),(1135,1053965465020031072),(1136,116560246309013),(1137,3481969),(1138,233653200879664),(1139,963865984279191598),(1140,9298167939323382202461),(1141,3383659),(1143,127007553347726),(1144,14905460158896376586274),(1146,199569145921592),(1147,3039553),(1148,1040456873416532166),(1149,86321998798998),(1150,118208037339289),(1151,1053962723422486682),(1152,208915598639164),(1153,1715905546915610656),(1154,37783211921947516931080224),(1155,37783211921947516662448157),(1156,226506375364664),(1157,102816753819802),(1158,3121529),(1159,4612208495364770857016),(1161,981897980679020598),(1162,247607957051759260403119570954),(1163,206714092298296),(1164,3416435),(1165,114363102060686),(1166,203418040418354),(1168,11437260581316170539030),(1170,10738647067),(1172,120960977617083),(1175,13208332681418425950255),(1176,13892845718),(1177,129207784259693),(1178,1058466322848465038),(1179,4612113908224703791159),(1180,123159665295455),(1183,206715098955832),(1184,1058448728581857422),(1185,1666385743700254775),(1187,15975159623998677336106),(1188,8265073678665901080719),(1192,2028463815567242959403672777801746),(1193,206723823108152),(1194,1711436585058926652),(1195,1013423728900710542),(1196,13892903066),(1197,1026944424931451080),(1198,1058469622188753101),(1199,118211594215574),(1200,14430126247),(1201,114363102478511),(1202,114363102478503),(1203,123709085106318),(1204,118761685573782),(1205,120410617782426),(1206,1026944424662982860),(1207,118211594543254),(1208,101716906582168),(1209,123709890445462),(1210,1693422185206972441),(1211,123709890445454),(1212,7969961829225159319755),(1213,14832845011),(1214,113813011087535),(1215,125908712800351),(1216,981897978665754648),(1217,119861130412127),(1218,963883579619401744),(1219,963883581632667694),(1220,1035947775424774239),(1221,981902378188660782),(1222,981902376712265752),(1227,563001636373905464),(1228,3468402267056396288026),(1230,8634067138824709456076),(1231,11806479191216153165853),(1232,120409141239986),(1233,1630371791766306890),(1234,29319698144468883111936022),(1235,68916704768358342830153928),(1237,27918057534),(1238,29319845736440270149648410),(1239,1139539913509298381),(1240,84122707042446),(1242,127558852665527),(1243,113812004118673),(1245,29319698112943136233275424),(1246,106389051217824415813804064),(1247,6420115509329015726126),(1248,12282306713),(1250,4612208495364099768382),(1251,123706736082990),(1252,1855551773738893372),(1253,1445724207111176252),(1254,10335993889),(1255,4280131071041889566800),(1256,3468267139824309649430),(1257,3468379733113528795161),(1258,14497276114),(1259,13960339658),(1260,1612398074985767010),(1261,31133308252838509085843518),(1263,118211594469465),(1264,1657384043010449456),(1265,12349530290),(1266,12802477288001504935968),(1269,196819494387782),(1270,13892796566),(1271,824256049930616982),(1272,127008761258167),(1273,109413689344166),(1274,15571149026),(1275,15503999081),(1276,127008761307302),(1277,127006881923177),(1279,8670996659067816632520),(1280,14631510227),(1281,1044962122311327951),(1282,10738647185),(1283,14429716625),(1286,118761685827751),(1287,837770698043064486),(1288,113813010702478),(1289,120408201453631),(1292,1040450275608510671),(1295,963865983876489262),(1296,123617277192007761833295906),(1298,9298217483321558556876),(1299,259997634494815537700442308642),(1300,233653469315120),(1301,423372453591777312),(1302,4612109390881181007904),(1303,3837283089390663761952),(1306,1715904447135481888),(1307,3837283089390395326496),(1308,990912328639324365),(1309,127008023134391),(1310,12282232986),(1315,1950092727538876448),(1316,118211594076303),(1318,810743601982406702),(1319,13892845722),(1320,3579091739248066945086),(1321,118761685926041),(1322,203424885522482),(1323,11806353090426855424025),(1324,1693555777816100905),(1325,13872991983806297342008),(1326,1855517135095595040),(1328,12765570287955625025610),(1330,972895730301067417),(1333,1630361895557636173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2520105,get4 s2520105 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2520105 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c06380591089 0x404885a50b6e 0x160435340c78b1a 0xbc23c80eb01ee) (w 0x1524202821081fb 0x1f9428385150afe 0x3f4300860511d6 0xc3c19287b50302)) (q (w 0x42423a805d0dea 0xa1c14487110f6e 0x70441a893901d6 0xa04030802f0f2e) (w 0x3f610f844480bb 0x5e40bf808b0be5 0x16040dd822b044e 0x84409c86608423))) (q (q (w 0x15a43d984eb09ee 0x70449c8581065a 0x1e5c39487af0ef6 0x180444987ef00c2) (w 0x11e443386050fca 0x3ac122805d01ee 0xf5c4904211805e 0x1e5c2c082450422)) (q (w 0x219c300889300c2 0x3dc01784790eaa 0x3d2108c05d01d6 0x9405c8073018e) (w 0x6f4135826f007a 0x20d421088890b02 0x1ca43bd81c100c2 0x180440487ef0422)))) (q (q (q (w 0x3dc017847910ce 0x1ed2039c05d01d6 0x1cc0bb818101d2 0x3dc433860711c6) (w 0x704030893901d6 0x17602e802f08f2 0x15d2039c09b0471 0x256403940c7921a)) (q (w 0x17446080cf1272 0x27b2074c061106a 0x33c49c8211845e 0x65a10fc061106a) (w 0x6ac1ee803d0606 0x9ec13f828102ee 0xd42c080e9043e 0x1ec40e080eb01ee))) (q (q (w 0x2304067802f08f2 0x3a6030883500ba 0x6ae03080531271 0x80c06786a904fd) (w 0x1ec418180e9006a 0x230406781ab005e 0xd6030883500ba 0x7b404785ab0de9)) (q (w 0x3d4042803504f6 0x33c07487550356 0xbc23c805d1182 0x18441a80eb01ee) (w 0xd60a087b2805f 0x9aa02ec2990d85 0x18615381ef0516 0x3a62c08089078d))))) (q (q (q (q (w 0x44436b898d03a6 0x122401780f70226 0x3a608180e881d7 0x2234029800906d5) (w 0xbc05b80b300fe 0x23c4984009811e 0x6ae01e80f280ff 0x260c074807f0de5)) (q (w 0x260a074c0eb0912 0x1341c881151236 0x260c01780e90dae 0x3a60ea80eb0912) (w 0x1bca075c2f31305 0xa64202870f0012 0x1eb412282b50ad2 0x182c3f285850956))) (q (q (w 0x13ac29c868d0d0a 0x22442c080eb09ce 0xe4436b81d706de 0x26244c1802f0912) (w 0x1c7c07481390282 0x3a40a089891306 0x3a620286c28013 0x3ae12182990b02)) (q (w 0x1eb20e0c585005d 0x1c3c4c681c101d6 0x2407b810d0222 0xba004c489005e) (w 0x5407980eb92ae 0x1d4c03980530022 0x2624489830012 0x260a101c54b0f59)))) (q (q (q (w 0x1fc12e421f8d72 0x87e10f80091306 0xbc2a5858510f9 0x18143f284050ace) (w 0x1b5c4c681d30576 0x87c07b81130222 0xbc2c08009047a 0x24fc4c440098912)) (q (w 0x25f430787e500d2 0x101415d80130c0a 0x16044c6810304a2 0x2420c898b01e6) (w 0xe4436b81df110a 0x23c4c1802f0912 0x2214244841901e6 0x1064079891b0012))) (q (q (w 0x260c00488850912 0x1eb414c80e88013 0x122401785810b0a 0x3a613b823a80d3) (w 0x944034421f839a 0x1224086870f01ee 0xbc0048111131a 0x94420283068013)) (q (w 0xcc48a40698b02 0x1dc06d40318062 0x12dc2a140338176 0x143c19f8512845f) (w 0xa9e16e835a8517 0x1d52174c37b0a71 0xa643884035806a 0xc8c33b43038f6e)))))) (q (q (q (q (q (w 0xcfe06480ee860f 0x17121cec37706b1 0xf1e14483c5928e 0x160422789e50865) (w 0x10663b6813687af 0x23c238c05101e5 0x1216434869688f3 0x71a24dc3ff1359)) (q (w 0x25ea2a4c1c9001a 0x28d44aa45a9886e 0x16ae14c80ff08aa 0x8ea063c0c70ac9) (w 0xf5a2dbc151012a 0x3ca1ebc31306f2 0x178e52985db815a 0x9e22f9c2f3002d))) (q (q (w 0x5a40e3421d843a 0x43c50245f582da 0x198616b84e88bf3 0x94a24dc3a30935) (w 0x143a337c1cd031e 0x14407a46778a4a 0x19743f28a5a8d2b 0x160441888e70942)) (q (w 0x239c16e88c28d4f 0x1d141fa85810e76 0xf4006800f0d4e 0x1b2c39f83790d4f) (w 0x3dc0878111015a 0x14c39c823d01de 0x2b607a8695054a 0x2b2354c2a30035)))) (q (q (q (w 0x85c10e40ad811e 0x1b0e1cd89ac843b 0x7160b681690389 0x1f86226844f0e35) (w 0x1aa4405c1510399 0x211608880f2906b 0x271a41ac0511069 0x20c05883f90af6)) (q (w 0x2c6381823d10e6 0x1cec1fc86c31491 0x113c1bc849b0d4e 0x1b2c07f80b10e7e) (w 0x14c00180450e72 0x95405c823d01ce 0x284c39e86a90122 0x2b441d80c90e06))) (q (q (w 0x127a2bdc835054a 0x191432c85f9137e 0x178a353c5810862 0x1cf41cd8a1f0122) (w 0xa9405686a91426 0x239c23087388bc7 0x178c4d686a707f2 0x211439f844f0202)) (q (w 0x1cf406487030af6 0xa9441a8a131076 0x1aa404880ad0172 0x1a9e028880a8af7) (w 0x1e9c22781010935 0x4dc42287150f62 0xa94526809100a2 0x22d420c80cf0192))))) (q (q (q (q (w 0x26b220cc0b90542 0x1cfc227810111ce 0x24405c88450bc6 0x32438180cf0e7a) (w 0x15ec20c818d054a 0x2b4354825504ae 0xf5c058873e8937 0x11439c86cb01fe)) (q (w 0x126c07380530006 0x63439e87030e8e 0xa9406780c90322 0x15ec20c80910172) (w 0x2b4354825504ae 0x95e0a885d48163 0x24405883d79076 0x176c50640b18d52))) (q (q (w 0x9dc11d8015001a 0x8142db44198122 0x2c420c883b04aa 0x2b605686a90af6) (w 0x1dca058c40d0dc5 0x85c11d44198b0a 0xf5e04f83d68937 0x20ca2bdc31306ad)) (q (w 0x542d843d787ae 0x87a2edc9610b6f 0x27434a45e382a2 0x202e0a8823a8d87) (w 0x9dc07280ad04ba 0x1a7a12ec3d70d86 0x97612e883580a2 0x1440e2821d04b1)))) (q (q (q (w 0x1a9c05683d704ba 0xa94526425984ba 0x5a410e826084bb 0xa7a0b4c0ad07ae) (w 0x85c08682610256 0x8763f880ad0476 0x1284242c4850a89 0x1ce439f854b06f2)) (q (w 0xfe415286cb0e92 0xa74029800f07ea 0x16041cd821d023a 0x11407780f703da) (w 0x27c11d827501ea 0x9643f883d7015a 0xf5c13a80f51492 0x9643f8809f0476))) (q (q (w 0x3c2d88a48843b 0x874073827c8b63 0x16c2353c3d702d2 0x27c35380ef019e) (w 0x1a9e1eb82590fe2 0x33c1d882a510e5 0x219c25783f090cf 0xf5c35380f31092)) (q (w 0x1a9e12c87f1013e 0xdcc2d3804106b5 0x10cc18a83a10b1e 0x127432c88cb0c8a) (w 0x1cfc054844f0752 0x1c7439e87390e06 0xa942c087410e6e 0xfdc4b783f905ae))))))) (q (q (q (q (q (q (w 0x144c3a3437387e2 0x19243498547096e 0x1c0c39f844f0862 0x12ec15287450e7a) (w 0xf0432589a70c66 0xec416582d3059e 0x47402c83730736 0x3dc05c80cf0192)) (q (w 0xf5c2c080f31092 0x2b40b4823b03da 0x1a9c12c87f1013e 0xe86067827c86e7) (w 0x5a410e83730b62 0x9643f8809f07ae 0x9dc4b0823a82d3 0x27c1fb800f1092))) (q (q (w 0xea6056826086e7 0x12121fbc6bb0a89 0x1fb43a4849d0a96 0x38c2238475054a) (w 0x43420f82c90072 0x65c1fc80f70b02 0x474183896c8073 0x4ac09781970072)) (q (w 0x7b410b80810752 0xf0411d821d0762 0x11400783f5001a 0xe6c04f80ef01ea) (w 0x9643f8816906e6 0x8ea01cc0ad07ae 0xe406782770b6e 0x1fc404f816906e6)))) (q (q (q (w 0x1eb201cc25907ae 0x38e3f0870f08ba 0x124a0b4c54b0dc1 0xe8c054421d8c7e) (w 0x9660c982a88153 0x1c12154c2a305d9 0x4407943738546 0x38e07188e88753)) (q (w 0xd541e0c1550395 0xe4c1ca82d4883f 0x2ae00580aa8727 0x57c10783350d41) (w 0x15d42b985330346 0x13b429a41a38a6a 0xd5a242c1d5072b 0x10fa2a2c3df0c52))) (q (q (w 0xf2426b45b7819a 0x18a60c085048793 0xda22f3c5e70b21 0x13c1b4463f864a) (w 0x90c515464b8722 0x203c2c146a1820a 0x239c39f46a7896e 0x1fb605680b28fc3)) (q (w 0x1ba2407c4050dd5 0x101437a4867880a 0x1034378486d87fe 0xb3c1cb48738f2e) (w 0x21b443948798596 0x2196432857490e7 0x21ee0b7816b0395 0x234a43ec2dd1349))))) (q (q (q (q (w 0x22161f083e305ba 0x22444c2a30ea1 0x12242494009879a 0x17e604785f88927) (w 0x1872445c0a11015 0x42c08a461d8916 0x4960928874822b 0xf2a43ac48b13b5)) (q (w 0x130c01143cb898a 0x79626281e48047 0x28b21eec2a507b9 0xa841e3488f8542) (w 0x16ce08f85b2878f 0x1a822a2c48d0a89 0xa9419646a18546 0x148e2448522865b))) (q (q (w 0x16fa1cec4870739 0x121c52845bf890e 0x58e24481629123 0x16aa307c0570c1d) (w 0x122408c45ab83be 0x225e21c832a8233 0x21fa44cc3250c95 0x12dc26c48a5834e)) (q (w 0x146c28c887e9163 0x1b241bc870a90ff 0x1e4c16e87c6917b 0x138c42e84fc9183) (w 0x21761bb887c89fb 0x3ba43ec4ed0f8d 0x65428748c38122 0x233e0a88072918f)))) (q (q (q (w 0x234e36c837b0f11 0x211a473c2050461 0xa2c29548478096 0x13b43e2452b8a1e) (w 0x54404d823091d3 0x23ce04d85d491db 0x24363d184930f2d 0x1422488c54b0f41)) (q (w 0xe411a49158626 0x248e0c98548923f 0x1502493c0990469 0x102430d492b8746) (w 0x24e62a587c2925b 0x80409b493b826e 0x25160cf8186927b 0x1d422e0c5c10bf9))) (q (q (w 0x13b42b245fd90ce 0x1dc03d803090cf 0x1102018c0dd01b6 0x11c0e64077819a) (w 0x3760ab8232808f 0x8e24a3c93d13c5 0x24f411a494b8026 0x18624a6c011029a)) (q (w 0x3c273494f88da 0x256602a81cc92af 0x8e2130c20104c1 0x143a4bdc00d0016) (w 0x11124c4c52b0366 0x53c49e4445861e 0x24024c5c2350472 0x100c2b146bd8d7a)))))) (q (q (q (q (q (w 0x14ca4c7c3cb0046 0x1f6447189eb069e 0x13b42ba86ab0d66 0x27c2ce434f8a96) (w 0x7e443285429323 0x4c4c548658512 0x53c27184e902e6 0xf0c50c898c9327)) (q (w 0x1be444688810ca2 0xe82328c71f005e 0x15e437581770502 0x17944548839037a) (w 0x75c29a868d0d06 0x1b1c2c084ed0a2e 0xf402b804d0dce 0x25dc37e86ff0df6))) (q (q (w 0x19442238439064a 0x10e64eb802f08d2 0x10e425188191319 0x160429d4439805e) (w 0xa640ef8a2e88d3 0x10e229dc58101fe 0xba21cc02f094a 0xfb44b944a5894a)) (q (w 0x1bc44c08437005e 0x11cc21c86ef091a 0x1be44c0846712da 0x1bbc24686f1005e) (w 0x1bc44b689d50872 0x1bbc4c0848d08ce 0xfb637c802f0872 0x4da21cc6f9026d)))) (q (q (q (w 0x1e3409b46518f7e 0x1e2418987a292e7 0x11f6150847c931b 0x4da4cac7b1026d) (w 0xc3c283499b8f76 0x212e42585c4934f 0x6fc0dd80270cad 0x1ffe15087fe8caf)) (q (w 0x8e233bc1910ced 0xac0c449a9929a 0x626150826b04da 0x20ba486c6431219) (w 0xc4c3e2482f8746 0x26ce1ad835905ba 0x20e43ae81410f89 0xc2c3e449b9837e))) (q (q (w 0x270e4e5830a937f 0x28aa4e3c5170c51 0x4c44b849cb848a 0x4ac09c84fc8263) (w 0x25c60bb81950376 0x1454280850d0f3d 0x3ca280c30f096a 0x1d924edc09100ae)) (q (w 0x2b446749dd9246 0x279e1288a5693cb 0x28824f4c54b0ae9 0x10a430249fd8526) (w 0xbec1e54429856a 0x15dc2ba8539077a 0x180c30388a911c6 0x282e07b84789413))))) (q (q (q (q (w 0x1bc45048a138572 0x93c128855f0496 0x285639287770852 0x1f9e2b487e70569) (w 0x18143f2854b0fed 0x9443788a13142f 0x1f9e2768a150fce 0x26260c989890a91)) (q (w 0x284e2b582890eca 0x1f9e3cf84b50fce 0x3dc37889db0f09 0xae44f38377113e) (w 0x238c3058539056a 0x13b44edc5830b8a 0x1e842c28797005e 0x11245304a158fce))) (q (q (w 0xc9433d87950c1a 0x69c3c2850d0f96 0xdf41bb85150a02 0x193429c85350702) (w 0x1ddc2c1882d11c6 0xbc3cf84b50f32 0x14063d085850f2e 0x14e429a837d1149)) (q (w 0x41450586f08a1b 0x1f9c2808a148c1b 0x92c504467b89da 0x4f450b854b0852) (w 0x1e8428781770376 0xbc24285850a2a 0x181c3f787f911c6 0x12d439287770c02)))) (q (q (q (w 0x19ec39d84ed0f3e 0x2444bd88448853 0x23923f3c56b0b0e 0xbc3cb85830932) (w 0x12663f387a10b0a 0x227c12887e70de1 0x1f9e21482b5047a 0x41c452c5f90da9)) (q (w 0x1f9c3d085850f2e 0xad415c82510de2 0x25411c44298852 0x6ec37881390fcf) (w 0x5dc11e889f04a2 0x14542b7850f0aca 0x1fbc3f288e3090a 0x13b430086050c0e))) (q (q (w 0x282606483d091cb 0xa243b282bb01ee 0x239647282990e1a 0x64405b828b10b1) (w 0x25411c89a9000e 0x227c12886f1022e 0x1d9438688e5047a 0x15ac14482990b0e)) (q (w 0x12d43cd84290a02 0x19ec39d84ed0f3e 0xa2e23b8238800f 0x27044a344298122) (w 0x1e6c287819108ef 0x161c05588468cf7 0x183452348e58ad6 0x161401787970b8a)))))))) (q (q (q (q (q (q (q (w 0x233a472c8e50f42 0x239444f8947847a 0x75439d81df0daa 0x127a472c007039e) (w 0x102c30c837d034a 0x84c2cb4a0b880e 0x1f942b485651416 0x20b435f88e310d2)) (q (w 0x161401787970b06 0xac41568a130f42 0x1c943cc877711ca 0x764276879f096a) (w 0x1c0ea873b03ba 0x101c2058614800f 0x2624152873a91cb 0x233a505c2a10eca))) (q (q (w 0x15f413c893d02da 0x64c491850f0366 0x282c44482a50e76 0x1e7c00382a10eca) (w 0x2182003c4b50f36 0xfe4259457d8172 0x5dc4d34861888e 0x269e02781c906d2)) (q (w 0x101c3fb83bf1005 0xaec107824f0a1a 0x1e643bb860d13b6 0x1f942e2860b0e4a) (w 0x13b429c83810d7e 0x23921dfc58311c6 0x238c29988050a32 0x282438648e58b06)))) (q (q (q (w 0xaec4edc0f70202 0x285618587651417 0x1a50bc9db056d 0x9c0c54007896e) (w 0x41c45286f09437 0x186250ec105114b 0x269a22bc45908ae 0x14aa50fc78506de)) (q (w 0x624135819b02ee 0x288e04a86f09443 0x8f444f82510b3a 0x28ae003879d0616) (w 0x54c516c09b0475 0x1c3ce81f90ea2 0x18044048a2103da 0x15ac25a81b51456))) (q (q (w 0x12e433585d90f3e 0x28ae3b28289000e 0x18524b8c9710a1d 0x14dc2a984f5066a) (w 0x14542ba85790a6a 0x1fbc45488e312e2 0x25c630086030c0e 0x165c0cd81950a55)) (q (w 0x25c418585290496 0x1d941448a2b0e76 0x12d439287990eee 0x19a43cf856b0f3a) (w 0x65600384b90cd6 0x13ac4c9889f0ac9 0x6ec09c84e309fa 0x1e6c28781770322))))) (q (q (q (q (w 0x1fbc003879d096a 0x25c630287e50c02 0x14540e889fd0ae9 0x19ac392879912e2) (w 0x262439d80070972 0x12d43cf856b032a 0x181c47186031152 0x28ae2b5891092e3)) (q (w 0x2544c5497192e2 0x92c37885970336 0x8f4127889f04a2 0x1e74392879b0f32) (w 0x66e00384b90cd6 0x286e0dd8a1b037d 0x177c3f28a2b0ac9 0x13dc27e81391436))) (q (q (w 0xa4c14b859702b2 0x1cec4b8819b056a 0x1e640ca82631312 0x15ac3ce84b50e4a) (w 0x12e433585d90f3e 0x102c4de4195800e 0x98e01787f88337 0x1bc42efc1570fcd)) (q (w 0x165c120824d0ea2 0x8f415c8293052e 0x276c3928799142a 0x26240ea873a8fcf) (w 0x7b441b875092e3 0x52c510806109c6 0x63c35288b50b3e 0x14bc287856502ee)))) (q (q (q (w 0x15ac3ce84b50a2a 0x12e433585d90f3e 0x52e103873b000e 0x216c51081ef0ea1) (w 0x31c35b84eb0b3e 0x152c125814b109e 0x12d4392879908da 0x17643cf856b0f3a)) (q (w 0x12e433581950512 0x6540ea873b000e 0x52c4b887648297 0x6543cf856b096a) (w 0x63e28b89e88297 0x6560a586031152 0x12d428b89f70a69 0x20de0aa89f8840f))) (q (q (w 0xcc41de84f50c31 0x152c28385670aca 0x1cec2a481770ada 0x73c15681d508da) (w 0x6541498517040e 0x23ac45487e511c6 0x180430186050c0e 0x1e7439287990eee)) (q (w 0x52a0cac14b000e 0x17ac39d428d851a 0x13ac271885b0272 0x1acc2f288e30a6a) (w 0xc2c44f828d0d6e 0x654003879d096a 0x71a146c14b0a2e 0x11f20e3c4fd0bee)))))) (q (q (q (q (q (w 0x4e40a98751113e 0x63c35b85f1038e 0xa340e781d50e76 0x13fc003879d096a) (w 0xa363b282890296 0x17ae275815709c5 0x15d435988e30a6a 0x12d415a889f1222)) (q (w 0x6542b580070f3a 0x264a2fbc14b0a2e 0x25c60a984fd0256 0x4e41158085108d) (w 0x227c06384eb09c6 0x1adc2f889710ea2 0x63c39d86d50a96 0x145c2fb81d503be))) (q (q (w 0x1e7425a879b0b0e 0x52c146856b000e 0x1676055859c8bef 0x264e2df8a1f093d) (w 0x12d415789f70ac9 0x81c34287e51456 0x1c3ce814b0bee 0x1bc408b84288297)) (q (w 0xaec11e889f04a2 0x1c342b585870296 0x45e2fb81950532 0x9c20a3c1470375) (w 0x554271414b8096 0x1cec0a586d4832b 0x15ac2c381d503be 0x45c14682990e1a)))) (q (q (q (w 0x5cc2ce41178bee 0x216c0a984fd02de 0x1c3ce84b50297 0x624093814482df) (w 0x202444981f908fa 0x5bc44f8751036a 0x12e433585d90b9e 0x227c15d8601000e)) (q (w 0x16143cb860d02de 0x11f2093c1170f42 0x56427e81898272 0x49c14282830b2e) (w 0x1e6415d86011126 0x18343ce84b50e4a 0x227c3a885850f2e 0x19ac08b87a102de))) (q (q (w 0x2132093c0070972 0xadc3008893028a 0x774236828303de 0x12e433585cf024e) (w 0x6d400387250f32 0x1d442c287970c1a 0x45c3d0816f113e 0x73c0c481c6824f)) (q (w 0x13fc35f89cb0bde 0x5bc3a8889f024e 0x1c3ce84b50c1a 0x1e842c28797005e) (w 0x98a093c765022e 0x5be3d081598b0a 0x279c4524189822e 0x1e5c0c486010572))))) (q (q (q (q (w 0x49c39d81d50b0a 0x14020e3c1170f42 0xa14141859709ee 0x1e6425c866b038e) (w 0x7543b280070e4a 0x71e08b81270e76 0x14e41bb82f30f09 0x4e427484e309d6)) (q (w 0x171434085e50376 0x7540e381810ff2 0x12d43b281270e76 0x1e5c01780070f3a) (w 0x49e08b87a10b0a 0xed44d789f105a9 0xddc44f86150f0a 0x2104505837d0702))) (q (q (w 0x1e643bb81890c02 0xbc3ce84b50f36 0x16143cb812713b6 0x19a43cf81170f42) (w 0x1cea0e3c0070972 0x71c0e781d51246 0x158a0e3c1270f3e 0x7be28684070a9a)) (q (w 0x227c125824f0bd6 0x210450582b90702 0x62430086810d36 0x12d439287990eee) (w 0x276c01780070f3a 0x1e842c28797024e 0x17240a24207822e 0x14f42c8884d04c7)))) (q (q (q (w 0x7540ec85650426 0x82c426428d83ba 0x201409c8331080e 0x14c427189930a0e) (w 0xa3427584f50a5e 0x17142c185f10cf2 0xbc39287990eee 0x7740ec81c713b6)) (q (w 0x5dc34d86590ea2 0x6243008a170a92 0x1c3ce8971113e 0x77c36a879b096a) (w 0x49c0e785850f2e 0x1e8410381d50e76 0xa0c0534117822e 0x75415c882b050a))) (q (q (w 0x138c43d84fc814f 0x6264a584e8824f 0x71e27184fd02e6 0x222415289710e75) (w 0x1c3ce84b50f36 0x1e08b82a10eca 0x28b208bc02d030d 0x9ac26c81ed0272)) (q (w 0x5dc00388090fb2 0x24443fb42078a1e 0x8f412886f10932 0x180434d87d3056a) (w 0x52c3ce84ed040e 0x15ac4c487651426 0x14d448886748417 0x13b4509820b0a2a))))))) (q (q (q (q (q (q (w 0x82e2b5814b0f3a 0x111c146c43d0f29 0x15b41cd842b061e 0x1aec454881b1346) (w 0x1a04341866311d6 0x1e7c28b85351222 0x13b4003856b0416 0x1e5a105c14b0f3a)) (q (w 0x1e842c2802f077e 0x82e0a5879d0416 0xf2c287817700c1 0x13d427b8515077a) (w 0x15942ba85770ace 0x202445487e51222 0xad430086030c0a 0x1ddc4c48a130eca))) (q (q (w 0x1862b587510e4a 0x14d40be8553144d 0x14145358575109e 0x181c47588a911c6) (w 0xc2c4e186010c06 0xc6a0bec5170512 0xcc42a9834d09ea 0x166429a802d084a)) (q (w 0x268c28289550aea 0x23ac3fc88a911c6 0xad430086030c0e 0x32413e431b8a2e) (w 0xefe475850502ee 0x145c4d181170a09 0x13b40ca879c822f 0xefc340853509d6)))) (q (q (q (w 0xc6c14082990e1a 0x1e7c28b817d0eca 0x1c943cc877700c2 0xbc4e54061800e) (w 0x1e842c287970c1a 0x82c3a8889f00c2 0x15a417c81e480c3 0x13b44f5813d0aca)) (q (w 0x18143f281c70f3a 0x1c3928777056a 0x288c11c413d8272 0x4e409e823d04a2) (w 0x145428781770376 0x71a09ec7d90fde 0x238c242879d02ae 0x22720bec73b0c0e))) (q (q (w 0x1bc4488854303da 0x5f415a823d04a2 0x1cec00386bb027a 0x4e4039413d8ad6) (w 0x143c0bb873b0376 0x21dc2be826e82fb 0x5dc3b2817d0bba 0x3dc110850f0cf6)) (q (w 0x6562ae857482fb 0x5f428a81c78a6a 0xad411e82510de2 0x180434086ab0572) (w 0x4341e8413d827a 0x82e386817d8192 0xa24212c2990eca 0x15ac0308587027a))))) (q (q (q (q (w 0x14e417d81e4827b 0x27d427585650ad2 0x6ec0a0813b0f3a 0x1ddc28a850f02ee) (w 0x1f943a8873b0e4a 0x10ae30388e30c0a 0x121429a89f70f39 0x1cec30388e30856)) (q (w 0x126606688708857 0x10ac15a830b0849 0x15bc29a44258fde 0x27d43ce442b8aca) (w 0xad421584eb09da 0x109430086810d36 0x1e7c09e889f0b0e 0xe9209ec56b00c2))) (q (q (w 0x1e741c384e300b6 0xcbc1a684eb09ea 0xae42cc8535090a 0x4a430588e30c26) (w 0x92c12786b70d66 0x1e643bb831b0aea 0x124428b80070e4a 0xa641df870c80b7)) (q (w 0x5ec488805b0502 0x268c4e385050eca 0x1c3f788eb0ff2 0xc6a02dc5170ad6) (w 0x16da0bdc517032a 0x11443ca8195875e 0x111c19a8615076a 0x1d9438689110ae6)))) (q (q (q (w 0xa2414c82970252 0x74427a817b0526 0x1a0435585990a6a 0x1e643bb858700b6) (w 0x18439d80070e4a 0x16e09e85170ad6 0x1124401413d82de 0xc9430c8795080e)) (q (w 0x1ddc3b281af014e 0x29e39d87250f32 0x29c33d852508ed 0x8f412887850de2) (w 0xaec1be838106ee 0xbc3cd8a1d1082 0x29e30085850f2e 0x29c44f8a1d1055))) (q (q (w 0x18439d813d0c02 0x16c3d085850f2e 0x17240a340a78f3e 0xc3c14641478b22) (w 0x140c223839b084e 0x19e448c88030a82 0x26ac2b0855d0a5a 0x1e643bb81ef0b06)) (q (w 0xae401780070e4a 0x2874415824f0496 0x21042c287970702 0x16143cb802f143a) (w 0x4f434d86810c02 0x1cec02d87a1014e 0x142c1b4405b80c2 0xe1436a804f11a2)))))) (q (q (q (q (q (w 0x1264386406186de 0x111c226845d0f2a 0x4f648883ba814f 0xb1a0b7c2990415) (w 0x18e429c878506ea 0x1e541d58023102a 0x147422384230772 0x22a447185750aee)) (q (w 0x1e643bb86030c0e 0x8d20bdc39b0e4a 0xad411e82511446 0x1d40f681f502f6) (w 0x1c48885410a86 0x1e8414487f90d76 0x108c1dc89508417 0xa4c2f381fe851b))) (q (q (w 0x147428f828d1202 0x14e429b8a5909ea 0x1f9430188a900ea 0x7fe30388e30c0a) (w 0xbec125824f0795 0x158c2b28535076e 0x15cc19a828c852f 0x7fc14b84f50a5a)) (q (w 0x181c45487e511c6 0x7fe03a86030c0a 0xba06ec23d01b9 0x37415a416f82de) (w 0x15042a181ed03fe 0x1e643bb84bb1222 0x5bc11080070e4a 0x1fe410587a10eca)))) (q (q (q (w 0x5ec15a40dd8d76 0x1d9403a81f102de 0x244409e85410a86 0x1fe444f87a1000e) (w 0x16c06e87510d76 0x1e1203ac79f02b2 0xc72030c37700c2 0x29c22b878505f2)) (q (w 0x128424f844d08b2 0x188c3cf87990eee 0x37627f84bc814f 0x12ea03ac05b00ea) (w 0x227c12886f10bbe 0xc2c11e805b02b3 0x5ee3d080750c02 0x200c0ffc3b70ba5))) (q (q (w 0xe0430c84570aa2 0x1f9c31580a706fa 0xbc3cb858313b6 0x29e00387990eee) (w 0xa4c0b781ff0045 0x1c943bb82b50ace 0x177c44f4023800e 0x7fe11e82510de2)) (q (w 0x180429b85390046 0x1e8403a869b0d02 0x8e488817b0eca 0xfe425984471389) (w 0x159c0b780f70a5a 0xdbc15a82bb0aca 0x29c488802303fe 0x1d434d86590c02))))) (q (q (q (q (w 0x12ec0bd87650f42 0xee4401402380b6 0x15742b086150ba6 0xa1412781ef0252) (w 0xaec1be8381041e 0x1ddc50e88410572 0x180400387250f32 0xbc03a869b0d02)) (q (w 0x29e01185850f2e 0x1d94505823d02b1 0x8c2c28797014e 0x37403a860100b6) (w 0x14bc409402380b6 0x227c09e88650d76 0x24443d080070ea2 0x1454103869a80b7))) (q (q (w 0x251c3d080c70aca 0x16c0a5879d09da 0x8c0ea873b1222 0x3c203ac7a10512) (w 0x50c26c40a78096 0x1d43cf40dd89da 0x54c05a40758eca 0x75439d81cf0976)) (q (w 0x1d401181df0daa 0x4e417e878480eb 0x1c4f584d905b6 0x1d402d40b589da) (w 0x73c49180230eca 0x1e7c01181d50e76 0xa0c131859080b7 0x182c2f882b708fa)))) (q (q (q (w 0x1d4444f80758b8a 0x1e5c30684d10296 0x16c2c2802f0e76 0x8c0ec81d503ba) (w 0x148209ec7990e4a 0x16fc40284070672 0x13c3c283770fe6 0x136405a81390396)) (q (w 0x160c32c8681101a 0x1c3cc87770ff2 0x77c36a81d9039e 0x1e5c306802f0ad6) (w 0x75439d805b0b0a 0x5663ce84ed0046 0xcc41ce413d827a 0x101c20587850c32))) (q (q (w 0x201445d803d009e 0x54c030846d0396 0x1d415b87510506 0x73c39287990eee) (w 0x77c36a81dd03b2 0x8c0ea873b0c1a 0x18ac2e2860b09a2 0x167444f404f8b06)) (q (w 0x1cec0e7804f047a 0xb7a027c02303aa 0x13c0ac406186ee 0x1e5c017879f027a) (w 0x73c4ee805b0b0a 0x1e7c01181d50e76 0x23ac1c889a6809f 0x15d41a786ab0f0a))))))))) (q (q (q (q (q (q (q (q (w 0xa242c389110cc6 0x73c003856b0a2e 0x77c36a81d50e76 0x16e02784ed0046) (w 0x1734308806111c9 0x20344f580b501ba 0xbc3cb85830c1a 0x1ddc02d87a10b0a)) (q (w 0x7740e780070f32 0x88402781df0daa 0x1cec0a5879d09da 0x45a02dc02303aa) (w 0x31c355824b11d6 0x45a030c5170aea 0x18414982ad11ea 0x1c943cc856b1222))) (q (q (w 0x7740ea81d9000e 0x160c40680dc80c3 0x1e6412585910b92 0x7740ec80070e4a) (w 0x1e842c2802f0442 0x1e74276805b00c2 0x13c0ea873b0296 0x153c2de40758046)) (q (w 0x1f9406e85650b96 0x1e642c186bf101a 0x7540ec80070e4a 0xbc276802303ba) (w 0x18403a87a10b0a 0x52c3ce84ed00b6 0x8c0ea873b0442 0xdf4472405b809e)))) (q (q (q (w 0x153423681290c32 0x1cec0e7841e80c3 0x1a6a03ac02303aa 0x7242b281770b16) (w 0x15ac28b804b1222 0x75439d81cf000e 0x13c01181df0daa 0x1e74276805b113e)) (q (w 0x153c030400780ea 0x20343f280b50aca 0x1e643bb85830d7e 0x7740ec81cf0e4a) (w 0x227c02781df0daa 0x1d43ce84ed00b6 0x16143cb860d005e 0x75439d80070f42))) (q (q (w 0x13c27f84bd0046 0x8e33c8504800f 0x2272027c1510395 0x26c405405b815a) (w 0x1c152873b1112 0x1d602887de80c3 0x184152873b04ee 0x1c15087651112)) (q (w 0x3762fa88ce816b 0x233c08bc0ad0261 0x18405a80dd127a 0x1e6c44482a50e76) (w 0x1e00382a10eca 0xba2030c0bf0b89 0xdf44a740b583be 0x3762e48590817f))))) (q (q (q (q (w 0x1ffa09ec2a11191 0x754447415983f2 0x5fc09d81f682df 0x6041e2417b82f2) (w 0x180415a41ef8542 0x7fe25b854683ef 0xd9a103c139046d 0x6ac41c420b861e)) (q (w 0x14220d5c5e50542 0x83e25b89ab0d12 0x1c6a11bc2a10ff1 0x91438242638a96) (w 0xa5e02a81ca851b 0xa6a163c1db0575 0xa64385429b8b82 0x11e0c9804685bf))) (q (q (w 0xbe61c283770da5 0xbee0c681e10391 0xbf612282510dd1 0x4a218dc2a50dcd) (w 0x5240e5431d849a 0x7543ee414983c6 0xcc6410853883c7 0xf7219cc1410bc1)) (q (w 0x1b3201fc1d3007e 0xadc0e9834d848a 0x7544f042b98572 0xd9e152873e869f) (w 0xdf61e682a50fc1 0xe1e370844d0dad 0xaec09c823d0471 0x20c059439d837e)))) (q (q (q (w 0x1240ab85f28107 0x143a059c01f012a 0x27f422b41918322 0xeae0ea89ca874b) (w 0x3162c785b50189 0xed608081070d91 0xede12283ff0ad1 0xbb21dcc5170f21)) (q (w 0xa9442b42ed848a 0xefe080870a8777 0xf160fc83a30a8d 0x1a4220fc1011079) (w 0x110a211c2dd096e 0x6a409b4425888e 0x10ae0a088b0884f 0x18a2221c8670edd))) (q (q (w 0x10343774457896e 0x11de1bb880488b3 0x4da24cc7a7026d 0x103437f44d98db6) (w 0x103620686ea8a03 0x127424f837708b1 0x142e4af82388a0b 0xbbc2d688f907e9)) (q (w 0x13f600884fc8a1b 0x1752286c4d10a19 0x145c22b4521802a 0x115e36f86e10d9e) (w 0xfd2292c4cb09c1 0x1fe448442ef85de 0xba229ec4ed0a63 0x6ba0ebc1d71042)))))) (q (q (q (q (q (w 0x13b419841af864a 0x1b7c28b83948663 0x63c3e245418dc2 0x1c5409b418f8f8e) (w 0x15360ab80728a93 0x225a2b7c09b1409 0x27c48f433d867a 0x9b6150826c8afb)) (q (w 0x9aa137c2a104dd 0xa8441c426b8542 0xa9e24682a68b17 0x66a2bdc48b0af5) (w 0xa9412f419b890e 0x61e090818684bf 0x5ea243c1211289 0xaac19c41238246))) (q (q (w 0xce615583aa82f7 0x26e2139c2a104e5 0x12244d943ab8542 0x167615189ca8913) (w 0x872030c2a100c1 0xa8441e421d8906 0xc607c80308907 0x20aa07cc2a11241)) (q (w 0xb3c0f445b5854a 0x7a647f83af0786 0xb3e04f80cf0bb5 0x1ed2145c09f0515) (w 0x203c3b243c38a2e 0x1d9c22a87068b83 0x14c44cb887c8b93 0x173e16e87a88b9b)))) (q (q (q (w 0x1da22ecc54b10f9 0x1bea2eec76507fe 0x63a2efc79d080a 0x1e820c7c7c7051e) (w 0x233a147c7b707fe 0x13b44cd45e18072 0x1c5a2f3c93b0aca 0xe1a0c7c76f031e)) (q (w 0x70c1b44387870a 0x68e1e581a28387 0xe2c286816b09f9 0x17942c5416b9406) (w 0x13f622a87868717 0x2652286c3950f51 0x8522f5c8b507fe 0xe4145407b80f6))) (q (q (w 0x17d60c681368be7 0x6ea196c2510659 0x41437545f783aa 0x184602589b08c1b) (w 0x230a309c7d913b1 0x1abc12f46238212 0xe8c0ff4629854a 0xb1e12782c683ff)) (q (w 0x18e608381050d8d 0x22b2103c23d040d 0x44c2b746758b02 0x3ca341c02f0cf7) (w 0x1a460688685821a 0xc3407a46af805e 0x7b433388448d9b 0x3fc03486750dde))))) (q (q (q (q (w 0x1c2c3b1878f050e 0xbc003848d03be 0x199e34189850136 0x1c2c3b180ff1155) (w 0x8f40f68007091a 0x199c0ab854d0476 0x261404d80b90196 0x199e04d86cd0d06)) (q (w 0x6f40bb829f0741 0x97c0e986010fde 0x8f44858131130e 0x43401e897b00a2) (w 0x3bc07a80f70222 0xbc2c08667019e 0x97e34189850136 0x93c2b483d509b5))) (q (q (w 0x164c2d9812909e6 0x1f94137817f02f2 0x7d40fe88090fb2 0x18c433a86010c0a) (w 0x7f607f828703a6 0x9be318885504dd 0xa7e3e280690df9 0x3aa279c0690dd5)) (q (w 0x33c49885d5002a 0x26c12f805301ea 0x16ce03486fe84bf 0x1bdc36381fd0dc5) (w 0x13cc03486ed0dca 0x23640c0826e83fb 0x7f43b786dd0e2e 0x1d1403486e683fb)))) (q (q (q (w 0x7f63e6829f03fa 0x9be1e783d50791 0x27541fa83ad05d5 0x8ba14fc02f12da) (w 0x5b42fa422f8c3e 0xd42175c1cb039a 0x97c050802f061a 0x33c33880f486a3)) (q (w 0xd444b443c9805e 0x97c05083c90baa 0x1dcc455871a84bf 0xbc44689d686a3) (w 0xf5646a8674879f 0x1f9426b892d0ad1 0xe0c30086050fb2 0x77c51b87eb06fe))) (q (q (w 0xdfe128858109da 0x13ce12f8009000d 0x28412f86af1091 0x122c3c745f589e6) (w 0x187c2b246318f52 0x16142a084ed016a 0x181430387e511c6 0x260407b82510576)) (q (w 0xbc2c0884501e6 0x13cc05087d70c62 0x150634187cd04be 0x80413b81c5026d) (w 0x1504467888b0262 0x16c442488450bea 0x13cc050825f005e 0x7143eb897e838b))))))) (q (q (q (q (q (q (w 0x71627980a104be 0x181c47189330729 0x1f3411e82770576 0x3dc12c80730476) (w 0x3cc34185f5059e 0x1f5c2d886311092 0x97c2c081c50976 0x1b5a0e2c4f30142)) (q (w 0x122c10145418916 0x23dc48e42038c3e 0x18cc20883b08beb 0x97c27981c51476) (w 0x94451b41c5805e 0x277a12fc58109da 0x206c2b182d70736 0x1f6435d87e513d6))) (q (q (w 0x13b425b86ab0d62 0x158e4bc843c89e7 0x15b2319c4b713d5 0x13ce3e1893909e6) (w 0x5a2333c7bb0f7e 0x94412f85650206 0x77c0b4467189da 0x13b412886710aca)) (q (w 0x1ff431b88068ce3 0x18de3df8939096e 0x1f0c49c8517139d 0x24fa33ac4ed0f7e) (w 0x1f6427684db06a6 0xd4e30287e50c02 0x136e3d6848b0f25 0x14d2292c52511f1)))) (q (q (q (w 0xdec36b468383aa 0x150436946af8916 0x1c2c245870e8a83 0xa6410188948d63) (w 0x19562c086548d9b 0x13922d0c5810b41 0x240c2ba44e58272 0xe6c1fb46d58b02)) (q (w 0x25b42b3895d0d36 0x24721fbc02f07f2 0x18041f886bb0736 0x3dc2d082b7010a) (w 0x7e414483f70966 0x9142a5802f0b02 0x168651c899c87ef 0x9140fc85f50615))) (q (q (w 0xc7e18f896c8beb 0x1eea374c245126d 0x50423446758cea 0xf9c1b24469848a) (w 0x77c2fa443d887a 0xc86190896c8e0b 0x1c9638b805d0f8d 0x1b362c086cd09b5)) (q (w 0x14dc2bc86af09f9 0x1d9606783d089fb 0x1e7646a82990ee6 0x181c1bd81df1451) (w 0x225415b861f02d2 0x3fc36347d98b02 0x1f643f3c0fb0fc3 0x19cc38347ef8f3a))))) (q (q (q (q (w 0xdec04e83c90206 0x1c2c36486e30e32 0xbd427046738e36 0x63c3fec4eb0fef) (w 0x28dc338809d0792 0x77c37f88a90fca 0x152c301860506f6 0x225415b861f02d2)) (q (w 0xfe40178417097a 0x19cc3ce87e70b02 0x25aa0c7c02f082e 0x63c06580ef07d2) (w 0xdec2928674831f 0x26743c686db07ce 0xfe4017818f12da 0x1ff4392418f897a))) (q (q (w 0x18143f2893f0ad2 0x63a1f3c581056e 0x281c2a0418f940e 0x1a94305868b07d3) (w 0x26041fc82030ace 0x139a292c02f082e 0x27417a80f3001a 0x12bc2c285248ce3)) (q (w 0x9140c7802f0ce7 0x7142c2801b095e 0x6b401b418f805e 0x1c1a01bc5110692) (w 0x1c6c13186e30caa 0x1f944a98670835b 0xadc1f386050976 0xfe42c081ad0f3a)))) (q (q (q (w 0x1b8a0d6c02f082e 0x14543f786c90206 0xc1c0658323006e 0x32c0d68a07005e) (w 0x105c1fc8307019e 0x17ec3b641ad805e 0x2741e486a50172 0x24ec0bb856707a2)) (q (w 0x132409781330a56 0xfe40d6896d026a 0x6c2c2841705fa 0x63c01784af038a) (w 0x26041238672831f 0x105c0e2818f1226 0x122c3d5418f805e 0xd261dc8517035b))) (q (q (w 0x63a0d6c1ad0f21 0x6a0c7c02f0946 0xf260e283b9848a 0x17607b858100b9) (w 0x245c29b854f10fd 0x238c27b84f50ace 0x18143038a370fca 0x1e4c0ef868b06f6)) (q (w 0x1cc43c187c10dc2 0x3dc2c0805d0f92 0xb621f3c02f0226 0x174431a85170972) (w 0x156c27688b70daa 0x147416cc7810986 0xff42ad86d50a2e 0x180430286bb0fca)))))) (q (q (q (q (q (w 0xf342c0899f0532 0x7c4426448b8842 0x146c09c86150252 0x13dc29b84e30a32) (w 0x224c47184eb10fa 0xdec3008607146e 0x1b843c981df0d16 0x1f2439887830f82)) (q (w 0xf9c204840f0916 0xbc08980f70b02 0x152c36a43e7897a 0x1bfc245c5170532) (w 0x44407b83e70dfa 0xdec00e43e7805e 0x1b8c38c81df0d16 0x128e38d870b0d92))) (q (q (w 0x128a072c0e5087d 0x434088811307ce 0x71401784b30036 0x3ba1f3c18f0792) (w 0x1be40498a53086e 0x24e448280f701f6 0xb543e187150532 0x111c233846508d6)) (q (w 0xf24017858107ce 0xf9e0178585031e 0x156c30f80b502d1 0x44c07b87d90daa) (w 0xc8c01b4437805e 0x39607283f0806f 0x4cc26587f70bcd 0xb5409a84c9025e)))) (q (q (q (w 0x238c21b8515006e 0x267c30286070fca 0x3dc1e485810532 0x3941d68113021a) (w 0x63c1f3802f0966 0xc1c0678706806f 0xdc38a82d507ee 0xeb408681c50036)) (q (w 0xf9c01784b301ca 0x1a1c3b94037831e 0xb5418380b9019e 0xf2401b87c30e36) (w 0x43407b81c50036 0xbc25980e5075a 0x1b6a01bc18f07ce 0x3ec07f86f90bf2))) (q (q (w 0x1c5449c8299120a 0x11ac16a85810f86 0xdc223846708ca 0xde0e083c9005e) (w 0x1c9c1e581f100f5 0x103c22a84f70ef2 0x1b342bb85650812 0x180c45482990406)) (q (w 0x16044cf86050fca 0x136c0e28913048a 0x181c45488e309fa 0xa644cf81df0c06) (w 0x44c35889810a82 0x12cc07b810d0222 0x244c122802f0b02 0x63c0e084db038a))))) (q (q (q (q (w 0x24c308407b806e 0x294c2d480ee81cb 0x3ec4c083078126 0xa64101890501ee) (w 0x1ec223806b0d62 0x25fc12281c109b6 0x16040c780371226 0x1a201bc1c5005e)) (q (w 0x12343c9406983be 0x63e20286ee80f7 0xf4407b8111112a 0x7b4067827b0502) (w 0x1e4c49b85ed0ec6 0x6c24682450c3e 0xdc4c18585000e 0xde0e2802f0b02))) (q (q (w 0x1b221f3c5ab0db9 0xd4a1fbc0fb0206 0x267a1a9c469010a 0x160407b811105fa) (w 0x243a204c1c5005e 0x1c6438b851709da 0x16042a589050532 0x119e1788290881f)) (q (w 0x44c37c837f0db5 0x12fc01780f70222 0x1f1c1f3871686ff 0xd4c2da43e78f52) (w 0x71400d814103aa 0x103e22a840e86a7 0xa6430587eb0d91 0x152c2b280c70d4a)))) (q (q (q (w 0x184c30040c78a2e 0x1d2425b868b0522 0xd4c06386ff0dc2 0xbc2c283e709da) (w 0x1f2420787aa818f 0xbc2c280c70e32 0xdc2578818818f 0xfdc0634353805e)) (q (w 0xf9e0e2801b048a 0xcf6078833d06d1 0xfb419e804d07cd 0xd4c259806b060e) (w 0x12f4017803702d6 0xc1e3f086e280d7 0x15a2063c3e7018e 0xbc2c285670bb2))) (q (q (w 0x1bfc42986fa87cf 0x115c365440f8dfa 0x5f4207868b0dba 0xbc2c287cd018e) (w 0x3cc1f5881c818f 0x31a207c02f0822 0x1a9434d860b11d6 0x91425e816b07ce)) (q (w 0x103c02681c50036 0x1ac1fc841708ce 0x1ae1a9802f006e 0x220c33388610c6d) (w 0x1ac16887c30b5a 0xdc017858506a6 0x1b8448386c880d7 0xea063c58102d2)))))))) (q (q (q (q (q (q (w 0xdac1f58065022a 0xee0178113009a 0x20642088321079d 0x196017803700d6) (w 0x1b6c352860b0d15 0x1be42d6803b127e 0x914032813305a2 0x6c40c83f9082e)) (q (w 0xee01b81c5005e 0x116a032c819006d 0x24e434d83bd096e 0x280c2f384f30c6e) (w 0x1f0c51282ed0ca2 0x4cc16884cb0b5a 0x71409a84c9025e 0xd2c210848f0bd2))) (q (q (w 0x1ae1e6802f0922 0x256c032831f0879 0xbc01d858500d6 0x4fc0b2403b806e) (w 0x39c1b440198032 0x94c0fe40658882 0x5407a80b9019e 0x1c7c029836b0026)) (q (w 0x4440898065064a 0xbc4ad80f7021a 0xdc01d80070012 0xda035c0370eae) (w 0x12dc13740e78e3e 0x1eec27689390c6e 0x1f0c51287bf01ce 0x2403584c905a2)))) (q (q (q (w 0xdc01d8585000e 0x10541a24037805e 0xee01780371306 0x159427e801903c9) (w 0x1f9447187750e46 0x181430386af1152 0xa6429d81df0c06 0x1ac44c08541133e)) (q (w 0x3dc08681110226 0x714489802f0b02 0xd1c1a4401989da 0xc9c10184bb121e) (w 0x13b400c84b3088e 0x161426d803b0c62 0x10541e482f70592 0x6601780371306))) (q (q (w 0xbc00384151031 0x6600c8009006e 0xa7a01dc1df04bd 0x6416682c9013a) (w 0x1ec3d0406b806e 0x1c34246870a80f7 0xfb42fc898481cf 0xf2448280fb01fe)) (q (w 0x111c23580e70532 0x152c00c802f0b02 0xebc21f411580d6 0x91449b8763019e) (w 0x454003801b091a 0x6401b82cb038a 0x1d8a08ac06b00f6 0x161408a413f926e))))) (q (q (q (q (w 0x1a438b4115805e 0x43407b82990e1a 0x43414c86c9005e 0x16ca0b2c02f0226) (w 0x3dc37087c703be 0x79601781130222 0x5a20fec71f0229 0x59444a872500d2)) (q (w 0x43407b8581080a 0x1b52034c02f0226 0x122c37141658532 0x43407b80690dfa) (w 0x7f40f2802f0222 0x1c2548065064a 0x1ac08a80190b0a 0x714017811105fa))) (q (q (w 0xfdc34580c680cb 0x1a9419e860b009a 0x7f425d83e7144a 0xdc1648007080a) (w 0x111c032806b022a 0xbf400c802f08d6 0x2072026c3ed038a 0x134259830100a6)) (q (w 0xdc16682cb005e 0xcf2026c065022a 0x1c7c25d8a2500a6 0x70402688590966) (w 0xb3400c811500ca 0x6601780370592 0x7143a8848d0e9d 0x1bbc24686f0806f)))) (q (q (q (w 0x1961788472809b 0x62034c0b50dbd 0x1604483406b894a 0x641b7803a818f) (w 0x77c00e868a8077 0x26042a08245003b 0xdbc01781110226 0x4560e289130032)) (q (w 0x7600c836f0039 0xfa20b2c0fb02c9 0x244c1238983003a 0x16c434c4169838a) (w 0x5a44c081c18126 0x260c01784db022a 0x4560178585035a 0x1f120b4c09d1305))) (q (q (w 0x28dc43e801d0076 0x641b7858103be 0x40c0e280a305fa 0xfe433a896c8077) (w 0x12f40b5838906de 0x4540328019005e 0x24003802f0b0a 0x641b7866c822b)) (q (w 0x79604e8332835b 0x147428b845f05b1 0x17421b890109ea 0x3dc08a842107fa) (w 0x44408684a30532 0x180435d802f0226 0x18143f286031152 0x128c204860711c6)))))) (q (q (q (q (w 0x44408681c505fa 0xca202ec02f0226 0x1720fec4410676 0x77c367405d879a) (w 0x238c2ba85990512 0x159c34e86a31152 0x145c00c836f0a96 0x31a101c1c505fa)) (q (w 0xbf41fb84a30a96 0xe4c17f841307da 0xd0c232846b12b6 0x640e2802f088e) (w 0x17d437540c7822a 0x1b2200ec1df003a 0x1b1c0b283d10196 0x6c28b854b003a))) (q (q (w 0x3c34c401d838a 0xbc00e8093102e 0x1b7c3828770803b 0x45400e81c50eba) (w 0x7f400c401d8792 0x33c00e4093822a 0xe6c1d683930126 0x6401780c70b42)) (q (w 0xea00ec05d022a 0x2141f6863d09ca 0x1b8407f879d0826 0x1c6c18482ff10a2) (w 0x1194235895b0726 0x6401784a70686 0xee0e2875f022a 0xd4407f83930dc1)))) (q (q (q (w 0xeb405c80cb0e36 0x1dcc0fc85a10126 0x91408a8019005e 0x12f401d81c50ebe) (w 0x33c049405d803a 0x12f408a803b00ba 0x44c503401d803a 0xb341688397005e)) (q (w 0xbc2c28019003a 0x64440802e803b 0x25b41d685628077 0xbc1c6838905aa) (w 0x7408a803b0032 0x1d0c02b869e8077 0x1eec25b837f035a 0x1d643df86db1406))) (w 0xe4401d84c90996 0x714017801d0696 0xec3cd0032 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134346),(3,1753174),(4,14630510679),(12,1704031),(13,1490998),(14,15705235551),(16,7711639835105849180297),(17,1914089222441812010),(23,1835103),(24,386577386038278515699307387713842374189073),(25,703177750965524787600633831443),(26,8486511180284925698087),(27,117661569376310),(28,14429921343),(31,2914855805465093472273),(35,1058448728514674833),(38,963883580156272664),(39,100617126535310),(45,100617260572735),(47,1441220604396478496),(48,423371354281426970),(50,14497276111),(51,95663820357678),(52,13577857559734986276943),(53,1810527),(57,12349530278),(58,12282355866),(59,990912328102273181),(61,1135024767666978911),(62,203418040549458),(63,13892845721),(65,534854176828936409132123234454),(73,1053963272909439071),(83,96218006110353),(84,29319808829440770737152026),(85,11812593815),(86,12416393279),(88,702645111263797276),(89,1040445325658235025),(90,202317119479825),(95,2028481146123219314910669719347234),(98,19949415999091713996111882),(110,10884029392041627942946),(112,100616052613262),(113,1135030266030686301),(114,118209245290641),(115,963883580424708124),(116,6899906536318566621334),(117,932353985322532959),(118,846817485871673477529476980806),(124,1396148323836420118),(126,120410886193306),(138,15705260127),(139,12416557119),(140,3394610784962370650134),(145,247607957310063223079140941863),(146,3652689537967054798858),(147,1040455770481934478),(148,14905419600110310195234),(150,119861197455510),(152,12416557208),(158,1414163272303042586),(159,510087515848302661741041877047),(161,1324087980348211239),(162,1324114368627277863),(163,3367551376800435427685103380448792050972033058),(164,824254950418817166),(165,127008761110703),(172,423371354281533466),(177,3394610785512998879258),(180,119860593090655),(181,127008761372879),(183,563001634427625504),(189,3800452647788931833870),(190,15101026461),(193,264949393987766175309473579026),(194,13355924648406880313355),(195,247605539200129040543652315146),(196,1040455771086053542),(197,10994736881380184383498),(199,927825092095434830),(200,1062978719843836077),(202,8117553798412569632925),(205,1585320400450560032),(209,284383374490713565741235274140450503101979439223078946),(210,61147003087371404818831084904031780930),(213,130872123606985967155937327),(215,8670987648569691291822),(216,15638143153),(224,123709689618585),(225,7674777890848593273003),(226,1499231),(227,114861530230037352903286832),(232,202317387653161),(235,3837346149131429994513),(241,423372453860204576),(242,14497276064),(243,11879694480),(244,1053962723690922138),(247,3948026603128125538351),(251,1855517135364096048),(255,13651072556336153288754),(257,56220659070865737327042648),(259,824256598410469415),(261,936862535235256395),(263,3948067154217476276266),(264,932346839973650586),(266,126034796609696959604080660),(268,102816552403098),(270,29319845736440270485192726),(271,56524034363536096271450254),(279,111834936401166702297595954),(283,27716730939),(297,1053944579131490446),(299,102266863739030),(300,8670987648019868377263),(302,810743601982406719),(304,6899915550115763650712),(305,138548935041052),(308,916185040805901156987932467227),(309,1414163272303001642),(310,1414163272303001626),(312,123707608768654),(313,423370803921633306),(325,118209849516192),(326,100066027577372),(327,1135030265761988697),(328,114363102445743),(330,240188780772735502628699062304),(331,113811266068646),(333,2515266397298923014271456770277404),(339,12322888959833724805134),(340,819754099772031039),(348,96720780832565599482011680),(355,1441185968370745361),(359,968376736504144027),(367,927827293534535741),(368,1026942225773822109),(369,111611974123661),(371,7711671379547378729110),(372,1657381842778980369),(373,68915671633582329186009230),(374,819754099772031033),(375,1040450275608486038),(380,113259362132049),(381,842269349196734606),(382,12215058489),(385,1135030261869445181),(386,7895990143215137570841),(387,702645114417455128),(389,1441220604195176496),(390,102266863534223),(392,247615514018881117783834509330),(397,95667712679960),(398,122105197386626057571155993),(406,463919143285162009),(408,463922444034883632),(412,51680737878048),(415,102815075901590),(416,13872960449809457414240),(422,100065222270992),(423,1657384043010449455),(426,15503999119),(433,13577366647034033340433),(435,123156980039743),(440,1657393389329047629),(441,100066027626524),(446,1008901980016009279),(451,9298140877039728304209),(453,15975362285431414972430),(458,202317388111920),(462,6491118844266153455190125421264910),(463,3579091737047298670624),(464,120409141239978),(466,2535548817784198423396314847182882),(468,11208491150),(469,747786514375139103323181146126),(474,85771571437601),(475,1693410641006223415),(476,1491001),(477,2213825487468333629454),(479,927827291655487521),(480,127005405601934),(481,1053965466496508000),(482,13651032017342168522807),(483,563001634427650090),(485,309517956149306867213540851746),(488,1310874),(490,623968931411943742960813998106),(491,14429929535),(492,8634058125027915120782),(494,2213825487468602064910),(503,109417084843002236905455690),(507,85771570913305),(510,206716575481912),(516,1441240399833980957),(518,837753100084912186),(524,123707541389370),(526,14698152093),(527,3579091722753446117405),(529,32342566095828767451004966),(530,986403780672307293),(531,1026919682966642856),(532,101167351988377),(533,13208350699117684908079),(534,2150183021712667094620374800023562),(540,810742502202212376),(545,13872987473606244515896),(546,120410617364555),(556,927825092632322126),(560,118761685901462),(561,10738679953),(566,1842027226665984034),(567,15503917271),(568,11745362070),(569,14497276102),(571,3579091737048439570464),(572,11745362073),(573,1139536065151606984),(574,1396148323836420134),(577,423370803787333661),(578,202317388111919),(579,247606446115881703097323814922),(580,827014676888993628745944915982),(585,1540281106246066198),(588,981883686357368922),(589,833266548525547670),(604,194620672491619),(605,1884387),(606,1917155),(620,810742502202146832),(623,15235342503),(636,15638249672),(637,15638249640),(640,1134990677303369817),(642,106393072869246211692658720),(645,968389380955103382),(646,13577839586018541125680),(656,109413890711702),(657,1540281106246066246),(658,623987674263855971009446010936),(659,127008761307319),(660,175930249535529),(664,468426044199125048),(670,463922444571754552),(674,26599578134329822517215302),(676,810742502202245148),(678,15503655095),(694,208915598762076),(695,12282232977),(701,12322906976431257542726),(702,118209782366271),(705,28454928446),(708,1751936541212688394),(709,11142315338119512449038),(710,1769950939722170378),(711,1787965338231652362),(712,14315123789751604543522),(713,1823994135250616330),(714,1842008533760098314),(715,15089887040847405711394),(716,1657393389530382384),(717,3449191),(718,51680737886240),(719,3547451),(721,1026938926433222798),(726,125908511481958),(728,119861197062287),(730,175925618925600),(731,990912328639144093),(732,3514653),(733,3547421),(734,14499591230488700059682),(735,1585320401323024416),(736,963872585039945786),(737,14499591248083033849922),(738,28991799358),(739,229255959691314),(740,8043618171438351753274),(742,9298194892746861822008),(743,8486484108109022879815),(745,522471439153643582),(746,102266863665302),(749,119861197201558),(750,1008923976758140986),(751,1035945572240769113),(752,118209782341695),(753,6899906538516851638414),(754,3547439),(757,8265105214309727010905),(759,3449143),(760,3547447),(761,118209782218815),(763,1360121175480811558),(764,1253521),(766,963870386016690230),(767,67707741942596296788885536),(773,3547457),(774,837753100084658209),(775,1053962173465280687),(776,96217536315537),(778,14942313105852063088706),(779,14942313108601580388418),(780,15052993570294320398402),(781,30226318708691662164000839),(782,12618036867212637823055),(784,120409073909910),(785,100615851294873),(786,3023183),(787,15503671479),(788,423369154452783121),(789,3481935),(790,3514703),(791,1508738864276439072),(793,196819762864198),(796,83572548182049),(797,3383639),(799,1058466322915647630),(801,3514711),(802,3383643),(803,3416411),(805,1013423729169260689),(806,3514715),(809,62871706699349633019265160),(811,3367548648892281095422663763606074239930875922),(816,127008760971335),(817,4612208495364770873406),(823,837765749569536142),(827,1139539913509134509),(828,3481963),(829,15100993681),(831,11806195462790361382941),(833,202317388120111),(834,123705595445390),(836,3416427),(839,28714165179372510558494742),(840,8302016720153049481358),(841,3449203),(842,11745312918),(844,123709487784078),(848,436900844592824345),(851,3948067154217207840806),(852,1491007),(854,129208120205519),(860,13893034144),(861,3383667),(862,563001636642340924),(863,28186492990),(864,11806479191216354689056),(865,14429839514),(866,4612167955269932269616),(884,563002186062585911),(911,15503851727),(946,14698373280),(997,13429788191944845393964),(998,11678122033),(999,1504255607157899334),(1000,196819561537571),(1001,1441220604195110944),(1002,113813011112078),(1003,119861197529238),(1005,126458870440032),(1006,423372453860212768),(1007,12282183822),(1009,2028404386283927242998230869622794),(1010,3449209),(1012,3088753),(1014,7969714099905612644415),(1016,12215238719),(1017,1657384043480358991),(1018,31133418946809350097993753),(1020,27716730942),(1021,828762946816860199),(1023,423371354281492506),(1024,522469239727571000),(1025,3579091739248066805792),(1026,3579091737048506679328),(1030,3481959),(1031,837753099548024890),(1032,522474187932762174),(1034,1058466873409683663),(1035,1013428126947156118),(1039,184175177629744),(1041,1058448728514674830),(1042,2515288693821595256373964144181282),(1043,91277699689437103546294314),(1044,101167352111254),(1046,28723363902),(1047,13651113082135461191735),(1048,127008090284182),(1049,12483739711),(1050,14429839520),(1051,127008761307311),(1053,12483674175),(1055,1657373596508954672),(1056,124522938512039454246830112),(1057,127558852591791),(1058,123705327009934),(1059,123706803404945),(1060,118209782169742),(1061,3468267135425726201894),(1062,170427993702438),(1069,1044962122311065775),(1070,31133418919791602167971862),(1071,12282232974),(1073,113811198836890),(1075,206715971493944),(1076,3514721),(1077,2892097),(1078,123155503587415),(1079,2744623),(1081,123159664853081),(1082,3800439155134609088574),(1083,3416379),(1084,117112015798416),(1086,138553901154409),(1090,846820508149031752095234646038),(1091,3481903),(1095,563001634427633696),(1096,436899747296043070),(1098,4280040975956712030240),(1100,8670983144970063831185),(1101,3449175),(1104,1040432131183337622),(1105,9335079442422691348680),(1107,2892119),(1108,3416445),(1111,123157516910649),(1112,1612347497450889254),(1113,113811266068650),(1114,963869287847886934),(1116,1135006073687965820),(1117,3579091739247529934880),(1118,7600761199081552486428),(1119,120409073827982),(1120,9298194954321929101383),(1121,100616052621465),(1122,113811198787734),(1123,8707921672960638042284),(1125,3383631),(1126,2892111),(1127,12349530287),(1129,1008919575893114961),(1130,138548934582331),(1131,4612109390880442679325),(1132,1035930179346415677),(1133,1135002774078464046),(1134,196819494158374),(1135,1053965465020031072),(1136,116560246309013),(1137,3481969),(1139,6863017558368784269462),(1140,128658296356969),(1142,101167352135855),(1143,127007553347726),(1144,14905460158896376586274),(1145,12483748006),(1149,86321998798998),(1150,118208037339289),(1151,1053962723422486682),(1152,208915598639164),(1157,102816753819802),(1158,129665559276916373820473366),(1161,981897980679020598),(1162,13355924648408021327914),(1164,3416435),(1165,114363102060686),(1166,203418040418354),(1170,10738647067),(1171,968375087236792473),(1172,120960977617083),(1173,1666395640378908759),(1175,13208332681418425950255),(1176,13892845718),(1178,1058466322848465038),(1179,4612113908224703791159),(1180,16913309813),(1181,1135006073687965813),(1182,8412557571359201657000),(1184,1058448728581857422),(1185,1666385743700254775),(1187,12282355769),(1188,8265073678665901080719),(1189,109413756493990),(1190,8412557571909225906343),(1194,1711436585058926652),(1195,127558852329615),(1196,113811198918822),(1200,14430126247),(1201,114363102478511),(1202,114363102478503),(1203,123709085106318),(1204,118761685573782),(1206,1026944424662982860),(1207,118211594543254),(1209,927840490828922958),(1210,1693422185206972441),(1211,123709890445454),(1213,12349530255),(1214,113813011087535),(1216,981897978665754648),(1217,119861130412127),(1218,963883579619401744),(1219,963883581632667694),(1220,1135036313881764015),(1221,69823878640316744065187990),(1222,8265123242997524987979),(1223,62476251390326538038186455142729318434),(1224,1040449723772100783),(1226,1008905284121591904),(1227,563001636373905464),(1228,3468402267056396288026),(1229,1035926881885814886),(1231,11806479191216153165853),(1232,120409141239986),(1233,1630371791766306890),(1234,29319698144468883111936022),(1236,8412557571909225906326),(1237,27918057534),(1238,29319845736440270149648410),(1239,1139539913509298381),(1242,127558852665527),(1243,113812004118673),(1245,29319698112943136233275424),(1247,96723363782084074471358512),(1248,12282306713),(1250,4612208495364099768382),(1252,1855551773738893372),(1254,10335993889),(1256,3468267139824309649430),(1257,3468379733113528795161),(1265,12349530290),(1266,100617059246143),(1269,196819494387782),(1270,13892796566),(1271,824256049930616982),(1273,109413689344166),(1277,127006881923177),(1278,15089999657227509891106),(1279,8670996659067816632520),(1280,14631510227),(1283,14429716625),(1284,12550668445),(1286,118761685827751),(1287,837770698043064486),(1288,113813010702478),(1292,1040450275608510671),(1298,9298217483321558556876),(1302,12282380454),(1307,3837283089390395326496),(1310,12282232986),(1315,1950092727538876448),(1319,13892845722),(1321,118761685926041),(1322,203424885522482),(1326,1855517135095595040),(1330,972895730301067417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2520105 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d8c00e86e9006d 0x24c0678007091a 0xee00e806b022a 0xbc01d858500f5) (w 0x24dc3b8403b803a 0xbc01d83910406 0x91400e80070032 0xbf449b880e80bb)) (q (w 0x71400e800700ba 0x17f4101875c80bb 0xe4400e81c500ba 0x17600c802f0076) (w 0xbc049c11100fd 0x1a3a02ec05d0076 0xe4437081df0206 0xec00c802f0ee6))) (q (q (w 0x1d7c00e80070112 0x17437f81c500ba 0x7601d802f0126 0xd841af80eb01e1) (w 0x45400e80cf0882 0x161400c803b00d6 0x91c09f401d805e 0xdc03d8007091a)) (q (w 0x12ac25881e48077 0xec02ec019005e 0xec02e804c8077 0xbc25685248077) (w 0xfc2035c9830032 0x24e4c183b102d2 0x12c40498a0710f1 0x260c489824700d6)))) (q (q (q (w 0x640e2802f1302 0xbc253876480d7 0xfc4c340938032 0x7b413f81770326) (w 0x101435d8785123a 0xa6420488950c02 0x43408980e7130a 0x74017858101ee)) (q (w 0x1d942a58037048e 0xe6c02e804d00f6 0x1ac0678093087e 0x12ac032403b8076) (w 0x240038019005e 0x1ab425d40098076 0xe2400e8009144a 0x2600c802f0076))) (q (q (w 0x2401781c11305 0xf7409183ba8033 0x32c07380ff07aa 0x3bc4c3803d0172) (w 0x11e43e68985108a 0x2408885f9011e 0x1dd43c58037005e 0x12343b1807b0512)) (q (w 0x7600c805d000e 0x7201bc08f01dd 0x2408880190eca 0x24088807f005e) (w 0x260178585005e 0x1c1a00cc3f7060d 0x1fe200ec6eb01f6 0x2c1fa402f8012))))) (q (q (q (q (w 0x41c369403b801e 0x41c36f403f8f12 0x17615086c0809b 0x19637980fb0e1d) (w 0x1ed2035c1050df9 0x40c36c404d809a 0x1e1a03dc6390dea 0x13b405a409386ee)) (q (w 0x1ae03587b4818f 0x1c3a073c0ff0dad 0x75415a40eb8202 0x3cc0228018822b) (w 0xb7c3c94123813a 0x59606488fc827f 0x1eda0b4c2f51085 0x244cc41ad8786))) (q (q (w 0x71600483de8383 0x12720f2c0090941 0x2421941fd8012 0x97e00484308407) (w 0x127a137c009085d 0x241f1427f8012 0xb2600483e4853f 0x10d2165c00907c1)) (q (w 0x2442042d58012 0xb7e004835885b3 0xd5a17bc00906b5 0x241ae42ff8012) (w 0xc1e00488d68603 0x265a18fc0091005 0x243fa43218012 0xcce00489d0864f)))) (q (q (q (w 0x200219ec00913a5 0x2433143438012 0xd1e00485c4868b 0x26aa1a4c0090d7d) (w 0x2441643518012 0xd5e004858286a7 0x3b2139c00904e5 0x2411b40ed8012)) (q (w 0x19e0048066846f 0x20121acc009111d 0x241e3435b8012 0xd7e00486a686bb) (w 0x1a821b0c0090ba5 0x2424143698012 0xe2600488ba86ff 0x27121c9c0091021))) (q (q (w 0x2435e43978012 0xeee00487fe875b 0x7ba1e1c0090b39 0x2436241ef8012) (w 0x5be004816e878f 0x83a1e4c0090fb9 0x24425420f8012 0x5ee004817a879f)) (q (w 0x1412030c00900c1 0x2420f43d58012 0xce6004833887bb 0x5620f1c00903c5) (w 0x242e641598012 0xf86004853c87bf 0x22120ebc00903ad 0x2429843e38012)))))) (q (q (q (q (q (w 0xf9e004862887cb 0xe7a1f4c00908ed 0x24198439f8012 0x2600482948663) (w 0x252a14ac643053d 0x72c03343eb802a 0xc4c244879e87db 0x102600585b087ef)) (q (w 0x1182207c86b03c9 0x5740dd44118142 0x6ee124831c82bb 0xc760c087d30f95) (w 0xe720aec15d028d 0x7921cec60b0bca 0xa0c15a44138cca 0x5fc2c98129047e))) (q (q (w 0x6fc0de813b02f2 0x1056151860b0bca 0xd4220fc0bd0405 0xbc0fb442f9152) (w 0x10c6305834683ef 0x78a207c377081d 0x60413941e3854a 0x86e10d82048867)) (q (w 0xddc0f288cd05ed 0x3d44a480ee886b 0xcfe086833e886f 0xdb221ec1511045) (w 0xb3c11c43d987b2 0xe8c0e04457813a 0x117e1d182d488b7 0x65a0dfc1bf00cd)))) (q (q (q (w 0x6a60d4832b0386 0x1d2a0e1c02f14b9 0xeae1d5876f02f6 0x1c42230c3a304bd) (w 0x19a232c7690cfe 0x40c1f344678fe2 0x11de349834888d3 0x120e29c802f0d01)) (q (w 0x28da244c2510ddd 0x77c29b448b83aa 0x70c471883e891b 0x7540e1448f86ae) (w 0xb7e1fb82de893b 0xe8c1fbc5c706a1 0x12865238346893f 0xd5a251c42f12a9))) (q (q (w 0xbc4e444a58cf2 0xddc0f244a78a2e 0x12ae0aa89588953 0xd4a1b1c1df06c5) (w 0x65c13c44ad8c5a 0xe8c18982d4832f 0xb563a9874f0eba 0xc2217c42f0af1)) (q (w 0x115414c82bd049a 0xa5614a8352849b 0x10ba257c1df06b1 0x152c1cb442f8512) (w 0x714321835289b7 0x1296252850889cb 0x9ca1aec17706b9 0x140c3c0427383f2))))) (q (q (q (q (w 0x194a279c2c1058a 0xc943ea44fd8676 0x7240b388228a0b 0x3dc07941c98326) (w 0x95410082348a13 0x73c0ea83ec8a23 0x1e3c0ff878487db 0x1eca292c7870f22)) (q (w 0x7542cc452b91be 0xd9c15283048a63 0xa941a943058636 0xbe617c88d28a77) (w 0x143a29ec2990d91 0xdec17b45418326 0x32405487028ab7 0x158e15087350172))) (q (q (w 0x1cf2108c21104f5 0x41410880cf0ac6 0xe437383050e76 0x12441508735015a) (w 0x1cec1be85628423 0x1cf4381810108ae 0xa8439a80cf0192 0x14c3ef437d8922)) (q (w 0x1ce4108837d0b03 0x160e04889ec8423 0x12442c1809b086d 0x10de1508735053a) (w 0x2b439d83050ac5 0x9d41be873d0afa 0x1c0c0808437019e 0x1cd42488211053a)))) (q (q (q (w 0x1cfa108c7390542 0x84610882758b0a 0x8f405689750dcd 0xdf63a48733046a) (w 0x143c28a88db0af1 0x9dc2a384b70e8e 0x1a4c355837d03da 0x97c32486450fca)) (q (w 0x11543eb873b0746 0x1c0c25d87450e92 0x33c39e809b0192 0xa8439a87330172) (w 0xb9c0b9802086fb 0x139c00b836d015a 0x1c7c179854d02ae 0x26c029837d01e6))) (q (q (w 0x26c39940218e66 0x1ce4108802113da 0xa94010c2a30e66 0x27c08c80068423) (w 0xb5c4b1830f010a 0x3a44ac41198522 0x94a173c8c502a2 0x26c02b82e702a2)) (q (w 0x1d9a1bec4ff05cf 0xa84173863f087a 0x10f406842e780ae 0x34c02b809b118a) (w 0x76c12644378842 0x193c30585bb0062 0x211405c86fd0406 0x1cbc3c08119118a))))))) (q (q (q (q (q (q (w 0x15c07f84370f7a 0xb9c4b1830f0532 0x10f4367411986fa 0xa841be81190dbe) (w 0x26c4b3411980ae 0x5b4476420380ae 0x94c0c6827703d6 0x23140a889590396)) (q (w 0x4621bec0570136 0x46610886a90406 0x115404d896705cd 0x84402b86a90232) (w 0x80e04d86a88233 0x1c1c173c43d06f9 0x46410180f3021a 0x84435480570542))) (q (q (w 0x106402b82e68233 0x84435481190542 0xb9e0a888f28233 0x2564056827711d9) (w 0xb9c064811d02a2 0x1aa410188c501e6 0x46608c821100ae 0x3a40cc832501a1)) (q (w 0x15c4628151039a 0x42c0f0806312c6 0x13c04d805701e6 0x1aa410880570232) (w 0xa842f18762809f 0x3d402782110d52 0x1aa404d821100a2 0xdb419d836a809f)))) (q (q (q (w 0x4661ff81fc81d3 0x19a03ac0cf00e9 0xaac41340218042 0x786150867e8333) (w 0xf720fec2a50bed 0x217402742038542 0x48e07b81228423 0x10ba19dc1210859)) (q (w 0xa9415c437d8542 0x6860d0831c8573 0x93218ec2a50739 0xa94245424d81f6) (w 0x160028174873b 0xb2a0bac0cb11f5 0x16143d843dd810a 0xbdc2e78794885b))) (q (q (w 0xbc32c442f85be 0x122e3068768886f 0x27ba2b1c2510dd5 0x77c247416782ce) (w 0xd063ed83408afb 0xc9a2c1c2450e95 0x10dc1ea432784a2 0x1bbc22c832c87ab)) (q (w 0xa643b944378f1e 0x7122ccc8d50e0e 0x7b4450459d85ba 0x168625a84bb0a8e) (w 0x1b622d4c0151045 0xed61da871101fe 0x167625488a70b39 0xcea2d5c7cd0791))))) (q (q (q (q (w 0x9b4135802b033a 0x8f404f82348057 0xcee2a584a684db 0xa9e276881f054d) (w 0x11ea253c2dd0c65 0x18223dc47f0e2a 0xdec246447f8302 0x16c60ea8536891b)) (q (w 0x1eac3ca84a70f51 0x444098897a8b67 0x171604d80ef01ea 0x1b8a2e3c61b09ad) (w 0xcdc28145cd84a2 0x40437a432f865e 0x3ec38845038dc6 0x1dba2e7c503020a))) (q (q (w 0xd6a2e8c771096e 0x541ec45d387fe 0x178e02b81cd0bb3 0xa6412681db0061) (w 0x3dc35c403188aa 0x93623b854683b7 0x160221ec0550879 0x5c41304581819e)) (q (w 0x5c11d8239003e 0x98628a85b082e3 0xfbe3da852b07dd 0x13ac1b781d50905) (w 0x12f421e80670e3e 0xd2c02789b50a4e 0x149c0b984fa8a4f 0x1e94495879889f7)))) (q (q (q (w 0x13e22f3c4c70982 0x25ec1f5836b0612 0x1eea184c52709f6 0xd2c02789ff0662) (w 0x24f4130819089f3 0x161c1c684f905a6 0x7541b5836f0976 0x13c017868100ce)) (q (w 0xcac21e89e30696 0xfac1b6858101d2 0x24f20c8c52712f6 0x161433b8399059a) (w 0x149c25d89e30322 0x1604074832b06d6 0x6464bd83eb06da 0x4bc0a680051351))) (q (q (w 0xc240f381910256 0x1604074832b087a 0x164bd83eb06da 0xbac1ec820113e5) (w 0x3a602a8151087a 0x13c0ea81db0385 0x4bc0f5412b8696 0x256407481cb031a)) (q (w 0x19a074c05502a2 0x1411e80e90256 0x162c0834b009e 0x3a636e81ff0dbd) (w 0x4ae1a9835b1219 0x8e411d81731279 0x4c611c81310996 0x1bd20a6c7cd0385)))))) (q (q (q (q (q (w 0x18544784191865a 0x78c242839f0702 0x1bcc37286ed0892 0xd6c18f8335065a) (w 0x179c01786810322 0xd2c02783511232 0x64643981db0b02 0x1ecc37d8251073d)) (q (w 0x13c0ed88730322 0x44c35c41918696 0x13c03380050322 0x64600285f90696) (w 0xe440ed88730255 0xd2c027858106de 0x55c0b880850166 0x140c882f30092))) (q (q (w 0x14024819111de 0x80412884388167 0x76c0e1823d0466 0x5240e581cf05f6) (w 0x1402480b302a2 0x6a2095c34b009e 0xe4408d864b09fa 0x24f412a82308237)) (q (w 0x17ac2914171884e 0x5c409a879b0f4e 0x7c00b82d70236 0xd4c321812b012a) (w 0x11c0a481cb05f6 0x13c059815112b2 0x1402485810696 0x11e005891a800b)))) (q (q (q (w 0x25ba059c0f70add 0x14a44c7411b8142 0x17e4281412b8aea 0x19a0a4c105076a) (w 0x70c0e781d50156 0x64606783b282e3 0xd6a0d4c1490e21 0x79e0ea82a5091e)) (q (w 0x806140827d0b31 0x49e1aa8155024d 0x8ce11e82390519 0x154c1a183bd0ae5) (w 0x180415a89fd0c32 0x14d427a802f0d56 0xdca12ac02f0d02 0x72c0e78a370bc2))) (q (q (w 0xddc119839d0e06 0x1c5c385809709da 0xec418801505e2 0x2c4003809707ea) (w 0x70a04bc3f907fe 0x5411980b187da 0x2c2130c03b07ea 0x9840508011051a)) (q (w 0xfac23940b18076 0x2c605883730072 0xdcc15289e50e05 0x1c2c1bd857c84c3) (w 0x4442fc89310d92 0x10143718261011e 0x1c441fc80b10e1a 0x48c0034097812e))))) (q (q (q (q (w 0x2c604b86e3080a 0x2c41fc803b0d31 0xad4297857484fb 0x93c2b081a285d7) (w 0xcd429b41a38496 0x27f41e5861909b6 0x13dc17582930562 0x100c1fd81a30aca)) (q (w 0x1a6c355827d0e1a 0x98c01786010d02 0x1c0438985850e36 0x25c0d480970e12) (w 0x25c13080b0812f 0x54410f80f4812f 0x68e04d80b180a2 0x1c1c1b982a50e06))) (q (q (w 0xc74209421f8542 0x3dc01e871106f2 0xf4407a85c50e16 0x74c04d809713da) (w 0x87c07b81c284c3 0x98e11e86c903a6 0x21d41f289fb0e2d 0x1024006870b0e1a)) (q (w 0x98c07986b9001e 0x1c3c10f8097047a 0x27042a48261019e 0x26c2fc86c90a22) (w 0x1c2a131c1a30e06 0x1c34002871710ea 0x1c3c13184570a9a 0x1b242a48261019e)))) (q (q (q (w 0x68c38185f91382 0x26c10f80970a22 0x52420785b484c3 0xc8438d85850e22) (w 0x1f5a0a4c21f012e 0x52438580050b02 0x52613085cd0136 0x26c0a480b10e05)) (q (w 0x1272130c2e70293 0x8f44bd4263843e 0x3d407780f704c6 0x22f41ad427d8136) (w 0x211449a8711076a 0x17e400683eb0e32 0x8d40f680d10866 0x25c11e85cd0466))) (q (q (w 0x2e4383809b043e 0x524130870304fa 0x5240d482628293 0x1c6a119c2610e06) (w 0x8cc130c5850642 0x52610f80970292 0x25c38881a9073d 0x9840a4828d043e)) (q (w 0x87c04b8149051a 0x52604a8256812f 0x1b8a0d4c31d068d 0x264210fc5cd12ea) (w 0x85c21342338072 0x138c0098130842f 0x2b40a5883b09d2 0x55c0c4413182ae)))))))) (q (q (q (q (q (q (q (w 0x55c11c41318262 0x8e426f812c8313 0x25d2130c039013e 0x151c131c6bb0d36) (w 0x1b9c0ab823b03da 0x12d40c4823d015a 0x4c4130873b0746 0x62604d82a50842)) (q (w 0x1bac1d182630b41 0x2b411e82a1000e 0x14441142618136 0x54c119807304c2) (w 0x6c09884bd0312 0xc5406241318546 0x87400489ad010e 0x4341b383050746))) (q (q (w 0x13c15080ef01ee 0x1b9c38e873701a6 0x1cec41d80c90c46 0x43451e4009854a) (w 0xa9441d873f0192 0x31602880f0810f 0x85a069c05110bd 0x72c467823b02ce)) (q (w 0x1440a8876d039a 0x59e41982a10136 0x26c0b380c90d29 0x44c05341678d52) (w 0x85e08888c28313 0x164a10ec1a30d51 0xc41248129017a 0xcc15e84f10a3e)))) (q (q (q (w 0x1bac0ef82e9091a 0x1da408981110d9e 0x16ec47188690b7e 0x1adc35986b50c16) (w 0x1d843b58721009e 0x4a2018c0f70542 0x13bc27886190ab2 0x182c0dd82bc817b)) (q (w 0x165405e80b50d1a 0x2f60ef804f0b26 0xcc05e8315083d 0xce02785b90c9a) (w 0xcc30485630579 0x44436786eb03be 0x1d843b587210226 0x147c28e80f70542))) (q (q (w 0xc601885770af2 0x13c019c0c70d9d 0xc9c37540bd8542 0x197c47180bd021e) (w 0xc43b485bf06ee 0x1c1c098876f009e 0x15ac2cc84210b92 0xa8410e80f702ce)) (q (w 0x2f608885c08063 0x226c06d80a50591 0x97c32786490b76 0x2e4052c3a302c6) (w 0x1c1c00e86eb018a 0x59c2cc84210b92 0xc42f9800705ba 0x8743b788330ad6))))) (q (q (q (q (w 0x31602782a10262 0xfe43f6821b00b5 0x2442f9800702c6 0xb740628091124a) (w 0x172401885f3000e 0x59c10e876f1066 0x4c402782a10842 0x2b421484668063)) (q (w 0x1cea02dc031054a 0x3161cd83a30a16 0x3d416d803d05ed 0x9bc05c80bb0622) (w 0x15dc2a880c504be 0x196c46586451152 0x1b2c1bc827f0cb2 0x3dc088810f06ce))) (q (q (w 0x13c056809100b6 0x1d04098874508ce 0x11542b588db0e3a 0x16e01882a50e06) (w 0xa94233897b01e9 0xa9404d84668177 0x18bc2ad40c58062 0xb7402286cb0f9a)) (q (w 0xf411e80390e76 0x13c06280f50176 0x15ac46d81310e8a 0x1c0c02d86e701f6) (w 0x29205dc031054a 0x115a052c04f05ba 0x2e4052873b0072 0x16c37380fb0176)))) (q (q (q (w 0x15ac38188db08aa 0x4c4152874508ce 0x212202dc0311076 0xa94233873b0812) (w 0x119c2268086814b 0x21e02d82a50062 0xf3404380c50011 0x20ec02d80c9014a)) (q (w 0x1084152803108ce 0xc631282e88013 0x16e04280b91399 0x208a043c3371049) (w 0x156a005c0110016 0x14bc1e740118062 0xc61ab880d1162 0x29606b80d51201))) (q (q (w 0x2c205dc4ad0af5 0x77c36340c5813e 0x1bc407b8a06818f 0x118a06ac07b0746) (w 0xf7437840d781ee 0x190c24a8a0701e6 0x15bc35483530382 0x35c05c804501ee)) (q (w 0x35603d86f501aa 0x7e423e81b704d5 0x1bca06bc2b10566 0x140c07b80d5083a) (w 0x3f606780fc81b7 0xb241d184050de5 0xb5c105410f853e 0x25cc48a84988263)))))) (q (q (q (q (q (w 0x14e415983e482c7 0xbc34084f506ea 0x93c1e581c682cf 0x186423682b50496) (w 0x6ee2a58360836f 0x14741cb41c18746 0x8fc01541c788a6 0x6fa015c15f03f2)) (q (w 0x1f6c05a415f8f9a 0x28345008960837f 0x82e36180cf002a 0x82c0e581cf0785) (w 0x27407980f70036 0x1eda062c0c500a2 0x26341f7420b8a02 0x87612184a08437))) (q (q (w 0x70a119c0f71069 0x7e4199424985fa 0xd5c25b802284bf 0x98609c83ce8047) (w 0x1d2403380090e79 0x9be27688b084c7 0x1dc43b7842b0e95 0x2fe1c080be84fb)) (q (w 0x265406ac10501a9 0xa361bb89ba84ff 0xace3b483e90ec5 0xbf215ec1f90865) (w 0x5841d242db8222 0xb9e23d857e82c3 0xba638381010ed1 0x89a175c8af08c9)))) (q (q (q (w 0xffc1f04145828a 0x1be407d871485e3 0x136407f854885e7 0x1ecc080871685ef) (w 0xc260c984bc85f7 0x792188c8230979 0x5540e64315914e 0x33c39e432780a2)) (q (w 0x21431d80f50a46 0x10d44d28659007a 0x8408283770952 0x139c20282d704ea) (w 0x119c39d814f02e6 0x8603380ad0636 0x24f404d81570475 0x8623387430042))) (q (q (w 0x1d0c010809b1315 0x64c193402188ce 0x55c25e812682af 0x91415b40218042) (w 0x12ac1848836824f 0x73c1dc81f6856f 0xc2635482810782 0x43a14ac6610529)) (q (w 0xccc0f689a10cc2 0x226c17e82950bfa 0x1aa404780070692 0xb5214ac157097a) (w 0x2e406780f70786 0xd4432380f501e6 0xb54042829485ab 0x73c0ab86a9000e))))) (q (q (q (q (w 0xadc18481550396 0xc440a5415780a2 0x52e028815702a6 0x9740a7817312ad) (w 0x26c4c580f51216 0x33c233874300ce 0x86010814b04c6 0x10b20a5c45508c1)) (q (w 0x145c011414f8922 0x354200859c82e7 0x266c02789e50df2 0xe8c3d884cb10b6) (w 0x4cc2f088b50992 0x1d43d3812f026a 0x1db206ac2a10eda 0xaa412e82a100ea))) (q (q (w 0x1d60998135025e 0x2414ac5850f85 0x97406a80750f4e 0x4cc09a812f0552) (w 0xd842c2893880eb 0x22d44cd84b70746 0x1504062885b0f7e 0x132c099812f026a)) (q (w 0x35626487a7099a 0x26c0bb82610475 0x97626684c90a1e 0x1efc0cb82810675) (w 0x7541fb81ed04ba 0x1e9c45a83a31276 0x22e403a80d500ce 0x65e09a8133025e)))) (q (q (q (w 0x97614c817d012d 0x45407b823d0515 0x180412e82618792 0x97603a81d5005e) (w 0x65a130c1d504c1 0x4d409788b904ba 0x1d406a80670266 0xb9c3e140d58b0a)) (q (w 0xb341408289050e 0x4aa0cbc4cd099e 0x22a4300845103ea 0xbc1d683f70fca) (w 0x1df4395834906a2 0x22e449d83a300ea 0x65c3d388b50b0a 0x4d409780d50eda))) (q (q (w 0x10c4130412b8266 0x77c4a381f683eb 0x7d403388470db6 0x1db404f819700ea) (w 0x19a06ac0d50256 0x1e32095c7bf0a82 0xcec3df41f5800a 0x4bc09a82ec84bb)) (q (w 0x2144e642618266 0x3e402d84a08517 0x17c4130819702b2 0x1d406a8759068e) (w 0x23c19f80828553 0x25d41fc86f90222 0xa5416981350642 0xd243f2825b04c2))))))) (q (q (q (q (q (q (w 0x4cc45a807501aa 0x492041c12f026a 0x56c135854f033a 0xf140fb80c10186) (w 0x56423e81f9105e 0x22d4041876d032e 0x4d409782610f4e 0xd1c2cf85f10266)) (q (w 0x3543ac83490d26 0xaa43b6408380ea 0x30e20b8a528183 0x30c091840904e1) (w 0x19c0ea83c30762 0x1d416980c1018a 0x20e04180d50eb2 0x1d43b681970941))) (q (q (w 0x81449340c1848a 0x128411e82510df2 0x4d43b6819700ea 0x19c2a0825c8187) (w 0x1d426683c903aa 0x1324061814f1172 0x356099812f026a 0x9ec1cd81ed07ed)) (q (w 0x1c5423580cd0b6e 0x24ec06a82810532 0x4bc061814f1172 0x20c03a8133026a) (w 0x11ac19480768187 0x219c38a85410b5a 0x75414c87e500ce 0xb441e184a10692)))) (q (q (q (w 0x22e41308075099a 0x1d64060814f1276 0x4d426480830186 0x128203bc133025e) (w 0x5f438a40c380ea 0x53c45c80c30532 0x4cc11082610182 0xeba060c12f026a)) (q (w 0x11ac2db40d585a6 0x49606a89288247 0x22e403a81d5060d 0x4d4099812f029e) (w 0x1dc06a81230e2a 0x128c3df417d8106 0x111c0be80670a82 0x48c38a8299024a))) (q (q (w 0x13240a788b901aa 0x1dc0418075099a 0x35609781350266 0x1efc16e88990f19) (w 0x77c26c826f11ba 0x8f42cd8a0f0272 0x266c25083490792 0x1d426584c910b6)) (q (w 0x65c06087590106 0x4cc03b88b50eda 0x1de06a812f026a 0x1d403b81e300cd) (w 0x1de06a876d032e 0x93c12583fb131d 0x1cac2b28393068a 0x1d41a487e50efa))))) (q (q (q (q (w 0x53c45c893909da 0x4bc09a8133116a 0x11f40ab876c8183 0x1d6413084e30272) (w 0x132406087bb10b6 0x1d41a485ef0996 0x30411980768183 0x3561b784b28183)) (q (w 0x7dc0cb87650ed9 0x20c03b80f704c2 0x1d4060806703aa 0x2644b4823a8247) (w 0x24741d781ed082e 0x1da092c39b05a6 0x110417181230166 0x37a0abc1330106))) (q (q (w 0xb4c09a82f30102 0x22e403b812501ee 0x4d4099812f029e 0x48c041843f02ae) (w 0x20603a83490d26 0x93c0bf81790fc5 0xc2c1dd80610412 0x12fc066876d032e)) (q (w 0x53c45c877d0e56 0x75409a8133025e 0x15bc17b40618172 0x4d40978061019b) (w 0x1dc07b80830266 0x180409180c100ce 0x1860408075005e 0x4cc09781350199)))) (q (q (q (w 0x18203bc07701ee 0x20c091807708d6 0x1d6431186f880c3 0x1c540fc80b9020a) (w 0x80c0f7847f0792 0x1d403380610f62 0xbc411e8a0e80ef 0x4d442d899b02a2)) (q (w 0x132c099812f0992 0x20603087b100ea 0x20e12283ff073d 0x1c5426c80cb014d) (w 0x4bc07b8101020e 0x1843d88133026a 0x20404187588183 0x30403087b100ea))) (q (q (w 0x37e0508256819b 0xa1c2bf84750e29 0x37c17680c30502 0x133c06080cd0f36) (w 0x4cc09a812f099a 0x2fc1c440c18eda 0x15fc22383c3017f 0x30c20382810506)) (q (w 0x133425f84cf073e 0x1ec403a877d0e56 0x4bc09a82ed00c2 0x1362061c1330442) (w 0x4bc083827f01ca 0x1843d88133026a 0x30c06f8758819b 0x1e9c3b6879b019a)))))) (q (q (q (q (q (w 0x1d404140c38182 0x9fa066c0610f62 0x1d6406680f708f2 0x4cc09a812f0102) (w 0x30c06087a700c2 0x7fc133845a8103 0x111c23a899b0f4e 0x1a4c09c857f09c6)) (q (w 0xd241e787150502 0x133c264820300ee 0x1843d884cd0996 0x4cc09a812f03aa) (w 0x30603a80670302 0x1d64061c0a10fad 0xf3c344814102c6 0x4bc0ea84b706a2))) (q (q (w 0x19c0c08133026a 0x15ea066c79b00ea 0xb5c1bb81fd10de 0x138c270878d0272) (w 0x1e9c06687bb0b5a 0x1843d884cb0992 0x1e6c03a80670302 0x11d42bf40c18182)) (q (w 0x80c03b87150502 0x231c0ea87bf0182 0x133c264808100ce 0x1ec403a8133099a) (w 0x161a03bc76d00c2 0x1c5203bc07700c2 0x41408086f902ca 0x20603b80610f62)))) (q (q (q (w 0xbb2060c0c500ed 0x16fc1fc878d0822 0x127403087b1063e 0x2040998135025e) (w 0x304033802f0cb2 0xe040b040cd80ea 0x12fc2b885b10a6a 0x1843d8877d0e56)) (q (w 0x20424e81e303aa 0x304033802f0d02 0x1f0a091c0cd00ea 0x33422381230afe) (w 0x30403381e30502 0x1d426684cf0102 0xfa40fa87588103 0x1c542f581010106))) (q (q (w 0x1334267857f053a 0x1dc03087b100ea 0x4d40998081116a 0x65438a40c1825e) (w 0x22e4226845d0f4e 0x1ec416984470182 0x4cc040807700c2 0xc7a066c12f026a)) (q (w 0x1843d880750bd6 0x4bc09a81330102 0x4d42f54123819a 0x2040308133025e) (w 0x40420e87148103 0x1843d8812301ee 0x1e3404088908247 0x33403087b100ea))))) (q (q (q (q (w 0x128c0f1812a8103 0x40406088b90532 0xb4426487150902 0x4d409784cd05a6) (w 0x1843d880750266 0x30609180cd00ee 0x1b6c08383850711 0x33404080c1136e)) (q (w 0x1d403087b100ee 0x218c21d8a1080c3 0x15c04e83b30962 0xf4404e819080eb) (w 0x11a437540778962 0x1fc12280f90d9e 0x19c04283470be2 0x12c400d834b009e))) (q (q (w 0x11c1c8807500ee 0x13c0b840758136 0x26c3aa82430696 0xc5203bc0750dea) (w 0x21cc02382cb06de 0x1d41cd8085000e 0x11e047809d00ee 0x3dc078843b0765)) (q (w 0x4c1b6809d008e 0x152c147404780a6 0x25b203ac5650ad2 0x18409b407780c2) (w 0x30603082e08103 0x228a066c0610b45 0x1844a6412380c2 0xb0c162807c80c3)))) (q (q (q (w 0x286402382ee80fb 0xb0c1628942824b 0xb0c16281ba8257 0x1bb403f8774825f) (w 0x16143bd83690f9e 0x18ac07b82c1057e 0x75415583570672 0x1cdc155812f0f06)) (q (w 0x4ce12281f680ff 0x48a095c4770255 0x166c4f541238a0a 0x13c16282bf0692) (w 0x4aa09ac77f0696 0x4de3b0812b8542 0xf4296882309e5 0x137418082ff0272))) (q (q (w 0x166c315867909ae 0xb0415f834906ae 0x1dd43bf807f058a 0x4d61518137026a) (w 0x12aa0a7c2a306a5 0x5dc25541578326 0xb040ab8781094a 0x1fc09a82a3058a)) (q (w 0x16143c14135826e 0xb143c089a3026f 0xd5c33c87cf0ef6 0x1dd40a7862d0546) (w 0x55e16082bf026a 0x9e40e782810265 0x7b40ab81931282 0xf434987610a8e))))))))) (q (q (q (q (q (q (q (q (w 0x1dd418083490256 0xb1416082bf026a 0x18b403f82a30586 0xfe401d407f829e) (w 0x42c36883791376 0xafc42480ef01ee 0x1fc3a6809f0582 0x4ae2ed85d48077)) (q (w 0x1d3404f80cb0192 0xee01d813380fe 0x15c39b81d30351 0xf401d804f0eea) (w 0x42c36880f71092 0x1d3404f813301de 0x1ae43a6403b80fe 0x10040e2413380fe))) (q (q (w 0x4241a986ed0c86 0xafc1a58133009e 0x4ce01d87770586 0x4d616182bf09c9) (w 0x1ddc1ff803b0eee 0x2794376414f8076 0x1d3415287370802 0x42c053415780fe)) (q (w 0x55c2a283790da2 0xa943b087370192 0x4cc3ba814f0542 0xb0415f803b0eee) (w 0xa3201dc77b0586 0x1cdc2f0877702ae 0xb0415f804f054a 0x4d4053c07f0e9a)))) (q (q (q (w 0xb1412641338202 0x4ca09ac1ed0586 0x29c09a413387fe 0x1dec01d87090202) (w 0x13744068356826b 0x1cda0a7c2c5057e 0x53c3bf88a1093a 0x8d411d823d0272)) (q (w 0x4cc3bb809f026a 0xec3848101014e 0xee3bd807f0e9a 0xa9401d812f026d) (w 0x101437640a78e6e 0x33c3218217038a 0x2403e87790d2e 0x1ddc01d82c3057e))) (q (q (w 0x29c15087610bc2 0x1e0c097807f0e9a 0xc7a004c03b0b0a 0xbc32c81e5070e) (w 0x2415880be8077 0x7640ee829b089e 0x1fe07d81e080fb 0xc7c1ad844f0125)) (q (w 0x29e1e1801a8127 0x34c3a540bf83aa 0x34e41d82a30542 0x2d43b481130d9d) (w 0x34c07b84ed0b3a 0x187432088e30746 0x4be150876f009e 0x13b42b487e90169))))) (q (q (q (q (w 0x1b3c02782a10ac6 0x34c3b781130222 0x28c08e40b58542 0x32c020808d00b2) (w 0x407a85a70b5e 0xf404280290b1e 0x10d4108828d074e 0x1d9c05a87690b3a)) (q (w 0xa9402782dd025e 0x34c07b87210546 0x600482a10ede 0x415080bd0bb9) (w 0x189c06983d7000e 0x615182a10e96 0x8e4167800d1091 0x2020c001013e))) (q (q (w 0x19dc3a34059917e 0x98c39e83a30846 0x25ec03081ed00b2 0x13c09c809b046a) (w 0x1d14020873b0002 0x1cc2a684bb054a 0x2c40004041919e 0x2a413a40598136)) (q (w 0x2b418d80fb054a 0x161418240618082 0x18402080ad0072 0x164131873d0e06) (w 0x32406780b9054a 0x10401c80070002 0x10401c800680c3 0x77c276801080e7)))) (q (q (q (w 0x1843ef4011809e 0x1cfc08986ca811b 0xa9402784350022 0xb7403080ef01ee) (w 0x13c03982a50e8a 0x2b418d8073080a 0x23404d803d0082 0x45c010401180b2)) (q (w 0x415280410072 0x6151801b0022 0x41a940118ba6 0x10600083468073) (w 0xb22027c00106b5 0x166000835f044a 0x872030c00106a1 0x401740738002))) (q (q (w 0x236000845a805f 0x17fa051c39b14a9 0x40de40a98002 0x2c600082ba815b) (w 0x8a205ac0010569 0x411540bd8002 0x3be00082d881a7 0x8b207dc001044d)) (q (w 0x418341178002 0x4be0048182823b 0xc82099c001133d 0x419941358002) (w 0x53e000833c826f 0xd120abc0010685 0x41a441618002 0x596000835682c7)))))) (q (q (q (q (q (w 0x164a0b8c0090c2d 0x240d241798012 0x5fe00485c282fb 0x16320c1c0090b11) (w 0x443a41918012 0x19e0008066832b 0xd8202fc00100bd 0x41c441978002)) (q (w 0x6960008392833b 0x6a600080090cad 0xf220ddc001078d 0x410741bd8002) (w 0x74e00083de838b 0x51a0f0c00107c1 0x40eb41478002 0x79600083e483af))) (q (q (w 0xe7a0fac00107d1 0x419842038002 0x576000815c840b 0x10520e1c0010385) (w 0x416342098012 0x84600084a4841f 0x16aa10bc00107a9 0x4250421d8002)) (q (w 0x8a6000857c844f 0x532115c0010939 0x4241414d8002 0x240008254845b) (w 0x71e00081c68467 0x6da018c0010061 0x2ea004c0090002 0x40e040bb8002)))) (q (q (q (w 0x57e000815e836f 0x4520e0c0010675 0x40b341158002 0x8d6000824882cf) (w 0x49a041c0010105 0x417841278002 0x5ce00081728477 0xaca124c00104bd)) (q (w 0x4011424d8002 0x7de00081f68047 0xbaa0a2c0010289 0x401d42558002) (w 0x1f6000807c8077 0x127a049c0010125 0x95c03340018002 0x96e23c806684af))) (q (q (w 0x9142b3853f0179 0x9761898792817b 0x72c473816d0101 0x20424d88288103) (w 0x54402888230cde 0x5b612886fe8103 0x332040c09b0101 0xc5c0c240a18142)) (q (w 0x1e40f98214819b 0x16f4141824b0aae 0x50c2e5819102fe 0x50e0c1859080f3) (w 0x167c07c82af04d5 0x7e40b180410bde 0x8e018802282ff 0x150a018c23d0385))))) (q (q (q (q (w 0x91c0f0418389a6 0x7ce09c8116830b 0x1ed43b4838b0081 0xed40ba8408842b) (w 0x3c022809d102e 0x1b7408387b282eb 0x3dc0ba80f2848f 0xbf40f24175813a)) (q (w 0x142400684e709d6 0xbd423783f902ea 0x1d94313425f813a 0x27407b812d04be) (w 0xc8c289412d85ea 0x75405681770812 0x1dc01e80410bca 0x17541d5407780f6))) (q (q (w 0x19c006803d013a 0x2740ea862100a2 0x12ec03b80410bca 0x3c239805100ce) (w 0x4b40ba804501ee 0x27407b80f30812 0x1161298066801f 0x92203bc59902b1)) (q (w 0x2760428159055e 0x132096c10b140d 0x1244026c06b0bf2 0x15c02380f280d7) (w 0x6360c6806682eb 0x5720e4c1c900cd 0x13543d9415d850a 0x226c05e82ca8493)))) (q (q (q (w 0xaa05ec7e50bde 0xffc0fa402b855a 0x9860fa878e84bf 0x172131c381009d) (w 0xbc30083590056 0x52a015c06110ee 0x177412640a5814a 0x37606e81448297)) (q (w 0x175203fc25100fd 0x4d43b941458132 0x51422c42678b06 0x9ae2c28792828b) (w 0x3be0ef838501dd 0x4961fc81250bb9 0x9c62c182030ed1 0x131429a4125824a))) (q (q (w 0x5e42eb42758986 0x9440a486ee82f3 0xffc0a280068293 0x5140a48202828b) (w 0xddc0f3414582a6 0xa0c0ee80dc8293 0xe3c1b24279850a 0x13143f9427f85ca)) (q (w 0x9e4093428d8986 0xa5608f81fc84f3 0xa6609381c10ebd 0x7063b881c10ee5) (w 0xa763d1898d08bd 0x110c203854f00f9 0x160c13883c3024e 0x102c0be407d8e96))))))) (q (q (q (q (q (q (w 0x5f2093c681080e 0x7d42df819b080e 0x1d9a0bec28d06ee 0x18043b5872100fa) (w 0x19a03ec02f0d36 0xce413c40df81be 0x1d6c0fc83c3048a 0xbc30087b90e5a)) (q (w 0x82a0cdc1630bde 0x82e1fc828f14ca 0x12400f8095002d 0x7d412887930dfe) (w 0x5e43e820b0ad2 0x2141cd83f907e5 0x4dc2a3820300ea 0x5c3af81f9048a))) (q (q (w 0x27ac370813905ae 0x12dc43e80ef04de 0xbc34d87c70f92 0x5e0b186930b36) (w 0xe5429c81a7010d 0x13b4125824f055a 0x1bdc37286fb003f 0x1c4c00f404984a2)) (q (w 0x20403340758e02 0xcbc28c85328103 0x23743fd891c810f 0x29941f882d70736) (w 0x4a40b880070132 0x158c127851d0a3e 0x58402f823d0b06 0x1a6c2cd86930aca)))) (q (q (q (w 0x58c27683f90c02 0x1c843b781a5005e 0x8aa02fc54b0ed6 0x67204ac1e3003e) (w 0x26601781f5024e 0x3c003840302cd 0x2c60ee80b0824f 0x2c2094c3770ec5)) (q (w 0xac3e440b18482 0x1ac10a402b8f7a 0xe6c212406b8b16 0x59e205826282c3) (w 0x7ec0f8812f0045 0x50413e811709e2 0x1dc43a5876f0ed6 0x8e0b1859b0bde))) (q (q (w 0x6163b781850dd5 0x10e02181910b49 0x48a036c02500da 0x48e192817500ae) (w 0x5d602b83a904a5 0x2a201dc3ff0075 0xbe2054c6cf070a 0x64610b819d01ca)) (q (w 0x171a0cec40d0499 0x13b4225844902ce 0x1e3c3c58787096e 0x1e3a0b3c1630b36) (w 0x14141cc41a5845e 0x15e192805712c6 0x8420eec96300cd 0x1a4c2a3839b088a))))) (q (q (q (q (w 0x60c2b241f182c6 0x60e0fc854b08fa 0x2ea0c2c5c10309 0x1e4c46087ad06f6) (w 0x88c24940bb8dc2 0x12e43348171026a 0x152c0db81c70002 0xe432187730ece)) (q (w 0x5c600980f28003 0x19a0c9c19300cd 0x154033415182a2 0x5560aa806680ab) (w 0x19a028c05100cd 0x73403341b78396 0x54e0a98066838f 0x19a025c04b00cd))) (q (q (w 0x183c03341cb92fa 0x7ee12c8066839b 0x19a055c0ab00cd 0x211c03342038522) (w 0x6be0da81ae8417 0x19a0b4c16900cd 0x150403342119166 0x3960728066842b)) (q (w 0x87210bc61100cd 0x16a4033421d836a 0x5360da814c8447 0x19a117c5e300cd) (w 0x68c03342419312 0x92e14b80668347 0x19a005c00b00cd 0x6d40af41898312)))) (q (q (q (w 0x6d6193806682bf 0x19a062c0c500cd 0x20d4033424d88e2 0x48e091806684a7) (w 0x19a0c8c19100cd 0x514033417582ea 0x15e02b8066828b 0x2052033c00f000d)) (q (w 0x302051c1af0146 0x28e051832504fe 0x10a060c0f707a1 0x19c04c40298052) (w 0x5412540438476 0x7740e5812300c6 0x26bc19281af00ae 0x1f43b440578976))) (q (q (w 0x4e40a0824a80fb 0x66c2f881cf109a 0x7e411080410786 0x1f6110807d0133) (w 0x48e3b4823b0edd 0x1454187845f0a19 0x5dc158850f0a26 0x273405c8273027a)) (q (w 0x1a04326859f010a 0x8dc01c8041026e 0x7e403382450976 0x1f40338123027b) (w 0x15e02b856b048a 0x70c09c81cf036d 0x1f602085f108fa 0x77602981cb848a)))))) (q (q (q (q (q (w 0x1dbc09480430ec5 0x10e122876b0ed2 0x88405f805100f9 0x3dc12640bf848a) (w 0xbec06589cc8477 0x21405f823b0282 0x17c44268245026e 0x2fa11dc1f90082)) (q (w 0x13fc021823b027a 0x1b3a021c0570ad6 0x103419c805781ca 0x784033800701de) (w 0x1dbc3b48123005e 0x25a05fc2210b06 0x96c06d40e5850e 0x26604c80be81df))) (q (q (w 0x1edc3c9817d0f8d 0xbc14486590d02 0x26412280bf044e 0x79204cc04309fe) (w 0x34c14f81050492 0x96c04280db10e6 0x3c07b805301e6 0x1042f8824500ce)) (q (w 0x74a06dc0390c86 0x416122806707fe 0x36c082803508f9 0x91411080410be2) (w 0xd604c8043017e 0x36e02181050131 0xa242a985550011 0x1edc1a0812706e2)))) (q (q (q (w 0x1ca43d787890fb6 0x1a0434d86ab01b6 0x88405f802f0c02 0x2601a80430132) (w 0x44412d40358b0a 0x1b3c055820a8087 0x1b84025807c8133 0x73c0ef809900ba)) (q (w 0xd400482450786 0x2619c802f0c02 0x1a4c2ef81830dfd 0x74c0a7869b0be2) (w 0x7e411b804102c6 0x88412d82fd030a 0x24033800f01ee 0x152c221405d806a))) (q (q (w 0x24743e3407d8ee6 0x7e407c814107a6 0x1a6c0e9807d08fa 0x1a4c02085f1005e) (w 0xd402e824502c6 0x1baa004c00900ce 0x34c0428089042e 0x77c0db86cf0272)) (q (w 0x1042f881c3039e 0x131c2608542806b 0x62c037817880bb 0x34c0138121033e) (w 0x5ec0cc847d01f6 0x9e0ea81150282 0xd40ef804b0d9d 0x4b436740358386))))) (q (q (q (q (w 0x70c383800703be 0xbc3008133006a 0x3dc12d848a80df 0x2ae07b825a8113) (w 0x1ca069c10904b5 0x44408686ff0b32 0x240ee812480e7 0x8a402b40db8442)) (q (w 0x4a4138819d0296 0x6c40db40578ed2 0x11bc0aa805102d2 0x4160ef81c281f7) (w 0x22091c8af0db2 0x4409140fb81f6 0x48e06d82f90442 0x15c091804b0395))) (q (q (w 0x3ec00380db0442 0x73c0ef809881b7 0x43412940998786 0x1664122822681f7) (w 0x36e06d858501f6 0x160c06d8035000d 0x43420e40db8442 0x56c08f80dc81f7)) (q (w 0x70c23e82850506 0x17402085f1044e 0x9140fc81630d26 0x2426880db01bb) (w 0x3dc0a780ee81b7 0x3be04481f900ce 0x1614000412381b6 0x19c26884ff01f6)))) (q (q (q (w 0x2406d876b0246 0x48c12d801c8247 0x93200ec0db01ee 0x7e41228137010a) (w 0x7406d812381ee 0x1c6c07f86e0803b 0x39e073870e81b7 0x1d9a07fc3390039)) (q (w 0x125c03680a3011a 0xd3c2d880ad0ec6 0x6a40d3819f044a 0x84c27b808b0536) (w 0x1a042f28693017a 0x7dc367815703ca 0x404017804102c6 0xba40ea8135020e))) (q (q (w 0x1c843b585dd0ed2 0x19c007801d0012 0x822036c24501fe 0xeec13982b10372) (w 0x17408f89cd0172 0x1a4c042808b08fa 0x1040b181370be2 0x1b4051c1f900ce)) (q (w 0x1b612280ff003a 0x16142cc80fb0001 0x2426884ff03ee 0x1b412280ff00ce) (w 0x28c00e81d50ed6 0x607f801d048a 0x2e406580e502b1 0x45c04289ed0013)))))))) (q (q (q (q (q (q (q (w 0x1042f880450272 0x7602981f90002 0x9cc05c801313d9 0x4e117817707b2) (w 0x760008053003a 0x1ed43c8817d0f89 0x1b601786810cb2 0x1a004c009087d)) (q (w 0x22051c1910232 0x58c34985470736 0x28c12a400983f2 0x12dc004844708ea) (w 0x1804110806d0336 0x742b5802f0cb2 0x50a004c001017e 0x47c03881d90506))) (q (q (w 0x11f407c81c3044e 0x7e402e80410be2 0x180405881630d26 0x3342af8071805e) (w 0xbc32c81670952 0x58c34985430a8e 0x12dc030868903f2 0x28c04182210336)) (q (w 0x1c2051c02f0cb2 0x22bc3c48071819a 0x66c25b85470146 0x58c349822100da) (w 0x240fc80610d12 0x2fc000856b003a 0x2e406580768013 0x11404281f2803b)))) (q (q (q (w 0x116000805313da 0x1b62a3830f02c1 0x91400b81830335 0x17c4017869b0442) (w 0x40b186930082 0xdf200bc0bf0012 0x1edc29583ef00da 0x1a4c00e8017035a)) (q (w 0x4030868902c6 0x1b600480bf03f2 0x2fc00080530025 0x5c10d401380da) (w 0x2403680130056 0x40308689017e 0x4e05c809c8013 0x3dc02881e901e6))) (q (q (w 0x4c0784017801e 0x10ba009c0f701e6 0x4c01e804b05f2 0x1a4c01c862d0a4a) (w 0x5c0fc800f02c6 0x2407b808902ea 0x5e2c280098002 0x61a036c293090d)) (q (w 0x89c0de823f03b2 0x5cc4d1802d00da 0x1dc405880170ee6 0x18043b5876f0ba2) (w 0x40308689005e 0x17c400e8044805b 0x5c01681f90082 0x1f1c25786dc808b))))) (q (q (q (q (w 0x694122807080db 0x12dc2a380610d12 0x1c60fc81630d26 0x740c4802b00da) (w 0x400b80450012 0xd740394045805a 0x400b8175045e 0xb40fc80450012)) (q (w 0x884038819a8013 0x400b80090056 0xdec0744009805a 0x4c01e804b05be) (w 0x166c01c862d0b66 0x58c349800f00ce 0x1f2009c1f90002 0xbc34d82210b06))) (q (q (w 0x40ba402b802e 0x74145402d81ee 0x1042f8824501f2 0x5e00480170056) (w 0xb40fc80130a49 0x3c01581630d26 0x260008009002e 0x8340cb40138672)) (q (w 0x7f41ed812f0a8e 0x50449784f10116 0x174413e87710046 0x1794110876b0ede) (w 0x58c349859b0082 0x9a00bc0090002 0xbc30087c5048a 0x402085f10bca)))) (q (q (q (w 0x16c0bf401d8012 0x74011c181057a 0x240098067002e 0x5ac2c280568013) (w 0x8842c18035000e 0x4e0048001097a 0x4c00bc4d101b9 0x161404440138012)) (q (w 0x1baa009c0130246 0xd8c12186cf0bf2 0xbc340876900de 0x4c3b980010ee2) (w 0x5c004401d8132 0x3540dd4009803a 0x15b415883f9088e 0x3dc11081c104ce))) (q (q (w 0x24077802f0d56 0x4c3b980010ee2 0x4c09180088027 0x4e09082948013) (w 0xa200bc3390011 0x146c0568507069e 0x153c045829b025e 0x4542b380bd09ee)) (q (w 0x8842c185dd076e 0x1a6c340860102c6 0x1a2402085e5005e 0x43b8876b00c2) (w 0x404083876903aa 0x15ac033800f0ed2 0x179400980170b0a 0x50a007c0090082)))))) (q (q (q (q (q (w 0xa0c142808b0276 0x7bc012817f03fa 0x1340358181057a 0x58c349805d0bca) (w 0x19c000804103f2 0x4c007858503aa 0x5c00480410bca 0x74419a8232801f)) (q (w 0x14c428b85830ada 0x1dac3b8877303aa 0xbc35586810442 0x1042f28013001e) (w 0x26fa00ec0090002 0x40178601048a 0x5c011801d001e 0x7406b8009003a))) (q (q (w 0x1042f8859f002e 0x40c37f40018012 0x26c12b40098dc2 0x6a007c0010036) (w 0x9a422f40178002 0x58c34980390c9a 0x761d180610d12 0x8e36785630209)) (q (w 0x1ecc012c16f0129 0xbc34087690f5e 0x9e02085e50026 0x53410e856b0091) (w 0x3cc08581090076 0x27b406880a1000e 0xbc34080270136 0x3c27f84bb035e)))) (q (q (q (w 0x27b2013c053002e 0x6bc00b809b0d22 0x14c013800f0976 0x26c18680f2804f) (w 0x9e013801701ee 0x6040e2836f0261 0x1ed40ea820513d6 0x9c3b487b30a56)) (q (w 0xa600781630b36 0x1ef43b880250f89 0x1794009802f0d02 0xdfc2e640258082) (w 0x44c01181d5029a 0x8e0798685108a 0x7543b4837f0e21 0x10ec4b2836f009e))) (q (q (w 0x46c47980cb07f2 0x27b400780c30822 0x17e4054402b8136 0x7f2016c22b0ac6) (w 0x10cc0f6822b040e 0xac014802d0302 0x179401380250046 0x2e4029800f0082)) (q (w 0x76c00b809b13da 0xcdc0d04023802e 0x150c2ae8683045a 0x994335867d0972) (w 0x179434981470b2e 0xa1412786010d02 0xbc02081630506 0x960ea81e30456))))) (q (q (q (q (w 0x8ac2f2828302b9 0x9e0ea804103c6 0x8e00b86270045 0xa62a6823d0455) (w 0xbe40f085f90911 0x51400883ff0f1e 0x5c06f80070046 0x5c06f800704be)) (q (w 0xb604882168057 0xd600080df0ea9 0x21b437a82510ad1 0x6fc3ed86d9005a) (w 0x1e2400087550c4e 0x1c017869b0d02 0xae0158023006a 0x98448e826f003d))) (q (q (w 0x541cd83f507f2 0x1a4c2cd81e30a16 0x9d413681ed02c6 0x4c0ea802f0d02) (w 0x8e409c80410bca 0x153404f822b047a 0x5c011822b047a 0x17e417c40158056)) (q (w 0x8c0158011086e 0xac0a48015000e 0x9c0c080248023 0x43b187230f16) (w 0x4426881490046 0x75418e40118056 0x9e04f8015807a 0x4240d5801f0049)))) (q (q (q (w 0x1d5412886f50122 0x5bc0ea87290f5e 0x8dc340822b0082 0x1da40f182870e22) (w 0x46000802b0022 0x96008805f0831 0x25c0de807f018d 0x180400880430b32)) (q (w 0x4407d8585046e 0x26c105402b804a 0xae00b80110056 0x1dba016c0df002d) (w 0xce01187630066 0x69c1c1831900f1 0x6f429c801d010e 0x83c25b826f072a))) (q (q (w 0x1b4c3c8878703be 0x238c03080230002 0x1f44020860b0cf2 0x760b2880d09da) (w 0x20400e84a700d1 0x59440688e309da 0x34c37d401d8416 0x70c0de825111b2)) (q (w 0xcc00e86dd03be 0x760b288e30416 0xd63c3818f0925 0xd416e85df07c5) (w 0x2140488035821e 0xb400385e7003a 0xe40b186430d26 0x5c01180110056))))))) (q (w 0x77c1ac826a803b 0x5a015c0230da6 0x1732016c0110cf6 0x9c29088170d0a) (w 0x7400b8011013e 0x4f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523767),(2,117661637238967),(3,1753174),(4,1134990678645768225),(5,129205166858286),(7,1523758),(8,15033909280),(9,20267261987),(10,15975704609037249536032),(11,1523894),(12,85772108693537),(13,1490998),(14,126456319819808),(15,911161349525621605197890920482),(16,1040449174217523246),(17,1695930),(18,126456319918112),(19,130874706443933692847194140),(20,127005874315296),(21,8301872581870061314080),(22,12483436576),(23,413),(24,12415533088),(25,1657451119192965178),(26,846820508149572248926067286038),(27,10738679961),(28,428),(31,1008919575892967457),(32,432),(35,14161666199),(38,128657893703713),(40,1171502),(42,13892706350),(44,846783329437295936797848035379),(50,981870490875019297),(51,704545),(54,9298194920235592015904),(58,911171021596274821332981981212),(61,123155504037921),(65,53332152868896),(70,50583642497050),(73,8043708210992822616093),(74,911161349525621605196951207968),(75,1277980),(82,114860718573288765645922333),(83,12214206496),(85,10268033057),(86,1360113478899417102),(89,12282109985),(90,175925887434800),(93,623991301078167736560466616407),(94,1896063827473522710),(96,1261601),(97,119861197529271),(98,14429937710),(109,1134992877669023777),(112,100616052613262),(113,1135030266030686301),(115,981870490338148385),(117,981870487184031777),(118,103371275130819516299927622),(126,120410886193339),(140,1585320401323089952),(142,68722698223645),(149,981902928750502038),(153,1441220603993653277),(159,1135020366264647741),(168,12282290222),(169,127005875298350),(175,1360166255457517582),(177,420),(178,424),(182,138548666662969),(183,68723436544032),(184,13355974798),(196,123705394077742),(198,102815948431406),(201,129205167022126),(202,463920795304517711),(209,12550856750),(218,15503540270),(225,3758489632),(226,58830784905258),(227,93469629595694),(228,1058448728111824942),(230,1053962173465280558),(235,57179906629649),(241,4026916896),(243,53331683041312),(244,1053962723690922138),(248,8080367517457847828522),(250,53332220174368),(253,8670987648019868377134),(255,13651072556336153288754),(256,1135000575055970365),(257,114363102445614),(264,113811266027566),(266,1062978719843835950),(268,102816552403098),(270,79168864116768),(271,13872654188542725644316),(273,1058455326389551150),(275,4026990624),(277,3758481440),(282,100065759068192),(283,3383355),(288,1135036313881763886),(291,1035951069262037025),(293,113811265994798),(294,10738647086),(302,9298086822849754652747),(314,24696889392),(332,11807051214342949666848),(334,856722215075089785954895585306),(339,3800421136337515970574),(348,11806735941475158581280),(365,123707273257017),(380,123159127916625),(381,1035951070067343393),(382,12215058489),(385,1135030261869445181),(389,1441220604195176496),(415,123707608768662),(422,100065222270992),(428,68723436552224),(464,120409141239978),(474,123155772473377),(479,927827291655487521),(488,1310874),(499,30789479956497),(510,206716575481912),(555,968376736571383963),(559,1558295504688332826),(561,10738679953),(595,1612347497383649359),(605,1884387),(669,3506223),(670,702640715096104976),(678,15503655095),(695,12282232977),(729,108207494967683582631034959),(735,1585320401323024416),(743,123155772538913),(748,1053962173465026702),(754,3547439),(764,1253521),(773,3547457),(787,15503671479),(801,3514711),(806,3514715),(833,202317388120111),(841,3449203),(1030,3481959),(1058,123705327009934),(1076,3514721),(1081,123159664853081),(1091,3481903),(1101,3449175),(1111,123157516910649),(1121,100616052621465),(1136,116560246309013),(1137,3481969),(1140,128658296356969),(1145,12483748006),(1151,1053962723422486682),(1166,203418040418354),(1211,123709890445454),(1270,13892796566),(1284,12550668445),(1302,12282380454),(1319,13892845722)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2520105 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xae012802b0021 0x43423580cb01d9 0xec25380748077 0x1614036403b85ba) (w 0xd64008802b0076 0x59440682370d02 0x9c00380390c86 0x7540e1821d050e)) (q (w 0xb40128041003a 0x9e04f812a804b 0x238c03680bb003d 0x9d4115858502ca) (w 0x221c00981d511c6 0x78c0b7802302ca 0x7400b8027000e 0x59447180330022))) (q (q (w 0x23ca008c025005a 0x7600b801102a6 0x7400b80290021 0x44059801a8023) (w 0x75415340178002 0xbe4070803d00a2 0x8c01f807b048e 0x4400d806701ee)) (q (w 0x23ca00ec0170002 0x38401e815f0272 0x4008801b01ee 0x1bbc27681d6803f) (w 0xc2c12886fb0d8e 0x1804019801f0012 0x59401788e3110e 0x75400880230b0a)))) (q (q (q (w 0x189c00e800f002e 0x1ea000c0010036 0x8d2004c0f70ade 0x9141fe400f839e) (w 0x1a6c3ae87c911d2 0x8640004011805e 0x7625b87c6802f 0x200fc1930001)) (q (w 0x9dc0004023819e 0x9e0648000804b 0x2014c27b0001 0xe84000402b831a) (w 0xce0fd8000805b 0x201dc4570001 0x724000403f842a 0x11611180008087))) (q (q (w 0x2024c2410001 0x14000404b8346 0x2e0058000800b 0x2027c0fd0001) (w 0x31400040579412 0x86010800080b7 0x89a000c33f0001 0x1764125405d915e)) (q (w 0x16cc3c3405580aa 0xce25d803280bf 0x18604981f50e15 0x1a6011801f002d) (w 0xffc08c80bd0cb9 0x11c00d843f088e 0x8c00389ed010a 0x1a401181e900b6))))) (q (q (q (q (w 0x5dc0e2406b80b6 0xa04027802d061e 0x1ac3d987b500ba 0x7a2016c05b00d2) (w 0x1a401680f7149e 0x3ca016c05b0046 0x80c00581eb00c6 0x14c0d980450086)) (q (w 0x7c01f80330422 0x73c053401f8976 0xce016801f00aa 0x16c00380830035) (w 0x7fc1d18058807f 0x1ed4021c78905ba 0xfc3aa87b30f46 0xcc0b1889b0d26))) (q (q (w 0x16c016801f000e 0x14c0b881cc8067 0x3ac1ff8194807f 0x3dc02b82fb077e) (w 0xcc07b803f000e 0x116016805b003e 0x1143d980430f45 0xfc0b1889b0d26)) (q (w 0xcc02680f70036 0x16c003802d003e 0x3cc005803e8037 0x14407a400b80a6) (w 0x12c00d402d8136 0x7c448e801c8037 0xa64140802903da 0x1a4c01786010022)))) (q (q (q (w 0x1614024401d82c6 0x5a014c01b0976 0x11c21f403382ee 0x8c02989ed12ee) (w 0x5dc1cd801c807f 0x161401f801711fe 0x5e00d80230052 0x2c088800f00a9)) (q (w 0x115412e400f803e 0x9c046845f012e 0x4cc10f401d8172 0x2ec088810d05b6) (w 0x17c00e818907a2 0x1a6c326880d001e 0xbc01c81650c02 0x5c00f85850022))) (q (q (w 0x3e02d80070036 0x2ac00740118182 0x9340428034802f 0x3dc00580390c86) (w 0x5c0088023001e 0xb4003c05b000e 0x5440128a2c8017 0x71a005c0070016)) (q (w 0x1c0a8800b00a2 0x1c01581b4800f 0x1e003805b0042 0x2e0b288870159) (w 0x3e26184c50d05 0xbc34080950f65 0x5e019800a8023 0x78c09f85bf0605)))))) (q (q (q (q (w 0x6e071803910d2 0x10404d801501e9 0x75400b4015800e 0x1c07b80f1007a) (w 0xed42fc85ce802f 0xbf4115401d804e 0x8ac0f388ae803f 0x17e41c2834c8043)) (q (w 0x7541158235115e 0x54010c0070042 0x96018803a802b 0x21cc2fc82f903cd) (w 0xa74008402980c2 0x3c2a680290f2e 0x1a0411e856b0026 0x70c00d864d0bca))) (q (q (w 0x9401c8041005e 0x8405c800703aa 0x3e00a8023004e 0x8c00780c30009) (w 0x5a002c021002a 0x22007c005003a 0x7400780f71186 0x262c28005800a)) (q (w 0xf9c113853d0dc1 0x118a008c2fd001f 0x2400840138226 0x4c00383d1021a) (w 0x5dc1004011800a 0x16140ea821d0016 0x3d401e80010026 0x1c00280110136)))) (q (q (q (w 0x1408880368003 0x7a000c0c10002 0x1408980070ade 0x182c06c80b48017) (w 0x25c020808d03aa 0x15bc17e806500ce 0x1400381130016 0x401180270172)) (q (w 0x3c08e816c8017 0x9c00c81d5012e 0x4003800b0012 0xae415680a68017) (w 0x46020860b001e 0x36c07380a5012d 0x1934355801380ce 0x4629d802f0022))) (q (q (w 0x2bc118841b11c1 0x4c0074015816e 0x19343558015047a 0x34008853b005e) (w 0x23c2fc88450006 0x8c01380070012 0x1400581110002 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  intro h32 h55 h56 h57 h59 h60 h61 h67 h69 h73 h79 h95 h96 h97 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u121 := (R u57 Z2912 57)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2520105 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z1262,Z2230,Z3614⟩,⟨(R (R Z509 u66 66) u73 73),Z1500,Z2377,Z3826⟩,⟨(R u32 Z793 32),(R u98 Z1827 98),Z2706,Z3941⟩,⟨Z1038,(R u56 Z2028 56),(R u63 Z3246 63),Z4093⟩⟩,⟨⟨(R Z193 u66 66),Z1341,Z2276,Z3665⟩,⟨(R u67 Z558 67),(R u63 (R u32 Z1557 32) 63),(R Z2460 u64 64),Z3861⟩,⟨(R u18 (R u1 Z836 1) 18),Z1881,Z2778,Z3985⟩,⟨(R u18 Z1083 18),(R u57 Z2070 57),Z3341,Z4123⟩⟩,⟨⟨(R (R Z321 u3 3) u15 15),(R u32 Z1399 32),(R (R Z2326 u111 111) u125 125),Z3721⟩,⟨Z637,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2551 18) 34),Z3884⟩,⟨Z935,(R u98 Z1938 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4026⟩,⟨(R Z1155 u55 55),(R u98 Z2145 98),Z3491,Z4151⟩⟩,⟨⟨Z397,(R (R Z1446 u96 96) u124 124),Z2351,Z3762⟩,⟨Z720,(R Z1770 u3 3),(R (R Z2641 u119 119) u123 123),Z3917⟩,⟨(R u18 Z985 18),Z1988,(R u60 Z3091 60),Z4051⟩,⟨Z1211,(R Z2193 u59 59),Z3540,Z1211⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R u18 Z1290 18),(R u60 Z2239 60),Z3618⟩,⟨Z522,(R u32 Z1504 32),(R u63 Z2394 63),Z3830⟩,⟨(R u79 Z804 79),(R u98 Z1837 98),(R (R Z2726 u55 55) u61 61),Z3947⟩,⟨Z1046,Z2039,Z3317,Z4105⟩⟩,⟨⟨(R u1 Z207 1),(R Z1364 u59 59),Z2283,Z3683⟩,⟨Z590,(R u63 Z1568 63),(R u128 Z2477 128),Z3868⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1901 u69 69) u97 97),(R Z2800 u120 120),Z3999⟩,⟨(R u82 Z1103 82),(R u57 Z2083 57),Z3397,Z4127⟩⟩,⟨⟨(R u67 Z333 67),(R u32 Z1406 32),Z2330,Z3737⟩,⟨(R u79 Z647 79),(R u98 Z1735 98),(R u98 (R u82 Z2577 82) 98),Z3896⟩,⟨Z948,Z1955,Z2965,Z4033⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2154 98),Z3498,Z4161⟩⟩,⟨⟨(R u1 Z414 1),Z1464,Z2358,Z3773⟩,⟨(R u79 Z755 79),Z1780,(R (R Z2646 u119 119) u123 123),Z3923⟩,⟨(R u82 Z998 82),(R (R Z2008 u111 111) u119 119),(R (R u60 (R Z3096 u59 59) 60) u64 64),Z4056⟩,⟨(R (R Z1233 u96 96) u120 120),Z2200,Z3564,(R (R Z1233 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u18 Z1302 18),Z2250,Z3633⟩,⟨(R u79 Z544 79),(R u32 Z1512 32),Z2435,Z3835⟩,⟨(R u79 Z810 79),Z1854,(R (R Z2750 u119 119) u125 125),Z3952⟩,⟨Z1058,Z2046,Z3323,Z4109⟩⟩,⟨⟨Z249,(R Z1388 u95 95),(R Z2299 u61 61),Z3691⟩,⟨Z613,(R u32 Z1620 32),(R u128 Z2481 128),Z3876⟩,⟨(R u82 Z910 82),(R u34 Z1910 34),(R u56 Z2878 56),Z4015⟩,⟨(R u82 Z1114 82),(R (R (R Z2115 u73 73) u97 97) u121 121),Z3434,Z4134⟩⟩,⟨⟨(R u79 (R u67 Z343 67) 79),(R u60 (R u32 Z1413 32) 60),Z2335,Z3745⟩,⟨(R (R Z669 u69 69) u73 73),(R u98 Z1740 98),Z2594,Z3904⟩,⟨(R u67 Z960 67),Z1969,(R u57 Z2971 57),Z4039⟩,⟨(R u56 Z1189 56),Z2172,Z3510,(R u56 Z1189 56)⟩⟩,⟨⟨(R u1 Z421 1),(R Z1472 u61 61),Z2363,Z3787⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u67 Z1790 67),(R u56 Z2654 56),Z3929⟩,⟨(R u82 Z1010 82),(R u56 Z2014 56),Z3197,Z4060⟩,⟨(R u57 Z1239 57),(R (R Z2219 u111 111) u123 123),Z3579,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨Z158,(R u82 Z1319 82),Z2258,Z3641⟩,⟨Z548,(R u32 Z1516 32),Z2453,Z3854⟩,⟨Z818,Z1872,(R u56 Z2756 56),Z3956⟩,⟨(R (R Z1074 u69 69) u81 81),(R Z2063 u120 120),Z3331,Z4116⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1392 u95 95) u123 123),Z2311,Z3703⟩,⟨Z618,(R (R u32 Z1630 32) u64 64),Z2511,Z3880⟩,⟨Z917,(R u34 Z1922 34),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z4022⟩,⟨Z1141,(R u34 Z2122 34),Z3456,Z4141⟩⟩,⟨⟨Z353,(R Z1441 u96 96),Z2343,Z3758⟩,⟨Z687,Z1751,(R (R Z2616 u55 55) u59 59),Z3909⟩,⟨Z970,(R Z1982 u55 55),Z2984,Z4043⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2183,Z3525,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨Z469,(R (R Z1495 u95 95) u125 125),Z2368,Z3806⟩,⟨Z788,(R u34 Z1801 34),(R (R Z2694 u120 120) u124 124),Z3933⟩,⟨Z1025,Z2020,(R (R Z3201 u61 61) u64 64),Z4083⟩,⟨(R u57 Z1248 57),Z2223,Z3594,(R u57 Z1248 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R (R (R Z1285 u73 73) u81 81) u121 121),(R u60 Z2231 60),Z3615⟩,⟨(R (R Z510 u66 66) u73 73),(R u32 Z1501 32),(R u63 Z2385 63),Z3827⟩,⟨(R u32 Z794 32),(R u98 Z1828 98),(R (R Z2721 u55 55) u61 61),Z3943⟩,⟨Z1039,(R u56 Z2030 56),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4101⟩⟩,⟨⟨(R u1 Z201 1),Z1344,Z2277,Z3670⟩,⟨Z565,(R u63 (R u32 Z1560 32) 63),(R u128 Z2473 128),Z3862⟩,⟨(R u18 (R u1 Z838 1) 18),Z1886,Z2787,Z3993⟩,⟨(R u18 Z1087 18),(R u57 Z2076 57),Z3352,Z4124⟩⟩,⟨⟨(R (R Z322 u3 3) u15 15),(R u32 Z1400 32),(R Z2327 u125 125),Z3722⟩,⟨Z638,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2557 18) 34),Z3885⟩,⟨(R Z938 u3 3),(R u98 Z1942 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4027⟩,⟨Z1158,(R u98 Z2148 98),Z3493,Z4152⟩⟩,⟨⟨Z399,Z1447,Z2354,Z3763⟩,⟨Z722,Z1777,(R (R Z2642 u119 119) u123 123),Z3918⟩,⟨(R u18 Z986 18),Z1991,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4053⟩,⟨Z1214,(R Z2195 u59 59),Z3542,Z1214⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u18 Z1293 18),(R u60 Z2240 60),Z3619⟩,⟨Z528,Z1507,(R u63 Z2396 63),Z3831⟩,⟨(R u79 Z805 79),(R u98 Z1838 98),Z2745,Z3949⟩,⟨Z1048,Z2041,Z3318,Z4106⟩⟩,⟨⟨(R u1 Z211 1),(R Z1366 u59 59),Z2287,Z3684⟩,⟨Z609,(R u63 Z1571 63),(R u128 Z2478 128),Z3873⟩,⟨(R u82 Z906 82),(R (R Z1903 u69 69) u97 97),(R Z2805 u120 120),Z4002⟩,⟨(R u82 Z1107 82),Z2086,Z3399,Z4128⟩⟩,⟨⟨(R u79 Z334 79),(R u60 (R u32 Z1407 32) 60),Z2331,Z3738⟩,⟨(R u79 Z648 79),(R u98 Z1736 98),(R u98 (R u82 Z2583 82) 98),Z3900⟩,⟨Z950,Z1958,(R u60 (R u57 Z2966 57) 60),Z4034⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2161 98),Z3500,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z415 1),(R Z1469 u61 61),Z2359,Z3774⟩,⟨(R u79 Z761 79),(R u67 Z1781 67),Z2647,Z3924⟩,⟨(R u82 Z1000 82),(R (R Z2009 u111 111) u119 119),Z3177,Z4057⟩,⟨(R (R Z1234 u96 96) u120 120),Z2205,Z3572,(R (R Z1234 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u18 Z1306 18),Z2253,Z3635⟩,⟨(R u79 Z545 79),(R u32 Z1513 32),Z2446,Z3837⟩,⟨(R u79 Z812 79),Z1866,(R (R Z2752 u119 119) u125 125),Z3953⟩,⟨Z1064,Z2052,Z3325,Z4113⟩⟩,⟨⟨Z261,(R (R Z1389 u95 95) u123 123),(R Z2300 u61 61),Z3694⟩,⟨Z614,(R u32 Z1623 32),(R Z2483 u111 111),Z3877⟩,⟨(R u82 Z912 82),(R u34 Z1911 34),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4017⟩,⟨(R u82 Z1115 82),(R (R (R Z2116 u73 73) u97 97) u121 121),Z3439,Z4135⟩⟩,⟨⟨(R u79 (R u67 Z344 67) 79),(R u60 Z1414 60),Z2337,Z3749⟩,⟨Z671,(R u98 Z1742 98),Z2598,Z3906⟩,⟨Z961,Z1973,(R u60 Z2977 60),Z4040⟩,⟨(R u32 Z1190 32),Z2174,Z3517,(R u32 Z1190 32)⟩⟩,⟨⟨(R u1 Z423 1),(R Z1473 u61 61),Z2364,Z3789⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u67 Z1791 67),(R u60 Z2656 60),Z3930⟩,⟨(R u82 Z1011 82),Z2016,(R (R Z3198 u61 61) u64 64),Z4064⟩,⟨Z1241,(R Z2220 u123 123),Z3589,Z1241⟩⟩⟩,⟨⟨⟨Z159,(R u82 Z1322 82),Z2262,Z3644⟩,⟨(R u79 (R u67 Z555 67) 79),Z1525,(R Z2456 u64 64),Z3858⟩,⟨Z821,Z1874,(R u56 Z2757 56),Z3960⟩,⟨Z1076,Z2064,Z3333,Z4117⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1393 u95 95) u123 123),Z2320,Z3716⟩,⟨Z625,(R (R u32 Z1631 32) u64 64),(R (R (R Z2538 u81 81) u97 97) u121 121),Z3881⟩,⟨Z922,(R u98 Z1932 98),(R u57 Z2920 57),Z4023⟩,⟨(R Z1151 u55 55),(R u34 Z2125 34),Z3458,Z4142⟩⟩,⟨⟨Z362,(R (R Z1442 u96 96) u124 124),Z2344,Z3759⟩,⟨Z694,Z1752,(R (R Z2619 u55 55) u59 59),Z3911⟩,⟨(R u18 Z971 18),(R Z1983 u55 55),(R u60 Z3085 60),Z4044⟩,⟨(R u32 Z1199 32),Z2185,Z3536,(R u32 Z1199 32)⟩⟩,⟨⟨Z471,(R (R Z1496 u95 95) u125 125),Z2369,Z3813⟩,⟨(R u32 Z789 32),(R u34 Z1810 34),(R (R Z2695 u120 120) u124 124),Z3934⟩,⟨Z1027,(R u56 Z2021 56),(R Z3203 u64 64),Z4085⟩,⟨(R u57 Z1251 57),(R u60 Z2226 60),Z3596,(R u57 Z1251 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R (R (R Z1286 u73 73) u81 81) u121 121),(R u60 Z2233 60),Z3616⟩,⟨Z512,(R u32 Z1502 32),(R u63 Z2388 63),Z3828⟩,⟨(R u32 Z796 32),(R u98 Z1829 98),(R (R Z2722 u55 55) u61 61),Z3944⟩,⟨Z1043,(R u56 Z2031 56),(R u128 (R u127 Z3293 127) 128),Z4103⟩⟩,⟨⟨(R u1 Z205 1),Z1355,Z2278,Z3680⟩,⟨Z569,(R u63 (R u32 Z1562 32) 63),(R u128 Z2475 128),Z3864⟩,⟨(R u18 (R u1 Z840 1) 18),Z1892,Z2788,Z3995⟩,⟨(R u18 Z1089 18),Z2077,Z3384,Z4125⟩⟩,⟨⟨(R u79 (R u67 Z331 67) 79),(R u60 (R u32 Z1401 32) 60),(R (R Z2328 u111 111) u125 125),Z3733⟩,⟨(R Z639 u15 15),(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2560 18) 34),Z3886⟩,⟨(R Z940 u3 3),(R u98 Z1943 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4028⟩,⟨(R Z1176 u95 95),(R u98 Z2151 98),Z3495,Z4153⟩⟩,⟨⟨Z401,Z1452,Z2356,Z3764⟩,⟨(R u79 Z751 79),Z1778,(R Z2644 u123 123),Z3920⟩,⟨Z995,(R (R Z2005 u111 111) u119 119),(R (R u60 (R Z3093 u59 59) 60) u64 64),Z4054⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z2196 u59 59),Z3543,(R (R Z1230 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u18 Z1297 18),(R u60 Z2242 60),Z3620⟩,⟨(R (R Z533 u3 3) u15 15),Z1509,(R u63 Z2399 63),Z3832⟩,⟨(R u79 Z807 79),(R u98 Z1839 98),(R (R Z2747 u119 119) u125 125),Z3950⟩,⟨Z1051,Z2042,Z3319,Z4107⟩⟩,⟨⟨(R u1 Z213 1),(R Z1367 u59 59),Z2294,Z3686⟩,⟨Z610,(R u32 Z1617 32),Z2479,Z3874⟩,⟨(R u82 Z907 82),Z1905,(R u56 Z2871 56),Z4005⟩,⟨(R u82 Z1108 82),Z2091,Z3412,Z4132⟩⟩,⟨⟨(R u79 Z335 79),(R u32 Z1411 32),Z2332,Z3739⟩,⟨Z654,(R u98 Z1737 98),(R u98 (R u82 Z2586 82) 98),Z3901⟩,⟨(R u67 Z951 67),Z1960,(R u60 (R u57 Z2968 57) 60),Z4036⟩,⟨(R (R Z1181 u95 95) u119 119),Z2170,Z3505,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z417 1),(R Z1470 u61 61),Z2361,Z3784⟩,⟨(R (R u79 Z772 79) u111 111),(R u67 Z1782 67),(R u60 (R u56 Z2652 56) 60),Z3926⟩,⟨(R u82 Z1007 82),(R (R Z2010 u111 111) u119 119),Z3194,Z4058⟩,⟨Z1235,Z2211,Z3574,Z1235⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1311,Z2254,Z3637⟩,⟨(R u67 Z546 67),(R u32 Z1514 32),Z2448,Z3839⟩,⟨Z814,Z1867,Z2753,Z3954⟩,⟨(R (R Z1070 u69 69) u81 81),Z2055,Z3327,Z4114⟩⟩,⟨⟨Z262,(R (R Z1390 u95 95) u123 123),(R Z2302 u61 61),Z3697⟩,⟨Z615,(R (R u32 Z1628 32) u64 64),Z2488,Z3878⟩,⟨(R u82 Z914 82),(R u34 Z1916 34),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4018⟩,⟨Z1129,Z2117,Z3445,Z4136⟩⟩,⟨⟨(R u67 Z345 67),Z1423,Z2339,Z3752⟩,⟨Z674,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2604,Z3907⟩,⟨(R u67 Z962 67),Z1976,(R u60 Z2978 60),Z4041⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2175,Z3521,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R u1 Z426 1),Z1479,Z2365,Z3801⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u67 Z1792 67),(R u60 (R u56 Z2664 56) 60),Z3931⟩,⟨Z1021,(R u56 Z2017 56),(R (R Z3199 u61 61) u64 64),Z4079⟩,⟨(R u57 Z1242 57),(R (R Z2221 u111 111) u123 123),Z3591,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R u82 Z1325 82),Z2267,Z3649⟩,⟨(R u79 (R u67 Z556 67) 79),Z1536,(R Z2458 u64 64),Z3859⟩,⟨(R Z829 u96 96),Z1877,(R u56 Z2767 56),Z3981⟩,⟨(R u18 Z1077 18),Z2065,Z3335,Z4118⟩⟩,⟨⟨Z300,Z1394,(R (R Z2323 u111 111) u125 125),Z3718⟩,⟨Z627,(R (R u32 Z1632 32) u64 64),(R (R (R Z2539 u81 81) u97 97) u121 121),Z3882⟩,⟨Z924,(R u98 Z1936 98),(R u57 Z2921 57),Z4024⟩,⟨(R Z1153 u55 55),(R u34 Z2128 34),Z3488,Z4143⟩⟩,⟨⟨Z377,(R (R Z1443 u96 96) u124 124),Z2345,Z3760⟩,⟨Z695,Z1763,(R (R Z2620 u55 55) u59 59),Z3912⟩,⟨(R u18 Z972 18),(R Z1984 u55 55),(R u60 Z3086 60),Z4045⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2188,Z3538,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R Z484 u2 2),(R (R Z1497 u95 95) u125 125),Z2370,Z3817⟩,⟨Z790,(R u34 Z1811 34),(R (R Z2699 u120 120) u124 124),Z3935⟩,⟨Z1032,(R u56 Z2025 56),(R u128 Z3218 128),Z4088⟩,⟨(R u57 Z1254 57),Z2228,Z3602,(R u57 Z1254 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1288,(R u60 Z2235 60),Z3617⟩,⟨Z516,(R u32 Z1503 32),(R u63 Z2390 63),Z3829⟩,⟨(R u32 Z797 32),(R u98 Z1836 98),(R (R Z2724 u55 55) u61 61),Z3945⟩,⟨Z1044,Z2033,(R u128 (R (R (R Z3316 u96 96) u120 120) u124 124) 128),Z4104⟩⟩,⟨⟨(R u1 Z206 1),(R Z1363 u59 59),Z2281,Z3682⟩,⟨Z587,(R u63 Z1566 63),Z2476,Z3866⟩,⟨(R u18 Z890 18),(R (R Z1900 u69 69) u97 97),Z2789,Z3997⟩,⟨(R u18 Z1094 18),(R u57 Z2080 57),Z3385,Z4126⟩⟩,⟨⟨(R u67 Z332 67),(R u60 Z1404 60),Z2329,Z3735⟩,⟨(R Z640 u15 15),(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2561 18) 34),Z3895⟩,⟨(R Z941 u3 3),(R u98 Z1948 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4029⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2152 98),Z3496,Z4157⟩⟩,⟨⟨Z404,Z1453,Z2357,Z3765⟩,⟨(R u79 Z752 79),(R u67 Z1779 67),(R (R Z2645 u119 119) u123 123),Z3922⟩,⟨(R u82 Z997 82),(R Z2006 u111 111),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z4055⟩,⟨(R (R Z1232 u96 96) u120 120),Z2198,Z3553,(R (R Z1232 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u18 Z1299 18),(R u60 Z2243 60),Z3632⟩,⟨(R u79 (R u67 Z543 67) 79),Z1510,(R Z2404 u15 15),Z3833⟩,⟨(R u79 Z808 79),Z1852,(R (R Z2748 u119 119) u125 125),Z3951⟩,⟨Z1053,Z2044,Z3321,Z4108⟩⟩,⟨⟨Z247,Z1370,(R Z2297 u61 61),Z3688⟩,⟨Z612,(R u32 Z1618 32),(R u128 Z2480 128),Z3875⟩,⟨(R u82 Z909 82),(R u34 Z1906 34),(R u56 Z2872 56),Z4007⟩,⟨(R u82 Z1109 82),(R (R (R Z2114 u73 73) u97 97) u121 121),Z3427,Z4133⟩⟩,⟨⟨Z336,(R u60 (R u32 Z1412 32) 60),Z2333,Z3741⟩,⟨(R u79 Z660 79),(R u98 Z1739 98),(R u98 (R u82 Z2587 82) 98),Z3902⟩,⟨Z952,Z1963,(R u60 (R u57 Z2969 57) 60),Z4038⟩,⟨Z1182,Z2171,Z3506,Z1182⟩⟩,⟨⟨(R u1 Z420 1),(R Z1471 u61 61),Z2362,Z3786⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1789,(R u56 Z2653 56),Z3928⟩,⟨(R u82 Z1009 82),Z2011,Z3195,Z4059⟩,⟨Z1236,(R (R Z2217 u111 111) u123 123),Z3575,Z1236⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R u82 Z1316 82),Z2256,Z3639⟩,⟨(R u67 Z547 67),(R u32 Z1515 32),Z2450,Z3840⟩,⟨Z816,Z1868,(R u56 Z2755 56),Z3955⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z2060 u120 120),Z3328,Z4115⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R Z1391 u123 123),Z2309,Z3699⟩,⟨Z616,(R (R u32 Z1629 32) u64 64),(R u57 Z2499 57),Z3879⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1917 34),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z4020⟩,⟨Z1130,(R u34 Z2119 34),Z3446,Z4140⟩⟩,⟨⟨(R u79 Z346 79),Z1428,Z2341,Z3756⟩,⟨Z675,Z1746,(R (R Z2615 u55 55) u59 59),Z3908⟩,⟨(R u67 Z963 67),(R Z1979 u55 55),(R u60 Z2981 60),Z4042⟩,⟨(R u56 Z1192 56),Z2177,Z3524,(R u56 Z1192 56)⟩⟩,⟨⟨Z460,Z1490,Z2367,Z3803⟩,⟨Z777,Z1799,(R u60 (R u56 Z2665 56) 60),Z3932⟩,⟨Z1023,(R u56 Z2019 56),(R (R Z3200 u61 61) u64 64),Z4081⟩,⟨Z1247,(R (R Z2222 u111 111) u123 123),Z3593,Z1247⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R u82 Z1334 82),(R Z2275 u124 124),Z3661⟩,⟨(R u79 Z557 79),(R Z1552 u96 96),(R Z2459 u64 64),Z3860⟩,⟨(R u18 (R u1 Z833 1) 18),Z1880,(R u56 Z2768 56),Z3983⟩,⟨(R u18 Z1081 18),(R u57 Z2067 57),Z3339,Z4119⟩⟩,⟨⟨Z310,(R u32 Z1395 32),(R (R Z2325 u111 111) u125 125),Z3719⟩,⟨Z628,(R u34 (R u1 Z1663 1) 34),Z2541,Z3883⟩,⟨Z926,(R u98 Z1937 98),(R u57 Z2922 57),Z4025⟩,⟨(R Z1154 u55 55),(R u34 Z2134 34),Z3489,Z4144⟩⟩,⟨⟨Z379,(R (R Z1445 u96 96) u124 124),Z2348,Z3761⟩,⟨Z719,(R Z1768 u3 3),Z2636,Z3913⟩,⟨(R u18 Z981 18),Z1985,(R u60 Z3087 60),Z4049⟩,⟨(R u56 (R u32 Z1202 32) 56),(R Z2191 u59 59),Z3539,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨Z498,(R (R Z1499 u95 95) u125 125),Z2371,Z3823⟩,⟨(R u32 Z791 32),(R u98 Z1826 98),Z2700,Z3939⟩,⟨Z1037,(R u56 Z2027 56),(R Z3228 u125 125),Z4091⟩,⟨Z1256,(R u60 Z2229 60),Z3613,Z1256⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
