import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2575820 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 14630568026) (lf 155655) (lf 155655)) (lf 62126769446929) (lf 7852466261) (lf 3506479)) (node (lf 1812111379) (lf 16711688377) (lf 15101198496) (lf 3260781)) (node (lf 35736342749201) (lf 1630403) (lf 1657386792527921232) (lf 105563585773596)) (node (lf 15637749897) (lf 15906513101) (lf 1990875) (lf 11677777966))) (node (node (node (lf 5033517067) (lf 15704342629) (lf 5033517067) (lf 5033517067)) (lf 132503030800529) (lf 1794139) (lf 3408193)) (node (lf 10330573015638421438472) (lf 35738222026805) (lf 7047274535) (lf 3375485)) (node (lf 123708011454609) (lf 1026937276964864194) (lf 64329148424243) (lf 12885426206)) (node (lf 8633913991695816810658) (lf 114363102478478) (lf 16980484285) (lf 131953878499386))) (node (node (node (lf 95118293049483) (lf 136355146301546) (lf 95118293049483) (lf 95118293049483)) (lf 4094074931) (lf 53332555816989) (lf 3457359)) (node (lf 102814874558603) (lf 106115557138589) (lf 1117020815994978472) (lf 113259361976336)) (node (lf 10773348927599370633250) (lf 15638077641) (lf 139104933028083) (lf 12483584058)) (node (lf 15906250925) (lf 123709085573325) (lf 3293449) (lf 138551351017536))) (node (node (lf 113811198697611) (lf 16443220149) (lf 123709890863261) (lf 3473761)) (node (lf 8117414157133615939724) (lf 1441187618913452064) (lf 68727060930637) (lf 12885426200)) (node (lf 11745435815) (lf 129206509461643) (lf 8121131097) (lf 16107462768)) (node (lf 96768768688270) (lf 8265082710607389065360) (lf 3522847) (lf 16643981379)))) (node (node (node (node (lf 1335435) (lf 136354072559706) (lf 1335435) (lf 1335435)) (lf 132503030849709) (lf 16443416787) (lf 3277107)) (node (lf 5570453523) (lf 1116998273120764072) (lf 1089996469384528034) (lf 3408241)) (node (lf 35736342732825) (lf 630857) (lf 132507057856721) (lf 123155772080156)) (node (lf 58827831877675) (lf 15906480269) (lf 1794235) (lf 136351119769646))) (node (node (node (lf 13624254603) (lf 16242221170) (lf 13624254603) (lf 13624254603)) (lf 8855301943827497287824) (lf 1558296054712582170) (lf 3522881)) (node (lf 17044376608787) (lf 68723570860085) (lf 13208337187768711561254) (lf 3506557)) (node (lf 123158188531856) (lf 12027736542807803314182) (lf 16443662547) (lf 14630469662)) (node (lf 4094009387) (lf 53331750412365) (lf 3187075) (lf 12885450816))) (node (node (node (lf 1171471) (lf 138554572243056) (lf 1171471) (lf 1171471)) (lf 3825639445) (lf 68725987057749) (lf 3277139)) (node (lf 51131384569883) (lf 139101174472861) (lf 58830516477995) (lf 15369109520)) (node (lf 1417385) (lf 50033081294923) (lf 139104933028053) (lf 1597603)) (node (lf 8707709976289488486540) (lf 132505178595529) (lf 3391763) (lf 14631329882))) (node (node (lf 44531361898509) (lf 1515699) (lf 9298167940976811344076) (lf 3309923)) (node (lf 157232310509594) (lf 106115557105825) (lf 110016824868412175078228012) (lf 15033171992)) (node (lf 3825541159) (lf 5436448843) (lf 8120901689) (lf 16644333688)) (node (lf 35737416622125) (lf 63228026200147) (lf 3260709) (lf 123159127523406)))) (node (node (node (node (lf 13745036271623) (lf 15033221216) (lf 13745036271623) (lf 13745036271623)) (lf 106114751783057) (lf 16443416725) (lf 3391803)) (node (lf 29138736029715) (lf 1414163272303001626) (lf 893029) (lf 3539313)) (node (lf 53330676293661) (lf 1679555) (lf 132506990739632) (lf 131951865233436)) (node (lf 90068884478223274941366282) (lf 1504246261309063182) (lf 68726792364093) (lf 13087752250))) (node (node (node (lf 11476885643) (lf 16913309820) (lf 11476885643) (lf 11476885643)) (lf 63225878437907) (lf 14832853203) (lf 3227973)) (node (lf 50031738724379) (lf 68723839311917) (lf 62129454243881) (lf 85771570872336)) (node (lf 811043) (lf 7047028807) (lf 1099011914909499570) (lf 835614)) (node (lf 4094009357) (lf 53331750412305) (lf 3293443) (lf 123158187999296))) (node (node (lf 25840603750411) (lf 7852171285) (lf 123709890977997) (lf 3359067)) (node (lf 85837127663781805736230924) (lf 9298023808194401697964) (lf 1630361895557480490) (lf 133050571571216)) (node (lf 1876141) (lf 50033081278475) (lf 9298262528114529304756) (lf 15033172003)) (node (lf 1360113478899417102) (lf 132505178595473) (lf 3522841) (lf 1876163))) (node (node (lf 97317584773263) (lf 1515577) (lf 1843297) (lf 3211625)) (node (lf 1318945) (lf 106115490054304) (lf 132507057873069) (lf 16107044888)) (node (lf 7046897705) (lf 7315529805) (lf 16712106168) (lf 105564793733166)) (node (lf 62126769446959) (lf 14698586323) (lf 3211559) (lf 128656685744206)))) (node (node (node (node (lf 1138699) (lf 136354475212896) (lf 1138699) (lf 1138699)) (lf 132504104607917) (lf 53332287332377) (lf 3277117)) (node (lf 10182981059645284720658) (lf 12550824107) (lf 1941733) (lf 3342711)) (node (lf 53330676293649) (lf 1876169) (lf 1990771) (lf 286750)) (node (lf 129204361732267) (lf 114912858300559) (lf 1711436585126035516) (lf 12483076154))) (node (node (node (lf 9887797121270329483274) (lf 16643981414) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 16308986035) (lf 1810525) (lf 3162439)) (node (lf 50029859659787) (lf 106115557187757) (lf 136905372803273) (lf 102264245534736)) (node (lf 1859747) (lf 7047159881) (lf 68727329415221) (lf 16643981342)) (node (lf 11611234445) (lf 62127843418129) (lf 3482023) (lf 128655746220096))) (node (node (lf 43433863667727) (lf 12685090997) (lf 121510733389981) (lf 3539291)) (node (lf 121508719763613) (lf 1581121) (lf 1941613) (lf 245784)) (node (lf 56628003282983) (lf 129206509478091) (lf 942183) (lf 835619)) (node (lf 97318524510351) (lf 132506252353737) (lf 3408159) (lf 15705071722))) (node (node (lf 6493974569610265067656) (lf 66524816023577) (lf 1585320401054597152) (lf 3457387)) (node (lf 53328528793629) (lf 581699) (lf 8855504637150434525356) (lf 10469228572)) (node (lf 15637749927) (lf 14027432139) (lf 2072811) (lf 119858445107246)) (node (lf 62125695672337) (lf 1744981) (lf 3244331) (lf 138552290541646))))) (node (node (node (node (node (lf 286727) (lf 128657491050586) (lf 286727) (lf 286727)) (lf 91882494582086001678942224) (lf 5973385237) (lf 3522863)) (node (lf 3422724115) (lf 16711622825) (lf 123709823778976) (lf 3309933)) (node (lf 53328528793617) (lf 1663171) (lf 1657386792527921200) (lf 13087506460)) (node (lf 1400875) (lf 14027432077) (lf 1990843) (lf 128654538260526))) (node (node (node (lf 9597722763) (lf 15705350250) (lf 9597722763) (lf 9597722763)) (lf 132504104607889) (lf 51133398212635) (lf 3440961)) (node (lf 10330573028833030774804) (lf 35738222026797) (lf 6913024071) (lf 3391869)) (node (lf 105563922071696) (lf 1630279) (lf 7718330451) (lf 548894)) (node (lf 8633913990596238000266) (lf 114363102445710) (lf 139104664395965) (lf 133053390143546))) (node (node (node (lf 112710479093899) (lf 138554169589866) (lf 112710479093899) (lf 112710479093899)) (lf 3557187605) (lf 68725718605909) (lf 3490127)) (node (lf 120407060603019) (lf 139101174472885) (lf 9150666052578913616040) (lf 119856431841296)) (node (lf 1384611) (lf 14027399305) (lf 136905641320661) (lf 12885426211)) (node (lf 12684992653) (lf 132505178595533) (lf 3293453) (lf 13825065027))) (node (node (lf 95667176464522) (lf 16443154581) (lf 139103322218653) (lf 3490145)) (node (lf 8117414155484147122316) (lf 1441187618913386528) (lf 68727060930605) (lf 1597464)) (node (lf 95668787273890) (lf 8043708269824413548682) (lf 8121131065) (lf 16241279011)) (node (lf 96768768655502) (lf 8855378520966094717072) (lf 3178789) (lf 16644595832)))) (node (node (node (node (lf 1597579) (lf 138553095848026) (lf 1597579) (lf 1597579)) (lf 106114751783081) (lf 14295916693) (lf 3309875)) (node (lf 10109185075051814354963) (lf 1531963) (lf 1876069) (lf 3457393)) (node (lf 53328528777241) (lf 696397) (lf 132507057856689) (lf 15369207836)) (node (lf 32438747488267) (lf 8707854109071898132620) (lf 1135040162709586106) (lf 138550143057966))) (node (node (node (lf 10403045515) (lf 16643981413) (lf 10403045515) (lf 10403045515)) (lf 8855301943827363070096) (lf 12765561280206010400794) (lf 3547567)) (node (lf 32437673631771) (lf 68723570860077) (lf 1908841) (lf 3539325)) (node (lf 319523) (lf 13893181639) (lf 16443662515) (lf 15033171998)) (node (lf 7315234859) (lf 53331750412361) (lf 3219847) (lf 13087801408))) (node (node (node (lf 25840603766799) (lf 136355683172466) (lf 25840603766799) (lf 25840603766799)) (lf 7852204085) (lf 68725987057741) (lf 3293523)) (node (lf 85835946946058649289785356) (lf 139100905971869) (lf 1630362445917470794) (lf 9664512016)) (node (lf 1482921) (lf 58829174317131) (lf 139104933028021) (lf 13825761358)) (node (lf 1433647) (lf 114912858284177) (lf 3424531) (lf 15033172035))) (node (node (lf 44533509398541) (lf 1515687) (lf 9298167940976811344028) (lf 3342691)) (node (lf 1288047087694594062) (lf 106115288670369) (lf 110016824881924623227781164) (lf 1875992)) (node (lf 7046766631) (lf 6241755211) (lf 66528306077785) (lf 16912449571)) (node (lf 35737416622121) (lf 50033483997203) (lf 3309861) (lf 13825253454)))) (node (node (node (node (lf 40133852274697) (lf 128657893703776) (lf 40133852274697) (lf 40133852274697)) (lf 132504104607919) (lf 1098999269653364884) (lf 3473723)) (node (lf 46730922074131) (lf 1414163272302936090) (lf 958565) (lf 3309941)) (node (lf 35736342700049) (lf 1745091) (lf 132506990543024) (lf 133051376877596)) (node (lf 90068884532266470469812234) (lf 1504246261309030414) (lf 1711436585663037532) (lf 113262180548666))) (node (node (node (lf 13624369291) (lf 15704342630) (lf 13624369291) (lf 13624369291)) (lf 11289920812058490978322) (lf 14698569931) (lf 3260741)) (node (lf 32437673615379) (lf 68723839311901) (lf 66528037642313) (lf 9663922192)) (node (lf 1368227) (lf 5973352521) (lf 2007157) (lf 15704342558)) (node (lf 7315365933) (lf 62127843434513) (lf 3326211) (lf 12885729344))) (node (node (lf 43432789794827) (lf 12685058227) (lf 139103322218715) (lf 3391835)) (node (lf 103914654638235) (lf 9298023808194401697948) (lf 15906726091) (lf 136349106503696)) (node (lf 1876149) (lf 58829979607051) (lf 9298276040562678857908) (lf 15033720928)) (node (lf 1360113478899384334) (lf 132506252353741) (lf 3391773) (lf 835651))) (node (node (lf 114909770817679) (lf 35737953542169) (lf 1585320401323098192) (lf 3342697)) (node (lf 18144022470681) (lf 106115489988768) (lf 139104396091565) (lf 16241279000)) (node (lf 11879653543) (lf 5436448781) (lf 136905574121656) (lf 11677491246)) (node (lf 62125695688721) (lf 16309199059) (lf 3309863) (lf 131955220676686)))) (node (node (node (node (lf 1812062219) (lf 138553498501216) (lf 1812062219) (lf 1812062219)) (lf 132503030833297) (lf 53332287234073) (lf 3326269)) (node (lf 14228553877) (lf 12550824091) (lf 2007269) (lf 3449251)) (node (lf 106113677893777) (lf 1745101) (lf 7852679267) (lf 1335326)) (node (lf 129204227498123) (lf 114912858267791) (lf 16980549853) (lf 15369453626))) (node (node (node (lf 86321394720907) (lf 16912449638) (lf 86321394720907) (lf 86321394720907)) (lf 1089973376486105250) (lf 53332555817045) (lf 3162443)) (node (lf 50031738740763) (lf 139101174472891) (lf 136905372803241) (lf 105562780467216)) (node (lf 368675) (lf 14027399367) (lf 68727597867093) (lf 16912449566)) (node (lf 15906218155) (lf 62128917192777) (lf 3514795) (lf 131954281152576))) (node (node (lf 96216999387275) (lf 12416622741) (lf 139103322218709) (lf 3318163)) (node (lf 6936696433977169445004) (lf 35738222010417) (lf 68727060930667) (lf 1335320)) (node (lf 56628003266567) (lf 113813212455051) (lf 205616728391782) (lf 1335398)) (node (lf 97318524477583) (lf 123709085524113) (lf 3440927) (lf 16107724912))) (node (node (lf 7674638247921714299016) (lf 12953526453) (lf 123709890896033) (lf 3506539)) (node (lf 18144022437905) (lf 614467) (lf 9298226494919463764140) (lf 10940022812)) (node (lf 12416589993) (lf 14832738507) (lf 2072795) (lf 123156980039726)) (node (lf 35737416572945) (lf 5973385299) (lf 3359023) (lf 123159932829786))))) (node (node (node (node (node (lf 548871) (lf 131956025983066) (lf 548871) (lf 548871)) (lf 106114751783085) (lf 6241820693) (lf 3211569)) (node (lf 5570207763) (lf 136902151184565) (lf 106994141352965631956762658) (lf 3285391)) (node (lf 53330676293663) (lf 1728707) (lf 1657386792527724592) (lf 113260167282716)) (node (lf 32438747504683) (lf 15906611405) (lf 1925339) (lf 131953073193006))) (node (node (node (lf 10403029131) (lf 16108003440) (lf 10403029131) (lf 10403029131)) (lf 8855234388183685070992) (lf 1558296054712647754) (lf 3473729)) (node (lf 10330573028833030774792) (lf 35738222026781) (lf 6913024039) (lf 3416479)) (node (lf 123156108116112) (lf 56630151028807) (lf 7718330419) (lf 1597470)) (node (lf 1417261) (lf 113813011087502) (lf 1139544861982818492) (lf 136351925076026))) (node (node (node (lf 112711552835723) (lf 133057014022256) (lf 112711552835723) (lf 112711552835723)) (lf 7852171315) (lf 68725718605901) (lf 3539279)) (node (lf 119859250954395) (lf 106115557073053) (lf 1925227) (lf 123154966773776)) (node (lf 1417379) (lf 15638012041) (lf 136905641320629) (lf 12886237248)) (node (lf 15906349229) (lf 114912858316945) (lf 3326221) (lf 13826023502))) (node (node (lf 113259362508938) (lf 9002857885867424759956) (lf 139103053717661) (lf 3514795)) (node (lf 8117414157133615890572) (lf 1441187618644951072) (lf 68726792233005) (lf 13825064984)) (node (lf 1384489) (lf 8634058123378647646346) (lf 8121032793) (lf 16241680498)) (node (lf 96218677297294) (lf 8855446076609772716176) (lf 3195173) (lf 16913031292)))) (node (node (node (node (lf 13020446858) (lf 15033213024) (lf 13020446858) (lf 13020446858)) (lf 97318524493969) (lf 16443482325) (lf 3326259)) (node (lf 1220629) (lf 33539064422427) (lf 827491) (lf 3482023)) (node (lf 35736342732817) (lf 11953940565911115726914) (lf 132506789224625) (lf 10469818396)) (node (lf 58827831894059) (lf 1695823) (lf 2072701) (lf 105565599039546))) (node (node (node (lf 11476787339) (lf 16644874360) (lf 11476787339) (lf 11476787339)) (lf 1466419) (lf 1558295504352788506) (lf 3178821)) (node (lf 50029859676187) (lf 68723570860061) (lf 66528037642343) (lf 3383707)) (node (lf 352291) (lf 113263121064130) (lf 134706483585203) (lf 827422)) (node (lf 4094042157) (lf 44535523123217) (lf 3227907) (lf 113262583201856))) (node (node (node (lf 43432789811215) (lf 138554706460786) (lf 43432789811215) (lf 43432789811215)) (lf 4094074901) (lf 68725987057693) (lf 3211609)) (node (lf 85837127663781805736280084) (lf 139100905906333) (lf 1630362445917470762) (lf 128652524994576)) (node (lf 1876137) (lf 58829979623499) (lf 136905641074869) (lf 14630469667)) (node (lf 26941189349391) (lf 132506252353743) (lf 3277077) (lf 15033983072))) (node (node (lf 82209907429036952849072140) (lf 1466535) (lf 9298167940976811278492) (lf 3359079)) (node (lf 157232310509582) (lf 869298094524989600) (lf 139104396091627) (lf 835608)) (node (lf 3825606697) (lf 7315497035) (lf 16712106216) (lf 16912769148)) (node (lf 62125695688745) (lf 63228026183699) (lf 3326245) (lf 15369617486)))) (node (node (node (node (lf 9740205152083120300038) (lf 131956428636256) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 132503030849681) (lf 1728711) (lf 3506491)) (node (lf 29139004497941) (lf 1414162721943142426) (lf 1876195) (lf 3342709)) (node (lf 53328528744465) (lf 1679561) (lf 132506722107568) (lf 136349911810076)) (node (lf 102816082665643) (lf 1504245711217672206) (lf 1711436585663037500) (lf 119859250413626))) (node (node (node (lf 13624500363) (lf 16107044966) (lf 13624500363) (lf 13624500363)) (lf 12550840499) (lf 14698569883) (lf 3293509)) (node (lf 50029859659795) (lf 95509714816837451367415836) (lf 66528037642281) (lf 10939924496)) (node (lf 1400995) (lf 7047094345) (lf 68727597867123) (lf 16107044894)) (node (lf 11879686315) (lf 62128917192781) (lf 3350935) (lf 15369502784))) (node (node (lf 25840603750407) (lf 12148170901) (lf 123709890977949) (lf 3473755)) (node (lf 103914654638221) (lf 9298023808194401632412) (lf 15906726059) (lf 138548129792016)) (node (lf 1026919682631073954) (lf 99739700883462732043010058) (lf 991347) (lf 1335397)) (node (lf 1360112928808026126) (lf 123709085556881) (lf 3522845) (lf 1597542))) (node (node (lf 114910844559501) (lf 35737953443865) (lf 1585320401323098144) (lf 3359083)) (node (lf 18144022470673) (lf 106115221553312) (lf 132507057627309) (lf 16643981336)) (node (lf 12416524455) (lf 7315628109) (lf 16712007864) (lf 13087653934)) (node (lf 35737416605713) (lf 16309248211) (lf 3326247) (lf 133054732320846)))) (node (node (node (node (lf 2885804043) (lf 835685) (lf 2885804043) (lf 2885804043)) (lf 106114751733905) (lf 66526963769369) (lf 3350935)) (node (lf 48932092846101) (lf 846779546229620890) (lf 7047274595) (lf 3187075)) (node (lf 123705863938193) (lf 1876173) (lf 7852679251) (lf 11677319198)) (node (lf 102816082649227) (lf 114363102478534) (lf 16980549821) (lf 12483084346))) (node (node (node (lf 95117487743115) (lf 131957099724906) (lf 95117487743115) (lf 95117487743115)) (lf 1482805) (lf 53332555817037) (lf 3359055)) (node (lf 50031738707987) (lf 103916399665309) (lf 136904835670185) (lf 9664225296)) (node (lf 368681) (lf 15638012103) (lf 68727597867061) (lf 11678277678)) (node (lf 12685025453) (lf 53331750363153) (lf 3547567) (lf 133053792796736))) (node (node (lf 113809185431691) (lf 16443187381) (lf 123709890928797) (lf 3375457)) (node (lf 8117288054694580748428) (lf 35738221944865) (lf 62129722712141) (lf 11677319192)) (node (lf 10846892702916925472774) (lf 129207314800843) (lf 2039929) (lf 15704342563)) (node (lf 792729753094504590) (lf 132505178546321) (lf 3473695) (lf 16241279043))) (node (node (lf 7674638256168252850316) (lf 16711622837) (lf 15101296848) (lf 3539307)) (node (lf 35736342749209) (lf 680003) (lf 9298240007367613317292) (lf 95667980976156)) (node (lf 15637815465) (lf 15906480331) (lf 2072763) (lf 11677769774)) (node (lf 62126769446953) (lf 7852433491) (lf 3408175) (lf 14630559834))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133055537627226) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 97318524526737) (lf 14832804051) (lf 3162419)) (node (lf 3422773267) (lf 136902151184553) (lf 1053967672365564066) (lf 3375473)) (node (lf 18143888220177) (lf 1859779) (lf 1657386792259289136) (lf 119857237147676)) (node (lf 58827026571307) (lf 14832738445) (lf 1925307) (lf 133052584837166))) (node (node (node (lf 11476770955) (lf 16241279077) (lf 11476770955) (lf 11476770955)) (lf 8855301943827497320592) (lf 1558296054712647706) (lf 3506497)) (node (lf 1269787) (lf 68723839311931) (lf 6912794663) (lf 3473789)) (node (lf 123158188531868) (lf 56630151012359) (lf 7718199347) (lf 13825064990)) (node (lf 3288703019) (lf 1712209) (lf 3162371) (lf 138550948364346))) (node (node (node (lf 112711552966797) (lf 136355548954736) (lf 112711552966797) (lf 112711552966797)) (lf 4094107701) (lf 68725718605853) (lf 3162451)) (node (lf 119859250946186) (lf 139101174472877) (lf 59930564976683) (lf 9664503824)) (node (lf 1482915) (lf 1663051) (lf 134706483601589) (lf 1335363)) (node (lf 15906218125) (lf 123709085573321) (lf 3457297) (lf 14630469699))) (node (node (lf 1187857) (lf 12416606375) (lf 139103053652125) (lf 3539297)) (node (lf 1288047087694594062) (lf 106115557171377) (lf 110016382146554406048989228) (lf 14630469656)) (node (lf 3288670247) (lf 1679437) (lf 8121032761) (lf 16643981347)) (node (lf 1450033) (lf 1728595) (lf 3227941) (lf 119860592590926)))) (node (node (node (node (lf 2617368583) (lf 15369764960) (lf 2617368583) (lf 2617368583)) (lf 132503030849705) (lf 14832803989) (lf 3359035)) (node (lf 15944596496403) (lf 1414163272303001642) (lf 860261) (lf 3506545)) (node (lf 53328528777233) (lf 1646787) (lf 132506990739664) (lf 128653330300956)) (node (lf 90067113590792198824411146) (lf 1504246261309063238) (lf 68727329235005) (lf 12482797626))) (node (node (node (lf 13624270987) (lf 16912449637) (lf 13624270987) (lf 13624270987)) (lf 32439150206995) (lf 121510733439179) (lf 3195205)) (node (lf 50029725442067) (lf 68723839311925) (lf 62129454243913) (lf 9663873040)) (node (lf 417827) (lf 1646665) (lf 16309182643) (lf 1875998)) (node (lf 3288702989) (lf 62128917192783) (lf 3260675) (lf 119859653066816))) (node (node (node (lf 43433863553039) (lf 138555109113976) (lf 43433863553039) (lf 43433863553039)) (lf 7852236853) (lf 123709890978005) (lf 3277145)) (node (lf 85837127663781805736280076) (lf 7084401006900703232156) (lf 1630362445917274154) (lf 131951059927056)) (node (lf 1482925) (lf 58829979639883) (lf 9298276040563618513076) (lf 14631067738)) (node (lf 1360113478899417126) (lf 123709085573265) (lf 3424537) (lf 1597541))) (node (node (lf 82209907429036952849072136) (lf 12349489318) (lf 9298154428528259072156) (lf 3178857)) (node (lf 157232243359758) (lf 106115490054320) (lf 132507057873101) (lf 15704342552)) (node (lf 7046832169) (lf 6241787981) (lf 136905574121656) (lf 102266258800686)) (node (lf 35737416622097) (lf 12470512450370236071954) (lf 3162407) (lf 13825261646)))) (node (node (node (node (lf 13423149193) (lf 133055940280416) (lf 13423149193) (lf 13423149193)) (lf 106114751766673) (lf 1720518) (lf 3522875)) (node (lf 46731190542357) (lf 12685107379) (lf 1908965) (lf 3252619)) (node (lf 53330676293657) (lf 1745097) (lf 1085497268139327664) (lf 138548935098396)) (node (lf 96218878664843) (lf 114912858300615) (lf 1711436585662906428) (lf 123157785346106))) (node (node (node (lf 7453250302387237781643) (lf 16241279078) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 16308936883) (lf 990912328639266970) (lf 3342661)) (node (lf 32437673615371) (lf 106115557187765) (lf 108807751456828358694338600) (lf 95667175669776)) (node (lf 1466531) (lf 5436416009) (lf 68727329415253) (lf 16241279006)) (node (lf 12684992683) (lf 53331750395921) (lf 3416479) (lf 12885737536))) (node (node (lf 43432789794823) (lf 16443154611) (lf 121510733455517) (lf 3490139)) (node (lf 121506840682637) (lf 9298010295745849426076) (lf 1062978719843958954) (lf 10469212184)) (node (lf 1368103) (lf 99740291179273090748661770) (lf 991335) (lf 1876131)) (node (lf 97318524510375) (lf 132505178579089) (lf 3359007) (lf 15704342595))) (node (node (lf 114910844690577) (lf 66524816023593) (lf 1585320401323032608) (lf 3391851)) (node (lf 35736342749213) (lf 1597507) (lf 9298240007368016167084) (lf 16912449560)) (node (lf 11342766217) (lf 7315496973) (lf 2072819) (lf 113261375242286)) (node (lf 62126769446957) (lf 1089990970819895490) (lf 3162411) (lf 136353267253326)))) (node (node (node (node (lf 5033287691) (lf 1876070) (lf 5033287691) (lf 5033287691)) (lf 132504104607913) (lf 12691900403601361141784) (lf 3375425)) (node (lf 48932092846089) (lf 1548349) (lf 7047274567) (lf 3219847)) (node (lf 123708011454621) (lf 1876181) (lf 7852679219) (lf 12482723870)) (node (lf 129204361715851) (lf 936862535504150670) (lf 16980484317) (lf 128655343566906))) (node (node (node (lf 112709673787531) (lf 133056611369066) (lf 112709673787531) (lf 112709673787531)) (lf 3825639475) (lf 68725987057755) (lf 3408207)) (node (lf 50031738707979) (lf 103916399599773) (lf 1080992018976014504) (lf 13087408144)) (node (lf 434221) (lf 13490512009) (lf 112434528969722038816768052) (lf 12482723875)) (node (lf 11879686285) (lf 62128917192721) (lf 3383707) (lf 136352327729216))) (node (node (lf 113811198713999) (lf 12685058197) (lf 139103322218701) (lf 3408225)) (node (lf 8117414157133615939732) (lf 1441187618913452080) (lf 62129722712109) (lf 12482723864)) (node (lf 10847144904496058220550) (lf 120410416439435) (lf 8121131113) (lf 15704809578)) (node (lf 96768768688294) (lf 132506252353681) (lf 3490079) (lf 16241942642))) (node (node (lf 7674638256168252850312) (lf 12953526441) (lf 15101296800) (lf 3244397)) (node (lf 53328528793625) (lf 811075) (lf 1974385) (lf 102265050841116)) (node (lf 15637881001) (lf 14832771277) (lf 1990891) (lf 15369355310)) (node (lf 62125695639569) (lf 5704933397) (lf 3457327) (lf 15369715802))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dea428c3f5082d 0x1dc2429c6c503e6 0x1aea42ac1f30402 0x215642a86b703e2) (w 0xe8242bc3af071d 0x19b242cc3a50676 0x1ab42eb466d8d5a 0x1bb242ec61f10b7)) (q (w 0x1ab430f485f883a 0x218e42e82e290c3 0x211c40a841d0de1 0x219e05d80e890cb) (w 0x202439c87a5020a 0x21ae016806290d3 0x21b602f83c50741 0x2042314c5bd0c51))) (q (q (w 0x189a42fc83910be 0x21be2ef82e50b76 0x17ea438c0bb0f2d 0x41423c48738d5a) (w 0x200405d879c90eb 0x21e642d865c90ef 0x1ab4307487b81da 0x20d41df86ca8c1f)) (q (w 0x1cd41df86b290fb 0x18d432d85ea90ff 0x220e18688818282 0x1a1a2fdc8610bf5) (w 0xf2c19048858d5a 0xd6c1904887878a 0x17862de85e09113 0x13a431886970cfd)))) (q (q (q (w 0x21cc34344e9861a 0x22360f882e49117 0x223e2ff868d0bb9 0x742448c0bb01d5) (w 0x4043624893831a 0x4dc0064895820a 0x22662ab8800912f 0x8cc2f1869d0c0d)) (q (w 0xa9c16f46078282 0x154e12e85529137 0x227629e82a90b29 0x227e0f684b50a05) (w 0xcb4450c3c30641 0x223c07548a38676 0x229e307861e914b 0x22a6171885d01d9))) (q (q (w 0x22ae35186a50cbd 0x107a456c3cd0901 0x1a822d5c5ab0c9a 0x199433145bf8b7e) (w 0x11dc457c6270c9b 0x1902459c2e31163 0x87c17a46418d1a 0x22de1ec8480916b)) (q (w 0x1804321c6650c85 0x11da45cc1d30726 0x1a9431048bb90f2 0x1ab432848bd8d46) (w 0x1852460c65d117f 0x1a9430848c38b76 0x195a463c5d9118b 0x1d3c00648c39186))))) (q (q (q (q (w 0x22fc350474f8f92 0x1db43f2800c9193 0x1eac3a2800c9197 0x1d4c3e6800c8e8b) (w 0x1e443a0800c8ea7 0x173434285e88e83 0xb5a04cc0990282 0x173617882f5037a)) (q (w 0x117c22d83c70641 0xc82466c47f0902 0xb8a22fc45f08b6 0x16e42ff48cf915e) (w 0x234631281d30bff 0x32469c3c10641 0x175a3abc3210eae 0x16f430145d7910a))) (q (q (w 0x23560cb81e08c07 0x177a351c6a50d45 0x15042b848d78b76 0x236e0bc815491b3) (w 0x177c0e985bb0c01 0x177e316830c8b77 0x1db6418876d02a9 0x16d60a085b50bd9)) (q (w 0x17b618682491101 0x15d424d854511b5 0xbba440c1330ae2 0x16fc31e48db8426) (w 0x237646882e28b7f 0x197446fc6ad0c79 0x238e352865291c3 0x117c19083d308f9)))) (q (q (q (w 0x15c42ba85490972 0x1f143f6845e91cb 0x15b2473c3cd07b2 0x19042ee48e98a82) (w 0xbca476c39311d7 0x16ac31748ef8432 0xbc03145ab861a 0xda478c3a3073a)) (q (w 0x3161bd8451018a 0x23ce15382a50e2d 0x23d63ce82a50e19 0x23de38982a50f45) (w 0x23e637e82b30f15 0x3247dc86f01d9 0x3247ec73d0eea 0x7823a5c7c50e96))) (q (q (w 0x240603088ff833a 0x240e0e9888f01d9 0xc8445184f50a1d 0x58e09981629147) (w 0x144c28883410981 0x95c295823a920b 0x58410581e2920f 0x1cc4055870c9213)) (q (w 0x126c2b7490b8f3a 0x16e4345490d892e 0x206c22387fa921f 0xe0427e49118e12) (w 0xc6c1f244fd8932 0x1ab433a4913862e 0xab40c682928d5b 0x245e0f782e4922b)))))) (q (q (q (q (q (w 0x133428188850ce9 0x165c45e82e08ceb 0x246e12c82d69233 0x169a48ec49909f5) (w 0x1c2f1891f8d3a 0x6340ea49218282 0x7442fd82e29247 0x16a42d38006924b)) (q (w 0x16a635186888b4f 0x17f2493c8a705c5 0xa4a494c6110d4a 0xb5c17748a7914e) (w 0x5240a5892b843e 0x1e940c68788925b 0x24c61e48320925f 0x12222dec5bd0c2d))) (q (q (w 0x1a82244c139092a 0x221431e46178c1e 0x1a2c2dc86248c7b 0x19e634686788b73) (w 0x1a2e0db81bd03c1 0x133a442c17303c1 0x1a9433b4933831a 0xa7c30882928cef)) (q (w 0x222c0e845b78b6e 0x18b434e86468c23 0x18ee34e863a8c8f 0xd5618683550c5a) (w 0x1b3a445c3cd08f9 0x72c0f8878503de 0x24de26d8598926b 0x141249cc4ab0ad9)))) (q (q (q (w 0xcac190493b89b6 0x24fe2288320927b 0x1c024a0c44f08f9 0xcac1ce4943855a) (w 0x144c0be84c0928b 0x6343c649478a1e 0x252e20383209293 0x15b42ba825d0aa1)) (q (w 0x24fe227893e929b 0x89e1148149044d 0x8a625585330ad9 0x12fa4a7c4ab0ae9) (w 0x25462b6857102fe 0x234a4a9c17d0ae9 0xf341ce48d3878e 0x1b8c36d800c92ab))) (q (q (w 0xbd412c82f28db7 0x1c48f862c92af 0x4c008862d861a 0x28c0528097011e) (w 0x50c0064011820e 0x50e1ec83208027 0x247e2b6849b1299 0x2566240837f08fd)) (q (w 0x121a4adc27104dd 0x233c23a4487892a 0x11ac18d846c919f 0x11b61df847888d7) (w 0x15c24aec6650d1d 0x7824afc56d02fe 0x21e423a49618422 0x17624b2c0e912c7))))) (q (q (q (q (w 0x231c07549678d4a 0xd241a8862c92d3 0xd4615982e08693 0x104a27dc38509f5) (w 0x87c2884413882a 0x25b626d84ca92d7 0x194a19fc33f002d 0x10a4433865392ce)) (q (w 0xf4c0a149678176 0xd3c05684288287 0x143c0e084fa92df 0x21e423c49718a2a) (w 0x3a24bac0eb12e7 0x3d436b49778156 0x10fc21449798d5e 0x221644281e492f7))) (q (q (w 0x25f6019802b0741 0x25fe21388c108e9 0x198a4c0c85505c9 0xeec280466392ba) (w 0x25cc074495d895e 0x260e1d7850092e7 0x1e244c2c5570f01 0x262620e8474930f)) (q (w 0x1e224c5c17302c5 0xc324c6c5430aae 0xe9c23e46378c6e 0x264645e8598931f) (w 0x264e153811705c2 0xd424cac5090ad9 0xa424cbc6670c52 0x87c1774999855a)))) (q (q (q (w 0x267619684169337 0x9ba4cfc2830ae9 0x220413749a182c6 0x11da4d1c1550506) (w 0xe0423e49a59182 0x9fc13749a7870a 0x18c6318830c9353 0x26ae28085a90b25)) (q (w 0x11da4d6c089084d 0x2ec14a49af8cba 0x26ce0bc84be9363 0x10a24dac11d0d6d) (w 0x26d424149b78176 0xc32241c3a70766 0x238423b46358c6a 0xec4081804d0722))) (q (q (w 0x191e323830c91c3 0x194232bc6650cad 0x265c23a465190c2 0x218630b85968ccb) (w 0x265e1bd837908f9 0x268a4dac04d01d5 0x1e242a2800d0336 0x1dd43bf873d0aae)) (q (w 0x23b4075419b8f02 0xa042b8473d809a 0x1226183848891db 0x121a0bbc177002d) (w 0x4dc11d44878272 0x154624d85508477 0x6821fbc30507ed 0x4d40d141a1826a))))))) (q (q (q (q (q (q (w 0xd8e18183628347 0x153a196c3010659 0x126c2a9454f8936 0xd9618183648aa7) (w 0x12fa27cc49909f1 0x125c26144bf892e 0x13de24c84f68987 0x241a260c4970981)) (q (w 0x4b40c84137826e 0xca617c83288323 0x64a1abc2fb06ad 0x123c25b4193825a) (w 0x14fe249853e896f 0x572119c12f0465 0x1244275415d8256 0x139e24884e689d7))) (q (q (w 0x63a1f7c2fd07dd 0x4ac0af418f825a 0x4c6098848482bf 0x312242c12f0c0d) (w 0xbec1a440c588c2 0x181e48688e48693 0x219a451c1511145 0x16c400348e581f6)) (q (w 0x16ce2d980068b63 0x1a2d6c5ad000d 0x172404540078b5e 0x22e2e5808a8b5f) (w 0x5022e4c5e30281 0x179c0a045cb8bca 0x17962f481408bc7 0xc320a0c5eb0281)))) (q (q (q (w 0x18cc18645e78c5e 0x156e34c855a861b 0x16ba2e9c6a50ba5 0x1a6c2e745af8d4a) (w 0x22e34d808a8b9f 0x17422e3c68d0b8d 0x18ac2ea45d18c56 0x17a634e86388bab)) (q (w 0x17da2f5c69d0bdd 0x1a7c2e545ef8d3a 0x179e34f85e68b97 0x178a2d6c6970b59) (w 0x1a5c31845e38d2e 0x18ae34286808bef 0x1792003c685000d 0x1a1418645e58d0a))) (q (q (w 0x170632d85c0861b 0x192a2e1c65b0b85 0x196c2d8462f8cb6 0x18c632d86348b63) (w 0x17d22e2c61d0b89 0x187430645f58c3a 0x186e30e861a8c1b 0x322d9c61d0b65)) (q (w 0x51c00641338266 0x4e609c800c828f 0x3209ac1350019 0x1d1c0064145828a) (w 0x18ce3aa800c8c3b 0x3231ac71b0019 0x1d9400646398eb6 0x196e3b0800c8c97))))) (q (q (q (q (w 0x32340c6fb0019 0x1d7c00646858ed2 0x3635a800c8d1b 0x552004c00902a9) (w 0xbfc09841558e92 0xc1c2434131891a 0x4e6183813885ff 0x18ca183c2f70c39)) (q (w 0x1f440aa461d8f9e 0x18ce392863482ab 0x192a31ac7d50c71 0x1f6c32d46398fbe) (w 0x196e38186808c97 0x1a32340c7e30d09 0x1afc00646858fb2 0x3161c380c4801b))) (q (q (w 0x18fa1c3c3011145 0x130428a468d91c6 0x1a5e48e81c10292 0x15c234cc0b11331) (w 0x14c44c3869b84d2 0x26342bf8775090e 0x1dd43bf83210f02 0x1dd43bf832107e6)) (q (w 0x1a7e30b85948d3b 0xb82352c009112d 0x2c437e46b5854a 0x1bee21c8461084e) (w 0x1a6415689270ee1 0x144c37e81e705d6 0xf4c23e838508c2 0x25644a8857101e2)))) (q (q (q (w 0x8b43c5876f0efe 0x121c29885770b06 0x15fc3bc869d0eea 0x131c2cc4703930e) (w 0x22fc35182930856 0xb8c30f86210c1e 0xbac15680b10ee2 0x160c289876f03ce)) (q (w 0x118422f86fd0f16 0xf4c23e8439070a 0x25644a8857101e2 0x1e0c34e87750efe) (w 0x261c38183e70afe 0xe14289442b8ef2 0x267238dc2eb0e07 0x182a3a3c47d0782))) (q (q (w 0xffc11983ef0c5e 0x90c04188bf0df6 0x17542de80cd0d32 0xab42cb86ab0d42) (w 0x10e423086fd0162 0x25643a380f10ef2 0x14cc34e85190eea 0x10ac4c385410f16)) (q (w 0x1412121c5830ede 0x14a412145418b72 0x194c07542438856 0x90e2c082428857) (w 0xe54305c8eb01d5 0xe7401783648c5f 0x70448e469d8746 0x10b237dc50f0a2a)))))) (q (q (q (q (q (w 0xac42da47478ca6 0x166446484288e93 0x1d5615684470162 0xb8a3adc2c505e5) (w 0x14123afc2a70b72 0x120c37e4761921e 0x15062a082e28907 0xa4a2d4c5a90b29)) (q (w 0x2447e476592d2 0x1f3e2f080ec8ed3 0x134305c60b0721 0x1341d9860a8fa3) (w 0x1d52451c0fb0fb3 0x5cc137490789b6 0x25a614f82f2924f 0x1a8c2cb498d83ce))) (q (q (w 0xd261f683489333 0xe3a4d1c8c9084d 0x136c1a785930b7e 0x26e64cc85d88b7f) (w 0xab405889a30b2d 0x1a6429084269347 0x217417049bb8b2e 0x18f41c749bd81d2)) (q (w 0x15643c049bf8a02 0x90c4e1c7871383 0x271e074871c938b 0x1a0e27386310d05) (w 0x220a4d1c4471345 0x892271c4e309c2 0x272617a82f1037a 0x1a624e5c4db0a01)))) (q (q (q (w 0x111c293851d10c2 0x218629985708a4f 0x21824e6c59704e2 0x2c44dd48618502) (w 0x16e428349bb888e 0x147c2ca49cf85ca 0x274e140857493a3 0x27560568447084d)) (q (w 0x105a072c09b01c9 0x275e212832307ce 0x13ae26581ab09d5 0xfba3b4c77f0ed1) (w 0x119c19046478c8e 0x45c170446588ca 0x276626d859288cf 0x105a4edc9d710ad))) (q (q (w 0x88c17949dd87ee 0x144c1a0851093bf 0xdbc1b5838e93c3 0x46c11182f493c7) (w 0xdd41b584ca93cb 0x19ce2da867293cf 0x27a617088af08e9 0xb7a4f5c8bb01d1)) (q (w 0x14ec271827703fa 0x9de2cc85970a7a 0x14ee23e83d91389 0x14f618b833b13b9) (w 0x3a2475c8eb0721 0x9c417049ed8bc2 0x116422b832093df 0x178c2fc819088af))))) (q (q (q (q (w 0x178e19e894c88b3 0x16624f8c28105dd 0xab423b89f39156 0x12e419049f5889a) (w 0x27e6206894c93ef 0x27ee18b84b91299 0x1da24fec5510ae1 0xa9c17049ff82f6)) (q (w 0x280e15382e29403 0x63e2e485ef031d 0x281642a804d11f5 0x215e20b832310ad) (w 0x243c2c982290a01 0x8a632f86a30cc2 0x1542503c27d0ae1 0x15242b64a0984c2))) (q (q (w 0x283618b89c49417 0x141a507c8c3084d 0x52c2a8475f8ebe 0x26043b84a11897e) (w 0x276e45f89da9303 0x120e21c84470905 0x233a1a4c3e90691 0x151450343e9854e)) (q (w 0x144c10d86b6940f 0x1c72509c3a70762 0x15fc4e14a158176 0x286610d8516942f) (w 0x140434388df13b5 0x10fc1a783af09b6 0x284c08b847693b7 0x13d432f86dd0ee2)))) (q (q (q (w 0x15c419088e30502 0xf9c29483f3084a 0xe343bf8775133a 0x12ec25c8a070ed2) (w 0x261c4e189db0f0a 0x12ac21f8783069e 0x284e331847693b7 0x246415385830edd)) (q (w 0xa0436e8771022e 0x15b42ba853304e2 0x276c21f89871386 0x1dec4e185770f16) (w 0x193433d49db942e 0x287619e899c9437 0x1de450fc5811385 0x272a4edc9db1443))) (q (q (w 0x13c44ff49cb875e 0x1ada4ffc50f0a2a 0x3c408e871d140a 0xa04240846f0ee2) (w 0x10841388a0d08fa 0x90c2b88341062a 0x28164c389c313b6 0x2814511c8510ef1)) (q (w 0x270c4ed8243067a 0x120408e846e940b 0x66c0e44a2588fa 0x47c06c80d7044e) (w 0x2894240846f0a5a 0x13fc18a847d082e 0x28142a28769067a 0x90c1a08421097a)))))))) (q (q (q (q (q (q (q (w 0x270c4ed8987141a 0x26ac26c84db0f06 0x281429984ab0f16 0xecc51286b681af) (w 0xc54506842101ae 0x270c4ed82430682 0x276c121833d1446 0xae417740d79386)) (q (w 0x26ac24f878081b3 0x15fc3c184db0b7e 0x35c2b685330f16 0x66e3bc89871386) (w 0x89e3b888f91231 0x89a0cdca1f0335 0x1204078811d0242 0x66c1d383b30d6e))) (q (q (w 0x9c42b685330f16 0x261c4ed80d70aea 0x3c408f898081af 0x15144ff86fa8337) (w 0x50c25c856d0aea 0x1dfc3ba80d70f0a 0x270c1218315141a 0x11f206bc98713b6)) (q (w 0x276c4e182430682 0x11fc1ed819a844f 0x21543b0419b88fa 0x66c1ed811f0c4a) (w 0x1e0c26d847d08fe 0x89c2ba8271142e 0x1bf421c89870906 0x270c4ed8243088e)))) (q (q (q (w 0x160406b878b0ef2 0x35c21c853b0f0a 0x196206bc9db1386 0x15dc06b419b93da) (w 0xab44dd40d79386 0x120e2778320844f 0x15c225ec0ff0e39 0x172c302453b8a9a)) (q (w 0x15244a842038406 0x102419045bf862e 0x1d8602e88fc8c0b 0xd5e2ef863b06ad) (w 0xc8231dc4bb02c5 0x7ec2da48f98a92 0x261e33185049303 0x26ee18b832b13b9))) (q (q (w 0x16d24edc02d0741 0x12124f6c1f703fa 0xd1c1d049ff847e 0xa0408d82f0940b) (w 0xa9c15687710dfa 0x1bf614f85830ede 0x1b723b8c28105e1 0x1a4c29f44bd897a)) (q (w 0x178443346938c62 0x1ada50fc6ab142f 0x1a8c1df85990dfa 0x1e0c26d865f0452) (w 0x17844e34a238afe 0x1bf450a85990d56 0x12f423b83bf0d6e 0x16043bc85830ede))))) (q (q (q (q (w 0x288c2bf878309b6 0x12f63c587890f0a 0x93e12784010d25 0xe8237ec33d0739) (w 0x1d8447e878586c2 0x16641278592938f 0x270c25e877a849f 0x12f64c289c30aee)) (q (w 0x24c250ac37d0a1d 0x9a429849318786 0x288e1f985430ae2 0xc841e484b90df5) (w 0x40c4b18890944b 0x12402e86b70e3a 0xd6c2c083a10ef2 0x288c51283c311fa))) (q (q (w 0x160c3b7857f090e 0x12f43bd877f0eea 0x289e06b87771386 0xa524a2c3c91289) (w 0x191c1278089098e 0x10a423b83fb0666 0x238c351865d084e 0x22442ec885b118a)) (q (w 0x1adc38e81030176 0xe843bc804900ba 0x28941ad83670b02 0x160c51188fd0ede) (w 0x14643b9877d0efe 0x15fc3c18775090e 0x35c3bb878b0f12 0xf0c5118a248d6f)))) (q (q (q (w 0x1dd42bf84870d6e 0x1e2406b87770efe 0x1e244e1877b144e 0x26144e18577097a) (w 0x12f6195869c890f 0x1bea34bc37d0d2d 0x1a5c4a346b7942a 0x1a7419e86fa8d2f)) (q (w 0xf2418a85810afe 0x1dbe1bd894a8e3b 0x121c3c5843f1441 0x15dc4e144878ef6) (w 0x198c2834487890e 0x1de646984808ee7 0x1dfc06b8777141a 0x1df6243811d0eea))) (q (q (w 0x23c23c1c8d308f9 0x234c4e2878b8656 0x35c3bb8487141a 0x1df63be87750efe) (w 0x105a461c8c30525 0x234c195839d085e 0x1dfc06b8777141a 0x23f624389c50eea)) (q (w 0x2834469846f08f9 0x1dd43bf80d70eee 0x1e1c12183150efa 0x11f447e84871382) (w 0x1dd43bf8a0d11a6 0x1df624380d70eee 0x9ba47ec32b082d 0x26ec22f494b845a)))))) (q (q (q (q (q (w 0x1dfc50688d308fa 0x121c06b87770eea 0x271c3c549858efa 0x283446989850486) (w 0x35c3bb87750efe 0x90c18a84bd090e 0x1dfc50688d3130a 0x121c06b87770eea)) (q (w 0x12f6229847c8487 0x2834469877d0486 0x1dd406b8777090e 0x152c2b840d78efe) (w 0x121e203899c8487 0x1dd61df898708d9 0x109a3bbc77308f1 0x10fc1f4477d8162))) (q (q (w 0xb842b1859687d3 0x92404280988eff 0x5b40d7809d0806 0xb8c06780cd084e) (w 0x18a42ea88bf05c2 0x21615286670cba 0x6bc1b984030bd9 0x26606780cd02da)) (q (w 0xe4a04ec44d0cc9 0x22c450141af91be 0xab42cc4249887e 0x100e4c88a0286e7) (w 0x27a22dcc5b91275 0x16ca2eac41d04f2 0x165a2f6c0b3016e 0x199615782e10496)))) (q (q (q (w 0x1e2e15388a71405 0x261605a80b90b61 0x261e230845d0641 0x9cc17049c188fa) (w 0x7ac0a049c38542 0x7d44c049c583d2 0x8540f049818c6e 0x283610481e0938f)) (q (w 0x121250ac0610749 0x13542894a218112 0x289e10b875a9447 0x164a514c2c105e1) (w 0x2c448a456b8ad6 0x28b605680ea9457 0xab448a8617126d 0x27e64fc856c8c2f))) (q (q (w 0x25364a68a1112a1 0x28460a482091209 0x22861ce89451141 0x184649d818d0c21) (w 0x2482453c8a705c5 0x16e45014a2f8352 0x4cc0f245b98402 0x24a41494a31826a)) (q (w 0x28d62bf88129467 0x7bc40a83d10d89 0x24a41474a3783e2 0x56c0ac89209253) (w 0x2486226861682b7 0x140a51cc1f30d71 0x15c425585330b52 0x243441645a98aea))))) (q (q (q (q (w 0xcac1bf83e49477 0x73a51ec3a50742 0xd6c1d045fb8bf6 0x290610c80d8947f) (w 0xda2d1c5a31411 0x752521c1bb038e 0x7bc50149299252 0x28161d38a04948b)) (q (w 0x73c14781571295 0xe8a4a5c6030b7a 0x291e1e486fb067a 0x15c2524c1c90011) (w 0x23c0664a4b881a 0x12e428740af815e 0x13c02c86b2949b 0x1c9c02586c0949f))) (q (q (w 0xecc2834a4f949e 0x1c8408186ba94a3 0x2ac3824a538f62 0x1c4252ac7930e4e) (w 0x295e3d087350156 0xe4252cc44d08e9 0x1643904a5b875e 0x8443de4a5d8f5a)) (q (w 0x2431c4a5f8da2 0x82c1028a619052 0x82c10286a494c7 0x299e0db81a294cb) (w 0x29a63cd80090e81 0x241a535c68d0721 0x4cc0ef4907869e 0x29b60aa8009026a)))) (q (q (q (w 0x7840ef802b0265 0x1cbc004863294df 0x24ec31e839094e3 0x1d12539c34f0c7b) (w 0x247253ac7b50012 0x29de28885150702 0x29e60bd817503bd 0x29ee1d883bf0fe5)) (q (w 0x29f621f84410e2d 0x1b5a509ca130a0d 0x1b9a53fc715083a 0x1452540c809083a) (w 0x110437f4a838286 0x19ac0984a858f2e 0xd3c1c74a878b6a 0x2a2e1a783909513))) (q (q (w 0x29f4383844d1015 0x11fc4ac846e94fb 0x2a3e2f5866e951b 0x11ba548c20b02a9) (w 0x2442549c315062e 0x2a4c23f491194fa 0x2a5614382f494fb 0x11fa54bc4db0e65)) (q (w 0x4543ba4a998872 0xf6c1904a9b883a 0x82453843d587aa 0x15fc2444a9d841e) (w 0x26cc2ba4a9f89ae 0x2a862b88551062e 0x9ba551c31b07c1 0x1743194aa583ae))))))) (q (q (q (q (q (q (w 0x2aa61d78476954f 0x29e40f1802d0345 0x5d60bd81750292 0x29c253cc4ad0a05) (w 0xbba555c21b0442 0x15643984aad8576 0x283e0588a0e955f 0x1cda28bc4c10a2d)) (q (w 0x50c23e4ab18ab2 0x2ad655787369567 0x1ca255bc54912bd 0xd3c2144ab9869e) (w 0x2af61ee83209577 0x2afe23f840d1519 0x183c0e8801b0525 0x133200dc18d10e6))) (q (q (w 0x10fc3944ac1831a 0x31e01980c69587 0x2b161e7805f0741 0xb4e169814f05a9) (w 0x169216ac28101b1 0x9ba563c465059a 0xd042614ac98502 0x5440e289048987)) (q (w 0x2b3613f82f49597 0x14b612b852d0475 0xd0425f850d03c1 0xc5c18d83e2959f) (w 0x2b4e1a7884295a3 0x105a56ac25704dd 0xb1c1774a1d943a 0xb40ef4ad7840a)))) (q (q (q (w 0x2b6e11d826e95b3 0x2b7616282c114e1 0x29c256ccad903c5 0x293a56fc21f0432) (w 0x1cc2570c3cd07be 0xa5c1374ae38aae 0xc545234ae595b6 0x2b9e25d8a76948f)) (q (w 0x2ba620b833d0ae9 0x17ac2f3800502bd 0x5ac25b866f0ce2 0x4643954005891e) (w 0xc82337c8950d66 0x14cc13248958a9a 0xa442cb808d045a 0x174c46286a3019a))) (q (q (w 0xebc23c4265855a 0xa9408888b295d7 0x2bb618281329167 0x13ea2d1c40d0b45) (w 0x125c4d944fb8932 0x1d8602f87609367 0x1dba337c66f14a5 0xf24526476f860a)) (q (w 0x294e0cc8a0c949b 0x191a4fdc31913f5 0xc7c2df464785fa 0x1a4e24986928b7f) (w 0x2b1a1abc2fb06ad 0x5245734ac782a2 0x138e24884e295cf 0x1a920adc12b02b5))))) (q (q (q (q (w 0x54450846a582aa 0x149e15685269423 0x2122eac1170ba9 0x6ec27c40858162) (w 0x2bbe46b80ea89f3 0x2462578c2151505 0x299c0ee4af38566 0x2bd60d9888294cf)) (q (w 0xbba57bc64d08e9 0x1b5257cc27b0586 0x68a57dc7f90762 0x2bf60ef8ad90376) (w 0x247257fc27b05dd 0x9ec3b44b01862a 0x94c11d476984fe 0x125c24c85109607))) (q (q (w 0x2c0658084c0960b 0x197c583c6a3126d 0x240aa81329613 0x2c360188a6e9617) (w 0x2c3e39581210d65 0x12da008c0190021 0x104404d46738ce6 0x1b141d987e89623)) (q (w 0x2c5603086329627 0x55458bc0091461 0x2c6e102820b1633 0x81458ec0090c69) (w 0x243404b1f8416 0xa04591c82d1643 0x2c960bd820504f6 0xbfa593c4db0ee9)))) (q (q (q (w 0xd3c2684b298afe 0x151e2a3853089a3 0x23aa595c43f0f81 0x5a073c0e7069e) (w 0xf3409248eb868a 0x17c03d4b2d87a2 0xae415b8a6c965f 0x2cce10c82d49663)) (q (w 0x20c259ac3e71439 0x2cde41688290a6a 0x1a04465853514c1 0x4e229acb370012) (w 0x1a9209cc4950012 0x81406c4495846a 0x2cde204855081b3 0x202259cc571143a))) (q (q (w 0x2cc259dc715088e 0x179430c4b3182c2 0xa1c10582ee8c33 0x2cfe206894c967b) (w 0x1bf625f83410df9 0xa72584cb091551 0x18da5a0c2bd046a 0x15242b84b4393da)) (q (w 0x2d1e1a08574968b 0x2d2611c82350aa1 0x2ba25a0c0c11681 0x15d25a5c94d07ee) (w 0x7cc3594b399672 0x2c065808a76969b 0x274a5a7c17913a5 0x8e455a4b518976)))))) (q (q (q (q (q (w 0x28ce51981d096a7 0x2d5637580090db5 0x2d5e41180090d09 0x2d663f680090e95) (w 0x18e45adc5590c69 0x2d7e2ac880096bb 0x22445b0c0ab0e0d 0x16ee2dd8b6381d6)) (q (w 0x5545b2c13304dd 0x152c35280090432 0x8644cd85710936 0x1a945b2499b85de) (w 0x5542ae8a3b0012 0x266c16182c716cf 0x2da625d85749337 0xd3c3fd499b9336))) (q (q (w 0x129c1c94b6b8fd2 0x2dbe2ac879c96db 0x20fc5b8c5591065 0x2dd605d8b6096e7) (w 0x2dde1828301082d 0x259a4cdc2811335 0x15543404b79869e 0x126c12e80090c72)) (q (w 0x25ac28885a50432 0x2c8212ec5771336 0x15545304b7b84f6 0x2dee5bd827b16fb) (w 0x2dea5bfc0090ea5 0x155440c4b7b84fe 0x2dee24c8b7a9703 0x2e0e05880bb0df1)))) (q (q (q (w 0x2e1640385551011 0x266c12e84f316f5 0x1684288425d8aee 0x25ba173c2e70b43) (w 0x1ffc38585fd11c6 0x239c570845f03a2 0x239e21c83d908c6 0x2dee07d80ff0d89)) (q (w 0x2e1e0e8888f1121 0x2e1c0258b7d0da5 0x2b7c4738b7b170a 0x79c2bb857b1336) (w 0x6345aa81550446 0x15f4534857916ae 0x2400648e78432 0x203e4078b7e9713))) (q (q (w 0x25ac13d88e70ed1 0x143c28882190426 0x976173825d0b3e 0xbba173c81f1639) (w 0x16ba2d0c25d0b42 0x56c047823107da 0x16ec2ec81850316 0x1c3c0258a2d170e)) (q (w 0x47c37787331706 0x8f416182f101e2 0x1f5c41f88330d9a 0x133a047cb571042) (w 0x143c1d084d9068e 0x224c0248ae1149e 0xa5430985ff0cf2 0x15e4047818d1706))))) (q (q (q (q (w 0x86411181e70aee 0x168410f821301ae 0x1e92047c57b04ba 0x23c2d7c7a30aaa) (w 0x8b458182f1023e 0x84c2bb899b1342 0x15f412e85a1043e 0xb245b08292811f)) (q (w 0x47c5b142c9853e 0x235c16482f101e2 0x224c2fe8601118a 0x1b0c0c687290096) (w 0x35c04788030f2a 0x9742bc857b0afa 0x1684109822303ce 0xb260258b86811f))) (q (q (w 0xb0c17880f10e56 0x1b14407877b031a 0x23c3fd87971026 0x9742bc857b0afa) (w 0x864111821f03ce 0xb22047c5a10426 0x1cdc12ec18d0206 0x1ce2161c83f0da2)) (q (w 0x155442086d304ba 0x16bc11181e70586 0x84c04780d7170a 0x15f42bd85770b42) (w 0x1452047c99b0af2 0xcf4428425d87a2 0x168619d88508587 0x16be554805910f5)))) (q (q (q (w 0x74c0e7801d145d 0x16ee0f882e2803b 0x184e250816b096d 0x1da60f7804b11f5) (w 0x8cc29f860d0d29 0x125c2b6453f848a 0x8c524460d8936 0x21543dd4695805a)) (q (w 0x226c3dc477b926a 0x166c55f47d79086 0x264444d48e788fe 0x25ae26d8ac09137) (w 0x264637680fd0e61 0x3aa461c8c30851 0x292605d8a2f8096 0x18c2164c18d0591))) (q (q (w 0xabc3a44abf8892 0x112c22486368e93 0x2afe2258abe95c3 0x73c0e8800f02bd) (w 0x140419c84789607 0x15ac2394b1d8776 0x15ae55f859288e7 0x112c22483af06a9)) (q (w 0x24dc49d8b1d087e 0x189c351890f0c9a 0x136c17186210c4a 0x2d861a389b686ab) (w 0x17ae2e485eb1605 0x782274c37509d1 0x16c47f4b63833e 0x2dfe21f847691ff))))))))) (q (q (q (q (q (q (q (q (w 0x2bda5c2c06103c1 0x165c48c86a90ad2 0x158c2b089e88ad3 0xd7c1d045618ad2) (w 0x169a2b4c05d0ac7 0xf7c28949e9816e 0x11fc22e83d495ef 0x8045284b8b8902)) (q (w 0xfec1998646971b 0x25860c18960971f 0x2e462a282850ae1 0x3a25bfc3bf16fd) (w 0x2ac148861511ae 0x10fc4f54b93855a 0x12e45414b958176 0x2e5e1df85049507))) (q (q (w 0x27a212ec22304b9 0x10fc2cb49e98166 0x2e6e2a489309733 0x2e7602a80510b61) (w 0x7425cfc45f08fd 0xd542674ba1911e 0x1ab40c684db0036 0xa9c0f882e30c3e)) (q (w 0x145427a89f68037 0xf5c55e43558a26 0xa3a4fbc35507af 0x9143418abd831a) (w 0xdc42008693027e 0x183c35185990b2e 0xfa430f86210666 0x10fc15382e30492)))) (q (q (q (w 0xa3c04389fe8803 0x216c43349ff8526 0xb8c5d2c61f1747 0x2b640d181de974f) (w 0x2eae2b385029753 0x2eb6129825904dd 0x22425d7c55f0a05 0x8fc5104bb180b2)) (q (w 0x24ce1a78932847f 0x140a5d9c16115b5 0x12840e94bb5893a 0x28ce0c68a32976f) (w 0x2ee621f89631491 0x2eee14082131341 0x2ef6427843f1011 0x223e076888f03a9))) (q (q (w 0x18da5dfc04b1205 0x186415a4bc1876e 0x2f0e1df88488c33 0x38a5e2c0611109) (w 0x12c4544bc7804e 0xebc3674bc983de 0x259253dca7b0d82 0x1544c24965815a)) (q (w 0x2f362068b489797 0x1f9a2d1c5a30ae1 0x11d423c843f0762 0x12ec1108514979f) (w 0x81c0f0422187a2 0x9d40a04195832a 0x2f4e02c80ec97a3 0x2f56106816103c5))))) (q (q (q (q (w 0x2f5e0aa80090269 0x24924b2c44112c9 0x18ba5ecc1ef009e 0x198c4c14bdb869e) (w 0x1dcc5544bdd9552 0x10fc3614773875e 0x2b0c39d4bdf8daa 0x2f862f08a2c9587)) (q (w 0xa4a5f1c85d06a1 0x243c28141cd839a 0x2f9e24a89a097cb 0xb2244ac8950ae1) (w 0x225c5b24be983de 0x2fae497884096cb 0x15825f6c5591071 0xbec3174bef887e))) (q (q (w 0x2d242b842f985f2 0x2fce2ab881097e3 0x4643584bf59032 0xd242134bf78222) (w 0x2c31a43498852 0x1fc426d87f297f3 0x2ff6004865a97f7 0x220a5ffcae30e71)) (q (w 0x30063fe874d0f8e 0x300e421843f1005 0x70e16881c301b9 0x2f605e80bf0b61) (w 0x1ef205fc68d136d 0x1eda602c7b70ab2 0x1c02603c7bf0aae 0x6344d84c0981f2)))) (q (q (q (w 0x302e22087009363 0x1442606c44112dd 0xd4c2164511838a 0x6d45eb40b98172) (w 0x303e05580ea86a7 0x303407c8be10cb1 0x110445d8a2c97c3 0x1ae40c686cc9823)) (q (w 0x2d365a687349827 0x213c38a8a2b1011 0x245260ac7a51082 0x213c38a87390156) (w 0x224c3f84c178f4a 0x63441e4c198f26 0x53c1124c1b8f42 0x16438f4c1d8296))) (q (q (w 0x6344944c1f8f26 0x28e651c87a09253 0x25da610c44d0b5d 0x2ac3584c2381f2) (w 0x295e52b81f30d72 0x2ee2612c6a1126d 0xffc29f4bb98206 0x275411385970106)) (q (w 0x238c35180cd0d32 0x28b42ec85d3118a 0x20e156804b01ea 0xffe08280ff0dc1) (w 0x28b608281170db1 0x1c52613c0090e9d 0x1b5a4b2c80912ca 0x1be2614c0ff01f2)))))) (q (q (q (q (q (w 0x30a661486d90216 0xbc417782230249 0x1b9420e87f69857 0x30be2ac87f4985b) (w 0x1ffc6134c318fde 0x30ce20e87a4984f 0xec4369841d0d5d 0x30d623a8477185a)) (q (w 0x90a61bc5590f6d 0x1b245c4424384fa 0x1bdc20e884e9713 0x30ce61986de9873) (w 0x1fe261dc44d0e29 0x2bea61ec705089a 0x2bee23c8475087e 0x30fe424844d0e21))) (q (q (w 0x310661a843f1871 0x2bea61dcc3b109d 0x2cb42894afb9882 0x87408d8a94965b) (w 0x310e08d82f49883 0x5f44e94c45843a 0x312600a80a0988f 0x11dc61683af10c9)) (q (w 0x1b62625c47108ea 0x1aba626c103022a 0x313e62686b301fe 0x1fe245ac27f1169) (w 0x2eb456d4c5197f6 0x1fdc2ab87ee98a7 0x1fe45fd859898ab 0x3ac3298aba98af)))) (q (q (q (w 0x384207809a98b3 0x258c43340db81b6 0x28ec352440f887e 0x46c10b82ec92c7) (w 0x1d6e08d875a85db 0x103e3c9840f0fcd 0x300c40281f3164d 0x2c9e2c6843f17be)) (q (w 0x3b4074805914a9 0xefc0f9861094ab 0x8740924c5b8096 0x52c16b82f105de) (w 0x10fc4b34c5d8292 0x317e613876d14d2 0x30cc61c8b951501 0x318e29688ec98c3))) (q (q (w 0x2ba4632c32d082d 0x2d5c1a78c5e98cf 0x259a62fcc2716b2 0x2a045e74c69868e) (w 0x30d457d8bdf1016 0x2f3e23480e295f7 0x231432e89891829 0x11c448885d910b6)) (q (w 0x2ec20e897e9313 0x1db45348b23087e 0x2bea4bfc0ff184e 0x103a57dca4f10f6) (w 0xbb2207c7f9185a 0x144417742ed858a 0x1d6c4c445118432 0x317c10b805901da))))) (q (q (q (q (w 0x1d6e07f8afb081e 0x268460ac52b11d9 0x317e0e58281186b 0x72c4d082370eb5) (w 0x31ae62f857f0b02 0x317c635827b0eb5 0x2bea3adc5810afe 0x26a2622cc5d188a)) (q (w 0x220613f81491102 0x9fc4408c6318cd 0x8746218c5c98bf 0x9fc2388c449887) (w 0x160407f875b18be 0x106420d86468eb7 0x26c421384750112 0xda446288e30cba))) (q (q (w 0x259c5ca85d910b6 0x2ec21f80ff10ce 0x2f7c5938bc2988b 0x1b32593c47908ea) (w 0x12c36186b91362 0x199c2f085bd01da 0x2ec4054bc3964e 0x72c61a4c5f8f4e)) (q (w 0x210462d86d2986b 0x30cc61c841d10ca 0x3fc2388bc318b7 0x122e2458c449787) (w 0x309c5ab876d14d2 0x308c53f4c638d4a 0x155c4b24c679866 0x2624074890b18ce)))) (q (q (q (w 0x31ae63182ed18cf 0x1ae2636cb9514d1 0x12c1d286c318d2 0x24444c480ed0092) (w 0x26824c4c0ff08e2 0x13042884c698396 0x8dc6318bc30e3a 0x15fc28c8c69045a)) (q (w 0x2f0e2c0875b186a 0x31aa631c37d0a25 0x30d45e18c69046e 0x160428c80ff0afe) (w 0x21f42ab88469787 0x1b4a61ac47908da 0x1074540886516fe 0x2f7a635c4711872))) (q (q (w 0x2f7e6358475186a 0xfcc4bf81511261 0x23c420b830507ce 0x1db46368c2692ff) (w 0x29c630897298db 0x51410c89051486 0xe9c1cd839718da 0x126c2a9831b0df6)) (q (w 0x25fc18084150a62 0x3fc38e84c104ba 0x9a42bf82ff04f6 0xde45e746fb8502) (w 0xdfc234497f818e 0xe9401580e31487 0xc140a2804112fe 0x154c04d82c50a62))))))) (q (q (q (q (q (q (w 0x26241d3891318da 0x3fc23881cb11e2 0x29a430e8c4492ff 0x243b68c2716ae) (w 0x2f3e07f8c669313 0x25f4162804101c5 0x10344898989028a 0x14c424d85530822)) (q (w 0x11c44bf8301082a 0x46c51345538a32 0x29a4245898892ff 0x25fc3b68c2716ae) (w 0xbfc37d8bcf0aa6 0x160428c81cb04d2 0x15fc5e1828104f6 0x31ac593448b8eb6))) (q (q (w 0x1e742ab87a48aa7 0x262601e807a8df7 0x1d3a440cc151101 0x1a143a088cb188a) (w 0xe5c20b4a278c3a 0x10fc3ca4b278d2e 0x2f0e6018abd0f4e 0x2f0c23a85991871)) (q (w 0x105c1cd851309b2 0x216c46286a30cba 0xdc02480ed0bb2 0x26a4116852f164e) (w 0xa7c06a80d302f2 0x1c7417a82ef14ee 0x9fc62e814d043e 0x5242bf81a108e2)))) (q (q (q (w 0x2ec35c40d38396 0x3b4074804b0d86 0x154c33385e101ab 0x3fc4408a2701a6) (w 0x1d6c2bf85810a32 0x11c4245827f1886 0xb0457f40d38b06 0x53c4e48225024a)) (q (w 0x20f4610870e844b 0x185a245c8430fe2 0x1a1432d844d0156 0x14be3a088cb0c96) (w 0x304a2a9c28118d1 0x185e0e884790762 0x1c7611d825711d9 0x212a2a9c0d30aa6))) (q (q (w 0x10745408a7f044e 0x89e23a8c331872 0x231447186a30cba 0x244407685d910b6) (w 0x2bec20789e500b2 0x2e623adc0ff08e2 0x1db46138535053e 0x14d608d897f13be)) (q (w 0x197429a8911044d 0x216c46288e30d46 0x103c02c80ed0bb2 0x89e07f847115f6) (w 0xe1c3b6843f184d 0x23c419584130982 0x11d404683a70872 0x173c32e80a308f2))))) (q (q (q (q (w 0x251a1c3c5db10b6 0x20b459083a709e2 0x3fc20e8c611376 0x72c1c380d4881f) (w 0x134c4a2438781fe 0x97458289050982 0x89c20783870446 0x212a113c54f0b0a)) (q (w 0x103e42f83878ab2 0x2df459144d3883a 0x153e23884d28a6b 0x2f7a440c97f0a69) (w 0x3fc06a885b0cba 0x15542ab88369353 0x14d44bf8965144f 0x16144d484d312cb))) (q (q (w 0x31a4138827b044e 0x154c06980ff08e2 0x26a660b8840844f 0x155461e83af1089) (w 0x19744d48c4b08f2 0x29542ec885b118a 0x10744628c1694ff 0x122c52a8a7f0bb2)) (q (w 0x38c21a84168917 0x14540e384c1067a 0xb1410c8151120a 0x11e40468439074e) (w 0x173c32e80a308ea 0x1b4a046c5db10b6 0x3b402586d10aaa 0xbcc092808d038f)))) (q (q (q (w 0x54410c8905038a 0x134c07f84710a6a 0x89c2a984710b16 0x31a413d827101a6) (w 0x231451389a8811b 0x14d44bf8a550bb2 0x10cc20b443581fe 0x162c26089450656)) (q (w 0x154c046843504ba 0x31a413d80d3044e 0x9762388c5a811b 0x30d443e85570da5) (w 0x71c42d865d08f2 0x29fa12ec0ff04ba 0x25fc61d44339102 0x21944168b210b5e))) (q (q (w 0x11c4219841d185a 0x155c1c3443381fe 0x1ea1c3c9731216 0xe1c1d3839f067e) (w 0x14bc1af805d007a 0x14d44b2821712fe 0x23412e843309a6 0x11c41138c6904f6)) (q (w 0x2362a980d301fe 0xcac2098483128d 0x10e41d388f10602 0x1974269847508f2) (w 0x16143ad80d510b6 0x3fc23881cb0446 0x11e41d78c3e844f 0x1974625854f187a)))))) (q (q (q (q (q (w 0x97607f8a5510b6 0xe841818361112d 0x1dc038811b04ba 0x11c40e58227044a) (w 0x95412b81530aa6 0x9b45d682f115fe 0x23413480d30476 0x30642a78616844f)) (q (w 0x177442d85ff0cba 0x34c07f8a4f01da 0x976061843684ab 0xcac20a88970d2e) (w 0x10e41d388f10602 0x71a19fc47508f2 0xcfa0e3c6670bc2 0x9542c581c709a6))) (q (q (w 0x11c40e58c2b0446 0x79c0a9826901fe 0x8ec1368bad15fe 0x3fc245415381a6) (w 0x71c2b18bce838f 0x1dc038811b0a5e 0xbc41138153044a 0x9b411d8bad15fe)) (q (w 0x72c2a9808d04d2 0x1b4203bc0d308e2 0x1b4a046c7f50762 0x1e9442788091772) (w 0x6344214153944e 0x2fb442541c78f4e 0x16140a94225944e 0x2b6c0bc89d314ee)))) (q (q (q (w 0x310c06981490296 0x1dc13f821f08e2 0x534550822482a7 0x34c0a58adb02a6) (w 0x103a0a9c07704fe 0x52c56d817913a6 0x1dc0a9841d04fe 0x2f9a03bc0d308e2)) (q (w 0x54e140890d1666 0x1dc06981cb044a 0x12fc18b89fc844f 0xa044d0823513a6) (w 0x89c0e5822504ab 0x89203bc07701a6 0x156441a422796a2 0x89a1c3c845067f))) (q (q (w 0x20ea113c07701a6 0x2b94177440f8ab2 0x5340a58c471542 0x1dc113822504fe) (w 0x164494407781a6 0x89e2bb822481a7 0x16460f80bb0fcd 0x1da209c0ed01d2)) (q (w 0x5cc177441d8aee 0x2682219c26f1342 0x2d3c56d44358e3a 0x8940e584350296) (w 0x120c14082248907 0x2a143ca441d883a 0x1dc2be841c8907 0x10762bf8ab480ef))))) (q (q (q (q (w 0x46c3b88c4115b9 0x122e6148c4d0d66 0x12ec269c1371341 0x14be140857113a6) (w 0x1cdc5bf85810e51 0x141c34785590c9a 0x1cec5a686b3077e 0x14bc39a89d30956)) (q (w 0x1dc0e5848b0e62 0x12fc2968ae88917 0x14bc2458c431342 0x72c14089d30ae2) (w 0x122e03b8bff08e2 0x2362297c5550e71 0x1dc3988ab10502 0x122e03b8bff0916))) (q (q (w 0x2ad229acb5102a5 0x1de03b848b0b06 0x2d52245c1331591 0x16dc177454f9452) (w 0xb2452481e70bb2 0x154e05d818d0206 0x1c5440480ab0105 0x20e42787a50da6)) (q (w 0x158e2ec88c51229 0x16be60e826113e1 0x15fc2dbc5590de5 0x237c5b681d28c2f) (w 0x1c7634886870c06 0x1bb23adc1f314a2 0x27c230bc0770c2e 0x5240be886585ae)))) (q (q (q (w 0x24345508ada9103 0x259612989a09253 0x27f637a85570dd9 0x153a52acc230dad) (w 0xbb608d82ed1886 0x1b9a2a7c23b1341 0x1bbc35785530b02 0xbb403b86170dbe)) (q (w 0x158a176c07708e2 0x11c636b8a550156 0x1bb423882ed0b6d 0x1dc36f86f70dde) (w 0xefc49d42ed8c2e 0xbb403b86d888e3 0x154e14089fc85db 0x27f446c807705da))) (q (q (w 0x156437642ed80ee 0x1dc17685638de6 0x1c1a176c0770aa6 0x16da2a9c97710ce) (w 0xbb403b86ed0b06 0xbb645281d080ef 0x211a2dbc70b17f9 0x24aa30bc6d3172e)) (q (w 0xd7c5b2470b8292 0x24dc40248a58606 0x29562ab88329257 0x202253fc5571075) (w 0x5a540c8010aae 0x1e603c807d0686 0x23aa03ec2c511dd 0x72c3bd41818302)))))))) (q (q (q (q (q (q (q (w 0x1dee40f8b1e8687 0x2412475c4bb1775 0x123c33948ef960a 0x63e096818e891f) (w 0x2a0a339c4910d05 0x12442744683862e 0x24160808bc889d3 0x2d323b4c1010ed1)) (q (w 0x5441aa4a5794ae 0x27de0a889f686ab 0x226a541c90d1541 0xc3c341489b854e) (w 0x27de10d89f68d07 0x304204ec1110139 0xec41c840f981f2 0x2a8618b8aa2950b))) (q (q (w 0x2a8e36184410d61 0x1b7a558c1bb17ad 0x2b3208ac6b9022a 0x155c3654acd843a) (w 0x136c4094add8da6 0x306c0f986cc95f7 0x3ec3734b1f831a 0x1ac2590c7290d86)) (q (w 0x25e436c4b2781f6 0xae415b8a6092f3 0x2df6079897696ab 0x2c9a5cbc2c11645) (w 0x122a593c97901e6 0x311c0aa89630012 0xa04486855d056e 0x23ac2b74155837a)))) (q (q (q (w 0x122e140825304c2 0x2a1a475c4db14f1 0x25ac44f889d091a 0xecc3084a7989b6) (w 0x23ae475877a8c23 0x25a2477cb0111dd 0x23ac5ab49698422 0x79c10582050582)) (q (w 0x2e5a475c2f505e2 0xbd4178820b040a 0x24b456588ee950f 0x2ea2496c21311b6) (w 0x2b2e53b88ef02f2 0x84c46d892d058a 0x24b62bf858301ae 0x220a580c5830449))) (q (q (w 0x2042441c4b1095e 0x5043868abf023e 0xa7c15582ad05e2 0x12d425985950b26) (w 0x20743e987590abe 0x200225ac89d0aae 0xdcc2238b978b02 0x1b2c54d88109777)) (q (w 0x2a6e08d811f0dda 0x35c4a5c18d1295 0xa7c160877b1787 0x2eec3868a9b05e2) (w 0x1e7425a85030d22 0x12d60f384db0aae 0x1bb41dc80110c69 0x252c06b82110d96))))) (q (q (q (q (w 0x20743e98759055a 0x2f0a008c5d103ce 0x2a6c17888eb053e 0x15942b380110e1a) (w 0x1a9c48785031276 0x1e740f384b50d56 0x462ab883309b6 0x1604408843f1001)) (q (w 0x2eec49b870d023e 0x2df439843b989b6 0x12d6386879d0dda 0x217c365846d1021) (w 0x193425a811b023e 0xee435586a90bc2 0xbd417780f1053e 0x20ec3ce88330022))) (q (q (w 0x461128b010aae 0x441dcc5571069 0x16f45158b968023 0xa52236cbbb0d56) (w 0x160440080bd135a 0x2f63e987590b1e 0x16c405e8a990b25 0x133c098801f0cd2)) (q (w 0x1a1c45f86ad1582 0x73c00785eb113e 0x146430185bd1126 0x63440e87d30eb2) (w 0x7e15584db113a 0x7c33e869114f1 0x7e3ac85190556 0x1ab41498423099d)))) (q (q (q (w 0x200434886870b7a 0x16542af85810a06 0x136c2ab801f126e 0x17d4335401f831a) (w 0x2b0444f81311606 0x1a9c30186ad121e 0x204400f86ab0d42 0x136c06b8077031a)) (q (w 0x20ec3ce88330ef6 0x2c040f382eb0aae 0x4413d82250a32 0x2eec4558a58803f) (w 0x12cc2b58140817b 0x1a8c280889d0abe 0x7fc330865f121e 0x1b2c43e8c3503f2))) (q (q (w 0x2f43868a9b0236 0x1f4c3ac881110be 0x4c60788557103a 0xa4c024818303c1) (w 0x1e042f085bd01d6 0xab45dd846d0d56 0x47c38687311216 0x155c3ce80f10262)) (q (w 0x42c05e413189b6 0x2f6376881110be 0x8b41f388e70a61 0x200422386990efa) (w 0x16f445f80bd0b02 0x1c345dd86ab0d42 0x4c417982e7058a 0x20ec3ce883309b6)))))) (q (q (q (q (q (w 0x2c0417f801f0aae 0x4413f827b044a 0x160459d40118772 0x202200fc71506e6) (w 0x20645bf80bd8b02 0x1b4c42780f1023e 0x9ec13f8b2312fe 0x7840c182928263)) (q (w 0x1bd45be873885d7 0x1aac2f087a50e2a 0x211c42084db003e 0x25aa00fc84f0f4a) (w 0x2c9428180d7093a 0x31aa1b9c4db03ce 0x1dd434785810c9a 0x213c26d81e71276))) (q (q (w 0x11b642386d3077e 0x12ce49b843f0179 0x5841378ad9112d 0xbbc16282c11646) (w 0x1dc37a878908da 0x3c408f811b1032 0x2ed44b5446d8fc6 0x35c4a5867d0d22)) (q (w 0xbd4543829f03ce 0x136c3d2846d05e2 0x18c2236c84f108e 0xd342c9842707fa) (w 0x25b40a0843f0176 0x7fc24e82a91012 0x257428084b30b02 0x1ab448786a30c2e)))) (q (q (q (w 0x198432f83bf117e 0x4c440c87390cba 0x20ac3f08767023e 0x213c423884109b6) (w 0x2c8c4bf86d3034a 0x1ce2098c27b04fe 0x1a1c1b944b38096 0x224c2fe88730cee)) (q (w 0x79c59280d70966 0x25fc369813105e6 0x9ec13f8b23058a 0x1e94420801f08da) (w 0x4442788471072 0xe82008cb01044a 0x1d6a00fca9f03b2 0xfcc4ce41318766))) (q (q (w 0x29f42d0848083b3 0xdce0a58bb285e7 0xb16162820505dd 0x1a42236c11f17e5) (w 0x89225ac0fb0f9e 0x46008855f8afe 0x17622b2c1f30c21 0x2ac148426584ca)) (q (w 0x12c176456b855a 0x17d613d8a288b1f 0x184606b807717e5 0x185e0a5827f0e15) (w 0x200448a88c71491 0x1e74386890b0d96 0x19a62ab883b1066 0x160409080f115c6))))) (q (q (q (q (w 0x160c06b857f0c22 0x35c03b846d044a 0x18542598aee88db 0x26a439c86d30156) (w 0x206408f81210e2a 0x15fc078846d0f4a 0x8942c180d700ee 0x2b8c593866888db)) (q (w 0x145c0e2891a8967 0x277c11183df05ea 0x184417984b30a2f 0x11b445a858101ae) (w 0x89400885830afe 0xbcc28b80828967 0x213c40c87391676 0x35c03b85810966))) (q (q (w 0x11b445a82250b06 0x155c17340838022 0x20c03e85f51646 0x20e008846d116a) (w 0x12142f8800102bd 0x2b02000c12f0b96 0x59c000848d0922 0xa4c0ea81ad0482)) (q (w 0x60c688931362 0x8cc273862b0c11 0x165c0c2837704a2 0x33c06680af0b32) (w 0xab42b584470526 0x2be421870f0dde 0x231433b85ff0001 0x605d85d90bba)))) (q (q (q (w 0x2bf2066c27f06e5 0x24b45658a1104d6 0x72c112857f0b06 0x4600880830426) (w 0x2c18180630749 0x249c4d040838602 0x116022838a819f 0x1aca008c2270021)) (q (w 0x2c9c4bc86f9020e 0x4be02680ec820f 0x1c320b3c3b9108d 0x22420eac73112ee) (w 0x2b62128cb7f10f2 0x16c5b1427f82c2 0x7840dc807885e7 0xffc516872080f3))) (q (q (w 0x1ec01d81268373 0x70427e407f80fe 0x1840f08a9f0742 0x2e5a1bbc19f06c2) (w 0x1bb415385d5087e 0x1bec2ab883b0f6e 0xee658082250022 0x1e121ffc5fb05c5)) (q (w 0x3024390446d80ba 0x109c1fe8356890b 0x15dc51343578852 0x159c28343b98772) (w 0x302c3d7448d85ca 0x44408286f88967 0x4143934111890a 0x16f417544858f5a))))))) (q (q (q (q (q (q (w 0x139e2bf884085d7 0x1f84427801b044a 0x128445c44fd9056 0x89c27e4517893e) (w 0x1e2400887bf0f4a 0x13f61dc8b01108e 0x2ec4b38a0513d5 0x159e40487a50e72)) (q (w 0x141c15182a11105 0x213a2b5c90f05c6 0x159c21f85cb8aee 0x2c0427e80610be3) (w 0x13f61dc8809044a 0x17722fdc3af13d5 0x15ae42d861f0ad6 0x1bd420d89c31685))) (q (q (w 0x1d9c42d861f0ad6 0xebc41c882b0fc2 0x1efc4b988690fee 0x10ec21e83af0022) (w 0x13f43fb80bb0bf6 0x211c58087a50e72 0x8942c083b91012 0x2a2227ec3b90d02)) (q (w 0x160411246118d1a 0x19a608287388c57 0x441dc87bf09fa 0x104620880e289fb) (w 0x271a335c03513b5 0x824004468d80b6 0x158615385608d53 0x251a13fc20f04fd)))) (q (q (q (w 0xe7418a831d06fa 0x5840ef431d8d3a 0xb2c2d2469d841e 0xd8e1cc83628e17) (w 0x1aea276c4ed153d 0x43e5fb8701021e 0x13b22b4c3d10ad1 0x21040c1884f06c2)) (q (w 0x7bc16482ed0802 0x20ac3f084ff0096 0xb2639c80bb020a 0xb24369805d0be1) (w 0x202428c8739020a 0x90451042c98f4a 0x26c421681ad03d6 0x2fac1a788930526))) (q (q (w 0x1e9405d882b1082 0x17fc2bf878900b2 0x17642ee88c511c6 0x1e9416487f71762) (w 0x41427e88090b06 0x1a0400887bf0e72 0x89428c83b90f12 0x159a0d6c2250b02)) (q (w 0x90639c810500c2 0x60c4da868d0da5 0xd3c32c88c30bc2 0x1fdc27380bb1576) (w 0x414404843f0482 0x15dc42782a70e72 0xee400887bf0f4a 0x8942c1858109fa))))) (q (q (q (q (w 0x6b61dc8681035a 0x274c5648a931365 0xbc1d14241823e 0x2c6c46a80088593) (w 0x139e11b854685db 0xe72276c54312a1 0x1ada2a3c3010606 0x26222b3c697092e)) (q (w 0x126428745f18436 0x13ec2894497892e 0x1ade2de82928d2f 0x1b4e44681f111a1) (w 0x1e523b3c1f10a05 0x10bc1cf47758b72 0x1dee59f8950885f 0x15923bec3b30b71))) (q (q (w 0x44c3784565809e 0x2c1c31047818d9e 0x9c429989188f0b 0x105a3c4c5750ada) (w 0x125c512442f885e 0x1f8e4ca85a48fc3 0x211e203840d0a61 0x217e306840d12a1)) (q (w 0x15d2434c33b082d 0x1f6c1904879897e 0x121c5464883904a 0x18463088aba913b) (w 0x210c3fc8abb1015 0x15b42948416913f 0x8aa45cc3410676 0x24ac40148d1837e)))) (q (q (q (w 0x238c44f842711ab 0x5b42f2489f8d46 0x19940d384930c92 0x165c1fe83ef1406) (w 0x241c3e043ef85c2 0x1c043d787b90f5a 0x2aec38743fd8f76 0xa4c15687050e0e)) (q (w 0x154c2ec88c511c6 0x241c39a45e596ea 0x1ca439387330df2 0x4b404483ee8c93) (w 0x23cc149889f0522 0x216c30f86a3118a 0x2de43a743ef8bb2 0x15fc31986850e96))) (q (q (w 0x1a843bf87208ccb 0x196445f80110c52 0x1ce45c18abb055a 0x1ca439387330df2) (w 0x2bc40147078afe 0x2be5ba80d7031a 0x1a8c057827f0981 0x17942ec85d3118a)) (q (w 0x15dc28c87070aa6 0x13fc07886650afe 0x27dc4768122815f 0x12ec4ce80090a52) (w 0x125c4b881d9140e 0x76623d857f0aee 0x210c3fc8b791015 0x76405785e58e76)))))) (q (q (q (q (q (w 0x2a4c2bf849712e2 0x3c4332847b0aee 0xfbc2a940af8872 0x2dd42bb85190872) (w 0x9020ecc57f0c92 0xff400888ed0a56 0x3c42bf857703b2 0x15fc21c80af0bca)) (q (w 0x1c7a057c0f10aee 0x1784078858301d2 0x1bfc056896f0cb2 0x1c7c3ca87930f3e) (w 0x160c2bf8439015e 0x40407b86b0815f 0x2a4c057889c83b3 0x1df439040af8aee))) (q (q (w 0x1c9c39987350d66 0xfbe05d84268483 0x3c408e87d90da9 0xe4402686d487fb) (w 0xff424083a707aa 0x2ec21486550c82 0x1fe44058849069e 0xff6418873b1086)) (q (w 0x14ae433865307dd 0x105c1f38bff1502 0x25c44c3833d0972 0x10e4078847b092e) (w 0x1345358aba8bcb 0x208c36480bb069e 0xf7c3ff87ed0e5e 0x1202324c3a70286)))) (q (q (q (w 0x117421c86490bca 0x1b243be87b48bcb 0x270444187ed1046 0x80413c889a8c93) (w 0x1b043fb87ad0dca 0x9da329cbfb0fe6 0x1ee4420883d054e 0x1a8c30f875d1042)) (q (w 0x176442d82fd069e 0x9de433852b12ce 0x1b0c402877d0f5d 0x194c13b86c99006) (w 0xa9c1008ba684ef 0x1fcc3f386c10f5a 0x1b3410087d68e0f 0xd3c30f87b9107a))) (q (q (w 0x9c4433896710b6 0xf9c295474b95d2 0x1b242bf85770e96 0x192419782770e0e) (w 0x11ec08f811d0482 0x118422e843901e2 0x15dc2bf80af0bca 0x1b2608986d88c93)) (q (w 0x1acc00882410e42 0x1cbc4c383d51172 0x2b72120c45d0afe 0x19642f080ef009a) (w 0x9dc59080bb07de 0x105c008865307ce 0xf8c197833b1172 0xa9c61240ef8afe))))) (q (q (q (q (w 0x4455d87b5117e 0x183441188250176 0x3bc1ea87ff0fda 0x10e432484810482) (w 0x2bc2f2846108ba 0x17941fe85770afe 0x11742bf85770872 0x12e437d40ef815e)) (q (w 0x261c22e814312e2 0xecc31e42418f36 0x1e3435c8201009a 0x1bea13bc11f023a) (w 0x1e8413b84811172 0x1e9c4c3834f0482 0x1c7c3ca87930f3e 0x15dc05780ef0f36))) (q (q (w 0x2d62057c5830afe 0x10641048693047a 0x10041f480d70836 0x9c4289891903ce) (w 0x15c41b3837f070a 0x2874203852908d2 0x17543fb87890976 0x1f9c3d686e5054e)) (q (w 0x10e43f487eb0f86 0x13fc05785770a32 0x90615385d481df 0x204c3dc88410dde) (w 0xcee5508a4284ef 0xf8e03e82230d2d 0x237c45f89d71511 0x2bc09443fd869e)))) (q (q (q (w 0x11a438d857088c3 0x2bc50e84070a52 0x15fc2bb849712e2 0x2bc19d84610022) (w 0x90436c44618aee 0x90639587210e72 0x1fec40485610f5d 0x9dc120856196f2)) (q (w 0x1c822eac66f0afe 0x1cac39687230802 0x23ec3d744018a56 0x9c452784010e52) (w 0x8242b881e701ae 0xf9c203852906aa 0x12ec5038a1d0012 0x199407785d50aba))) (q (q (w 0x13fc28c84390cde 0x2bc19d849712e2 0x2e1a200c57f0aee 0x2b7c5ab8c27031a) (w 0x1caa2eac21f03ce 0x179662786e916f6 0x293c2f285f50ba9 0x13ec289821301ae)) (q (w 0x11ac230840100fa 0x15fc2bb80af0676 0x13405f8a8480fb 0x1fe440586d5069e) (w 0x1f440d873b1086 0x2bc2bf85770872 0xf74243846880fb 0x12143f440bf86fe)))))))))) (q (q (q (w 0x204c08287b88677 0x118608287ae8803 0x27da234c0bb0c21 0x28745388485880e) (w 0x10e412084bb140e 0x15fc2bb849712e2 0x15fc2b082768483 0x2874242800884ef)) (q (w 0x3bc13b84bb140e 0x125c4b884390cca 0x1f4120857f0aee 0x3f437440ef815e) (w 0x3bc0dc87b104ef 0x2fc03e80af0482 0x2fe03e80af0aee 0x1a941bf88470ead))) (w 0xf8c09c800913c2 0x255c27d8a7702fe 0x25fc4f2811b160a 0x3be2bf85770446)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5821333838919515698717910129434638),(2,36271648864107700828045351),(3,14794586003383372562438),(4,1026919682631073931),(6,9664806928),(8,2031809),(9,13020504202),(13,20771479611373918284407259527203119136),(14,3367548648892260790728930442054176270729756678),(15,71335294263840300300902575),(34,71334740861516989502693515),(59,12952805423),(60,53199193202684587280572558),(62,601711705027769373569856962619),(63,554660008826812761434901012616),(65,113812541128848),(66,58654213782778251633642296189116481565),(69,15532527832722422530067),(70,8929151952371149709393),(71,139104396050625),(76,212523165492200682788326650029407069528578917757329434),(78,4612122915974116999197),(87,8966131051249666736322),(92,12765628834200420605963),(94,136355750281306),(95,4929222287587486708284271459541051),(98,68010231737543660301041803),(99,119860392050843),(102,1089977225179422889),(103,101167016583342),(105,264943046905883796468719206431),(106,86446239720610822038487071),(107,1425454),(108,869297544769167533),(109,6936786507619185672332),(114,66498742345067554189582476),(115,264946674421302465400494309390),(119,73451135867634433597350033),(124,3579078221848289452046),(131,10470162465),(135,864776900026572833),(136,105563586043937),(138,837748702038147105),(151,1288072926284996625),(152,34155991790794801254899726),(153,13020487818),(154,13020520586),(155,16443195571),(160,14905419600110310195234),(161,8892357587952331268290),(162,13020536970),(163,13020602506),(169,9187564022332975857832),(170,1121502422772441265),(173,2089335797133173826439968242941962),(174,1324083581899038726),(175,1324114368224616454),(177,11678318759),(179,16644964464),(186,1053944579802652841),(187,13423141001),(192,1908873),(199,247605539200129040543652315146),(200,10994736874783114616842),(201,10994736881380184383498),(202,842269349196734606),(205,190767415156762),(208,1053944579064430763),(209,1053944578930204810),(214,2031713),(215,1860030631871299598),(220,12885696545),(225,41875144472763757057525538908229812372),(227,9298212957725321977899),(230,94902890714776554564698127),(234,1288115262180515872),(236,702640711069343775),(257,2271877479334687806636249575604240),(272,1121528812259319953),(274,2031858),(275,2072824),(276,106696890622551815101317200),(281,1378164161628233746),(285,133053390684339),(287,34458075581661781965504552),(289,16980582581),(292,309514329630138468605683433504),(295,517249969341432039186687935647780430217282),(296,2535581004225145997741678519263246),(298,623997044361407770916698833064),(302,8117553796212875042955),(306,47689867897405986416921665534679031834),(315,1008859097451470879),(319,132502896582795),(353,133606300934345),(354,869295894897729693),(356,936862535571259531),(361,1135012671898730652),(362,1121502422638133421),(371,98967590600806),(373,130872714015405558066536474),(374,68915892971990466314748043),(377,1058442681200550027),(380,2914887322415409610766),(383,1917155),(387,1130563),(390,14794739153262386675778),(398,74962293200712710368125126),(404,1468229558448218118),(406,13826064583),(413,1008919579114192929),(415,16107069552),(417,1080969473349263407),(420,57491443542417847953778846112267059206),(424,11806479192865420607517),(425,1026919682966642856),(426,75264524556531677361733805),(427,470970237928200221631537325737655631298570),(433,8043721780623295242378),(434,1053962173263995018),(441,1089973376754507945),(443,9298240006266692165771),(451,16242311280),(476,16643989601),(490,8412728724089973784721),(491,8892357580805304238225),(500,309514329630174497402702397472),(503,12765561280206010277919),(507,133055538430163),(510,15237492540627860717647),(511,19647258394225192691089440),(512,8634085138372831223839),(513,309517654212968340240143351840),(519,16912449651),(520,74054823978158554413744268),(521,86446239810705904330080287),(526,1925150),(533,1562766664964194318),(535,8154447283261118398606),(537,869298094525005998),(538,75264561364439336561787048),(555,8412710713539151020189),(556,2150183021712667094620374800023562),(559,9335079445721964413122),(560,8043645160598173655071),(562,9335079443521531822237),(563,11806353092076122865689),(564,264946977058590268120166260767),(565,1135030266232520860),(566,1058460275534078091),(568,111225787599529899735777297),(569,7708187196958688130282974519984208),(577,8265123232005697019962),(579,995412629463302338),(580,1982691),(581,9187564022333110132913),(582,911220587444230069240163860512),(583,297137347494716228791800496162),(586,1026923531391565992),(587,16175112400),(601,8043645193034236928064),(602,1661845306607804430),(603,13282196222757367775272),(606,139103322202320),(607,131957033337000),(608,136355079848104),(609,1117024664621293736),(616,13355924648408021327914),(617,1103484175636611240),(625,2535581007851665260734022372622370),(627,1094498968560877749),(628,307042076882487431396084695084),(629,7383693401798483610300883088785451),(630,9187573055373505634504),(635,1135039063399415980),(636,1080994218401956011),(637,1135037413930541228),(638,16644964449),(648,1085495066498629805),(651,31738103154494604124217358),(659,4612203982417885093917),(661,3394610782212584636447),(662,134704335896755),(663,16643940382),(666,1121528811319943342),(669,136903493353653),(670,133055538405577),(671,4427745561524495081490),(672,34156139261156903793066016),(675,13960339651),(679,8929061902373264670888),(680,1135041812513849524),(681,10552519480646496944159),(685,224308426063974),(687,2031851),(689,1982488),(690,37783101309046414865981457),(691,76171477306278364961136840),(692,1085487920612253835),(693,26216945751939740300780551935304179265296927047712),(711,14508844018487257410519057),(720,133605361328329),(721,1121529362954821816),(723,14351864145614343323654),(724,75262421235841874316984368),(725,297135835857880420980431011864),(726,14647012050793696149510),(727,75264672256576809394880656),(728,14942159955973048975366),(729,15089733908562725388294),(730,15089887040847405711394),(731,810742502202245148),(732,309519165923712737481087778833),(733,11806425149670160719904),(734,3547451),(735,139104932987093),(736,3318025),(737,3318029),(738,3350797),(739,3481873),(740,14315123789751604543522),(741,136355750314104),(742,76169447916704787734986908),(743,3449113),(744,3547417),(745,3416349),(747,3023135),(751,14315123807345938333762),(752,3547423),(753,76171514204266813741146311),(755,14499591248083033849922),(756,3187015),(757,50180425894263872336332128754988285986),(758,123615100291544634567647238),(759,3186987),(760,72845455256518530608226440),(762,106115020095645),(763,14647165200672710262850),(765,34155733486838172413583386),(767,3481903),(769,3547439),(770,9039931532844889342146),(771,9335174030110500602040),(773,24181431311140196295327758),(774,2040037),(775,3383611),(777,1621361843598065703),(779,9298244486775166017692),(780,2515266397298923014271456770277404),(781,3350845),(782,1130597),(788,3547457),(789,2031835),(790,2028448957264014187361744988487686),(791,23879015370781403396653070),(792,14942313105852063088706),(793,1130526),(794,1130598),(795,15052993570294320398402),(796,16241475698),(797,1121528814004191399),(800,3481935),(801,3514703),(803,34458075586179676921987090),(805,16107257968),(806,3514721),(808,2842945),(811,3514715),(813,10470113308),(817,3023201),(820,1116958684795641889),(821,114363102224523),(822,3383655),(823,123158188392481),(825,277331515939597768003812868140),(826,34156139382775536758947882),(827,3416427),(828,3481963),(832,16644128888),(833,9187564041576979701936),(834,15704604778),(837,103915594293390),(838,1085463728873414795),(841,297140974714950986839901093940),(842,584376614251204040031361687691),(844,11585118278274758623261),(845,16712106163),(846,132502896591017),(847,1418702609883955260),(849,3416445),(850,1026919683100868776),(852,72846193157824270782759051),(854,3383659),(858,11806208973589243494429),(859,1950091627960025114),(868,35736342741009),(873,34154552733070276633559054),(877,1130520),(893,16644522042),(894,1080992017566744744),(897,1085489020191482032),(901,9335151509363249029277),(910,111527207249060129654824974),(926,24181431293125797785845777),(928,12483379258),(930,12886032448),(931,1292583126337929242),(932,123617277192009961460531234),(935,14630862938),(937,15033516128),(938,4612172457219889520669),(941,279805884750195533073965260814),(943,309519165813032273038830600224),(944,113809185431598),(946,18136064199188913963876366),(947,13577312604388730609711),(948,292764765259030545),(950,1135006073687965820),(951,1026942225236975816),(952,136902151209120),(953,34155991763780352463994912),(954,36225235722844402671085378305479933969),(955,34155991763778153507848224),(956,8412728724089839567008),(957,76171514204273411884818632),(960,1080943082922844193),(961,8412728728488221728962),(962,11843372707404541820988),(964,75264192123261402676166688),(965,37781330205425513064038426),(999,238046415151118),(1000,24181431311140196295327761),(1004,34155069322960886986653713),(1008,5111783787106199729096995039183042),(1009,76473745668184817652080828),(1031,1008905284121591904),(1059,1094498969097773234),(1064,16309248198),(1065,8264925050529462878257),(1066,864786795631353905),(1067,12323370859288645460042),(1068,113813011112078),(1069,3383583),(1070,2629919),(1071,1121528263443390664),(1072,16711688309),(1073,1292568831210160160),(1074,623997042553383650165720973468),(1075,1288079525166710815),(1076,14094573769),(1077,95668988412047),(1078,932357836364963985),(1079,1292568830941724704),(1080,8264979067335235330075),(1081,3383599),(1082,12986944725439260139551),(1083,981886980193509403),(1084,1121528262033866920),(1085,194065950040078),(1086,1080943082252017745),(1087,1080943081916342302),(1088,623997044029154704558679990428),(1090,96218677321870),(1091,8412670175645416308881),(1092,68916594069877852527411339),(1093,132506252443855),(1094,11806425149669892284448),(1095,1734183115005916078094),(1096,10551947470165694996494),(1097,11142315338119512449038),(1098,75264044905152565847982261),(1099,13020586122),(1100,14630723674),(1104,72846193301955953345216706),(1105,34155069322960336895287313),(1106,120410416439480),(1107,19647258443765338347929626),(1108,2398346971950310744078),(1109,3121505),(1110,132506252337312),(1111,2892097),(1112,1445708812874547232),(1113,29319845686888028321480733),(1114,132504104542368),(1115,132506252288160),(1117,1292586425543950368),(1118,3121473),(1119,3383643),(1120,2892123),(1121,27808651491857247890653210),(1122,3416379),(1123,2580767),(1124,3121499),(1125,16912564348),(1126,9335079445721024839840),(1127,29319845722916825407553568),(1128,8855301943827094438029),(1129,8412728724089973891266),(1130,940906974040123966614305194044),(1131,3514655),(1132,139104933011640),(1133,1085473625686343855),(1134,19647258394225192422604814),(1135,3383631),(1136,3579082724901046706193),(1137,3416411),(1138,10551947470165627838481),(1140,139104933011688),(1142,16712106177),(1143,76171477306278362813399208),(1144,936862535235518608),(1145,1134992872366907451),(1146,837755299443515453),(1147,8929061886975671803965),(1148,76473745672681269380055234),(1149,2398328957551801262094),(1150,14094557385),(1151,842269899086766219),(1152,932347939015483531),(1153,1771099121151472033806),(1154,292766964282286097),(1156,106114617516174),(1157,102265051201563),(1158,16711983288),(1159,3481969),(1160,1135030266030686301),(1161,1080987070167130256),(1163,11806208971939372072977),(1164,37783211921949166198521888),(1166,1135037413930401964),(1167,1135044011537268948),(1168,309519165923789295375412863002),(1169,11142315338119445266446),(1170,19647258394225192691040270),(1172,76171514204273409065943220),(1175,9150422825756194070571),(1176,8892357580805304344770),(1177,109411771653779054783848495),(1178,1080943079768596527),(1179,14020088508102268911676),(1180,16712106089),(1181,13577366650333239574576),(1182,8412670174545703395522),(1183,8412728729038447247554),(1184,123709756711120),(1185,7084252354570109820987),(1186,132505044336841),(1188,7084387452663326171179),(1190,76171514204273411884744904),(1191,16711614569),(1192,1121530463741837512),(1193,136901547139241),(1194,1085491219147604166),(1196,15101173920),(1197,11946737721),(1198,13577312604388663763017),(1199,16712106153),(1200,869290945081884715),(1201,6789212565475876470904),(1202,851281496790909096),(1203,3394610777814538125343),(1204,869290946088542269),(1206,13356005721448725102666),(1207,104576031414278396255133725),(1208,76171219020335037466517712),(1209,3579064711049474465818),(1210,29319698112917294823981070),(1211,1288061931168718877),(1213,12765709902292852490266),(1214,114363102093451),(1215,106114483200145),(1216,16617053857906804223007045228454756369),(1217,13577312604388730871887),(1218,122407096840658888262115334),(1219,8412728729037172129949),(1221,11879694503),(1222,106113609998385),(1223,15101296721),(1224,6845636641),(1225,309517654397557380915957006361),(1226,1121530463809020113),(1227,15101173963),(1228,1878069771875614780),(1229,139104932995265),(1230,115462546981058),(1231,16712007849),(1232,101167016558760),(1233,4612208486017445355549),(1234,1562802403186180128),(1235,15906644173),(1237,37783212016548400826384464),(1239,1855536378965262368),(1240,94904624852840169098043423),(1241,131957033336999),(1242,10551893412126692425745),(1243,12765561280205473407007),(1244,1292601820317450300),(1245,133055538389193),(1246,2398346976348357255194),(1247,34156139369251542462447686),(1248,8412728721890346549405),(1249,11806208973589042167833),(1250,122105197422654854925770786),(1251,1085463728873414798),(1252,72542670448848202592682128),(1253,111225787599529900205940815),(1254,14020646961052125724729),(1255,34155991687204313848217632),(1256,14020088509201847386163),(1257,16712007873),(1258,12765709898993713274909),(1260,14020088509751939129436),(1262,133055538430150),(1264,132506990485680),(1265,1504253408134668358),(1266,1085473625417687185),(1267,1630361895557636173),(1268,117570471193471488694116358),(1269,3579082725447983947802),(1270,123616834470152191827386402),(1271,1441253589946695712),(1272,136902151209136),(1273,1589839395187032124),(1274,37782916796570231252451357),(1275,9187564032778806075537),(1276,9298280542513307353309),(1277,1135044011537342665),(1278,2031640),(1279,6368958896100940945220405467365416),(1280,11806479192865622130720),(1281,11806479192865622065184),(1283,16712097973),(1284,1135041812513849533),(1285,139104932921557),(1286,1085463729074946190),(1287,11621863147636018077725),(1289,34155991763780352531103776),(1290,932356186829086859),(1291,1950108670390173727),(1292,8892393620597372199057),(1293,2974049),(1294,128107199185090),(1295,1715921489766907935),(1297,1085496716772638891),(1298,5111783787106199801156788100366530),(1302,6510092321),(1303,10551749296938616569873),(1304,106664373108874),(1305,32340979549718945017839630),(1306,133605696028768),(1307,67707557569739948162424879),(1308,8855274904080005603375),(1309,15369437304),(1310,72543814313632103021019278),(1311,936862535705018507),(1312,1085473625619234989),(1314,96718677547955175890878481),(1315,9298244509316563935374),(1317,136904030462136),(1318,1121528814205788361),(1319,113259361722383),(1320,13577312602188029493265),(1321,1085496714558021774),(1322,15704465514),(1323,72542412068313880431288347),(1325,12322934001327489499150),(1326,927847080649941007),(1327,8929021365024385925136),(1328,1089970077414260850),(1329,8929093425371431690354),(1330,68915929924028158407221423),(1331,579413066993516285054074077322),(1332,837768498281513018),(1333,1562793056464879630),(1334,8412526042313250930856),(1335,873795096478564507),(1336,98967590600734),(1337,309519165923762285324668370958),(1338,864790096045736000),(1341,1080977169931051089),(1342,9298172442926029996188),(1343,16912449657),(1344,16644784218),(1345,76171514204273408931692711),(1346,12322861933837510909966),(1348,12322906976431257542726),(1349,12322906976431257542670),(1351,2957607),(1352,7195099482442733838508),(1353,1135028616763613340),(1354,1121502421899878560),(1355,1053911039865626654),(1358,1085466478122491934),(1359,129758144315562),(1360,1008923428546789520),(1361,8043483056850581823504),(1362,828760199850746027),(1363,113809185431582),(1364,12987016787981905813536),(1365,1085466478122246174),(1366,1139516821147680944),(1367,942110),(1368,1067478468093370536),(1369,8892357587952868163778),(1370,1982494),(1371,139104932765865),(1372,981843547941068830),(1374,11585037196439035723823),(1375,122408351372412926619615298),(1377,1135026959375114270),(1378,1013423729169260689),(1379,76473561164692741804105885),(1380,136902151127206),(1382,106114214789265),(1383,8597124086889448800398),(1384,1080981022584717456),(1385,9298212923638247186507),(1386,134702523916454),(1387,1139516820946280621),(1388,96768768655499),(1389,1089973376754548902),(1392,123315045737123898500644930),(1394,1089975026021990566),(1395,9298280541963685331113),(1396,136903292166328),(1397,12987016787981637378080),(1398,14161338506),(1400,596757225045819665082477830289),(1401,37783211921949165929889821),(1402,18112759891526742782501747786997104674),(1403,1085497267669303441),(1404,139101174407344),(1405,8634085101539662078048),(1407,106115490029744),(1408,2031803),(1410,16175112368),(1412,309519165923789313519502458912),(1413,1026919682631073959),(1414,873795096478441611),(1415,869283245211238416),(1416,16443146389),(1417,8265069165717538734161),(1418,113811198697502),(1419,68915929865478614002499726),(1420,8412526041763293757582),(1421,8412584591307564245134),(1422,111234162421339913628229664),(1423,594281947880267333963476230187),(1424,119856431841313),(1428,1990883),(1429,9298023757610624966720),(1430,8892393606851329269916),(1431,62871780364736984255660168),(1432,68915893012529460567990439),(1433,1121528811319943341),(1434,128106930651219),(1435,1135041812513841332),(1436,76171514204254717905141940),(1438,1121502422705234089),(1440,842272647530389643),(1442,139104932765880),(1443,136903225057464),(1444,1135041810500378803),(1445,623997044361407790160233005240),(1446,1080943078694838302),(1447,136902151053479),(1448,136905372475561),(1449,12550823966),(1450,8929093430319905046642),(1452,927840490828922958),(1453,1130611),(1454,1982602),(1455,14630674522),(1456,12766061180315008196639),(1458,13020627082),(1459,1121497474366013608),(1460,136905372401833),(1461,8265123242997524987979),(1462,12322888955985366671374),(1463,12483190842),(1464,15704416362),(1465,16242262122),(1466,981870484633411611),(1467,195),(1468,32342160285471893740584991),(1470,1288061931101593625),(1471,106390084321065885076029457),(1472,136354475171936),(1473,85768014356507),(1474,932341891634380939),(1475,225322920576877649162462814222),(1476,810742502202146832),(1477,8412728714191080497297),(1478,13577312602188029632529),(1479,34458075608697675394416658),(1480,136905506693301),(1481,4611951758295341195293),(1482,37782510941179011878092831),(1484,14020088509750865256508),(1485,626472924550663518751311913154),(1486,122406174417886809864421391),(1487,9335079445720555077792),(1488,1292559484488859662),(1489,1860036677842763807),(1490,1445705512124678175),(1491,27505460743210812423012383),(1492,8633913992795529773222),(1493,13577348635934797013040),(1494,12685058214),(1495,13577348638134156230704),(1496,86441553765684210439553055),(1498,13577312604388663779376),(1499,11142306355109513519118),(1500,309514329630174494103362068497),(1502,9298276025712023183453),(1503,1771099121151472033809),(1504,1010189298781407367250458460177),(1506,932341341543014539),(1507,66497856824778177679360139),(1509,1002758937318736161087940681743),(1510,1135041811104358579),(1512,1000285777286411091199117246489),(1513,1288072927291637791),(1514,96218610016398),(1516,23878683284360327426474001),(1517,264946674384368444856428871694),(1518,34156139369260889183739936),(1520,32342344752912628957028366),(1521,10588994084000590200861),(1522,1914091971288039472),(1524,264946673867810079443064709137),(1527,37783396411922195417628704),(1528,9298280526017612677299),(1529,15033376864),(1530,16644833376),(1532,1597542),(1533,8855491110951476633678),(1535,2031646),(1536,539769061058762446553242501160),(1537,9298212975316300472413),(1538,16241918016),(1539,16644571200),(1542,104576031436796394391986205),(1543,10551803340134145040398),(1549,8855491099955487432747),(1550,1080963428250927248),(1551,927843781712404495),(1553,1288082823701585949),(1554,15200680128819680215100),(1555,981883686357368922),(1559,133054732230734),(1560,16242032718),(1561,1116994968679555130),(1563,12885844032),(1568,1121502421430018193),(1571,136902151119017),(1572,46528334626506628647488815721619783686),(1576,9298240005716868702286),(1577,1089975026156241062),(1578,16644685902),(1579,940910601039015841510602686524),(1580,264946977058585738679398121486),(1583,9298140900131283918875),(1585,1085481873164558512),(1586,14094549192)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575820,get4 s2575820 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575820 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f041a7810512cd 0x1cec42187f91016 0x1f407780bf1036 0x2bc235857f0872) (w 0xff44d7407d8aee 0x4e61fe8c24817f 0x1eb41538a1f18ad 0x24da0bfc7270fce)) (q (w 0x1cac15389b71192 0x20543fd881316d6 0x2de439a42238f62 0x27ca120c0bf075e) (w 0x1ebc55484db054e 0x17ea1f1c241100a 0x1ccc401883d0176 0x88c2bb817f07c6))) (q (q (w 0xebc09c417f8afe 0x4e615381050e6a 0xcc4154849f091d 0x11cc49b81a702de) (w 0x1a8449d89cb099e 0x11a448786790cba 0xebc26d8655117e 0x1c843dd8743136e)) (q (w 0x1ca209cc34f0272 0x1004399416f88c2 0x5fc19d816f0272 0x1f42bf84390446) (w 0x41439d4139815e 0x21243e083af017e 0x206c42187f91016 0x2bc2bf84390272)))) (q (q (q (w 0x4209cc07d0aee 0x2fc40284db0452 0x2b345ac416f88ee 0x29ec4bf811b0bea) (w 0x1fa439387e7172a 0x1244b080d682ff 0x1b144488bb1099e 0x19543ec85e10cf2)) (q (w 0x136c4db80bb0cb2 0x1fec4098b6b0e56 0x10e412041a7902a 0x20141d7816e8447) (w 0x2e520b7c4390446 0x200c41e8223875e 0x5fc0d3816f0e66 0x15dc235857f0872))) (q (q (w 0x1c9c07f86e482df 0x263449b417f8fd2 0x136c34386a10a0a 0x2c4c4b480d6834f) (w 0x1a840d38933126e 0x26dc32a88bf0cf2 0x204c5b5872b09b6 0x1bc2114c8150ff6)) (q (w 0x69a120c73501fe 0x3c412083af07fa 0x1ca407f86e68483 0x3fc37742418482) (w 0x5fc11482410e66 0x15fc21c816f01e2 0x1cec07f86f682df 0x202c42483af017e))))) (q (q (q (q (w 0x5bc40d88430ff2 0x15fc21c807d0272 0x2fa03ec577015e 0x109209cc3b10232) (w 0xe9c4b8834f166a 0x1e7c38f8105017e 0x2bc3cb87950f26 0x15fc2bb879b0872)) (q (w 0x29a20b7c58300fa 0x28742038a0713ee 0x197423a8c330976 0xe9c4b8816f117e) (w 0x1e6c38f8105017e 0x15fc3cf81390d72 0x10e43cb87950f26 0x15dc057807d0b06))) (q (q (w 0x4e603e85830f1a 0x1ae41d88115017d 0x11ac21c813901de 0x15fc3cf87930f2a) (w 0x15dc03e80af0f2e 0xb743c640ef8b06 0x1a840d3893b126e 0x2fc1fe80f10d0e)) (q (w 0x1e9c07787a1075e 0x1e5c3ca87930f3e 0x15dc21c80af00fa 0x1c8203ec5830afe) (w 0x2be38086e101e6 0x230a05fc0fd0dad 0x2c61a780b1055a 0x3be3d782a711a9)))) (q (q (q (w 0x1f2079c20901ad 0x2954420407d96ee 0x18342ab882c822b 0x22ec4da4139903e) (w 0xdfc381416f8762 0x69e25d899e82ff 0x2542114c8d710cd 0x1adc35542418c1a)) (q (w 0xcee54b87348663 0xa1e14389531529 0x6ba1bfc9b304dd 0x1f3a0d7c61f093e) (w 0x26944db43e3809a 0x3dc05f43fd820a 0x100657d8814817f 0x11863f383af1009))) (q (q (w 0x1caa239c34f12d9 0x1caa242c7fb1762 0x4443d8870901ee 0x1ec413b872a8223) (w 0x231c14a42778372 0x1b6408486f8852b 0x16ea057c0af017e 0x4a406d40bf917a)) (q (w 0x15860a184808213 0x1a1c55482dd1275 0xebc33d86ad0c9a 0x2fe05f893685bb) (w 0x23ea2eac19d0269 0x188a2f2c04d0402 0x43435945f58b9e 0x19a440c45fb8df2)))))) (q (q (q (q (q (w 0x188e55c87328c23 0x236231ec34f11c1 0x29ac212464982f6 0x27bc46c4653869e) (w 0x7660ec85fa8cb3 0x1f44ce848707ed 0x11f429e899c8bf7 0x10b421c881707ce)) (q (w 0x2b43ef896f181a 0x66c40387f5069e 0x3de40380ad01ee 0x27ec0cdc93f0bf5) (w 0x10b63ef882908fa 0x2b1c2d282cb14c1 0xb2e3ef895f132a 0x13c2fdc1e101ad))) (q (q (w 0xa1429d46658092 0x19a611b8962850b 0x48a34bc0fb0d75 0xab43ce46b780ba) (w 0x94c2a747038e1a 0x11f20a9c1531342 0xa0421a4253927e 0x168e2d1847c886b)) (q (w 0x2ddc559817f08dd 0x1c1e02580ec88df 0x213238dc28505d9 0x1d5e403874b8af6) (w 0x165a3bec441089a 0x98c2b8477f8566 0x117c229853c8f37 0x1f7c414847f0902)))) (q (q (q (w 0x106420d86368f6b 0x20fc07b87368f87 0x114c3898a4d0af2 0x20a423e846308be) (w 0x2984279899b0f7a 0x69c3ef860704fa 0x1524165812281ef 0xf7c1ec814308f6)) (q (w 0x20a44cd87b501ee 0x217450040f78fbe 0x63c26742cb9122 0x2e42c882af03f6) (w 0x19dc17082e5122e 0x191431f862911c6 0xb2c1a786530722 0x161c41f40b9809a))) (q (q (w 0x13416587a30172 0x29840d28737104e 0x3c43de827104fa 0x11fc40388ed0ae2) (w 0x121c1f383f10812 0x50c4ce87f50da2 0x20a41d383cd07be 0x27ec42681a70fbe)) (q (w 0x14d421a40b981ee 0x18435b818f834e 0x238c21483470742 0x2b407486390bb2) (w 0x3c438988070e6e 0x12044e08439127e 0x27ec05c842d08fa 0x2e63ef882901ee))))) (q (q (q (q (w 0x27c207bc05d0c71 0x26cc214c17d15ca 0x10b64e98281097e 0xf1c4dd84bd0aa1) (w 0x23b42d7842d062e 0x18431c442d8246 0x3de05c80f7085a 0x274c54184290df9)) (q (w 0x105c1cb81230502 0x25442df854d0812 0x1f7c41483c711a6 0x117c3bd44298172) (w 0x26ea216c7df1052 0x11f4216832b085e 0x10bc1e78428885f 0x280a07bc0b901ee))) (q (q (w 0x3a43d1885b0c3e 0x138a214c0a70182 0xb9425884af04e6 0x243c30f85070a0a) (w 0x2982217c5dd10b6 0x67401b8bc5037e 0x1e8c02580d71202 0x10a421788e501da)) (q (w 0xe5c31c825d100e 0x102442684170736 0x25441fc85bf0a9a 0xe9c1e388d308f6) (w 0x1d8c3ee87df1052 0x1ef410086f301e2 0x211408e86d1023e 0x26ea1cbc8370172)))) (q (q (q (w 0x20a423e89c108aa 0x1cdc07b83970fbe 0xf1c42f88d281ef 0x20a407b847f0902) (w 0x18e207bc0b90fbe 0x2b542b8439795b2 0x6f453043c784fa 0x484566877105ea)) (q (w 0xf8c34844298502 0x33425f442f94a2 0x168c5048b470576 0xaee47689d30502) (w 0x12fc1a0843108f9 0x274c05c82bb167a 0xaee476840907ee 0x4840f3842f0da1))) (q (q (w 0x21143b889f101e2 0x12ac3fa87370172 0x1b42217c0f713a6 0x168c21483a70eb6) (w 0x1e1c02c842f04c2 0x23b42558a1d0576 0x21143ef828113a6 0x3dc3fa87370172)) (q (w 0x9ac0ee42bb906e 0x152c2be8ada8853 0x20a45a3894d1366 0x2772217c5750ae2) (w 0x10b421ac33d0862 0x2874204842f08fa 0x2e43ef85710aea 0x10d450e44bd81ee))))))) (q (q (q (q (q (q (w 0x10b418b80f70fbe 0x166c4fc442d8172 0x10b6414842d0ada 0xf6e1ed85e50da1) (w 0x80417281af139d 0x10241ea86d1009a 0xe9c1ed899d12a2 0x1bcc07e842d08fa)) (q (w 0xaec3de84bd04e2 0x1cdc07b87f5106e 0x2e442287df1052 0x1741d140b9844a) (w 0x1fc38d818e81ef 0x20a419081810c72 0x12ec25c80b90fbe 0x5dc1e3418f8a2a))) (q (q (w 0x13d403d8a6102ef 0x12e4289818f0712 0x1ef20c7c5150976 0x2e440b807703e2) (w 0xaee02d8638835f 0x9f40bb83450ae9 0x65c0138a6100f6 0xaec5ea81e10c72)) (q (w 0x29840cb842882ef 0xfec32342bb84fa 0x11dc1ba8504868b 0xdd61da865d0d0e) (w 0x1d2a1c4c9b30ae9 0x60c0e784a10ebe 0xec1af83b5006e 0x1c4c40385df0ab6)))) (q (q (q (w 0x2df443389e90bda 0x1243b187dd104e 0x1fd402586d100aa 0x41407480a700b2) (w 0x2e440b80770f7a 0xfee2c4880687b7 0x1a3c3268477087a 0x10b605c8817076a)) (q (w 0x13744268579107d 0xed4216850509c2 0xfea216c0b9102e 0x10b42ef85a7016a) (w 0x3a431c83db0f46 0x1f74413885b10e6 0x1dc3de81050ec6 0x1bcc2ae80b9102e))) (q (q (w 0x14639b805100aa 0x5040d9894f0a05 0x18c4138827304ea 0x1a1c1ba888d0b76) (w 0x1d8c3ee88270c3e 0x2e440b80770f7a 0x216c02880ec87b7 0x1ef408286f307b6)) (q (w 0x2e440b873700ee 0x12e430243db844a 0x1121fdc5750ae2 0x694530404589ea) (w 0x15c42da884d0a96 0x9c413982750e92 0x1d8c41382e505c6 0x1fd41e8818e885b))))) (q (q (q (q (w 0x1b4402480590436 0x9f43b488fb14c2 0x1dc3de810504e2 0x29820c7c0b9102e) (w 0xd6c10d83210a9a 0x1fd41e883a100fe 0x1f7c414804900b2 0x86c03f44358e6e)) (q (w 0x15341e8805d14c2 0xd9c1fd8321143a 0x216c30f842d0c6e 0x1f7c414843501da) (w 0x1ef408287dd104e 0x2e440b873700ee 0x12e42b886f3034e 0x10b45e044bd8aea))) (q (q (w 0x216c2e3861f00de 0x1da4076809f0bba 0x60425e86d10096 0x41431c818f0aea) (w 0x205c39b80770f7a 0x211411286f3034e 0x209c3ee80b907b6 0xea421e847687b7)) (q (w 0x193c216841e897b 0x1f74413830d0c6e 0x824480430d8aba 0x153431c8a1d14c2) (w 0x15244268a030f46 0xc341b383fb0642 0x9c42ba85710972 0xc363ef882905ca)))) (q (q (q (w 0x2e440b810501d9 0xc3430f885b0e6e 0x1cdc05c8817020a 0x492186c3db01ae) (w 0xb140e2851300e6 0xbd453080738d16 0x23b446d821304c2 0x2e418687bd0502)) (q (w 0xc3611283db01ae 0x205c082827111f5 0x9d43a4441f8172 0xe8c1958878885b) (w 0xe9c1d787f500be 0x17e05c8817108a 0x243c1ba8af50a09 0x177442d827304ea))) (q (q (w 0x41407688fb1152 0x1d8c3ee882709c3 0xc3442280b9102e 0x17c36844e38e6e) (w 0x2e440b84e3077e 0xc344228225083e 0x1bcc39b83db01ae 0x1b4452f817680bf)) (q (w 0x243c28383a7077e 0x1bcc07f80ed0bba 0x2e440b807701ae 0x3fe3de89d30956) (w 0x2b5c556837314c1 0x2e440b807701ae 0x2cdc4808a1c82ef 0x18e453181771252)))))) (q (q (q (q (q (w 0x205c03b80d70fbe 0x274c47682810172 0x1341d187f482ef 0x79c52f81db01fe) (w 0x26cc4f8842f067a 0x5dc1e38261050a 0x205c03b80d70e6e 0x23b414084ff0172)) (q (w 0x1ef207fc7bd13a6 0x3fe07f81778022 0x2984142c26111d9 0x84c4f88b51036e) (w 0x1dc06b80ff108a 0x1ef40bb80b9102e 0x4943468132883f 0x49610982f50582))) (q (q (w 0x197c35188610b2d 0x144c3be83a708ee 0x298416281c50e26 0x3c4629841f024a) (w 0xbd4426829f16aa 0xa044cd8b5113e2 0x3fc422821302ee 0x1f7c3de807701ae)) (q (w 0x37207fc0b9102e 0x1df42b887131622 0x23409484770872 0x1a3403080230cba) (w 0x3b40998a6f10b6 0x2e440b8737020a 0x1243ef80ff05b2 0x2604186412583c2)))) (q (q (q (w 0x11dc192841906d6 0x1974542839308f2 0x1bcc2ee885b0c82 0x1d8c3ee882701da) (w 0x20dc07f80b9102e 0x95c2b841778e6e 0x2340bb87f484af 0x1a3403086d10cde)) (q (w 0xb6405c88170266 0x1240b087df01fe 0x496092823d03c2 0x1df405582651845) (w 0xc840bf80e30e26 0x152c131854d109a 0x15d42b884b904c2 0xc43d18737020a))) (q (q (w 0x20a4099819d004e 0x1f7c07f80b9102e 0x65c0994027824a 0x584092802714c2) (w 0x11e2013c3970fbe 0x171c32e806f013e 0x177442d82010bca 0x3b4368808d0fea)) (q (w 0x205c024805b00c2 0x279a037c0ff0172 0x15aa04fc9e30946 0x11dc04f87c313da) (w 0x216c33b86410cba 0xebc20c85d90bba 0xe3c24f8982813f 0x19ec35686430d0e))))) (q (q (q (q (w 0x18dc26e834b099e 0x3b407480570bda 0x106420d83af013e 0x49637e8574813f) (w 0x1f74413809f0fea 0x3fc05c88170ec6 0xd40c18845106e 0xd4092409f847a)) (q (w 0x1bc56c816103c2 0xb640dc8639108a 0x1bcc05c881701fe 0x1d2a131c0270e6e) (w 0x1824119828f054e 0x201c0768057000e 0x2ec05985e10b7a 0xebc43a89730cce))) (q (q (w 0x8f404f82630fea 0x65c3d1883f14c2 0x7840c1819d033e 0x1d8c3ee8ad902c2) (w 0x6e431c806f0032 0x2e440b80ff05b2 0x9c42287370de6 0x67412b823a804f)) (q (w 0x1be030826f03ca 0xe840df80750455 0x26ec1c44075806e 0x3fc16c8075114a) (w 0x9c0eb816100c2 0xd6c4dd889480eb 0x27e3ef8829114a 0x27c1d08acf0ae9)))) (q (q (q (w 0x584030820914c2 0x27e013806f03ae 0x27c03a80330249 0x1be31c806f02c2) (w 0x170403ac0811891 0x6cc25781410b62 0x141c123827500ae 0xb94076812f0a0a)) (q (w 0x17842e8890f05c6 0x21d433386610c52 0x27e1d7810512e6 0x1c4c01d879b01c5) (w 0x3a414f80c9014e 0x18a42f08a6105c6 0x1b443488439040e 0x5f402685070ee6))) (q (q (w 0x106c2ba84e10956 0x209c1d7809f0832 0x9c0f387630fba 0x205c07f8737020a) (w 0x1bcc00c87f50172 0x27e41b806f0c72 0x2984026823d02ed 0x82410786d1011a)) (q (w 0x1fd404f8845042a 0x1cdc082802700de 0x9e05c881701fe 0x4a407c80db0e25) (w 0x12402d8023011a 0x3fc16c80b9102e 0x1be39b802704fa 0x236013826b03c9)))))))) (q (q (q (q (q (q (q (w 0x234030802b00dd 0x18e40cb857b100e 0x9c141827d14c2 0x124607873680df) (w 0x1c4c30f885b0852 0xa7c0de82cd08ce 0x65c2be87a300de 0x9f453082710c72)) (q (w 0x9c37981170506 0x1be07f80b9102e 0xe4035806900bd 0x1a4c2e2809501a2) (w 0x166423b83710f86 0x189c2e986a30c9a 0x106c20c89190c42 0xacc04e844d06a2))) (q (q (w 0x205c08b87dd104e 0x211202fc0ff0172 0xaea034c3bf141a 0x205c03486d1040e) (w 0x9f453081970172 0x38a034c0270506 0xfc40ee809b037a 0x1040cb841704d6)) (q (w 0xc5c2f1406b8186 0xdc1af806b065a 0x10e421f88070186 0x205c08b882908ee) (w 0x1c4c02080ff0172 0x213400c819700be 0x9c437981a500de 0xa0c13e8a610aba)))) (q (q (q (w 0x78202fc069004e 0x199c31482e503ce 0x1bcc08b827100be 0x65c07f80b9102e) (w 0x9c141827d14c2 0x1c4c14f80da80bf 0x1bcc08b835105c2 0x1a607f80b9102e)) (q (w 0x187c035c85b025d 0x1fd439b8069011b 0xac01186d10252 0xb6402f805b00c2) (w 0x1bcc08b827d04e2 0x3fc05c8817004e 0x9e31c806f109a 0x23ea02fc17b06e5))) (q (q (w 0x2e440b87370372 0x892034c0ff05b2 0x2e840764027804e 0x89204ac04b00df) (w 0x2760da8a61078e 0x5ec56d829904dd 0x18e204ec09d0296 0xe4c3fa402d805a)) (q (w 0x20a41e38ab0813f 0xe9c1e8809e8193 0x129c0d380c90a26 0x1b444228837044a) (w 0x19040e881ef035e 0x3b444785dd0bfe 0x60c013878701fe 0x12bc283409d813a))))) (q (q (q (q (w 0x193432e868f00a2 0x1460138787035e 0x14423c841b07b5 0xc840d783f900a3) (w 0xe9c1e883c5108a 0xd4379866b10b2 0x20a441b82250c72 0x1b4405c88170fbe)) (q (w 0x1e1c02c87f50096 0x27404fc737004e 0x27a016c737005a 0x55c39b888f0092) (w 0x60c0138787005a 0x205c0828736805b 0xb404ec0ff0172 0x27e0b481ce805b))) (q (q (w 0xfe441b80510449 0xf144228321035e 0x20a41d383d10796 0x27405c88170fbe) (w 0x1e1c02c87f50de6 0xf6a028c737004e 0x2e440b841b0832 0x1862064c0270f0e)) (q (w 0x740d4828d0152 0xb8c0e7893b048e 0x18a4301890f05ca 0x199c33084a10962) (w 0x7623c89730eee 0x1542e080751739 0x1e8c2be884c80eb 0x1d40a082a30562)))) (q (q (q (w 0xb8c074824704ea 0x18a42f085d105ca 0x3fc3b187dd104e 0x19c04e80270f0e) (w 0x1d639b86f30192 0x61c26f8bb50999 0x261455f87568153 0x3463b187dd104e)) (q (w 0x20620280810c59 0x36e44685f50145 0x20406d827317a1 0x1d8c3ee882701a2) (w 0x15431c801901fe 0x32403a866708ea 0x1bcc0138787035e 0x27405c88170e6e))) (q (q (w 0x5404980a08103 0x5042e08b9d0c62 0x187c172827304ea 0x3a42ed885b0b9e) (w 0x19f434880a90102 0x741dd83b500ea 0x1f7441381af0192 0x3fc05c88170ec6)) (q (w 0x1543798067013a 0x18e4028846d107e 0x9c3c380590fea 0x63c2b840158e6e) (w 0x5c03f843503ce 0x21142b482211376 0x2e441b8225002a 0x12431c80ff05b2)))))) (q (q (q (q (q (w 0x9c3c380590fea 0x271200ac0510e6e 0x1d5a00ec0a3049a 0x197423a843b0892) (w 0x1cdc00a80ed10b6 0x14604e80b9102e 0x50445481a900dd 0x1d61398275138a)) (q (w 0x1d4034801d05c1 0x1e1c07f8763104e 0x176c2e786f3004e 0x54076885b0c3e) (w 0x213200ec737013a 0x10fc19085710a92 0x15a41d0880706b6 0x294422805d04e2))) (q (q (w 0xeac19b83bb0fea 0x14400e8631065e 0x11e423a83a706de 0x1f7441387df1052) (w 0x1bcc31c80b9102e 0x216c32e85db0b9e 0x1cdc04e801501da 0x2b842cb401d844a)) (q (w 0xd9c1908549109a 0x16d431884b90a66 0x1d416d85750ae2 0x1f7c414827104e6) (w 0x1a8c3b187dd104e 0x27400a80ed0bb2 0x2e440b84190836 0x211407f81e903d6)))) (q (q (q (w 0x1bcc00e80c9035e 0x89401387870e6e 0x14540c0807e80a3 0xe9c1d487f500ba) (w 0x3fc16c80b9102e 0xe442b487f480d3 0x11dc21e836b100e 0x18e405c881700d2)) (q (w 0x216c32e85dd0c82 0x79c04e801501da 0x7406481af108a 0x9c3c387370de6) (w 0x13cc01e81c880d3 0x1d2411e884d14c2 0xa7c03487c30b6a 0x21140d3805105c2))) (q (q (w 0x79c0d781eb03d2 0x187c112801d0192 0x1bcc00a80ed10b6 0x1d8c3ee88270c72) (w 0x1e1c07f80b9102e 0x1cdc016809d004e 0x10ec2bd8806802b 0xef455f8637109a)) (q (w 0x1bcc064847908ea 0x16d405c88170fba 0x240c0b482470282 0x2540d487630ed2) (w 0x209c07f890503de 0x12c076885b0cba 0x9c3c380150da2 0x11e200ec737013a))))) (q (q (q (q (w 0xc2418583b707b6 0x3b442d865d003a 0x5436881ef0096 0x2e440b809d0e6e) (w 0x56013878701fe 0x17aa00ec171091d 0x274c0084027813e 0x14615985ba805b)) (q (w 0x11ca034c37906c5 0x13436740759436 0x2065298b1680ff 0x24e25d817b0a29) (w 0xda04ec0491465 0xd7c4be866b00c2 0x6cc0d58292813f 0x28e45b8b9e8143))) (q (q (w 0x27da052c4b90a29 0x2a62798ac70a92 0x2e605d87471121 0x190423e83a70721) (w 0x3ac62c85dd0872 0x156417340c9869e 0x24c2a580d194c2 0x143c2ba856d09e6)) (q (w 0x1564530409391d2 0x3fe173857701b7 0x45e04984bb09e6 0x3fe04984bb01fd) (w 0xc841ad859b0715 0x216c51741258a92 0x187c39886cb1216 0x41c00a82e50ab2)))) (q (q (q (w 0x15c4563857d04e2 0x6fc10d81e7024a 0x144c2bb820901ae 0x12e408b80ff028a) (w 0x15dc60284970126 0x231c14940938486 0x24e2a3809281ff 0x41e4088559102d)) (q (w 0x45e313864d08ee 0x45c092c2e11809 0xf3433783a70aee 0x5c614f809307a2) (w 0xb3a0bbc2cd01a1 0x2d1449841818afa 0x2ddc0bb818102a2 0x24c0b8827111b2))) (q (q (w 0x1e5c35a870882e3 0x156447a41778f62 0x9c40928c0511ee 0x15242be8571022e) (w 0xe9c0a889310aee 0x2ddc1e883cd0cde 0x36c1528658822f 0x199c314857d14d2)) (q (w 0xb9c40785b708ee 0x19bc1d3811714ea 0x1f8a06dc3d1079a 0xf2449884650a92) (w 0x2ddc0b880db0c1a 0x2adc49840db8126 0x24c5bb80db029a 0x126c5cd40db8486))))))) (q (q (q (q (q (q (w 0x49642d8552822f 0x5360bb82e10965 0x1be439584410e51 0x120c0a6861f024a) (w 0x15dc2be80d1059a 0xf3433781a70af6 0x964138829f07a2 0x2ddc08b87e30ae2)) (q (w 0x24e04980db0872 0x24c3f78577185d 0x58456c806481a3 0x10fc23a40db9212) (w 0x4961df8476822f 0x11c20a6c4ab1719 0xaf453641718402 0xf6449f4177857e))) (q (q (w 0x61e0cd847c8303 0x1fcc53d834f0fa1 0xe1a0c7c6cf107a 0xa04008419f8b06) (w 0x6be13085708357 0x6d640280bb0f41 0xbd20dcc1f1039d 0x556140877102aa)) (q (w 0x6fe2bd857906c9 0x1a20e4c5590029 0x1641ca4069805e 0x886080870683af) (w 0x8ee10088631369 0xbba126c077020d 0x274c134817d052e 0x29042be825484af)))) (q (q (q (w 0x8e412b86a501b2 0x956134890d046a 0x2c13482351671 0x2fc212bc23900c2) (w 0x98e2ba84bf062e 0x77c132c2090d49 0x2fe2146c2350d3a 0xa6644b82390392)) (q (w 0xaee17188bd1731 0x1c9c39a89cb0e75 0x7c449d42bd8e66 0xb3e2df88d2857f) (w 0x241216cc19d0519 0x20ec38686cb0566 0x86c0e483098f6e 0x1741e8807a8437))) (q (q (w 0xc2450e803d002e 0x15c459b821b0392 0x1a9425c8b530016 0x14d406b85750976) (w 0xb6411c82350afa 0x9b414c8269121a 0x2f342088b48807b 0xf4020807b8ae2)) (q (w 0x12ec352829b15ca 0x8d411c857d0aea 0x9b414c8269121a 0x10620483f6807b) (w 0x16242b88575143a 0xa6400582690472 0x7740be82628437 0x9b4134857504ae))))) (q (q (q (q (w 0x5f614c819d007a 0x20043988be10e19 0x15c212bc1c916e6 0x2b0c395429b8082) (w 0x29ec589881485b3 0x15c45e6847e8617 0xec03d430d84d2 0xc34088866f0182)) (q (w 0x9a414c82f10afa 0x1b2a060c29701e2 0x7243db8731120a 0x44602e8239053e) (w 0x724398807b0611 0xac011805d0222 0x95406b82690532 0x15f40be821b0472))) (q (q (w 0xdc1af880080f7 0x50401d8183130a 0xac405386cb0bd6 0x88402a870d055e) (w 0x1f3c02882e301d2 0x1a4431486030bc2 0x20740f884db0a06 0x20ec39887d30eb2)) (q (w 0x7241c38b730f6e 0x30414c826302ca 0x35c13485750956 0x86c2c3823904aa) (w 0x1ec01e857d02fa 0x72412b88108077 0x15621f863c807b 0x1ee0b9864915b5)))) (q (q (q (w 0x3aa060c8d90499 0x35a000c0bb0002 0xcd400e4111840e 0x48410882f482cb) (w 0x444dd894c82fb 0x16042a987268437 0x14cc2ca86ab0bc2 0xa7c2bf8bfb0ae2)) (q (w 0xbbc49487f901e2 0x81456b82c505ea 0x1e4c0088281029e 0x2d642a281c8829f) (w 0xa040b085710fde 0x299211cc14f0022 0x1f14140890d078e 0x1f9a126c0111592))) (q (q (w 0x1fa453d8b950b02 0xb5c08d811f0e4e 0x236407887930ff2 0xbd41778bad18a6) (w 0xa040a78239049a 0x5845d4414f8022 0x2ddc099423994da 0x6dc34581df00c2)) (q (w 0x24342bf8a070472 0x936008828105de 0x15c42ce82611251 0x4414082ef049a) (w 0x86c45286fc849b 0x15c4494854d005a 0x82c0088281121a 0xa041e38ada8437)))))) (q (q (q (q (q (w 0x152c58d42558022 0x86c12a857103b6 0x86e0088281121a 0x15c40ed85451635) (w 0x81410d86691592 0x15740a7824d0416 0x53e0088281121a 0x86e18083030749)) (q (w 0x9361d283790745 0x9560088281019d 0xa044d081790059 0xa6613682578022) (w 0x205442989030e55 0x314c0de86688613 0x1574566877105ea 0x28d2186cac90502))) (q (q (w 0x1e5c14f8c53157a 0xd2e3348106866f 0xcdc4f8821d042e 0x1c244bb85d9118a) (w 0x48408d8b0f0f2e 0x1574033830d01e2 0x2b2411680770502 0x25439542178022)) (q (w 0x1b1410ec813031a 0x79c07880770f2e 0xab42d4433793e2 0xab639a833b0df2) (w 0x1ac4387818d0129 0xab607882ad1726 0x240c2ee84a117c9 0x1c7c26d804b01da)))) (q (q (q (w 0x1e843ce879f0d72 0x1cea156c0f1055a 0xd460e386d5012a 0x8b400882810559) (w 0x4dc2b842ad823e 0xab6156835086c7 0x2b6c2bf8577066e 0xa044f881e7183a)) (q (w 0xa6410b80111592 0xd8a19bc0f101ae 0xa5407443638502 0x2d3451c8a57163e) (w 0x47c078822d055a 0x15fc008828111b2 0x2054429821c852b 0x15fc14a87970d8a))) (q (q (w 0xa04078833718a6 0x85c0088ac900ee 0x272210ec0d70532 0xa6410b821d050e) (w 0x53c06b80110502 0x2b241168b92829f 0x9ec5d682f0842f 0xbd410c8962843b)) (q (w 0xd8c008427b843a 0x33a14ac0111592 0x27c214cc28104da 0xa66140829912ca) (w 0x26844b1863b0a21 0x4414c82810aba 0x4214ac14f052a 0x53c14a829996a2))))) (q (q (q (q (w 0xab6055858e852b 0xbd4245821916b1 0xbc614088b50ee2 0xcde1f785211731) (w 0x231447186a30522 0x10fc44880bb0bb2 0x288c1d389ea86cb 0x2ec1b2804903c2)) (q (w 0x1fd43f3843f0e4e 0x1fe43f4857f0b0a 0xa7c17880f11336 0xdbe109801113e2) (w 0x144c02483a701f1 0xb140e2868b0e0a 0x1f9c2c58a0714da 0x27c44cd87e9160a))) (q (q (w 0x44140879306de 0xdbe0a782950426 0x1c9c1b785811861 0x53c008828116d2) (w 0x84c14289f086df 0x53c008829506f3 0x10dc2a1858a870f 0xbc47683fb153e)) (q (w 0x50c1e9847b161a 0x6dc345851300ca 0x185c1c38a6d038a 0xbc44f8817d023e) (w 0x2c1400882811336 0x1f140a782950426 0xde400842f186de 0xb140e28b2c86df)))) (q (q (q (w 0x236c582836f14da 0xa6410981ab05ea 0x53e0a7829505e2 0x27c42198c4704c5) (w 0x2d3c13741ab8502 0xae414b82b7101e 0x1dc0d580110502 0x16245a5426381ae)) (q (w 0x2c2c5c8854b0a9a 0xec13781610ae2 0xa56140890d01b2 0x15d4574803b06fd) (w 0x442c482810536 0xec5644299829e 0xbc601d80108573 0xa660a785830531))) (q (q (w 0xadc57f88db019d 0x2ccc01d8b511616 0x53c140890d0572 0x9ba067c0110532) (w 0x12ec28a403b8076 0x9be24c8ab0829f 0x1aea14cc0f711e1 0x764380872101ea)) (q (w 0xdbe4cd80d083b3 0x2c3218cc3190d05 0x111c05843798016 0xdfe18b885e8163) (w 0x25c20aac1550619 0x18344fc430d892e 0xe265bb8a1c870f 0x5ba1c5c31709d9))))))))) (q (q (q (q (q (q (q (q (w 0xc5c243416f8206 0xe560968458871f 0x25321cbc30507f5 0x52403c43b78c1a) (w 0xef6306877a80f3 0xd5a0cdcb770335 0x2d440a943578926 0x28340178a9e82a7)) (q (w 0xee20ccc19909e2 0xc7c1c543b98aba 0xc4e189838e863f 0x4c21c5c1010bc9) (w 0x81c03c4131809e 0x36e10580da80f3 0x3aa0a9c28102a5 0x82e02581ef10c6))) (q (q (w 0x1ea04ac1ef0129 0x1ee0a580110502 0xe3e008828116cd 0x2be414088d915b5) (w 0x5e44cf43c58022 0xb1c1c783c502f3 0xe3c46c80cc858f 0x336008828115ae)) (q (w 0xbd40de8285071d 0xa1c00887710502 0x2e4444043c58022 0x2b441a083b7097e) (w 0xa042ba80cf071a 0x10e44dc43c98022 0x1cc423e8703136a 0xf6e41d86cb1216)))) (q (q (q (w 0xe542fc822f0b59 0xa4409680210322 0x136c4f8829f0526 0x79c0ff81f90922) (w 0x23144878a510a02 0x1cf42ec85dd064e 0x444da87d905f2 0x33c098804d0766)) (q (w 0x6462c081c88043 0x11f20fcc11f16ea 0x724191885100fa 0xe341d981f90e7a) (w 0x7220fcc0f1019e 0x26cc0ffca930586 0x1ac436a821708fa 0xf6c140857503f2))) (q (q (w 0x47c47685330792 0x441e280f10242 0x10c454941f9819e 0x1c9423e81870712) (w 0xe342ae8a3b03f2 0x47c1e482810aea 0x33c00883c50242 0x11f40ff818683f3)) (q (w 0x157451d802d0792 0x47c09080110502 0x47e067838d078a 0x7e60fc87910f3a) (w 0x7e43ed811f1069 0x27c415b838e823f 0x6aa0fcc01105aa 0x6ae08f8011052a))))) (q (q (q (q (w 0x6ac174817903f1 0xa041e2811f0076 0x2ab4163411f8022 0x47c14089f115f2) (w 0x2b5c2a741798022 0x236403d8243071e 0x262a03dc0110502 0x5cc2a5838f15ae)) (q (w 0x5e403d803b0ae2 0x47e008811f0502 0xa0408f80c101ad 0x2be455680cd0022) (w 0x15f403d80110502 0x35c03b875280f7 0xf1c49440c1823e 0x4415c807b0502))) (q (q (w 0xae453389f0819b 0x81454841798022 0x19408d865a8357 0xbd40bc80f113ea) (w 0x1a141d784db0356 0x1d4c46587410c96 0x3345c8857f16ca 0xa04067838d0572)) (q (w 0x30408f807b0022 0x5e626d89f4819b 0x1a143a0865b075e 0x3c43a988cb0c96) (w 0xe3c16280d90b9a 0x4414080cf1722 0x47c066816100f6 0xc3c1db40c18182)))) (q (q (q (w 0x304541854d0266 0x44140857100f6 0x15fc5ae40c1819a 0x16043fd40c18182) (w 0x206c25580210176 0x8608f881500f6 0x1fec5b580bb0fa1 0x844e940cd871a)) (q (w 0x1e5c408872b0392 0x8608f80110d8a 0xbbc0f384b51275 0x5e438682c10dda) (w 0x160449481c91076 0xe3453d80110502 0x33c026807b0042 0x6ac0c888328357))) (q (q (w 0x2e5440041ab8b0a 0x29ec03d81c91076 0x7fe067838d0042 0x81606783e30c89) (w 0xd3c25589cb1015 0x19740928c030aea 0x3b42ee885b121e 0x7fc2bf820514b6)) (q (w 0x8400882810356 0x6ae067804d00f6 0x20140da857f031d 0x33c010838d03fe) (w 0x6ac41a81910356 0x6ae0c886ca831f 0x1b540d58b950d85 0x33c1c68a7b031e)))))) (q (q (q (q (q (w 0x2a220c7c07b0042 0x15fc15e8733093e 0x19840e488df121e 0x2b0c39484770cba) (w 0x6ae03d80cf071a 0x6ac0ffc1910e61 0x8453d818f0e62 0x1e520c7c0cf071a)) (q (w 0x160452d879f069e 0x840e482050afe 0x1ae4026879d0f42 0x860c7871f019e) (w 0x35c03b8a4f0611 0x55c08f80cf071a 0x4414080210076 0x2c4c20089aa831f))) (q (q (w 0x15d425587731036 0x2d040f385891222 0x161c0b0838f03f2 0x63c0ce819f01b2) (w 0x33c1c680c100f6 0xec2b88533023e 0x8600882810042 0x4408f807b04c5)) (q (w 0x58410881f881b3 0x44140803b01b2 0x98417640d98042 0x28ec2b88161031f) (w 0x27c4060805b0aba 0x8400882810422 0x7740cb82d68357 0xbd408d81ab175a)))) (q (q (q (w 0xa04108805b13e2 0x84060807b0022 0x2e4c38441ab81b2 0x554116811b161e) (w 0x1e5c03380111592 0x52462088648237 0x46c0b1898b0296 0x6ac06b80771036)) (q (w 0x47c008802101b2 0x5cc0c7402180f6 0x28ec2b8898b03b6 0xa1c1c7407b8aba) (w 0xbd40de807b043a 0xa0401080f10ee2 0x46a010c0c10022 0x4415c815501e2))) (q (q (w 0x840e5853480f7 0x2cc446d40c18022 0x842ae8a3b0426 0x36600882810076) (w 0x30606c80c101ad 0x27c4010857f02a5 0x34c3cb40d98022 0x95c11688130e56)) (q (w 0x27c414f81cb019e 0x3040ab80770022 0x1212069c1cb01b2 0x1e5c07880cf0b0a) (w 0xd2c12a411b8182 0x87c0e582810aba 0x4406980210432 0x87c33440d380ee))))) (q (q (q (q (w 0x44140855d0432 0x2f4c395411f8042 0x3c455e861511ae 0x47c4f882f5053e) (w 0x1e5c1408ac9045a 0x1dc06980110182 0x47e03b8107019e 0x2d4413d85dd0235)) (q (w 0x8403b811f1026 0x157406982811592 0x2e4395411b8022 0x135c0ad834707da) (w 0x7440c181850316 0x3c408d85ff03a6 0x8f440884890a16 0x79c3fd856f04f6))) (q (q (w 0x4dc5a88adb102e 0x204c2bf80d90b0a 0x1ec362804f023e 0x20343e5881b0f2e) (w 0x72c0698ac900ee 0x266c140855d019e 0x1de06080210022 0x84c17a807311b5)) (q (w 0x44140807701ae 0xa1416b40738042 0x1dc06b88db1336 0x8400882810182) (w 0x36c1c7407b80e6 0xe3403d89e50582 0x1dc06b88db019e 0x1cc00882810042)))) (q (q (q (w 0x26741e9839680e7 0xc64032800b030e 0x33c1c6821302fa 0x1cc010855d1476) (w 0x952039c0110502 0xf1a03bc0210426 0x8641c7801104da 0x1de03b8021043e)) (q (w 0x6dc01080731419 0x1ce008807713e2 0xd8a03dc19b08f9 0xe3a060c01105e2) (w 0x8401684bb035e 0x44140807713e2 0x52403989a08043 0x4414080c10042))) (q (q (w 0x15c40a484d28023 0x860a489a1052e 0xb62898b771261 0xb42b8852918c9) (w 0x27840a885710a86 0x2672016c1bd038a 0x2c48085890536 0x840de89e116ba)) (q (w 0x1a2039c02d038a 0x105a034ca9f0b0a 0xf341e9832d072e 0xb3401e80d080ef) (w 0x1dc2b88aa11412 0x2834024802d00d2 0x278400881510a26 0x840de81b7038a))))))) (q (q (q (q (q (q (w 0x16e02d8b5c807b 0xb40db8a0d007a 0x24c2c5403d8042 0x1a40398011007a) (w 0x7145068513005a 0xf60de81b70042 0x15c2034c06116b9 0x16c2bd8aa11412)) (q (w 0x71450681bd0a26 0xe5c21b405b836e 0x11540328379005e 0xb4c02d83d307be) (w 0x6f428981510af6 0x1a40db81c5141a 0x84506802d00e6 0x86008803d036e))) (q (q (w 0x37a016c42b084d 0x65406b403d8386 0x1cec124872080b7 0x1e4a032c7290e3e) (w 0x1a639387e70176 0x1e9c421834f0171 0x1ce3fc873b1016 0x45203bcad31015)) (q (w 0x30605d8c5517b6 0x1992067c6110f7d 0x19dc26840d18306 0x285c33e40d38bb2) (w 0x1cd410086b281b3 0x19603280db8e42 0x1e9a06fc43f0ff1 0x46e47986ff0566)))) (q (q (q (w 0x1eba06fc0df0fcd 0x9fc354411f9656 0x4de136889715b2 0x31420a9c20f04c9) (w 0x5562838503075e 0x1b120b9c2a70805 0x43c38487b1021a 0x1eec1d787ac821b)) (q (w 0x5f61d787a0821f 0x2b820a7c20f029d 0x61623a84790756 0x62e36c82790e71) (w 0x251204cc3330131 0x63e19589310592 0x18a44878bab05bd 0x16620cac6ab0d4e))) (q (q (w 0x2aac09141ab8662 0x1cdc50389c112b2 0x1cc4392872f0ab2 0x211c0e441af8022) (w 0x1cbc0d7832108fa 0x6be17f87310e4a 0x8b430f860f1579 0x2a740d782e301ae)) (q (w 0x3c4399851303ce 0x1c7c1538a07115a 0x1cdc2bb873b0b06 0x6be0088721155e) (w 0x6de285830d08f9 0xd54423840d0d35 0x6dc5738a7108fa 0x1cdc2bb8a07035e))))) (q (q (q (q (w 0x6be17f8725155e 0x2934512859f08f9 0x1cbc0d78315062e 0x167c18641af8e4a) (w 0x12e40c341b78a1e 0x1cbc0d7847d036e 0x1f42c541af8e4a 0x7bc36489248387)) (q (w 0x2a9c06b86b3031a 0x1aca0e2c049162a 0x15dc39d41d18d92 0x182411982450b2e) (w 0xa3c1498087000e 0x1884007860f0d46 0xb8c49283ff0c3e 0x1c64391818d03de))) (q (q (w 0xcea003c7330a32 0x5cc2738847026e 0xc8417f876f03ce 0xd6c19581e10e76) (w 0xe841d1866b0aee 0x1acc0e8800701ae 0x1ccc0e287250e5e 0xe1454f84390032)) (q (w 0x117c4c383210236 0x4439082990656 0x1cbc46985830e3e 0x2a9c58a886b0e4a) (w 0x24f2003c633005e 0x234c1d083a306f6 0x1a09bc7250e5e 0x4da003cbff06fe)))) (q (q (q (w 0x1e0038bff06fe 0x440788af30e41 0x15b424082710a66 0xb0c37c8bff0aea) (w 0x24fc22a873b0b42 0x1cbc003807d08a6 0x66a003c4390e4a 0x10740d74137915a)) (q (w 0x2ffc397813708f6 0x267209bcab5000e 0xc6c1e0831507ee 0x6be23e85770af6) (w 0x5241a088f90985 0x14f4190414982a2 0x282c11241c582a2 0x16940d78149038a))) (q (q (w 0x70423e85770af6 0x10246324149837a 0x52455983d9079a 0x70423e85a502a2) (w 0x27720a4cb77037a 0x5445bb845f067a 0x524229857708b6 0x5442cd856c82a3)) (q (w 0x2e0c37f41498292 0x2b65ba8795015a 0x14120a8c1010475 0x26423a41af83e2) (w 0x197417182e108ee 0x176442d85d30c3e 0x160403e4099854a 0x71628c89fa8383)))))) (q (q (q (q (q (w 0x7461b483710995 0x29619089310149 0x82a0e9c4a10039 0x16143f041db8202) (w 0x114422788d308a6 0x7e62c2883283bb 0x3c40ee8835017e 0x113c21c88d30902)) (q (w 0x20ec159881f0faa 0x77622a870d08a6 0x187c42d8bd30e61 0x20ec24080f100a2) (w 0x168448f40518e1a 0x114c22780510682 0x24fc0ee87ef08aa 0x1e22028c81f0faa))) (q (q (w 0x20d445b84b901e2 0x20ec38682b300a2 0x1f542298455127e 0x47a028c439103e) (w 0x1f3a08fc5810aee 0xacc38641dd8096 0x9c401d42059076 0x8465d28a00841f)) (q (w 0xc72109c3f50391 0x4405742179262 0xfc33580368433 0xfe02e897d06b6) (w 0x87639a85b90e41 0x280210fc5810029 0x11f4185422f915e 0xfcc6324233874e)))) (q (q (q (w 0x8f60a183d90477 0x319211dc3170475 0x16e4357424590d2 0x1a1400d874484ab) (w 0x232c325861d060e 0x191c044829084af 0xc942228443118a 0x30462c80b90bb2)) (q (w 0x1f423f80f11122 0x30605d838d069e 0x3162130c0610d01 0x1ce440c80cf177a) (w 0x4745c540cf9012 0xa9c06080ce823b 0x1e9442788090176 0x1ce42c185770b02))) (q (q (w 0x20e400887bf1056 0x9843fb80491082 0x24bc0f381e11096 0x187c14982e30306) (w 0x21042ec885b118a 0x3a414580110f7e 0x30611287390a32 0x172a05ec0bb0179)) (q (w 0x30400887bf054e 0x120205ec739017a 0x25ea060c47f0302 0x4ba067ca030ca2) (w 0x474357418181f6 0x98e2bf801484c3 0x11f455983f30489 0x63c36d42659116))))) (q (q (q (q (w 0x63e18b818e84f3 0x1b8c37582650391 0x44091427b8dda 0x1f422a80670503) (w 0x1b845f18bd2850b 0x1abc57881210dba 0x1b9437186eb050a 0x1f422a86d701e2)) (q (w 0x22dc2ba82710db2 0x66c18984b913f6 0x27f437b86eb04f6 0x1bac18b82788243) (w 0x1c4140427b8dc6 0xc8423789970742 0x94c4458987115a 0x48437183cd04f6))) (q (q (w 0x2ca442340718dd6 0x1c4206857104d2 0x7244fe81211116 0x9e403e40718dda) (w 0x99422f845308b6 0x158c37186eb00e2 0x141c231898e80e3 0x1bc415282db0dae)) (q (w 0x982090c6e100e2 0x1b8c37580af0202 0x1b9a130c6d90dc2 0x98436f86d910ce) (w 0x9e62b1858110b6 0x236409084ad0de9 0x16ec17286f704e2 0x9e430f86871406)))) (q (q (q (w 0x98436f86e103e2 0x1bb403886f10ac6 0xa9c4e68a008243 0x9e42bb86f684f3) (w 0x27f418f87830872 0x1b8c375861f0d42 0x158c36f86e100e2 0x2d841d0427b84c2)) (q (w 0x1b6c2c080610dce 0xc7c3c188d30872 0x1b7c36c86e30dd6 0x48406b80710ac6) (w 0x952090c27b117e 0x11f437b83a707aa 0x15fc37781c10aee 0x155c37a831f0242))) (q (q (w 0x1b7c37086e30dd6 0x1bb403886f104c2 0x1c62b185830ac6 0x18942ca890f175d) (w 0x1c2090c2e3032a 0x10f42ef41958022 0x28b437442558876 0x98400886e084c3)) (q (w 0x9ee22e856084c3 0xab2140c5830029 0x3fc607428581ea 0x2ae02580ab01ea) (w 0x1f1207ac3cd0741 0xa1e180830312aa 0x85a145c5770029 0x85e2608317067a)))))))) (q (q (q (q (q (w 0xa56182830f18c9 0xa6603e82c3127d 0x8720e4c5830391 0x1cec359871f0226) (w 0x201210ec6d90e42 0x202c59086c30eea 0x3f435742a58f5e 0x40436c42ad8d66)) (q (w 0xa42089c2ad0226 0xd92156c0bb054e 0x22ec09742b3854e 0x15ec1bb412f8762) (w 0xd7c22b825c856f 0x5e4085826084bb 0xadc419825d0e1a 0x16242bd879d1076))) (q (q (w 0x21641d3888707e2 0x1f5456288110742 0x20d41af805d103e 0x24840fc410b8ad2) (w 0x20ec2c4879d106a 0xf3c4a041798af6 0x35c2b481791022 0xfd400a410b8216)) (q (w 0x7e611b801482f3 0xfda11bc5310029 0xfcc00a42618a32 0xae628c858a856f) (w 0x277215ec5430029 0x146429e42c18a32 0xb1650380148587 0xeda163c5191375)))) (q (q (q (w 0x14641c342c98a32 0xb5628c8a8285a7 0x89216bc8d90029 0x146461842258a32) (w 0xb7e28c837285b7 0x52174c31f0029 0x14641de407d80fa 0x17e28c805e85db)) (q (w 0xa6a083c519020d 0x1464020429b8a32 0x1e00380148083 0x520e0c1c10029) (w 0x2f400a411f823e 0x8f611e8014817b 0x5211dc23b0029 0xa6400a426584ca))) (q (q (w 0x1e344d887b8802b 0x2214cc7af0e42 0x1a62103c20d040e 0xbac333420d941e) (w 0xbae467847503ce 0x133a018c031178d 0x1cc41a7899101b2 0x156440087b70f3a)) (q (w 0x146c34f828e81b3 0x274414742ef8a4a 0x19f435685bd0d42 0x20ec15382ef099a) (w 0x1edc2c4857b0f3a 0xb6a147c5590022 0x366008818301b2 0x10fc212851d0b25))))) (q (q (q (q (w 0xc541c081871022 0x3642be891d1076 0x19ec35686570d42 0xa3c400834f099e) (w 0x6ec24c85590faa 0x13640c184d505b6 0x61e1308c6481b3 0x36626a80d916e1)) (q (w 0x2bc5c1878b180d 0x1bec27b88ef03ce 0x96427d825b0062 0x684145817504de) (w 0x36414081bb0346 0x1c02147c18309aa 0x2c63dc87ad0162 0x1f02147c011051d))) (q (q (w 0x4431480af0d6a 0x1dc38b84cf0cfa 0xa3c3d388430ff2 0xc410f818309b2) (w 0x68c14584fb04b6 0x6840ba826f04b2 0x36414084d50376 0x36410f88990063)) (q (w 0x23bc0fc8aa482eb 0x6840d1827f04de 0x135414584f70502 0x3640ba81838376) (w 0x5d4138818282eb 0x9c4018417581b2 0x87c0ba88090306 0xb14137403181b2)))) (q (q (q (w 0x13dc1c08031029e 0xa0414581a1123a 0xc60dd84d501b2 0xf0c33583110269) (w 0x6ec26a8031123a 0x5d62ac870c81b3 0x142404780930449 0x15f414581a30cd6)) (q (w 0xc40dd84d501b2 0x15f433581a2811f 0x23c27c84f70702 0xc626a81bb0062) (w 0x23e28281650a05 0x15ec40085590515 0x3660de82d08127 0x59631086a30b29))) (q (q (w 0x9940c1c45500f9 0x12e41ee8a188343 0x2a627980a90347 0x18920ddc1971709) (w 0x6f62dd81f117ca 0x7e608d89430f81 0x19212cc6a104f1 0xadc450887f0516)) (w 0x105410985590502 0x464319802f060a 0x1cc400887210d66 0x1198272)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312459644815663473041492838440974),(2,36271648864107700828045351),(3,1080987620459036702),(4,1026919682631073931),(6,9664806928),(8,193),(9,13020504202),(10,70428341721281187001417842),(13,20771479611373918284407259527203119136),(14,297137347494716231541116469282),(15,71335294263840300300902575),(16,1121528811051483309),(19,50180425894265383641185104880162127906),(22,27808651527870649867649038),(24,1941675),(29,136901748523174),(30,5111711971772808855189187672096916),(31,936862535705043083),(32,134704805863539),(34,72845898136035275971076235),(40,75263934301259756441444399),(42,37782879903088132489469969),(45,842268247806033966),(47,837766849215406195),(50,41875550185329618827976338893521027102),(52,981897980947316763),(53,1860030078961049617),(55,1771099123350495289358),(56,15101067288),(57,5111746641952664570096724385988622),(58,106692315775975040398090319),(59,9298212975317508284491),(60,788225053284245646),(61,1026944424058929352),(62,121510666289266),(63,8855085735304879136783),(64,596758131740044746872449204366),(65,113812541128848),(66,58654213782778251633642296189116481565),(69,15532527832722422530067),(70,1445698913242963985),(71,61146921975065661993044060364001869858),(73,2072666),(74,2398288421856620044305),(76,390660774542806199975480254115423709274138),(78,43223045924703183296651290),(79,8080610766818475344011),(80,1414190210337841178),(81,9335137994166656057504),(82,616566985757421332853243265200),(84,76473745654648177092173969),(85,18136064221712409658892305),(86,981886983817388059),(87,12886179873),(88,4746593936584871744530098501935146),(92,27506087995559712257204238),(94,9150638968851090858016),(95,309519165923766780676683456544),(96,8892357587952800907424),(98,68010231737543660301041803),(99,119860392050843),(100,557105359801759038414996586510),(102,37222805712219426084036016719066816529),(103,2535541388329872973888874172645402),(104,792676968012324879),(105,10588913037351588585514),(106,86446239720610822038487071),(107,1425454),(108,9298023808194401697969),(109,1080969473349263390),(111,9298140911124588765262),(114,66498742345067554189582476),(115,264946674421302465400494309390),(119,7707909931336695836263705259753531),(121,132503030833198),(122,1085491219147604110),(123,936862535235281035),(124,3579078221848289452046),(127,1292566082363932698),(131,15033327712),(132,554655172975978371324910370956),(133,542282120144496184293996077082),(134,1008911880117420065),(135,8855365002463449587776),(136,97318390079534),(137,9664208929),(138,16644915306),(139,12987070831177367224352),(140,7785458323402731036702),(141,1135009371148263485),(142,1026944423119003793),(143,864753807128240192),(144,309521583996838996413585424416),(146,12987016787981905428497),(151,3579082724898228133905),(152,4169432591649756012561),(153,13020487818),(154,13020520586),(155,123709890822174),(156,229),(160,14905419600110310195234),(161,8892357587952331268290),(162,13020536970),(163,13020602506),(164,1139547610023338157),(166,13577853039091116417041),(167,1121528812326477993),(168,34155069282443883503108113),(169,8892357563211104788655),(170,7464550728467797728579036809797680),(173,2089335797133173826439968242941962),(174,1324083581899038726),(175,1324114368224616454),(177,11678318759),(178,1445724207648178236),(179,16644964464),(183,3579082724898160984081),(184,111225787599529899735916561),(185,37782916774043986778521632),(186,10469924892),(187,68915745429563624255717533),(188,14698569842),(190,8855274878243026100282),(191,132505983885488),(192,1288072926217838609),(193,1013431426018943090),(194,8276094665860160089353458796740640),(195,981901280825376883),(197,136343804387358),(199,8892357578055988297867),(200,1794151),(201,10994736881380184383498),(202,1843224),(204,1085496714558021771),(205,1026944424931344584),(207,16107659376),(208,72846193360502198208012402),(209,9187564045973415370897),(211,16712081577),(213,37782916774041237999403034),(214,2031713),(215,13577312604387119996975),(218,8855419042361449373723),(219,1085496168627806416),(220,11142342363015744405542),(221,932341891634405515),(222,34156139369243294849949728),(223,139101912785034),(224,14832746610),(225,9298212976973084999866),(226,1135044011469906035),(227,9298212957725321977899),(228,1532007),(230,94902890714776554564698127),(232,1630361895557537869),(233,297137346387844030374816833570),(234,1288115262180515872),(235,12322780866295170981919),(236,105563586428961),(237,2398346971400487780369),(238,1950084479322415121),(252,9298023806543120015419),(255,1794078),(257,2271877479334687806636249575604240),(258,1134992874849968189),(259,8412526042863006523531),(261,19647258389713345988214801),(262,37782326473739374294351901),(263,136901748375609),(264,37782289463144991978422303),(267,5030634339535307475566150769197224),(268,1277985),(269,13893132430),(270,623994322433396009306818215966),(271,1794162),(272,1288065230710235153),(273,309519165554827403299379216415),(274,2031731),(275,2072824),(276,1932094271880691743),(279,13023964301730452537376),(281,1080984870673580113),(283,1099002567986659442),(284,70730573000521916825854124),(285,14295875698),(286,72846193360503848281063538),(287,34458075581661781965504552),(288,136905574187208),(289,16980582581),(290,14094573774),(292,309514329630138468605683433504),(294,113813212414094),(295,517249969341432039186687935647780430217282),(296,2535581004225145997741678519263246),(297,8412728727938197422274),(298,117269494288334069109948482),(299,5111761502068322548096848942719008),(300,1020159315623764066093530308640),(302,564566854351322172346376364171),(304,119860996235379),(305,1925234),(306,8892357587952868016242),(315,15033958433),(317,72846193360510444545245341),(319,132502896582795),(320,1532018),(322,17833426938439130755080209),(323,132506252238926),(325,2072690),(326,72846193189350567685996710),(330,1687747),(332,777497074875311477968066723887),(333,1121516168144158835),(338,5111761497232619485836956102508624),(342,94905288935630121780789279),(345,2535585955985303166299219354181646),(347,14295916658),(348,1135035763589070963),(349,309520072249192106574746091552),(350,136905641074802),(351,111225787599529898595065903),(352,119860996128883),(353,119860794826867),(354,16711590002),(355,119860660609139),(356,9298280541412453318771),(357,309512515282083774287235506190),(359,626472924366137529569793138882),(361,1135044010866090099),(362,76171514195235423082831987),(363,139104932528242),(364,1135030266030170142),(365,13825368142),(366,7362824205291480153206371719323709),(367,837770697506103411),(371,98967590600806),(372,136905305530482),(373,29079742750146929419105613692732178458),(374,9298280541413057298547),(377,1058442681200550027),(383,1917155),(390,9298244509318241820880),(393,14832804046),(396,1121528813467541680),(398,74962293200712710368125126),(404,1468229558448218118),(406,13826064583),(411,517286689366230118061172669833153459150879),(413,1080992561818869790),(415,16107069552),(417,1080969473349263407),(418,34458075608697675058839570),(420,57491443542417847953778846112267059206),(424,623992508823116496295116005408),(425,1026919682966642856),(426,75264524556531677361733805),(427,57491484122092335728539755907505143818),(434,2535585955985303143781221217329166),(439,139104932995150),(442,15200626076826045120544),(443,9298240006266692165771),(452,15638085838),(453,4169319980766807187473),(459,9187564041576040202424),(476,991329),(490,8412728724089973784721),(491,8892357580805304238225),(500,309514329630174497402702397472),(503,12765561280206010277919),(510,240188176272882659873069162527),(511,19647258394225192691089440),(519,16912449651),(521,86446239810705904330080287),(534,1012672734756945604285812719641),(559,9335079445721964413122),(560,8855419053355559501905),(562,9335079443521531822237),(564,264946977058590268120166260767),(565,1135030266232520860),(569,109412398870107956041179215),(582,911220587444230069240163860512),(586,1026923531391565992),(603,13282196222757367775272),(606,12986944727088460570656),(607,131957033337000),(616,13355924648408021327914),(628,307042076882487431396084695084),(629,7383693401798483610300883088785451),(638,16644964449),(651,31738103154494604124217358),(659,4612203982417885093917),(661,3394610782212584636447),(662,134704335896755),(663,16643940382),(669,136903493353653),(671,4427745561524495081490),(672,34156139261156903793066016),(675,13960339651),(687,2031851),(690,37783101309046414865981457),(691,76171477306278364961136840),(692,1085487920612253835),(723,14351864145614343323654),(725,297135835857880420980431011864),(728,14942159955973048975366),(729,15089733908562725388294),(730,15089887040847405711394),(732,309519165923712737481087778833),(733,11806425149670160719904),(734,3547451),(735,139104932987093),(737,3318029),(739,3481873),(740,14315123789751604543522),(745,3416349),(746,106665178685611),(747,3023135),(751,14315123807345938333762),(752,3547423),(755,14499591248083033849922),(756,3187015),(759,3186987),(760,72845455256518530608226440),(763,14647165200672710262850),(765,96768432914478),(767,3481903),(773,24181431311140196295327758),(775,3383611),(777,1621361843598065703),(781,3350845),(785,1053962164874338334),(788,3547457),(789,2031835),(791,23879015370781403396653070),(793,1130526),(794,1130598),(795,15052993570294320398402),(797,1121528814004191399),(800,3481935),(805,16107257968),(806,3514721),(817,3023201),(821,114363102224523),(822,3383655),(823,123158188392481),(825,277331515939597768003812868140),(826,34156139382775536758947882),(827,3416427),(828,3481963),(834,15704604778),(837,103915594293390),(838,1085463728873414795),(841,297140974714950986839901093940),(842,584376614251204040031361687691),(843,7084198277837396107289),(846,132502896591017),(849,3416445),(873,34154552733070276633559054),(877,1130520),(893,16644522042),(901,9335151509363249029277),(910,111527207249060129654824974),(926,24181431293125797785845777),(928,12483379258),(930,12886032448),(931,1292583126337929242),(932,123617277192009961460531234),(935,14630862938),(937,15033516128),(938,4612172457219889520669),(944,113809185431598),(946,18136064199188913963876366),(947,13577312604388730609711),(948,292764765259030545),(950,1135006073687965820),(955,34155991763778153507848224),(956,8412728724089839567008),(959,14020088509750529499165),(960,1080943082922844193),(961,8412728728488221728962),(962,11843372707404541820988),(965,37781330205425513064038426),(993,123314123386405014953541657),(999,238046415151118),(1000,24181431311140196295327761),(1066,864786795631353905),(1067,12323370859288645460042),(1068,113813011112078),(1069,3383583),(1071,1121528263443390664),(1075,1288079525166710815),(1077,95668988412047),(1078,932357836364963985),(1079,1292568830941724704),(1080,8264979067335235330075),(1081,3383599),(1083,981886980193509403),(1085,194065950040078),(1086,1080943082252017745),(1087,1080943081916342302),(1090,96218677321870),(1091,8412670175645416308881),(1092,68916594069877852527411339),(1093,132506252443855),(1094,11806425149669892284448),(1096,10551947470165694996494),(1097,11142315338119512449038),(1099,13020586122),(1104,72846193301955953345216706),(1105,34155069322960336895287313),(1107,19647258443765338347929626),(1108,2398346971950310744078),(1109,3121505),(1112,1445708812874547232),(1113,29319845686888028321480733),(1117,1292586425543950368),(1119,3383643),(1120,2892123),(1121,27808651491857247890653210),(1122,3416379),(1125,16912564348),(1126,9335079445721024839840),(1127,29319845722916825407553568),(1128,8855301943827094438029),(1129,8412728724089973891266),(1134,19647258394225192422604814),(1135,3383631),(1137,3416411),(1146,837755299443515453),(1149,2398328957551801262094),(1150,14094557385),(1151,842269899086766219),(1152,932347939015483531),(1153,1771099121151472033806),(1154,292766964282286097),(1157,102265051201563),(1159,3481969),(1160,1135030266030686301),(1161,1080987070167130256),(1164,37783211921949166198521888),(1169,11142315338119445266446),(1170,19647258394225192691040270),(1176,8892357580805304344770),(1178,1080943079768596527),(1179,14020088508102268911676),(1180,16712106089),(1181,13577366650333239574576),(1186,132505044336841),(1188,7084387452663326171179),(1194,1085491219147604166),(1197,11946737721),(1198,13577312604388663763017),(1203,3394610777814538125343),(1210,29319698112917294823981070),(1213,12765709902292852490266),(1214,114363102093451),(1217,13577312604388730871887),(1219,8412728729037172129949),(1225,309517654397557380915957006361),(1227,15101173963),(1228,1878069771875614780),(1232,101167016558760),(1233,4612208486017445355549),(1235,15906644173),(1240,94904624852840169098043423),(1241,131957033336999),(1246,2398346976348357255194),(1247,34156139369251542462447686),(1248,8412728721890346549405),(1249,11806208973589042167833),(1251,1085463728873414798),(1255,34155991687204313848217632),(1258,12765709898993713274909),(1260,14020088509751939129436),(1268,117570471193471488694116358),(1270,123616834470152191827386402),(1275,9187564032778806075537),(1279,6368958896100940945220405467365416),(1280,11806479192865622130720),(1281,11806479192865622065184),(1286,1085463729074946190),(1289,34155991763780352531103776),(1290,932356186829086859),(1295,1715921489766907935),(1298,5111783787106199801156788100366530),(1304,106664373108874),(1307,67707557569739948162424879),(1310,72543814313632103021019278),(1311,936862535705018507),(1314,96718677547955175890878481),(1315,9298244509316563935374),(1317,136904030462136),(1319,113259361722383),(1326,927847080649941007),(1332,837768498281513018),(1334,8412526042313250930856),(1336,98967590600734),(1337,309519165923762285324668370958),(1342,9298172442926029996188),(1343,16912449657),(1344,16644784218),(1346,12322861933837510909966),(1348,12322906976431257542726),(1349,12322906976431257542670),(1351,2957607),(1358,1085466478122491934),(1359,129758144315562),(1361,8043483056850581823504),(1364,12987016787981905813536),(1367,942110),(1369,8892357587952868163778),(1374,11585037196439035723823),(1377,1135026959375114270),(1378,1013423729169260689),(1383,8597124086889448800398),(1388,96768768655499),(1392,123315045737123898500644930),(1395,9298280541963685331113),(1396,136903292166328),(1397,12987016787981637378080),(1398,14161338506),(1403,1085497267669303441),(1408,2031803),(1412,309519165923789313519502458912),(1413,1026919682631073959),(1418,113811198697502),(1420,8412526041763293757582),(1422,111234162421339913628229664),(1431,62871780364736984255660168),(1440,842272647530389643),(1452,927840490828922958),(1453,1130611),(1455,14630674522),(1458,13020627082),(1461,8265123242997524987979),(1462,12322888955985366671374),(1463,12483190842),(1464,15704416362),(1467,195),(1468,32342160285471893740584991),(1471,106390084321065885076029457),(1472,136354475171936),(1474,932341891634380939),(1475,225322920576877649162462814222),(1476,810742502202146832),(1477,8412728714191080497297),(1479,34458075608697675394416658),(1482,37782510941179011878092831),(1486,122406174417886809864421391),(1489,1860036677842763807),(1490,1445705512124678175),(1491,27505460743210812423012383),(1496,86441553765684210439553055),(1499,11142306355109513519118),(1500,309514329630174494103362068497),(1503,1771099121151472033809),(1506,932341341543014539),(1509,1002758937318736161087940681743),(1514,96218610016398),(1516,23878683284360327426474001),(1518,34156139369260889183739936),(1524,264946673867810079443064709137),(1527,37783396411922195417628704),(1529,15033376864),(1530,16644833376),(1535,2031646),(1536,539769061058762446553242501160),(1537,9298212975316300472413),(1539,16644571200),(1549,8855491099955487432747),(1551,927843781712404495),(1555,981883686357368922),(1563,12885844032),(1578,16644685902),(1580,264946977058585738679398121486),(1583,9298140900131283918875),(1585,1085481873164558512),(1586,14094549192)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575820 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a109c4d90a05 0x4e423e8137031e 0x4e4182863311a6 0x62a003c7310ab2) (w 0x1ce20c5c2710ae2 0x62c2aa89cf1272 0xe9c1e7811301b6 0x101c445873508fa)) (q (w 0x1c8400382b70812 0x2abc15b40078022 0x63c44488a081b7 0x221c07b418b8272) (w 0xa2c10e40f78272 0x1ccc14080f710fe 0x1cac1af836104c2 0x36c0c58011000e))) (q (q (w 0x3de18284150c66 0x1c39581190749 0xe7a003c41501ee 0x3dc003805d110e) (w 0xc1420a863301b6 0x90411240078272 0x36e1e582b70812 0x192c46581f11405)) (q (w 0xadc3a088a10516 0x216c2ac861f0502 0x1b6c31a80fd01da 0x12402e87610e8a) (w 0x4e40088305074a 0x140c26d819281ef 0x1e742e484a10bde 0x4660958a030f32)))) (q (q (q (w 0x20ec54f84a10425 0xe9c282412b86a2 0x45454f839d09b2 0x4ac16b86fb1126) (w 0x640b481a90232 0x240c0378271048e 0x22342dd886b00c6 0x17fc48781cb126a)) (q (w 0x3b442d861f0bba 0x8ac0ef41198092 0x2bb409a8013028a 0x4ae008830500c2) (w 0x98c5ca828b038d 0x1bc3d887af0f1a 0xe9c46982770232 0xa0445080490022))) (q (q (w 0x4442a839d0272 0xb5c424411981ae 0x23ec0b382a704e2 0x1eec3c087a11152) (w 0x35c1a180490232 0x4e414088a10022 0x1c07b812b02f2 0x46609c83051142)) (q (w 0x1e742c2818d16e1 0x23ec10781698ab2 0x55c2ac82250f6e 0x1be008890300de) (w 0x4e407887790cdd 0xd0c08c82c100de 0xc14450812b01ae 0x12400380f70022))))) (q (q (q (q (w 0x2754427406f8272 0x48c38a8809119a 0xa7c13880e30ae2 0xf9c18288a911f6) (w 0x3b42ec88e30022 0x443db8139000e 0xac01185550ab2 0xfc42058409080e)) (q (w 0xadc024800701ee 0x3e438040e380de 0x89207cc7af0f62 0x3e447d8271072e) (w 0x38c09483e501ba 0x8c15b8011074e 0xfc420584070056 0x3dc03783170636))) (q (q (w 0xe7409c8049000e 0x3c406e81d881c7 0x7bc55184768233 0xe9c06e80f9146e) (w 0x19744aa839d0252 0x3b4071885b0686 0xac01180d70232 0x1c07b8011142a)) (q (w 0x101c20583f10092 0x79c47d406f80de 0x38e5b281df04e2 0x4d43a280630226) (w 0xc14024806f15da 0x1be00380f70022 0xe9207bc1c90f19 0x2ec3a3406f80de)))) (q (q (q (w 0x1b0c35c80d501f3 0x34365835f0392 0xec11240d5868e 0x224c3ce41198502) (w 0x74a095cb710ab2 0xcbc60d8507091a 0x4ac15b83211262 0x4e409683a7060a)) (q (w 0x1d0405c874e8257 0x464095836106ba 0xf9c04a8bbf02ae 0x1da41238271068e) (w 0x216c30f85ff121e 0x17742e3806d0362 0x7bc1d3804b0442 0x1b61f380d5120a))) (q (q (w 0x12c3d780b901ed 0x1d1435d87b706be 0xd1c00883e700da 0x44c34b819480db) (w 0x4403680958cde 0x1c037824d0746 0x2e607c886680db 0xf9c05c85750df5)) (q (w 0xa9206ac011012a 0xadc404893105ae 0x20042ac85570502 0xe9c00883051006) (w 0x222c5c040f78272 0x101c2b9822b035a 0xa7416080410d16 0x2b3c07b80d50502)))))) (q (q (q (q (q (w 0x9b413583a3178a 0xd401981e103ca 0xc14518835f06c2 0xd1c008806d01ae) (w 0x18a019c00700de 0x2bb409a874501c6 0x2540198049005e 0x1bc0038011060a)) (q (w 0xadc1be80a4805f 0x7c432585590a26 0xe643b088fb03ce 0x4e431a83050092) (w 0x221c2ac82b68067 0x4e418286350746 0x1b6c14480fd0066 0xc140098745028e))) (q (q (w 0xbc03780070022 0xf4406d400784e2 0x17418283a3110e 0x4e40038013805e) (w 0x2d9409c8012800f 0x1e20a8305000e 0x4e0fc811b0f19 0xbe40580b90f4d)) (q (w 0x2dfa019c4090481 0x18e1df893b0cc6 0x4e400588fd04b9 0x1be00388fc80db) (w 0x25613182ff046d 0x472052c1391381 0x4e419040d58272 0x38e09c845e81b7)))) (q (q (q (w 0x50a07bc13911a5 0x4e400440f98272 0x3f609c8a248013 0xf5208cc13908c9) (w 0x4e4559411b8272 0x4ae09c8930823b 0x1252096c13914d9 0x4e434a41438272)) (q (w 0x62e09c898682af 0xf5a040c1390101 0x4e458c418f8272 0x65609c819a8327) (w 0x5da0cdc139072d 0x4e41a941778272 0x6b609c88868353 0x2c2a0d8c1390471))) (q (q (w 0x4e414641c98272 0x76609c82ce83a7 0x94a03dc13900f5 0x4e45c541f98272) (w 0x54e09c8152841f 0x8f2109c1390f05 0x4e4060421d8272 0x28e09c80a28183)) (q (w 0x85a110c13904c9 0x4e400a42178272 0x8de09c827a802b 0x81a11cc13904b9) (w 0x4e40d042078272 0x6863a482e08273 0x41435e820f0f95 0xbdc39180af0202))))) (q (q (q (q (w 0x1c8c05c80f10f52 0x1e3c00882fd05f6 0x40610f87c70502 0x1f4a082c07d08f9) (w 0x1342080c1010ab2 0x190433c81d70946 0x1ec20ebc34f0caa 0x1eac058897b0272)) (q (w 0x1f02058c7210176 0x13140c680b10516 0x4e608d847c8163 0x25ec2b287b10d76) (w 0x1eec145823b0f82 0x2ec0eb807d0162 0x10841c687ab0e42 0xd3c0c68c370f6e))) (q (q (w 0x75e0c785128163 0x44a107c86f01d5 0x8f613b80af01aa 0x1c8207fc0ff01d1) (w 0x44c37086bb01f6 0x19643f806481f7 0x3a2089c0bb01fd 0x93608080ed1796)) (q (w 0x27fa129c20906a9 0x16f417182e102da 0x22c4500416d8c52 0x13ac268425b887e) (w 0x4042d8425d869e 0x9b608085b284cb 0x177a137c1010bed 0x40431b42798202)))) (q (q (q (w 0xa2608085e684f7 0x93a146c1010b4d 0x404349424f8202 0x56e080815a851f) (w 0x2b8214fc1010ce5 0x40400d42a58202 0xb3e0808b9c8037 0x13a2168c10113d1)) (q (w 0x4043e142d78202 0xbc608085aa85df 0x2620c2c1010309 0x40412a40998202) (w 0x956030864a8203 0x11fa081c103025d 0xf340ec412f846e 0x8761e6821c83b3))) (q (q (w 0x1e7a11bc4fd17e9 0x1e343d087a7017e 0x1b3410587b8817f 0x1c11c42f58e66) (w 0x8e61af89450016 0x242c03081db01ad 0xbde1af83a10e62 0x11dc33385e103a9)) (q (w 0xf34408844d021a 0x8e438682f7074e 0x1edc365883b054e 0x87c00885590f3a) (w 0x229a086c5890ad2 0x1c8438f823982d2 0xbde053821f0022 0x87c10582390d71))))))) (q (q (q (q (q (q (w 0x441a182f7014e 0x6342c287b88473 0x1e3435d87010156 0x4341a182f70472) (w 0x20ea055c0110026 0x15645b886cb0b72 0xe9c61b8b6f067e 0x2ac06b809f06ee)) (q (w 0x94008810d043e 0x5d42ac810a804b 0x2c436885901b6 0xac053821f06be) (w 0x20ec0f8878a8057 0x156419f81690f3a 0x35c086821f014e 0x87c61b80250056))) (q (q (w 0x9600880af0022 0xae10f81691249 0x1aec38081690509 0x87c008802b0f1a) (w 0x18406b8343155e 0x43410f804900ba 0xae00880130432 0x1b2c398890b0415)) (q (w 0x440098c370ab2 0x4402f822a813f 0x89413e857480bf 0x17c56c81b11366) (w 0x23445c2405f832e 0x216402f8037110a 0x87c2c2801106be 0xdc04f80d6806f)))) (q (q (q (w 0xac10c810d043e 0x13f40834037804a 0x6b41f8843710be 0xd7c42c83a1079e) (w 0x94015810d043e 0x1b2005c0370016 0x15ec2c4800b000e 0xf9c0bc8072800f)) (q (w 0x1dc62f862e8017 0x82413581de804b 0x213c13e82830eda 0x232a015c83b0aae) (w 0xa0c3b6802b032e 0xae41d8557109e 0x4741aa8ae907c1 0x70411d84f50016))) (q (q (w 0x1a340dd81570092 0x824010823d141a 0x2d9413f8009032e 0x1f9414082c50056) (w 0x155c42780110f82 0x14b44d0400b9076 0x69c2ba85710712 0x1c7428b85068043)) (q (w 0xaac05085988057 0x17e4a487b8806f 0x4d2036c4db17b9 0x22ec448407396ee) (w 0xce400e409f887e 0xb8c1728aeb048e 0x223200ec61f0cba 0xb5c4c140a184e2))))) (q (q (q (q (w 0x2ae0fe81f7096e 0x141c28281b30039 0xc30f80ab05c6 0x19c4075832910b6) (w 0xa2421f84230bd2 0x2a2c25e847704f2 0x199c34883930722 0x106c20c87cf0c8a)) (q (w 0xb5c2824003875e 0x7632286911512 0xb9413988670569 0x7431485e105c6) (w 0x141c2eb80e8803b 0x4f413684b7016a 0x19c4194801d0276 0xbbc14485e90c36))) (q (q (w 0x10fc220843d0202 0x14c1d7841b0832 0xd2200ec00300ae 0x176a055c4771182) (w 0x1e32045c0910116 0x352048c7af0176 0x5ec0d440af96ee 0x86205ac1e303ca)) (q (w 0x9dc00880fb015e 0x14cc12040af8022 0xadc15e80948217 0x436037818a812b) (w 0x45a09ac21501ad 0x283406b4117845e 0x4f643887fa8277 0x5a609e878b1035)))) (q (q (q (w 0x5d63d78bb10f59 0x20e2a383d10105 0x11da000c00101ad 0x6120bcc3a90896) (w 0x9cc2da817b85de 0xa9c105418582f2 0x65e36087f90317 0x22fc35183370559)) (q (w 0xa9c30f86210c1e 0x6ce06a86ca8353 0x7060e884dd0a01 0x13640b2c16505c1) (w 0x77e05d8a8083a3 0x78e0f880590055 0x826112828b109d 0x826104822714fd))) (q (q (w 0x8661538bef17e5 0x882113c56701e9 0x354386422b8faa 0x136c0a887550d96) (w 0xd3c03e822b02ce 0x20043ea82a7071a 0x184000422b8aae 0xcac11386350092)) (q (w 0x640083cd063a 0x2b140f080351461 0x7c436580d70ec2 0x136c09081e70402) (w 0x8ac62a800102ce 0x155c3ea88010432 0xa9c2c68115017a 0x157c10486fb03be)))))) (q (q (q (q (q (w 0x291c1134001844a 0x18ac0004035879a 0x26604c80ea8003 0x60578001180d) (w 0x963fc80590049 0x27b41f682310115 0x40413d828d01d2 0x15c055801d087a)) (q (w 0x106c001841900a6 0x760be87928007 0x14e23b88ab01dd 0x19dc137867f04b9) (w 0x2e42ec843b0a46 0x20741a7886712ce 0xeac27f855916e2 0x152c385408b8752))) (q (q (w 0x2f544e3812d0062 0x1c3405480d7042a 0x1104365804900b2 0xff43e8860b0872) (w 0x15645b887d5069e 0x2dbc16d808b0176 0x22e000858d0af2 0xae404082f3028d)) (q (w 0x9c436580d705be 0x1f540b7805903ce 0x156416d8a031402 0x10fc1b281a90092) (w 0x2dbc05d840f054e 0xb14534408b8116 0x1e444fb80a9834e 0x2ae3c983b10d72)))) (q (q (q (w 0x2f60a789f70259 0x1f3a055c23b0155 0x85405e40ef983e 0x1e7c02a86b9031e) (w 0x3bc06b8263058a 0x8ec05584770cce 0x1e9c21f87930f22 0x128c06940ab8516)) (q (w 0x35c0e380251762 0x20ec3fc88430016 0x94a012c28b04c6 0x34e0a78b890d7e) (w 0x34c10a8b770179 0xdc0c240bd858a 0x2314351865d04ea 0x216c3ae88210dde))) (q (q (w 0x2ec41658c590bb2 0x5bc05e80d700b2 0x34e131843f0176 0x1f140a7825316b1) (w 0x35c0c6811281df 0x34c3f880ef0203 0x34e13182c5054e 0x8ec06983a71729)) (q (w 0x404580ab004a 0x2db2045cb5f004b 0x1643e788dd0c8a 0xe9c1d880bc8157) (w 0x1b0c0c780bc81a7 0x23450140ef8f92 0x29c01e80ac8227 0x187c4e18c00807b))))) (q (q (q (q (w 0x216c192841906d6 0x1cf44ba860b02de 0x7ec04d803d01d6 0x134094811303ea) (w 0x1b9c06980ef00ce 0x4162880b0f2a 0x3ae0c286e6807b 0x104a077c7fd0e9a)) (q (w 0x3bc500861f10b6 0x7ac0f4816d0cce 0x35c02c818d124a 0x200403e823b007a) (w 0x202c15387e70ffa 0x98c40187950516 0x103a012c0250116 0x88c19f403d8af2))) (q (q (w 0xf616d8b6f007a 0xcbc19685bf0581 0x1974575800305e2 0xff421d843d1746) (w 0x20743ac83af069e 0x15742ac833f16e2 0x10fc1fe40038176 0xc41d83af069e)) (q (w 0x2dbc2ac833f16e2 0x9401e82db0002 0x7c4015400396be 0xf63d08793183e) (w 0x1d2045c00304c5 0x10fc0368477093a 0x743cf828b0f4e 0x763ce87930f42)))) (q (q (q (w 0x17741f3864110ad 0x1dc4248867005e 0x88c5bc883c805f 0x74145802f087e) (w 0xa9c50f8936805f 0x1fc43f987f901be 0x22c00e802f0516 0xa3a00ec003004a)) (q (w 0x165458e8a010496 0x216c351890f0c3e 0x3b443d85d90bba 0x1324254402f854e) (w 0x1a44343816d0cda 0xc944ae815d137e 0x99413c85f3095e 0x7dc0fe81e305a2))) (q (q (w 0x1d605980b70a82 0x3aa017c057005d 0x3a44de885b0cba 0x1d415387fd0e9a) (w 0x15040fe81f7005e 0x14c26d844b0892 0x1574145880b054e 0x11843f388050f2a)) (q (w 0x200c400874d0ffa 0xc00e800104c6 0x41c1314003804a 0xeb4066401d8006) (w 0x2e9c2da820304f6 0x9d422284430312 0x8445bc80ff04e6 0xa9c3fd880d0ea2)))))))) (q (q (q (q (q (q (q (w 0x4f43cb81cb0dd2 0xa9c08084ff1026 0x1fa43cb828b1036 0x8fa012c8130ff6) (w 0x23145d382ad03fa 0x3fc05c85d90312 0xbe15388670422 0x1fec406828b1036)) (q (w 0x41c012881516d6 0x1e5c09e801d1026 0x242c04c40038006 0x7640e87590e1a) (w 0x1a3410a803103ad 0x1564012c6cb0c6a 0xc621c83130206 0x26a029c3f118c9))) (q (q (w 0x10c07080dd04be 0x113438640438186 0x4a40214057803a 0x14c01280db00ce) (w 0x13402b40438c6a 0x14c41d8043004a 0x7145b780310ab2 0x9600080030af6)) (q (w 0x2b9c173827d0041 0x249436581e713ee 0x20ec0c682a717b2 0x14c2c2855916e2) (w 0x9406b8059038a 0xc2bd8b6f0002 0x9602982c88043 0x1bb429c827302c9)))) (q (q (q (w 0x9419782a513da 0xa9c26d85411612 0x1d6440e857b1076 0x16145b8833f075e) (w 0xa0c16f40258ab2 0x2dbc01280008063 0x8616d80210006 0x87c01085590fa9)) (q (w 0xc10f81070006 0x15d40cd83888007 0x111c28f820c8043 0x87408240259346) (w 0x15e1ef84808087 0x1d6147813f053d 0x4c40f9804f176d 0x30453e8136809f))) (q (q (w 0xc32045c12f08fe 0xf340fc847d0972 0x26e0b080d68133 0x35a059c1e501ad) (w 0x18406b40b7833a 0x2e648080d680c3 0x35a061c1cb02c5 0x2a7406b40cd9462)) (q (w 0x37e58a80d681bb 0x35a075c1cb0c75 0x7c06b40ef965e 0x40634e80d6803f) (w 0x35a081c37701ad 0x9fc06b407980f2 0x20604080d6820b 0x35a089c19301ad))))) (q (q (q (q (w 0x66406b411582ee 0x4b60d880d68243 0x35a097c1d301ad 0x54c06b413191fe) (w 0x4fe2ea80d6827b 0x35a0a3c2eb01ad 0x6ec06b414f840e 0x2e00580d682a7)) (q (w 0x35a05ac0b501ad 0x72c04140d381a6 0x57612a80d68107 0x35a018c03101ad) (w 0x149c01240bd817a 0x35e1ef86ca804b 0x58616385bf01b5 0x144a0b1c38d06dd))) (q (q (w 0x13bc1e18359003e 0x183c30f8258803f 0x59e14f824e82cb 0x14e0e2805301b5) (w 0x1caa071c0e308f9 0x23a032c01100ca 0x1f42047c4db0562 0x1cec3fc86d500ee)) (q (w 0x22a03bc73b18be 0xee4395408b8e4a 0x5de00880010e72 0x40e2bc810316b5) (w 0x4a40d6811101dd 0xc6c08c804701ca 0x441638161002e 0xb342bd82430062)))) (q (q (q (w 0x1b2c0428124808f 0x740248079028e 0x49c47a870d0882 0x1cc443b82e7008e) (w 0x1d6440e87d51022 0xcfc2ac879d0f6e 0x4412180930af6 0x33200ec2370062)) (q (w 0xae43ea8047800e 0x1b2c43e85b880f3 0x20ec40880790ec2 0xcfc2ac879d0f6e) (w 0x40c008801d16e2 0x11a03cc263003b 0x18c35c40858436 0x4b2049c1e7029e))) (q (q (w 0x24c3ca40ef82a6 0x1e7c3d087a70f2e 0x244445987168127 0x10e409480e08223) (w 0xd1c063802907fa 0x4a407240298022 0x28f448983e50706 0x44401488590742)) (q (w 0x1f0440586d5077e 0x18c3d740298022 0x1b0a063c7b90d76 0xd5a070c80302e2) (w 0x5cc49b836d0666 0x33c1f482490576 0x243c070843f0176 0x188431288bf0d46)))))) (q (q (q (q (q (w 0x31c50182a70c3e 0x641c680110052 0x131c0b9402980ca 0x6d421f80cf0f16) (w 0x1eec41e88051092 0xa603280110052 0x1fec40d82a7174d 0x19404980290f62)) (q (w 0x3bc0f380d9029e 0x86c1458011019a 0x7403c8085058a 0x9440064029846e) (w 0x5743a788cb0ea6 0x1d0403087610092 0x1d84030821f00ca 0x3600e828b0052))) (q (q (w 0x3200ec1a91405 0x40c131400d815e 0x6fc0a480ee8053 0x76408983a1132e) (w 0x86c014800d0486 0x19402382b880cb 0xa601880290436 0x2ddc16381d901c5)) (q (w 0xa40308b5a808f 0x45ff4029844a 0x19ac06240658022 0x33410980f701b6) (w 0x19401482e900de 0xb2a006c21b001a 0x225c099807992b6 0x37c3a088cb0e8a)))) (q (q (q (w 0xa2c0088b770e9e 0x2160308049043e 0x360578029001a 0xa600880010a5d) (w 0x24e0e2853b01b5 0x7c040c08104fa 0x15e400687910062 0x3140308740818b)) (q (w 0x86c04040c58052 0x1d3a00fc01f0af2 0x225c09988cb00f2 0x18402480df0e8a) (w 0x1c9415987c880f3 0x1e2040c7ab0fca 0x4404080798022 0x7c02485850af2))) (q (q (w 0x31400680290062 0x2043e680788103 0x7c2c28579018a 0x1e600680290062) (w 0x12040e280a50245 0x1d8403c83cd050e 0xa42bc8031003e 0x7e006838d0022)) (q (w 0xa601481630019 0xae403cc00716b5 0xd200fc01f0052 0x4131817701be) (w 0x3400f828b0022 0x2407980ee8003 0x332006c00d020a 0xb1400680850436))))) (q (q (q (q (w 0x2bc00f800104c6 0x36008805e8003 0x7e21f81650525 0x72014c011186d) (w 0x7c4400883b087e 0x42c2833f0ab2 0xa42bc8aaf020e 0x11c00ec26316de)) (q (w 0x1b2a01ac58500ca 0xa9c23e820b079e 0xb1c41d887705da 0xa45b780650ab2) (w 0x740008585006a 0x760578263155e 0x26c201ac01b1075 0x17f416788c50462))) (q (q (w 0x223413a80270282 0x229c15082a3174a 0x200443b8b870dda 0x7c40c68759103a) (w 0x7419f8b710ab2 0x1e40148b6f0002 0x87c02fcaaf004f 0x21602f828a8103)) (q (w 0x73c16781ed0281 0xa62062c15b1246 0x14ac2ec8089118a 0x1ebc048878d01d2) (w 0xd341a240898022 0x109c4bd847512ba 0x21cc471864d0d0e 0x22406285fd0c02)))) (q (q (q (w 0x10fc0d582ab0552 0x6404287c109b6 0x1ec404887af0e8a 0x1eec3db87b9001a) (w 0x443c687430f66 0x7402f80810002 0x12842528674818f 0x11d2066c1f10372)) (q (w 0x193435180cf849e 0x1a3c34483bb076a 0x93206fc5031426 0xdd406740e190b6) (w 0x504070865d0d42 0xabc06f84b1095e 0x136c21f80bf0562 0x1e540f8828b0f4e))) (q (q (w 0x1e7c3d0879d0f2e 0x1574008873f0f32 0xd5a067c00100ca 0xaec1dd83b5117e) (w 0x92400c80bb0c3e 0x300c4018a03054e 0x37e40988430d0a 0x238c21d83eb07dd)) (q (w 0x3a41dd85d904f6 0x16d437b82ef0eee 0x31426e84a102b2 0x1dac00c80cd0372) (w 0x3160f8818d105e 0xa8c06282290c01 0x317c40588a70542 0x316000818d03e2))))))) (q (q (q (q (q (q (w 0xa9c24982bb0ff9 0x4412b80c50036 0xd2062c00103e2 0x6340b480c5103a) (w 0xe340f8808501be 0x20406380cf0002 0x7a01ac01d00be 0xa2c424801f854e)) (q (w 0x205460d8805036a 0x20406380cf006a 0x17c00e80650002 0x6c145873a806b) (w 0x1c8439a872b0e66 0x17c01a871f0e5a 0x6e000801d0022 0x87a01ac247011d))) (q (q (w 0x4c0d54081804e 0xba41098439021a 0x343e0809109b6 0x1e343d587bb0f72) (w 0x9c14580010022 0x204032801d0036 0x18844cc81c6801b 0x2b405f85bb114e)) (q (w 0x10e408685330026 0x2ddc03782130482 0x7c4032801105d2 0x6c013828b0002) (w 0x2160068081003a 0x1c4435085330efd 0x35430782410872 0x1b3c149806f0426)))) (q (q (q (w 0x21245f482a705d2 0x306c41e81b5100a 0x3404287db0f42 0x9c14580010102) (w 0x36032801d0036 0x12840af8a8f0c25 0xffc0b58335001e 0xa9c0de8541124a)) (q (w 0x17c145873b0676 0x1cd439981f1031a 0x44006871f0e42 0x400e80650aba) (w 0x58c207400d815e 0x280a007c065001a 0xd940d48165039a 0x21dc4088801087e))) (q (q (w 0x3c01482a70ab2 0x194000858516de 0x1940b1800c801f 0x20040c6801e8037) (w 0x1e7441d88771022 0x1e4014855916e2 0x194000800f0036 0x25200ec263001f)) (q (w 0x3f415e857104d2 0x364084846a803f 0x8c0548355008a 0xfc1ad897d0742) (w 0x1d0400f831b0786 0x6c10f82c50022 0x7400780010106 0x1b52011c00d00ca))))) (q (q (q (q (w 0x232c4218be9007e 0xb2013c7c11016 0x12c5dc809f171e 0x10fc01f80890d76) (w 0x1ec404887af0e8a 0xf0c01383670f66 0x20c10f8023003e 0x34007801b003a)) (q (w 0xb6008800100ca 0x1b0c0f3804b1249 0x309c0c6803f06aa 0xf0c18d88030e9e) (w 0x1a1401f82f4808b 0x79c63183a08097 0x6343b2878b0092 0x17e15383c30096))) (q (q (w 0x17c05d81a70089 0xf0c013802d054e 0x87c1628023003e 0x194008801b003a) (w 0x3c00680010106 0x98c00ecaaf001f 0x7bc02489248047 0xfc1ad86b30742)) (q (w 0x25400f812b0c66 0xa9c0b28abd045a 0x6c39d821f05b2 0x8c399818d003a) (w 0x19400680010106 0x3c00887210e3e 0x7e41b781c4801f 0x7604183cd071a)))) (q (q (q (w 0x71401280a50e19 0x2dbc2ac88011076 0x741e68083008e 0x4032800d001e) (w 0xfc0ed86b8803b 0x2943a08013015a 0x443c6801f00de 0x1941318099079a)) (q (w 0x20c00e801b001e 0x12a011c00d0002 0x2b407a81e7013a 0x2944cb817f0026) (w 0x8c23e801f00de 0x4400d82630132 0xf3403280010106 0x600e800d001e))) (q (q (w 0x423e806f026d 0x2bc007800d079a 0x440018aae8003 0x98c006c0290002) (w 0x24407387ae801f 0x4e00880010f5a 0x10fc036849f08d1 0xa2c3e0821f0f5e)) (q (w 0x1ec43dc810f0f6e 0xc3c687bb0f5a 0x34000800f0022 0x2c2410f82d88037) (w 0x1ccc145873b054e 0x1c8439387350e56 0x3c008801b0e3e 0x32a006c00d0002)))))) (q (q (q (q (q (w 0xcbc13d8039012e 0x12ac25f85250382 0x16d42ba82910b86 0x231433b890f0282) (w 0x9c413982750ba6 0x26f42ec85dd0312 0x23d438681d501fe 0xa5403380d51216)) (q (w 0x1e7400887b70e62 0x34000881d0eb2 0x243c0a68574801f 0x6041c585dd04e2) (w 0x20cc00c800f0d96 0x1cc43db87ef0c6a 0x4403885850ab2 0x3400082250062))) (q (q (w 0x1c340a881b28037 0x1b2a00ec025054e 0x20cc1a7800f1146 0x6400e883b0af2) (w 0x200443b863500e2 0x1cc43db879d0fde 0x4414a801b0ab2 0x89400680010062)) (q (w 0x6610f800f867e 0x6e174807d0271 0x1aec3dc804d0025 0x400887210f5a) (w 0x8040268a728027 0x1e4c3ca86b90f3e 0x1fc200fc0010e3e 0xba011c6c10b72)))) (q (q (q (w 0x1b1c36680bb069e 0x1cca013c6b30d86 0x8042dc8a03011a 0x4c00f8023004e) (w 0x6c145823300ee 0x98c000807d052a 0x19400c800f001a 0x6c03f80c8803f)) (q (w 0x6d440287f30fb6 0x98c00f8735107a 0x3c000800d00ca 0x2842ba400f8032) (w 0x141c03584ab0c3e 0x1f3c08d86910d96 0x1640f883a707e2 0x1edc028847d048a))) (q (q (w 0x156419f82db0e62 0x40068011044a 0xecc01e4019801e 0x1e843c9879d0d72) (w 0x11f200fc00f0002 0x6410f4023848a 0x1e340ba87208033 0x1aea013c0010022)) (q (w 0x17742ff801b009e 0x1eb43db80270ab2 0x400680110f76 0xb60328019001e) (w 0x16fc2ba82610711 0x164107883b04e2 0x200443b81f1003a 0x156419f82db0f3a))))) (q (q (q (q (w 0x76006800f0002 0x34000801b003d 0x7e01680650032 0x7400680010035) (w 0xbe00c8065005a 0xc60008069032d 0x21dc365818b1075 0x8cc14580310056)) (q (w 0xb400e801f00fa 0x441a1801900ca 0x4007802f149e 0x212415380aa8063) (w 0xc414587f3106a 0x7c000807d0466 0x64032802d003a 0x44007802f0686))) (q (q (w 0x8cc527802a803b 0x15640f8807d0036 0x7439887270e6a 0x3400c8065005a) (w 0x414a800f0002 0x44001400d815e 0x63c05e40038002 0x34c048816f0026)) (q (w 0x98c11d821f023e 0x1eb43d887b70ab2 0x3403280010022 0x12e4169400f8006) (w 0x1ec0c184630027 0x66006800108fa 0x14c09a89a715ed 0x44060857b0246)))) (q (q (q (w 0x6e032800d0002 0x6200ec21f0085 0x15ec00d805307a6 0x6e032800d0002) (w 0x9f441981210011 0x13401080c90c6a 0x35400c86cb07a6 0x2600681a70002)) (q (w 0xb9c09a84f315ed 0x20ec05182430246 0x21dc004870d004a 0x15643ce801b1002) (w 0x69c000801105b6 0x74006800f00ca 0x26007800d0002 0xc00881910f6d))) (q (q (w 0xeac20c8166801f 0x197423a80370752 0x10fc04f88c50d46 0x1ebc2ec885b0162) (w 0x1f0400780270122 0x3427f85590516 0x1eb43d9878d0aba 0x1edc3708a5d0f62)) (q (w 0x19400080090006 0x114c00940038022 0xfc407c811d00f6 0x8a007c00d0002) (w 0x1edc000800f00a2 0x291406b400f8022 0x15e40e2883b00f6 0x32442d88330c3e))))))))) (q (q (q (q (q (q (w 0x3c40088771762 0x156402c87b70f3a 0x34000801105b6 0x240068065003a) (w 0x2a12001c0030002 0x80c0b688df01a2 0x199c32e827504e6 0x11dc12d8249034a)) (q (w 0x1ca406e812d054e 0xb140058ac301a6 0xa2c11d821f0c46 0x1c7c27f855904c6) (w 0x44390872d0e32 0x1b6439880010e4e 0x260018065001a 0x87c14581c30441))) (q (q (w 0x1564006800104c6 0xc39880090e56 0x2e00181fe8013 0x106c20c83a900e9) (w 0x45c12d89931232 0x1394147400f854e 0x5cc15d841b0832 0x4e15381e9119e)) (q (w 0x1acc0f384d903ad 0x1a8c5228a030b32 0x614333865f0c52 0x3c13a82730026) (w 0x1cb438c84ff098a 0x106429f400f854e 0x6e15381171232 0x9d4139801313fd)))) (q (q (q (w 0x2af446180870036 0x3c3998623031a 0x2c3948ac302ca 0xa2c11d873b054e) (w 0x1c7c2ae872b0ab2 0x1c9c00887210e5a 0x2436c87310002 0x2600680650006)) (q (w 0x68c138853303a1 0xa9c09185750ada 0x1ec00c801514e2 0x884162808b0e76) (w 0x69c557828b043a 0x1c7c00680010012 0x19400180110e42 0x260bc817a8007))) (q (q (w 0x414a80af0005 0x2001c2810003 0x8d4000400b8b12 0x3e2c38000801b) (w 0x2009c57d0001 0x2dc0004015853a 0x6e14b80008033 0x200ec0b90001)) (q (w 0x2d04000401f8286 0x8e02d80008043 0x2012c1150001 0xec0004027833e) (w 0xb609780008057 0x2017c1310001 0x4fc00040319602 0xa0c04d802a8003))))) (q (q (q (q (w 0x8143c282e2806f 0x400e802103ce 0x4c41d827d16ca 0x8a00ec0110f6e) (w 0x80403140218ec2 0x7417380210d96 0x200441d87b7087e 0xdc008855916e2)) (q (w 0x760138013001e 0x9f404983c3147d 0xdc059813b0392 0x431a80610026) (w 0x2bc00e80218ab2 0x76083800b0062 0x11cc45f85230849 0x2c2455482dd0cba))) (q (q (w 0x20ec3db834f087e 0x156416d8b711002 0x2c00880270026 0x18d2011c00f003a) (w 0x1543658135005e 0x2dc439888011076 0x8c009855905b6 0x41c00e800f0016)) (q (w 0x3ea00ec003015e 0x912011c0f100ae 0xb0c122803304c2 0xb4c19e82c0804f) (w 0x9c03d847d062e 0x9ac1cd80b4804f 0x11f42ba854d082e 0xbb425f82c90082)))) (q (q (q (w 0xdc00182c70482 0xc4005801d0026 0x6600c8072805f 0x40410b81b71115) (w 0x741e6800b0032 0x6401080028033 0x9a00cc00f005e 0xc010c00b0026)) (q (w 0x9e00c801d0062 0x48c2b6850d0049 0x61c23f83df0812 0x7140ca807b18ca) (w 0xdc00180190022 0x5400e800b0026 0x5601380310002 0x142406d8a4b08f9))) (q (q (w 0x15d40a2815709ea 0x6c13383190bf6 0x34016813d003e 0xc401b8001002a) (w 0xa6a006c01d004e 0x560e28c6504d6 0x5406480490165 0x2dc416d87311002)) (q (w 0x4c00580190ab2 0x9c01180030002 0x3c00680a70062 0x1b4a000c011003a) (w 0x360f888dd006a 0x1429b84490b25 0x6bc58e800d076a 0x199c34886ab02aa)))))) (q (q (q (q (w 0x20ec40884db0f9e 0x1645b885590eb2 0x157461b82db03e2 0x4c00780010022) (w 0x11f2002c33f044a 0x1d9c1d384ab05a6 0x84002400d857e 0x19145454005844a)) (q (w 0x160028aae8023 0x7a40f581850341 0x10b417140158012 0x1974004801505ca) (w 0x3b4376885b0c3e 0x204440e875900b2 0xa416d85591076 0x20040ee80108013))) (q (q (w 0xe9c1ef800b0d96 0x2dc42ac81c500f6 0xb6c000800f00b2 0x1400080130012) (w 0xb52002caaf044a 0x9c401580c30296 0x10fc08589d88013 0x1a8c487800d1022)) (q (w 0x20ec26d86210c4a 0x24446400b906a 0xa400988350016 0xb1c400800f16e2) (w 0x15640008635000e 0xf442f84009800a 0x363b486ca8017 0x32005c6350016)))) (q (q (w 0xb9c00b800b00ba 0x18d4138828304fa 0x3ac2ba400b8002 0xb1c004800b0056) (w 0x15640148635000e 0x2abc11280050002 0x5bb8003015e 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h55 h59 h61 h75 h91 h95 h107 h108 h111 h115 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u76 := (R u107 (R u91 (R u75 Z548 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z554 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z557 75) 91) 107)
  have u67 := (R u107 (R u91 (R u75 Z558 75) 91) 107)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2575820 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4127 u115 115),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1202,(R u34 Z2131 34),Z3542⟩,⟨(R u1 Z411 1),(R u91 Z1427 91),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3814⟩,⟨Z785,(R u98 (R u65 Z1689 65) 98),(R (R Z2880 u55 55) u64 64),Z3946⟩,⟨(R u82 Z1012 82),(R u98 Z1943 98),(R u127 (R u125 Z3162 125) 127),(R Z4028 u115 115)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4143,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1227,Z2276,Z3615⟩,⟨(R Z587 u11 11),Z1501,(R u59 Z2603 59),Z3873⟩,⟨Z823,(R u98 (R Z1745 u66 66) 98),Z2922,(R Z3966 u79 79)⟩,⟨Z1071,(R (R Z2008 u111 111) u119 119),(R u125 Z3212 125),Z4061⟩⟩,⟨⟨⟨Z281,Z4160,Z281,Z281⟩,(R u18 Z1293 18),Z2333,Z3684⟩,⟨Z652,Z1538,(R Z2697 u115 115),Z3906⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1837 98),Z2992,Z3986⟩,⟨(R u82 Z1115 82),Z2039,Z3357,Z4078⟩⟩,⟨⟨Z342,(R u82 Z1332 82),Z2370,Z3761⟩,⟨Z721,(R (R Z1629 u31 31) u64 64),Z2767,(R Z3925 u76 76)⟩,⟨(R u91 Z948 91),Z1894,(R u59 Z3074 59),Z4010⟩,⟨(R (R Z1179 u95 95) u119 119),Z2059,Z3467,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4131,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1212,(R u98 Z2151 98),Z3559⟩,⟨(R u1 Z426 1),(R Z1446 u76 76),(R Z2538 u115 115),Z3827⟩,⟨Z789,(R u34 Z1719 34),Z2897,Z3952⟩,⟨Z1032,(R u98 Z1950 98),(R u127 (R u125 Z3166 125) 127),Z4032⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4148,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1233,(R (R Z2300 u47 47) u61 61),Z3619⟩,⟨Z619,Z1507,(R Z2617 u55 55),Z3878⟩,⟨(R (R Z828 u76 76) u79 79),(R Z1770 u43 43),(R u125 Z2944 125),(R Z3971 u79 79)⟩,⟨(R u18 Z1081 18),Z2013,Z3318,Z4065⟩⟩,⟨⟨⟨Z300,Z4164,Z300,Z300⟩,(R u18 Z1302 18),Z2341,Z3703⟩,⟨Z681,Z1542,Z2719,Z3911⟩,⟨(R u82 Z906 82),Z1854,Z3003,Z3992⟩,⟨Z1126,Z2043,Z3403,Z4084⟩⟩,⟨⟨Z357,(R u91 (R u75 Z1370 75) 91),Z2376,Z3773⟩,⟨(R (R (R Z747 u11 11) u31 31) u47 47),Z1646,Z2778,(R Z3931 u76 76)⟩,⟨(R u18 Z972 18),(R u34 Z1906 34),(R u59 Z3081 59),Z4014⟩,⟨Z1184,Z2070,Z3493,Z4105⟩⟩⟩,⟨⟨⟨⟨Z146,(R Z4135 u115 115),Z146,Z146⟩,Z1216,(R u98 Z2163 98),Z3591⟩,⟨Z462,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3832⟩,⟨Z793,(R u98 Z1731 98),(R (R Z2907 u119 119) u128 128),Z3957⟩,⟨Z1046,(R (R Z1982 u47 47) u55 55),Z3197,Z4052⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4152,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1254,(R u125 Z2308 125),Z3635⟩,⟨Z628,Z1515,Z2654,Z3896⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),(R Z2962 u123 123),(R (R Z3975 u79 79) u115 115)⟩,⟨(R u18 Z1093 18),Z2020,Z3325,Z4070⟩⟩,⟨⟨Z314,(R u18 Z1308 18),Z2357,Z3733⟩,⟨Z697,Z1548,(R (R Z2726 u55 55) u61 61),Z3915⟩,⟨(R u82 Z912 82),Z1867,Z3016,Z3999⟩,⟨(R (R Z1153 u31 31) u55 55),Z2047,Z3439,Z4090⟩⟩,⟨⟨Z387,Z1394,Z2435,Z3794⟩,⟨Z777,(R (R Z1655 u95 95) u128 128),Z2783,(R Z3936 u76 76)⟩,⟨(R u18 Z985 18),(R u34 Z1917 34),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4019⟩,⟨Z1191,(R u107 Z2091 107),Z3500,Z4109⟩⟩⟩,⟨⟨⟨⟨Z194,Z4139,Z194,Z194⟩,Z1223,Z2236,Z3602⟩,⟨(R Z483 u2 2),(R u125 Z1491 125),(R u98 (R u82 Z2586 82) 98),Z3857⟩,⟨Z797,(R u98 Z1737 98),Z2912,(R Z3961 u79 79)⟩,⟨Z1053,Z1988,(R (R Z3201 u61 61) u64 64),Z4057⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4156 u115 115),(R Z270 u2 2),(R Z270 u2 2)⟩,(R u91 Z1274 91),Z2329,Z3642⟩,⟨Z633,Z1528,Z2690,Z3902⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1813 34),Z2972,(R Z3979 u79 79)⟩,⟨(R u82 Z1108 82),Z2027,Z3335,Z4074⟩⟩,⟨⟨Z320,(R u82 Z1325 82),Z2364,Z3741⟩,⟨Z713,Z1606,Z2753,(R (R Z3919 u76 76) u79 79)⟩,⟨Z924,Z1881,(R u63 (R u59 Z3029 59) 63),(R Z4005 u115 115)⟩,⟨Z1158,Z2054,Z3462,Z4094⟩⟩,⟨⟨Z400,Z1413,(R (R Z2460 u47 47) u64 64),Z3806⟩,⟨Z781,(R u34 (R u1 Z1663 1) 34),Z2802,(R Z3940 u79 79)⟩,⟨(R u82 Z1000 82),(R u98 Z1932 98),(R u127 (R u125 Z3152 125) 127),Z4024⟩,⟨Z1198,Z2117,Z3521,Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4128,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1205,(R u34 Z2132 34),Z3543⟩,⟨(R u1 Z414 1),(R u91 Z1429 91),(R (R Z2487 u108 108) u128 128),Z3816⟩,⟨Z786,(R u98 (R u65 Z1692 65) 98),(R (R Z2881 u55 55) u64 64),Z3948⟩,⟨Z1023,(R u98 Z1944 98),(R u127 (R u125 Z3163 125) 127),Z4029⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4144,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1228,Z2285,Z3616⟩,⟨(R Z588 u11 11),Z1502,(R u59 Z2608 59),Z3874⟩,⟨(R (R Z824 u76 76) u79 79),Z1746,(R u59 Z2926 59),(R Z3967 u79 79)⟩,⟨Z1074,(R (R Z2009 u111 111) u119 119),Z3222,Z4062⟩⟩,⟨⟨⟨Z282,Z4161,Z282,Z282⟩,(R u18 Z1296 18),Z2335,Z3686⟩,⟨Z653,Z1539,Z2699,Z3908⟩,⟨(R u82 Z901 82),(R u98 Z1838 98),Z2994,Z3987⟩,⟨(R u82 Z1119 82),Z2040,Z3378,Z4079⟩⟩,⟨⟨(R (R Z347 u67 67) u79 79),(R u82 Z1334 82),Z2371,Z3762⟩,⟨Z722,(R (R Z1630 u31 31) u64 64),Z2768,(R Z3927 u76 76)⟩,⟨(R (R Z966 u67 67) u115 115),Z1900,(R u59 Z3075 59),Z4011⟩,⟨(R (R Z1180 u95 95) u119 119),Z2060,Z3488,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4132,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1213,(R u98 Z2152 98),Z3560⟩,⟨(R Z429 u11 11),Z1447,Z2541,Z3829⟩,⟨Z790,(R u34 Z1723 34),Z2898,Z3954⟩,⟨Z1037,Z1955,(R u125 Z3175 125),Z4033⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4149,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1234,(R Z2301 u61 61),Z3620⟩,⟨Z621,Z1509,Z2647,Z3879⟩,⟨(R u18 (R u1 Z833 1) 18),(R u107 Z1777 107),(R u125 Z2945 125),(R Z3972 u79 79)⟩,⟨(R u18 Z1083 18),Z2016,Z3320,Z4066⟩⟩,⟨⟨⟨Z308,Z4165,Z308,Z308⟩,(R u18 Z1303 18),Z2343,Z3704⟩,⟨Z692,Z1545,(R (R Z2721 u55 55) u61 61),(R Z3912 u115 115)⟩,⟨(R u82 Z907 82),Z1855,Z3004,Z3994⟩,⟨Z1129,Z2044,Z3405,Z4085⟩⟩,⟨⟨Z369,(R u91 (R u75 Z1375 75) 91),Z2378,Z3774⟩,⟨(R (R Z748 u31 31) u47 47),Z1649,Z2779,(R Z3933 u76 76)⟩,⟨(R u18 Z974 18),(R u34 Z1910 34),Z3085,Z4015⟩,⟨Z1187,Z2071,Z3495,Z4106⟩⟩⟩,⟨⟨⟨⟨Z159,Z4136,Z159,Z159⟩,Z1217,(R Z2166 u108 108),Z3594⟩,⟨Z463,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3848⟩,⟨Z794,(R u98 Z1732 98),(R (R Z2909 u119 119) u128 128),Z3958⟩,⟨Z1048,(R (R Z1983 u47 47) u55 55),(R (R Z3198 u61 61) u64 64),Z4053⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4153 u115 115),(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1259 u27 27),(R u125 Z2319 125),Z3637⟩,⟨Z630,Z1516,Z2664,(R Z3897 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1810 34),Z2965,(R Z3976 u79 79)⟩,⟨(R u18 Z1094 18),Z2021,Z3327,Z4071⟩⟩,⟨⟨Z315,(R u82 Z1319 82),Z2358,Z3735⟩,⟨Z700,Z1549,(R u125 Z2734 125),Z3916⟩,⟨(R u82 Z914 82),Z1872,Z3017,Z4000⟩,⟨(R (R Z1154 u31 31) u55 55),Z2051,Z3452,(R Z4091 u115 115)⟩⟩,⟨⟨Z388,Z1406,(R (R Z2456 u47 47) u64 64),Z3800⟩,⟨Z778,(R (R Z1656 u95 95) u128 128),Z2794,(R Z3937 u76 76)⟩,⟨(R u82 Z997 82),(R u34 Z1918 34),(R (R Z3121 u108 108) u123 123),Z4020⟩,⟨Z1192,(R u107 Z2093 107),Z3505,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4140,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1224,Z2241,Z3604⟩,⟨(R (R (R Z509 u66 66) u73 73) u76 76),(R u125 Z1492 125),(R u98 (R u82 Z2587 82) 98),Z3861⟩,⟨Z817,(R u98 Z1739 98),(R u59 Z2914 59),(R Z3962 u79 79)⟩,⟨Z1059,Z1991,(R u125 Z3209 125),Z4058⟩⟩,⟨⟨⟨Z275,(R Z4157 u115 115),Z275,Z275⟩,(R Z1286 u73 73),Z2330,Z3661⟩,⟨Z634,Z1530,Z2691,Z3903⟩,⟨(R u18 Z886 18),(R u98 Z1826 98),Z2977,(R Z3980 u79 79)⟩,⟨(R u82 Z1109 82),Z2028,Z3337,Z4075⟩⟩,⟨⟨Z329,(R u82 Z1328 82),Z2367,Z3756⟩,⟨Z718,Z1617,Z2755,(R Z3921 u76 76)⟩,⟨Z936,Z1882,(R u59 (R (R Z3042 u27 27) u43 43) 59),(R Z4006 u115 115)⟩,⟨Z1161,Z2055,Z3463,Z4096⟩⟩,⟨⟨Z402,(R u91 Z1421 91),Z2476,Z3808⟩,⟨Z782,(R u34 (R u1 Z1666 1) 34),Z2804,Z3942⟩,⟨(R u82 Z1007 82),(R u98 Z1936 98),(R u127 (R u125 Z3153 125) 127),Z4025⟩,⟨Z1199,(R u34 Z2119 34),Z3536,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4129,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1210,(R u34 Z2135 34),Z3546⟩,⟨(R u1 Z415 1),Z1433,Z2512,Z3823⟩,⟨Z787,(R u98 (R u65 Z1694 65) 98),(R (R Z2883 u55 55) u64 64),Z3949⟩,⟨Z1025,(R u98 Z1948 98),(R u127 (R u125 Z3164 125) 127),Z4030⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4146,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1231,(R (R Z2297 u47 47) u61 61),Z3617⟩,⟨(R Z590 u11 11),Z1503,(R u59 Z2609 59),Z3875⟩,⟨(R (R Z825 u76 76) u79 79),Z1752,(R u59 Z2927 59),(R Z3968 u79 79)⟩,⟨Z1076,(R (R Z2010 u111 111) u119 119),(R Z3229 u128 128),Z4063⟩⟩,⟨⟨⟨Z283,Z4162,Z283,Z283⟩,(R u18 Z1297 18),Z2337,Z3688⟩,⟨(R (R Z667 u73 73) u79 79),Z1540,Z2700,Z3909⟩,⟨(R u82 Z902 82),(R u98 Z1841 98),Z2995,Z3988⟩,⟨(R u82 Z1120 82),Z2041,Z3380,Z4080⟩⟩,⟨⟨(R (R Z348 u67 67) u79 79),Z1337,Z2374,Z3763⟩,⟨Z723,(R (R Z1631 u31 31) u64 64),Z2773,(R Z3928 u76 76)⟩,⟨Z970,Z1903,(R u59 Z3079 59),Z4012⟩,⟨(R (R Z1181 u95 95) u119 119),Z2063,Z3489,Z4102⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z4133,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,Z1214,(R u98 Z2160 98),Z3561⟩,⟨Z459,Z1455,(R u34 (R u18 Z2551 18) 34),Z3830⟩,⟨Z791,(R u34 (R Z1729 u2 2) 34),Z2904,(R Z3955 u115 115)⟩,⟨Z1038,Z1958,Z3177,Z4050⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4150,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1235,(R (R Z2302 u47 47) u61 61),Z3632⟩,⟨Z622,Z1510,Z2652,Z3881⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1795 u67 67) u115 115),Z2948,(R Z3973 u79 79)⟩,⟨(R u18 Z1087 18),Z2018,Z3321,Z4067⟩⟩,⟨⟨⟨Z309,Z4166,Z309,Z309⟩,(R u18 Z1305 18),Z2345,Z3726⟩,⟨Z694,Z1546,(R (R Z2722 u55 55) u61 61),Z3913⟩,⟨(R u82 Z909 82),Z1860,Z3007,Z3997⟩,⟨Z1132,Z2045,Z3417,Z4086⟩⟩,⟨⟨Z377,(R u91 (R u75 Z1381 75) 91),Z2379,Z3784⟩,⟨(R (R (R Z749 u11 11) u31 31) u47 47),(R Z1653 u95 95),Z2781,(R (R Z3934 u76 76) u115 115)⟩,⟨(R u18 Z981 18),(R u34 Z1911 34),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4016⟩,⟨Z1189,Z2083,Z3496,Z4107⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),Z4137,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1218,(R u107 (R u75 Z2211 75) 107),Z3595⟩,⟨Z471,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3849⟩,⟨Z795,(R u98 Z1735 98),(R (R Z2910 u119 119) u128 128),Z3959⟩,⟨Z1051,(R (R Z1984 u47 47) u55 55),(R (R Z3199 u61 61) u64 64),Z4055⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4154 u115 115),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u91 Z1262 91),(R u125 Z2321 125),Z3639⟩,⟨Z631,Z1525,Z2665,Z3899⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1811 34),Z2966,(R Z3977 u79 79)⟩,⟨(R u82 Z1103 82),Z2025,Z3328,Z4072⟩⟩,⟨⟨Z317,(R u82 Z1322 82),Z2359,Z3738⟩,⟨Z711,Z1550,(R u125 Z2735 125),Z3917⟩,⟨(R u82 (R Z916 u66 66) 82),Z1874,(R u63 (R u59 Z3019 59) 63),Z4003⟩,⟨(R (R Z1155 u31 31) u55 55),Z2052,Z3458,(R Z4092 u115 115)⟩⟩,⟨⟨Z395,Z1411,(R (R Z2458 u47 47) u64 64),Z3801⟩,⟨Z779,(R (R Z1657 u95 95) u128 128),Z2795,(R Z3938 u76 76)⟩,⟨(R u82 Z998 82),(R u34 Z1922 34),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4021⟩,⟨Z1196,(R u107 Z2102 107),Z3506,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),(R Z4141 u115 115),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1225,Z2242,Z3613⟩,⟨Z581,(R Z1494 u95 95),(R u59 Z2596 59),Z3866⟩,⟨Z818,(R u98 Z1740 98),(R u59 Z2915 59),(R Z3963 u79 79)⟩,⟨Z1063,(R (R Z2005 u111 111) u119 119),(R u125 Z3210 125),(R Z4059 u115 115)⟩⟩,⟨⟨⟨Z276,Z4158,Z276,Z276⟩,Z1288,Z2331,Z3680⟩,⟨Z637,Z1532,Z2693,Z3904⟩,⟨(R u18 Z890 18),(R u98 Z1828 98),Z2978,Z3982⟩,⟨(R u82 Z1113 82),Z2029,Z3339,Z4076⟩⟩,⟨⟨Z330,(R u82 Z1329 82),Z2368,Z3758⟩,⟨Z719,Z1620,Z2756,(R Z3922 u76 76)⟩,⟨(R Z938 u27 27),Z1892,Z3071,Z4007⟩,⟨(R Z1176 u95 95),Z2056,Z3464,Z4097⟩⟩,⟨⟨Z403,(R u91 Z1424 91),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3809⟩,⟨Z783,(R u34 (R u1 Z1668 1) 34),Z2805,Z3943⟩,⟨(R u82 Z1009 82),(R u98 Z1937 98),(R u127 (R u125 Z3154 125) 127),Z4026⟩,⟨Z1200,(R u34 Z2125 34),Z3538,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4130,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1211,(R u98 Z2148 98),Z3553⟩,⟨(R u1 Z423 1),Z1438,(R Z2537 u115 115),Z3826⟩,⟨Z788,(R u98 (R u65 Z1695 65) 98),(R (R Z2884 u55 55) u64 64),Z3951⟩,⟨Z1027,(R u98 Z1949 98),(R u127 (R u125 Z3165 125) 127),Z4031⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4147,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1232,(R (R Z2299 u47 47) u61 61),Z3618⟩,⟨Z618,Z1504,(R u59 Z2614 59),Z3877⟩,⟨(R (R Z826 u76 76) u79 79),Z1765,(R u59 Z2928 59),(R Z3969 u79 79)⟩,⟨(R u18 Z1077 18),Z2011,Z3317,Z4064⟩⟩,⟨⟨⟨Z293,Z4163,Z293,Z293⟩,(R u18 Z1299 18),Z2339,Z3697⟩,⟨(R (R Z670 u73 73) u79 79),Z1541,Z2710,Z3910⟩,⟨(R u82 Z903 82),Z1852,Z3001,Z3991⟩,⟨(R u82 Z1121 82),Z2042,Z3395,Z4083⟩⟩,⟨⟨Z353,(R u91 Z1369 91),Z2375,Z3764⟩,⟨(R (R Z746 u11 11) u47 47),Z1643,Z2776,(R Z3930 u76 76)⟩,⟨(R u18 Z971 18),Z1905,(R u59 Z3080 59),Z4013⟩,⟨Z1182,Z2064,Z3491,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4134,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1215,(R u98 Z2161 98),Z3589⟩,⟨Z460,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3831⟩,⟨Z792,(R u98 Z1730 98),(R (R Z2906 u119 119) u128 128),Z3956⟩,⟨Z1044,(R (R Z1979 u47 47) u55 55),Z3196,Z4051⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4151,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1241,Z2307,Z3633⟩,⟨Z625,Z1513,Z2653,(R Z3895 u76 76)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1799,(R u125 Z2957 125),(R Z3974 u79 79)⟩,⟨(R u18 Z1088 18),Z2019,Z3323,Z4069⟩⟩,⟨⟨⟨Z310,Z4167,Z310,Z310⟩,(R u18 Z1306 18),Z2356,Z3729⟩,⟨Z695,Z1547,(R (R Z2724 u55 55) u61 61),Z3914⟩,⟨(R u82 Z910 82),Z1866,Z3013,Z3998⟩,⟨(R (R Z1151 u31 31) u55 55),Z2046,Z3434,Z4089⟩⟩,⟨⟨Z378,(R (R (R u91 Z1389 91) u95 95) u123 123),Z2380,Z3793⟩,⟨(R (R (R Z750 u11 11) u31 31) u47 47),(R (R Z1654 u95 95) u128 128),Z2782,(R Z3935 u76 76)⟩,⟨(R u18 Z983 18),(R u34 Z1916 34),(R (R Z3119 u123 123) u128 128),Z4018⟩,⟨Z1190,(R Z2088 u43 43),Z3498,(R Z4108 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),Z4138,(R (R (R Z191 u66 66) u67 67) u76 76),(R (R (R Z191 u66 66) u67 67) u76 76)⟩,Z1222,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3596⟩,⟨Z472,(R u125 Z1480 125),(R u98 (R u82 Z2583 82) 98),Z3854⟩,⟨Z796,(R u98 Z1736 98),(R Z2911 u128 128),Z3960⟩,⟨Z1052,Z1985,(R (R Z3200 u61 61) u64 64),Z4056⟩⟩,⟨⟨⟨Z244,(R Z4155 u115 115),Z244,Z244⟩,(R u91 Z1265 91),(R Z2324 u111 111),Z3641⟩,⟨Z632,Z1527,Z2671,Z3900⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1812 34),Z2971,(R Z3978 u79 79)⟩,⟨(R u82 Z1107 82),Z2026,Z3331,(R Z4073 u115 115)⟩⟩,⟨⟨Z318,(R u82 Z1323 82),Z2362,Z3739⟩,⟨Z712,Z1551,(R Z2749 u119 119),(R Z3918 u76 76)⟩,⟨Z917,Z1875,(R u63 (R u59 Z3023 59) 63),Z4004⟩,⟨Z1156,Z2053,Z3460,Z4093⟩⟩,⟨⟨Z399,Z1412,(R (R Z2459 u47 47) u64 64),Z3803⟩,⟨Z780,Z1659,Z2801,(R Z3939 u76 76)⟩,⟨(R u82 Z999 82),(R u34 Z1924 34),(R u127 (R u125 Z3151 125) 127),Z4022⟩,⟨Z1197,(R Z2115 u73 73),Z3517,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),(R Z4142 u115 115),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1226,(R Z2247 u43 43),Z3614⟩,⟨Z585,Z1500,(R u59 Z2602 59),Z3868⟩,⟨Z819,(R u98 Z1742 98),(R u59 Z2916 59),(R Z3965 u79 79)⟩,⟨Z1065,(R Z2006 u111 111),(R u125 Z3211 125),Z4060⟩⟩,⟨⟨⟨Z277,Z4159,Z277,Z277⟩,(R u18 Z1290 18),Z2332,Z3682⟩,⟨Z638,Z1534,(R Z2696 u115 115),Z3905⟩,⟨(R u18 Z894 18),(R u98 Z1829 98),Z2989,Z3985⟩,⟨(R u82 Z1114 82),Z2031,Z3341,Z4077⟩⟩,⟨⟨Z336,(R u82 Z1331 82),Z2369,Z3759⟩,⟨Z720,(R (R Z1628 u31 31) u64 64),Z2757,(R Z3924 u76 76)⟩,⟨(R Z941 u27 27),Z1893,(R u59 Z3073 59),Z4008⟩,⟨(R (R Z1177 u95 95) u119 119),Z2057,Z3465,Z4098⟩⟩,⟨⟨Z404,(R u91 Z1425 91),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3813⟩,⟨Z784,(R u34 (R u1 Z1669 1) 34),Z2859,Z3945⟩,⟨(R u82 Z1011 82),(R u98 Z1942 98),(R u127 (R u125 Z3161 125) 127),Z4027⟩,⟨Z1201,(R u34 Z2126 34),Z3540,Z4126⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
