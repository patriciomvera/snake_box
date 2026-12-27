import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2536600 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 1679437) (lf 3162371) (lf 128657491050586)) (node (lf 6509830173) (lf 6241820693) (lf 3227973) (lf 6509830173)) (node (lf 11812593834) (lf 6510338079) (lf 102264245534736) (lf 11812593834)) (node (lf 103916399648939) (lf 132507057873101) (lf 15704342563) (lf 103916399648939))) (node (node (lf 44532435656719) (lf 1695823) (lf 3375385) (lf 1966181)) (node (lf 125356406571176) (lf 53332287234073) (lf 3440993) (lf 125356406571176)) (node (lf 132503030800529) (lf 106993846205060452603936802) (lf 548888) (lf 132503030800529)) (node (lf 8389107757) (lf 134706483716307) (lf 133052584837166) (lf 8389107757))) (node (node (lf 50029859659795) (lf 53331750395921) (lf 3326245) (lf 136355683172466)) (node (lf 58827831877675) (lf 120960977617050) (lf 3244397) (lf 58827831877675)) (node (lf 7852171315) (lf 57731273482311) (lf 113260167282716) (lf 7852171315)) (node (lf 680003) (lf 139104664576213) (lf 113262180548666) (lf 680003))) (node (node (lf 1288081172622204954) (lf 1728595) (lf 3506487) (lf 1288081172622204954)) (node (lf 7315267629) (lf 123709890977949) (lf 3187075) (lf 7315267629)) (node (lf 66524279136281) (lf 1630362445917470794) (lf 827422) (lf 66524279136281)) (node (lf 14564335817) (lf 1711436585663037532) (lf 16643981379) (lf 14564335817)))) (node (node (node (lf 2885902347) (lf 6241787981) (lf 3260675) (lf 15033213024)) (node (lf 15033704592) (lf 16443416787) (lf 3244363) (lf 15033704592)) (node (lf 3288719405) (lf 1843297) (lf 123154966773776) (lf 3288719405)) (node (lf 103366643761306) (lf 9298240007368016167116) (lf 16912449571) (lf 103366643761306))) (node (node (lf 3422724115) (lf 12322848423588720623686) (lf 3244315) (lf 16644874360)) (node (lf 10847144912192706764834) (lf 15101272265) (lf 3162467) (lf 10847144912192706764834)) (node (lf 1466419) (lf 128658297356515) (lf 1875992) (lf 1466419)) (node (lf 139100906021045) (lf 134156727894194) (lf 548918) (lf 139100906021045))) (node (node (lf 85231410240267290920763402) (lf 132505178595533) (lf 3309867) (lf 85231410240267290920763402)) (node (lf 90068884478223274941366282) (lf 53332555817037) (lf 3482023) (lf 90068884478223274941366282)) (node (lf 7852236853) (lf 15571149026) (lf 16107405340) (lf 7852236853)) (node (lf 1745097) (lf 2039929) (lf 15369453626) (lf 1745097))) (node (node (lf 18144022470681) (lf 12470512450370236071954) (lf 3506491) (lf 18144022470681)) (node (lf 12684992653) (lf 139103053766813) (lf 3416479) (lf 12684992653)) (node (lf 8120639529) (lf 130307900334283) (lf 1966110) (lf 8120639529)) (node (lf 1663051) (lf 16980549869) (lf 13825253454) (lf 1663051)))) (node (node (node (lf 25840603766799) (lf 14027432139) (lf 3350935) (lf 16107962464)) (node (lf 811043) (lf 14564368533) (lf 3162451) (lf 811043)) (node (lf 3288670225) (lf 12986944728738600452128) (lf 16107307024) (lf 3288670225)) (node (lf 4094124077) (lf 16174948529) (lf 113261375242286) (lf 4094124077))) (node (node (lf 10182981059645553156114) (lf 13960339658) (lf 3440927) (lf 136354877866086)) (node (lf 3825606697) (lf 1794139) (lf 3457383) (lf 3825606697)) (node (lf 63225610002451) (lf 860261) (lf 16241279000) (lf 63225610002451)) (node (lf 1135011022027194524) (lf 68727597867123) (lf 827446) (lf 1135011022027194524))) (node (node (lf 1286173) (lf 114912858284177) (lf 3211569) (lf 1286173)) (node (lf 129205167038635) (lf 68725718605853) (lf 3277173) (lf 129205167038635)) (node (lf 1396146674501828646) (lf 1908841) (lf 286750) (lf 1396146674501828646)) (node (lf 1646665) (lf 1693419988130267192) (lf 136351925076026) (lf 1646665))) (node (node (lf 2214846489) (lf 133055538430163) (lf 3375425) (lf 2214846489)) (node (lf 26941189349391) (lf 139103053652125) (lf 3441023) (lf 26941189349391)) (node (lf 1531963) (lf 129758144512170) (lf 11677319203) (lf 1531963)) (node (lf 99740291233316286277107722) (lf 3129438) (lf 16107814990) (lf 99740291233316286277107722)))) (node (node (node (lf 43432789794827) (lf 15906513101) (lf 3547567) (lf 15435874405)) (node (lf 1876137) (lf 1777753) (lf 3490139) (lf 1876137)) (node (lf 97318524493969) (lf 15101206689) (lf 245784) (lf 97318524493969)) (node (lf 68723570860061) (lf 1666395641519816786) (lf 15369355310) (lf 68723570860061))) (node (node (lf 32437673631771) (lf 1712209) (lf 3195173) (lf 138554169589866)) (node (lf 15637815465) (lf 12765570287405265141786) (lf 3359083) (lf 15637815465)) (node (lf 12483723443) (lf 1908965) (lf 95667980976156) (lf 12483723443)) (node (lf 175925887369248) (lf 68727597867061) (lf 1966134) (lf 175925887369248))) (node (node (lf 121508719730843) (lf 123709085556881) (lf 3326259) (lf 121508719730843)) (node (lf 4094009387) (lf 105180088500219139439820828) (lf 3424633) (lf 4094009387)) (node (lf 3825655849) (lf 13282196222757233557544) (lf 548894) (lf 3825655849)) (node (lf 7047094345) (lf 68727329366109) (lf 15033172035) (lf 7047094345))) (node (node (lf 6509830175) (lf 6241853525) (lf 3522881) (lf 6509830175)) (node (lf 1360113478899384334) (lf 9298167940976811278492) (lf 9663873040) (lf 1360113478899384334)) (node (lf 1414163272303001642) (lf 68726792478797) (lf 14630469667) (lf 1414163272303001642)) (node (lf 129207314800843) (lf 2040049) (lf 123159932829786) (lf 129207314800843))))) (node (node (node (node (lf 1812062219) (lf 5436448843) (lf 3187075) (lf 16107913306)) (node (lf 2214797329) (lf 7852433429) (lf 3260741) (lf 2214797329)) (node (lf 1441967) (lf 6376087631) (lf 9664225296) (lf 1441967)) (node (lf 102816351084699) (lf 132507057873069) (lf 1966115) (lf 102816351084699))) (node (node (lf 114359947894924) (lf 44535523139655) (lf 3424537) (lf 1966309)) (node (lf 56628540153895) (lf 66526963769369) (lf 3490145) (lf 56628540153895)) (node (lf 1080961229026328720) (lf 106994141352965631956762658) (lf 13825064984) (lf 1080961229026328720)) (node (lf 8389107741) (lf 134706483585203) (lf 136351119769646) (lf 8389107741))) (node (node (lf 32437673615371) (lf 53331750363153) (lf 3211559) (lf 138554706460786)) (node (lf 58827831894059) (lf 120960977551514) (lf 3309933) (lf 58827831894059)) (node (lf 3825639445) (lf 1612345848116297798) (lf 119857237147676) (lf 3825639445)) (node (lf 811075) (lf 139104664576181) (lf 119859250413626) (lf 811075))) (node (node (lf 10551960966121102983182) (lf 63227623530515) (lf 3522871) (lf 10551960966121102983182)) (node (lf 7315365933) (lf 121510733455517) (lf 3219847) (lf 7315365933)) (node (lf 3825639449) (lf 1630362445917470762) (lf 1875998) (lf 3825639449)) (node (lf 15638077641) (lf 1711436585663037500) (lf 16912449603) (lf 15638077641)))) (node (node (node (lf 5033385995) (lf 7315529805) (lf 3285391) (lf 15369764960)) (node (lf 319523) (lf 14295916693) (lf 3359055) (lf 319523)) (node (lf 3288719401) (lf 53332555735073) (lf 9664503824) (lf 3288719401)) (node (lf 102816283967642) (lf 8855504637150434525356) (lf 11677384750) (lf 102816283967642))) (node (node (lf 3422773267) (lf 12322848423588720623630) (lf 3490077) (lf 16912449637)) (node (lf 1384489) (lf 16711950553) (lf 3309923) (lf 1384489)) (node (lf 63225610018867) (lf 133056343867619) (lf 15435874328) (lf 63225610018867)) (node (lf 103916399599773) (lf 134156727763122) (lf 13825065014) (lf 103916399599773))) (node (node (lf 85232590957988797898440714) (lf 114912858316945) (lf 3326251) (lf 85232590957988797898440714)) (node (lf 90068884532266470469812234) (lf 68725987057755) (lf 3359091) (lf 90068884532266470469812234)) (node (lf 12685058227) (lf 15571149026) (lf 133051376877596) (lf 12685058227)) (node (lf 1745101) (lf 66528306077753) (lf 126456320278586) (lf 1745101))) (node (node (lf 2214846493) (lf 14698586323) (lf 3522875) (lf 2214846493)) (node (lf 15906349229) (lf 123709890928797) (lf 3359103) (lf 15906349229)) (node (lf 8120639513) (lf 130307900137643) (lf 16241279006) (lf 8120639513)) (node (lf 58829979623499) (lf 16980549853) (lf 15369617486) (lf 58829979623499)))) (node (node (node (lf 43432789811215) (lf 14832738507) (lf 3449251) (lf 133055940280416)) (node (lf 10773348927599370633250) (lf 16443482325) (lf 3277139) (lf 10773348927599370633250)) (node (lf 11215841098488869093392) (lf 12986944728738332016672) (lf 136349106503696) (lf 11215841098488869093392)) (node (lf 4094124061) (lf 1085497268139327664) (lf 119858445107246) (lf 4094124061))) (node (node (lf 10330573028833030774804) (lf 13960339658) (lf 3490079) (lf 138553901154406)) (node (lf 3288670217) (lf 12765570287955625001034) (lf 3211625) (lf 3288670217)) (node (lf 92484965266054652776169490) (lf 893029) (lf 16643981336) (lf 92484965266054652776169490)) (node (lf 4094107697) (lf 66528306159701) (lf 1876022) (lf 4094107697))) (node (node (lf 51131384569877) (lf 132506252353743) (lf 3162419) (lf 51131384569877)) (node (lf 129205167055019) (lf 68725987057749) (lf 3309941) (lf 129205167055019)) (node (lf 170428060852274) (lf 66527500755017) (lf 11677319198) (lf 170428060852274)) (node (lf 5973286983) (lf 1693419988130136120) (lf 138550948364346) (lf 5973286983))) (node (node (lf 53328528793625) (lf 5973385299) (lf 3408193) (lf 53328528793625)) (node (lf 26941189316623) (lf 9298167940976811344076) (lf 3473791) (lf 26941189316623)) (node (lf 33539064487963) (lf 129758144315562) (lf 442403) (lf 33539064487963)) (node (lf 120410416455883) (lf 2072825) (lf 133054732320846) (lf 120410416455883)))) (node (node (node (lf 43433863536651) (lf 15906611405) (lf 3383707) (lf 15436914790)) (node (lf 1482925) (lf 66526963769429) (lf 3244381) (lf 1482925)) (node (lf 132503030849705) (lf 1013430876934635680) (lf 11677319192) (lf 132503030849705)) (node (lf 4094074909) (lf 1666395641519816754) (lf 126455514972206) (lf 4094074909))) (node (node (lf 50029859676187) (lf 53331750412365) (lf 3227941) (lf 16242311282)) (node (lf 127555698294953) (lf 121510733373595) (lf 3391851) (lf 127555698294953)) (node (lf 16241819827) (lf 1941733) (lf 10469425180) (lf 16241819827)) (node (lf 175925618933792) (lf 112434528969722038816768052) (lf 16643981366) (lf 175925618933792))) (node (node (lf 121508719763613) (lf 123709085524113) (lf 3359031) (lf 121508719763613)) (node (lf 7315234859) (lf 105181121517887267174711324) (lf 3449251) (lf 7315234859)) (node (lf 3825655833) (lf 136905372803303) (lf 13825064990) (lf 3825655833)) (node (lf 5436416009) (lf 68727329366077) (lf 15704342595) (lf 5436416009))) (node (node (lf 2214830105) (lf 7852466261) (lf 3547567) (lf 2214830105)) (node (lf 1360112928808026126) (lf 9298167940976408625308) (lf 85771570872336) (lf 1360112928808026126)) (node (lf 1414163272303001626) (lf 68726792478765) (lf 15033172003) (lf 1414163272303001626)) (node (lf 119860593524939) (lf 2040033) (lf 14630559834) (lf 119860593524939))))) (node (node (node (node (lf 2885804043) (lf 6241755211) (lf 3195139) (lf 136354072559706)) (node (lf 6509830169) (lf 14564368595) (lf 3293509) (lf 6509830169)) (node (lf 1433770) (lf 6376087583) (lf 113259361976336) (lf 1433770)) (node (lf 103366643826858) (lf 139104127639757) (lf 16241279011) (lf 103366643826858))) (node (node (lf 936845490254913676) (lf 44535523139599) (lf 3490073) (lf 16242221170)) (node (lf 56628540203047) (lf 15101272277) (lf 3514795) (lf 56628540203047)) (node (lf 1080961229026295952) (lf 106994141370980030466244642) (lf 14630469656) (lf 1080961229026295952)) (node (lf 95509714816837451367415836) (lf 133605898215603) (lf 138550143057966) (lf 95509714816837451367415836))) (node (node (lf 50029859659787) (lf 12396576851988690042896) (lf 3309863) (lf 138555109113976)) (node (lf 58827026554891) (lf 120410617757850) (lf 3342701) (lf 58827026554891)) (node (lf 7852204085) (lf 1612345848116297766) (lf 123155772080156) (lf 7852204085)) (node (lf 11953940565911115726914) (lf 9150688575524852891828) (lf 123157785346106) (lf 11953940565911115726914))) (node (node (lf 1288081172622204942) (lf 63228026183699) (lf 3359035) (lf 1288081172622204942)) (node (lf 15906218155) (lf 139103053766861) (lf 3375485) (lf 15906218155)) (node (lf 8120639541) (lf 13355929156955920744490) (lf 15435874334) (lf 8120639541)) (node (lf 15638143177) (lf 1711436585662906428) (lf 119860592590926) (lf 15638143177)))) (node (node (node (lf 112710479126669) (lf 5436448781) (lf 3293443) (lf 126458870415456)) (node (lf 352291) (lf 14832836821) (lf 3490127) (lf 352291)) (node (lf 3288719377) (lf 12986944728738600517712) (lf 126453501706256) (lf 3288719377)) (node (lf 1548349) (lf 9298240007367613317292) (lf 102266258800686) (lf 1548349))) (node (node (lf 5570256915) (lf 12322848423588720590862) (lf 3359007) (lf 16913309820)) (node (lf 3288670247) (lf 16711885001) (lf 3342691) (lf 3288670247)) (node (lf 63225475784723) (lf 133056612303075) (lf 15704342552) (lf 63225475784723)) (node (lf 139100906021037) (lf 133605831098546) (lf 14630469686) (lf 139100906021037))) (node (node (lf 120409073885339) (lf 123709085573321) (lf 3457327) (lf 120409073885339)) (node (lf 102816082665643) (lf 53332555816989) (lf 3391859) (lf 102816082665643)) (node (lf 16443154611) (lf 1900775) (lf 136349911810076) (lf 16443154611)) (node (lf 1876173) (lf 66528305946681) (lf 128655343566906) (lf 1876173))) (node (node (lf 53328528793629) (lf 16309199059) (lf 3277117) (lf 53328528793629)) (node (lf 1433647) (lf 123709890863261) (lf 3383707) (lf 1433647)) (node (lf 16644513972) (lf 129207851638955) (lf 16643981342) (lf 16644513972)) (node (lf 58829979639883) (lf 16980484317) (lf 126457662455886) (lf 58829979639883)))) (node (node (node (lf 43433863553039) (lf 15906480331) (lf 3482023) (lf 136354475212896)) (node (lf 1417385) (lf 1777875) (lf 3359067) (lf 1417385)) (node (lf 97318524526737) (lf 12986944727638820388896) (lf 138548129792016) (lf 97318524526737)) (node (lf 8389107771) (lf 1990771) (lf 123156980039726) (lf 8389107771))) (node (node (lf 10330573028833030774792) (lf 1704143) (lf 3522847) (lf 16108044394)) (node (lf 7046832169) (lf 12765570287955625000986) (lf 3309929) (lf 7046832169)) (node (lf 92487031319405306755432466) (lf 958565) (lf 16912449560) (lf 92487031319405306755432466)) (node (lf 175925887434800) (lf 66528306159669) (lf 15435874358) (lf 175925887434800))) (node (node (lf 85837127663781805736280084) (lf 123709085573265) (lf 3277107) (lf 85837127663781805736280084)) (node (lf 102266259734699) (lf 68725987057741) (lf 3252619) (lf 102266259734699)) (node (lf 170428060852262) (lf 66527500754985) (lf 442398) (lf 170428060852262)) (node (lf 7047028807) (lf 1693419987324829752) (lf 13825065027) (lf 7047028807))) (node (node (lf 2214846481) (lf 6241820755) (lf 3440961) (lf 2214846481)) (node (lf 1360113478899417126) (lf 8265136760400524181660) (lf 3506559) (lf 1360113478899417126)) (node (lf 33539064422427) (lf 129207784521898) (lf 12482723875) (lf 33539064422427)) (node (lf 129206509478091) (lf 2072817) (lf 136353267253326) (lf 129206509478091)))) (node (node (node (lf 43433863667727) (lf 14832738445) (lf 3178773) (lf 15704342629)) (node (lf 1876141) (lf 53332287332377) (lf 3318163) (lf 1876141)) (node (lf 132503030849681) (lf 1859683) (lf 442392) (lf 132503030849681)) (node (lf 8389107765) (lf 1666395641519685682) (lf 128654538260526) (lf 8389107765))) (node (node (lf 50031738724379) (lf 53331750412361) (lf 3260709) (lf 16644964472)) (node (lf 1400875) (lf 120410684874907) (lf 3457387) (lf 1400875)) (node (lf 1482805) (lf 2007269) (lf 102265050841116) (lf 1482805)) (node (lf 581699) (lf 112434676557187076642734132) (lf 16912449590) (lf 581699))) (node (node (lf 8117288054694580748428) (lf 132506252353681) (lf 3408183) (lf 8117288054694580748428)) (node (lf 4094042157) (lf 123709890978005) (lf 3506553) (lf 4094042157)) (node (lf 8120639543) (lf 132506789404873) (lf 14630469662) (lf 8120639543)) (node (lf 7047159881) (lf 68727329235005) (lf 1966147) (lf 7047159881))) (node (node (lf 53328528777241) (lf 5973385237) (lf 3178821) (lf 53328528777241)) (node (lf 11812593834) (lf 6510338139) (lf 9663922192) (lf 11812593834)) (node (lf 1414163272302936090) (lf 13429720636300764741676) (lf 1876003) (lf 1414163272302936090)) (node (lf 128656686547147) (lf 1974497) (lf 15369715802) (lf 128656686547147))))) (node (node (node (node (lf 5033287691) (lf 7315497035) (lf 3227907) (lf 138553095848026)) (node (lf 6509830161) (lf 14832804051) (lf 3342661) (lf 6509830161)) (node (lf 1450033) (lf 6375989279) (lf 119856431841296) (lf 1450033)) (node (lf 103366643826842) (lf 139104127639725) (lf 16643981347) (lf 103366643826842))) (node (node (lf 1812111379) (lf 43435743043599) (lf 3522841) (lf 16643981413)) (node (lf 10847144907794660253730) (lf 16711885013) (lf 3539297) (lf 10847144907794660253730)) (node (lf 1080961228892078224) (lf 133606435250403) (lf 15033171992) (lf 1080961228892078224)) (node (lf 103916399665309) (lf 134156727894226) (lf 12482723894) (lf 103916399665309))) (node (node (lf 50031738740763) (lf 123709085573325) (lf 3244331) (lf 50031738740763)) (node (lf 90067113590792198824411146) (lf 1810525) (lf 3285391) (lf 90067113590792198824411146)) (node (lf 4094074901) (lf 1612345298024710182) (lf 128653330300956) (lf 4094074901)) (node (lf 1679561) (lf 9298276040562678857908) (lf 12483076154) (lf 1679561))) (node (node (lf 1318945) (lf 12470404363979179180050) (lf 3391803) (lf 1318945)) (node (lf 15906250925) (lf 121510733389981) (lf 3391869) (lf 15906250925)) (node (lf 3825541145) (lf 1630361895557480490) (lf 15704342558) (lf 3825541145)) (node (lf 127557846040777) (lf 1711436585126035516) (lf 123159127523406) (lf 127557846040777)))) (node (node (node (lf 112161729937549) (lf 7315628109) (lf 3326211) (lf 128657893703776)) (node (lf 417827) (lf 16443449557) (lf 3260753) (lf 417827)) (node (lf 3288702993) (lf 12986944728738600517664) (lf 128652524994576) (lf 3288702993)) (node (lf 4094124085) (lf 16175145137) (lf 11677491246) (lf 4094124085))) (node (node (lf 5570453523) (lf 12322848423038629232654) (lf 3408159) (lf 16108011622)) (node (lf 7046766631) (lf 1117015867454554312) (lf 3424615) (lf 7046766631)) (node (lf 63225878470707) (lf 827491) (lf 1966104) (lf 63225878470707)) (node (lf 139100906021021) (lf 2007157) (lf 15033172022) (lf 139100906021021))) (node (node (lf 14631256219) (lf 132505178595529) (lf 3522863) (lf 14631256219)) (node (lf 129204361732267) (lf 68725718605909) (lf 3424627) (lf 129204361732267)) (node (lf 31339772796967) (lf 1892578) (lf 138548935098396) (lf 31339772796967)) (node (lf 125358554317000) (lf 1693419988130267224) (lf 16107651130) (lf 125358554317000))) (node (node (lf 18144022437905) (lf 16309248211) (lf 3350935) (lf 18144022437905)) (node (lf 26941189349415) (lf 139103322218653) (lf 3408255) (lf 26941189349415)) (node (lf 16644513960) (lf 129758144512202) (lf 16912449566) (lf 16644513960)) (node (lf 58829174300683) (lf 1139544861982818492) (lf 128656685744206) (lf 58829174300683)))) (node (node (node (lf 25840603750411) (lf 14832771277) (lf 3514795) (lf 138553498501216)) (node (lf 1482921) (lf 1769682) (lf 3391835) (lf 1482921)) (node (lf 132503030849709) (lf 15101305049) (lf 10469212184) (lf 132503030849709)) (node (lf 68723570860077) (lf 64329148424243) (lf 11677769774) (lf 68723570860077))) (node (node (lf 1269787) (lf 1695946) (lf 3178789) (lf 136355146301546)) (node (lf 7046897705) (lf 12765570287955624935450) (lf 3342697) (lf 7046897705)) (node (lf 133603213615283) (lf 1876195) (lf 10469228572) (lf 133603213615283)) (node (lf 175925887434784) (lf 68727329415221) (lf 15704342582) (lf 175925887434784))) (node (node (lf 85837127663781805736280076) (lf 132505178595473) (lf 3309875) (lf 85837127663781805736280076)) (node (lf 3288703019) (lf 68725987057693) (lf 3375481) (lf 3288703019)) (node (lf 3825655861) (lf 13282128667113555558440) (lf 12482723870) (lf 3825655861)) (node (lf 5973352521) (lf 2072701) (lf 14630469699) (lf 5973352521))) (node (node (lf 53328528793617) (lf 7852433491) (lf 3506497) (lf 53328528793617)) (node (lf 1360113478899417102) (lf 9298167940976811344028) (lf 3539327) (lf 1360113478899417102)) (node (lf 32439015923739) (lf 1941613) (lf 13825064995) (lf 32439015923739)) (node (lf 129207314784459) (lf 2072801) (lf 138552290541646) (lf 129207314784459)))) (node (node (node (lf 1187857) (lf 8707854109071898132620) (lf 3277077) (lf 15705350250)) (node (lf 1876149) (lf 66526963769417) (lf 3375457) (lf 1876149)) (node (lf 132503030833297) (lf 63229100089443) (lf 12482723864) (lf 132503030833297)) (node (lf 4094009373) (lf 1666395090623021106) (lf 16107552814) (lf 4094009373))) (node (node (lf 32437673615379) (lf 53331750412305) (lf 3309861) (lf 16913399932)) (node (lf 58827026571307) (lf 120960977617098) (lf 3178861) (lf 58827026571307)) (node (lf 4094074931) (lf 1892455) (lf 10469531676) (lf 4094074931)) (node (lf 614467) (lf 136905641320661) (lf 12482797626) (lf 614467))) (node (node (lf 8117414157133615939732) (lf 8855446076609772716176) (lf 3424567) (lf 8117414157133615939732)) (node (lf 3288702989) (lf 123709890977997) (lf 3539321) (lf 3288702989)) (node (lf 66524279136297) (lf 1925227) (lf 15033171998) (lf 66524279136297)) (node (lf 7047028745) (lf 68726792364093) (lf 16241279043) (lf 7047028745))) (node (node (lf 2214830097) (lf 7852499029) (lf 3195205) (lf 2214830097)) (node (lf 11812593834) (lf 6510338127) (lf 9664118800) (lf 11812593834)) (node (lf 1414162721943142426) (lf 13429788191944442740780) (lf 15435874339) (lf 1414162721943142426)) (node (lf 128657491853515) (lf 138555110064352) (lf 126458467762266) (lf 128657491853515))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73a323c26f052d 0x8d40fa864983c2 0x13b4216464b846e 0x184326c471085b) (w 0x194627684708c9f 0x18f430882a30a5d 0x195602380608ca7 0x11da23cc41908f1)) (q (w 0x195e21981bb082e 0x136232cc037030d 0x197623a865b89b6 0xfdc1fa83f30ca5) (w 0x198602385c48cbf 0xe8414b81e1055d 0xfdc1f9836f0462 0xd221d0c3c107d2))) (q (q (w 0xfdc30843e9864e 0x78c11a466387ea 0x199e1fa86108ccb 0x1282325c33d0c95) (w 0xc4c26cc4d909b6 0x57403c866987a6 0x180c2dc856905fa 0xc04189466b8c7a)) (q (w 0x8e4335466d80f2 0xfcc1d7864b03ce 0x7e4331865f07ea 0xf040fa81cf0cca) (w 0x127a1d0c3a1067a 0x13d41f8464b885a 0x10cc32fc41709eb 0xfc2332c0650cc7)))) (q (q (q (w 0x135c335c41b09d6 0x19b6325866c8cdf 0x19c624f84ed09d5 0x19d6189867387e2) (w 0x10fa232c4ed08c9 0x19de0498485093a 0x19bc1e94679838a 0x12c620a84b08cdf)) (q (w 0x19b4030467b868e 0x19f60fc82be8cdb 0x192233fc26f057d 0x18d2340c2350422) (w 0x73a1d0c3a107ea 0x10d2125c24b04a2 0x34c08242518832 0x1a0e05280f4886b))) (q (q (w 0x8da342c04700c5 0xc042ae46818d02 0xc142af468785fa 0x1422343c6870bf2) (w 0x114a344c07900ea 0x5740a8445389c2 0x1a3612481ce8d17 0x19232cc18d0cb1)) (q (w 0x1194238468f80e6 0x6540db81790d23 0x1354240469380f2 0xb6616c81c50936) (w 0x19234ac3f50c2d 0x128a34bc1b90c9a 0x1a6623b84a3894a 0x117a246c4a50919))))) (q (q (q (q (w 0x192c18844138826 0x139c274847288bf 0x125627684948c97 0x13a4233469b893e) (w 0x73a34fc42f0d3b 0xfc2350c2df049a 0x7cc16144f189e2 0x105422642e585ca)) (q (w 0x1a8e12381ce882b 0xf4a352c4ed08b5 0x1a9423846a78cba 0x55420b84608d53) (w 0x104c21846ab8866 0x113426484f28d5b 0x1abe07c844d87e2 0x139a227c419089d))) (q (q (w 0x105c21946b189d2 0x16bc0ae8614882f 0x4d420584548867 0x11f40e2440b887a) (w 0x1ad631680a08d67 0x104604984110881 0x50e0e281430ced 0x110619b833d0751)) (q (w 0x157c33bc6730621 0x1ae606983728d6f 0x122a35dc69d08b9 0x13a424b448b89da) (w 0x6540c9854e8d7b 0x6e432884ea8327 0x1afe0d1865187e2 0x159232bc65700c9)))) (q (q (q (w 0x159a360c60d0602 0xc7c30746c3863e 0x158c180860a8d8b 0xcdc19e83a68d8f) (w 0x185c16885f88d93 0x72c12f42d18a8a 0x13b425c425f8392 0x5bc04b816c8973)) (q (w 0x5be08681ba82db 0x132a267c4db099d 0x192c0db44cb89da 0x9ac0e7464b87ca) (w 0x1334274845c8d97 0xc5626c831488bb 0x8d2366c4d707a9 0x138420046cf8472))) (q (q (w 0x24c00084370da3 0x1b5605f80c50da7 0xf4a36bc35107a1 0xa8c1e946d98766) (w 0x1b761d8856c8db7 0x15ba266c4e90999 0x100400046dd8dba 0x116c0a944018806)) (q (w 0x100e26b81290836 0x14ca20dc3b10739 0x73a22dc15b02ba 0x4bc0bf4533849e) (w 0x106620c846a8dbf 0xc54235c1610db5 0xcdc19543158546 0x1b6e0fc82368657)))))) (q (q (q (q (q (w 0x1b8617f83010ab5 0x1b842f383070abd 0x1b8e34381f90dc3 0x149a372c0bd0209) (w 0x1552373c5190602 0x154a374c5af0602 0x159a375c5950602 0x12f2376c60f0602)) (q (w 0x4bc0bd44bd8992 0x12ee27484ba8993 0x1242377c24f0469 0x1bc623e849189c2) (w 0x1a82379c3b10bed 0xd441ea46a185ba 0x1bde08685108deb 0x12ba37cc26f0589))) (q (q (w 0xb7c0e744af89b6 0x1bf614681ce8df7 0x49a37fc2130581 0xaa40e741278136) (w 0xa1c0e742a9854a 0xb7616e86fa8e03 0x25609280950245 0x1a8a091c6bb02a5)) (q (w 0x94c1184125849a 0x1b7c09781228d47 0x4368847c8247 0xcdc194447d838a) (w 0x164417f85948653 0xbdc0e582f88d77 0xa4e14983a685ef 0x13fa17cc1f90461)))) (q (q (q (w 0x102c04946d18022 0x1b7e37f82c48817 0x18a37dc4e9085d 0x65403a817b0d3e) (w 0x1c0e1d8866e8dff 0x13ba382c673061d 0xfc415987078d7a 0x1c2e17e82cb0e13)) (q (w 0x192386c1fd057d 0x6da387c1530d5a 0xe8c1e247118346 0x1a9c0db43a3829a) (w 0xd9c0bb839e878b 0x125e37d84968d4f 0x1bee0f6803b056d 0xc3a389c2cb056d))) (q (q (w 0xdba38ac2b50d36 0x8f41894385870a 0x198e33186548e2f 0x1c1238cc4ef07e1) (w 0xb2c382471b85ae 0x139c27484ee8e3b 0x13be1f084e787e2 0x1262243c4870389)) (q (w 0x13cc1f8465f8cbe 0x16360ca858c89e7 0x1c7e25384790e21 0x13dc231c47b08c5) (w 0x1c12390c3f102a6 0xa3414b4723810a 0x120624081c48e4b 0x119e23384e90e31))))) (q (q (q (q (w 0x712274c047056d 0xc141f84485890a 0xeb40a683c68e4f 0x2bc1ac4729874e) (w 0x8ca057c343068e 0x1e42a9472b8492 0xa64397c7050e5b 0xb2c398c595052e)) (q (w 0x167c1fe859505fa 0x1cd61fa85a48e67 0x1cc2399c59f0e66 0x7dc15f82df058e) (w 0x16640e787330b26 0xafc16f82370d76 0x164c2cc81cf03ee 0x1bc40e247318e66))) (q (q (w 0x1cce15382968de3 0x1cc224cc4a50931 0xa9414b47338e66 0xc3a35dc6bb054b) (w 0x7ec1b7471f8e3e 0x119e233817a8e6f 0x1c7239cc2a50e61 0xa5c14c851b010a)) (q (w 0x6da39cc7390b2a 0xfd42cf465d8cba 0x1ce439ec5a50e77 0x1342c681b68e73) (w 0xb5c276853908e2 0x2141f8870509d6 0xa34160851b02d6 0xfd42d282970532)))) (q (q (q (w 0x165439985a30b3e 0x1cc439c8593054a 0xbf436d859289d7 0x13ac35d82a50b2a) (w 0x19c418842a58e62 0xad2275c2cb0e4e 0x18a276c3f10e0e 0xcf41e345398026)) (q (w 0xe2e19d838a878f 0xe221c6c33b0719 0xcf41d143898676 0x32604680c88747) (w 0x7c21abc33106ad 0x23406541f1837e 0xd6619883588197 0xeea1dec3350779))) (q (q (w 0x23c09a43bb866a 0x4ce0478132826b 0xdf21bfc33306fd 0x704133437d8666) (w 0x9a60e0826884cf 0x2a2063c08d018d 0x22c05340a98116 0xc8e0488322814f)) (q (w 0xc92190c0910641 0xc0434743258122 0x195618286548b1b 0x1b52338c2fd0e25) (w 0xbf438e468f811a 0x19b6180866c8d77 0x13aa36ac2fd0e29 0x103400044eb8602))))))) (q (q (q (q (q (q (w 0x103e2078000881b 0x2202c4050001 0x10240004407880e 0x102621b80928003) (w 0x24a21bc4390125 0x10f404944398876 0x24e21f80928877 0x71221ec47f0389)) (q (w 0x13dc1f841c58906 0x108e26d842287e3 0x10aa212c4a50849 0x11ec213442b894a) (w 0x10fe27084a8884f 0x10da202c4e30809 0x138c21e443789c6 0x101e26a8406887b))) (q (q (w 0x120221cc4d50871 0x131c247447b89aa 0x6263800088ff 0x71221dc4c70875) (w 0x127420641c5898e 0x120624e8484881b 0x1162225c46f0895 0x11bc207445988de)) (q (w 0xc8e0e18322881f 0xc92190c1c30641 0xcbc19143258386 0xc8619783208647) (w 0xcb2192c32f0649 0xa241d1432d866e 0xcbe1fe859e8513 0xe8e1a983550cf1)))) (q (q (q (w 0x115a237c66b08e1 0x118c0a94483881a 0xa4e1438292890b 0x1042247c1a10821) (w 0x11bc0dd449d816a 0x12a613083aa894b 0x131e27a841700c1 0x6da26ac2870e49)) (q (w 0x11bc0db44db88f2 0x138e1cb83e489c3 0xdbc1ba80e50719 0xdf424084c289ef) (w 0x12cc1ab40e381c6 0xaf411944c3886e 0x13de0fc84f68e0f 0x1c22389c6f104d1))) (q (q (w 0x2dc1ab470983da 0x1c7633783cf0e2b 0x6da262c4110989 0x1cb41894725810a) (w 0x1cc613082968e4f 0xdf2138c271052d 0xd741a4437d8982 0x1cce151851a86bb)) (q (w 0x124c13447398b46 0xd76193835c8e7f 0xdba3a0c7390e5d 0xb2c39e4743864e) (w 0x9b41d3473d8e82 0x1d023a2c28f0e83 0x8540fe43c18782 0x13c432d871c8e83))))) (q (q (q (q (w 0xf4a38ec43d0966 0x10f425983cf0e2a 0x11ec24d82da887b 0xe64017826685b7) (w 0xd7415242678736 0x7dc1b742a584de 0x8f4393435d8702 0x163c2cb83b10e3a)) (q (w 0x126e19f84f50946 0x71c0e582af052d 0x168413782a50e1a 0xc242d182210936) (w 0xb5439e8593058e 0x3840dc422185a6 0x59404981a107c6 0xa962b885970616))) (q (q (w 0x8b4114800703e1 0xa941338341063e 0x120435984890922 0xf3c1aa835308f6) (w 0x163c2cb87030762 0x196c26783f108f2 0x123438c86b109e2 0x7c616982d509ea)) (q (w 0x146a116c30b00c1 0x154c116831300e6 0xb1c13782c1006e 0x8840f8859a845b) (w 0x128c11685a10b46 0x164c1f8825109ea 0x167c39a859f0e7a 0xd820f8c5a30e66)))) (q (q (q (w 0x12da110c20f040a 0x7c4397422d8822 0x6dc34c830e83e3 0xc2e3788266854b) (w 0x7c62d1873303e1 0x1cda1a0c04d030d 0x122619387430426 0x62c0c4814b0275)) (q (w 0x12ce22f80608937 0xea228dc12902a5 0x6ea1e1c3c3026e 0x654328457188e2) (w 0x1c361e683e48d33 0x7c60f8832f0b29 0x73a38ac4e707c9 0x322173c2e705c6))) (q (q (w 0x7c238ec439088e 0xd820f8c59f07f2 0xa9c0e743d987b2 0x85c32442ad855a) (w 0x6540db4649851a 0x1cbe0ca81b88e4f 0x2bc11183d904cd 0x88e0fb8384815f)) (q (w 0xe6209dc13b0309 0x19f21c2c4f1099e 0x39406a4285850a 0x44c21b845081ab) (w 0x127c36783108227 0x7c42c8872d0cd6 0x8e433b43d98b2a 0xedc095839a886f)))))) (q (q (q (q (q (w 0xa161468284876f 0xb0a228c28907dd 0x1c1e0fc867d0e0e 0xc3a399c3b107c9) (w 0x28c1a2473589b2 0x7a4119473d86aa 0x120426983ba8e87 0x134e10986fc8777)) (q (w 0x9ee0a4827b0775 0xeee13683bf074d 0x9ee1f3827b07c1 0x14ca0fac1f50461) (w 0x93c11843bf8492 0x14ce109870087cf 0xd2237ec4550265 0x93c365435b86b6))) (q (q (w 0x1664383867d0492 0xf641658593058e 0x9260f885910b2a 0xf3c13381d90de1) (w 0xc4c1fc85a30762 0x1c6424f84d7099a 0xd3c2cd831f0cd6 0xb54169858f0b2e)) (q (w 0x16942ca83d90596 0xd6c39c45998b3a 0xec414f830a86b7 0x1c6426683f90b46) (w 0x16641ad859b063e 0xb54169858f0b2e 0x16942ca83d90596 0x76421e430b8b3a)))) (q (q (q (w 0xcb4185435b879e 0x16942d0859f0492 0x154c367866c8493 0x9bc14c82c1006e) (w 0x7c42c882c70c8e 0x169416585930492 0x1cb439d859507b2 0xec41e241f18b2a)) (q (w 0x7c619781f08493 0x50a185c03d0569 0x2c406f820d04fa 0x1c7a02ac05700aa) (w 0x5ac2dd405785ae 0x50e1fe85b881bf 0x16f2106c3f50b71 0xfe42dc427d87ee))) (q (q (w 0x83610685bc865f 0xa96151816b0549 0xf6601f8043081d 0x10f60b2819d036d) (w 0x6740db814507c9 0x4240858408828b 0xbb417581ce8aa7 0x42408580928b1f)) (q (w 0x6240a5818a8b23 0x16561d883988297 0x16ba2cbc04d0311 0xc9c3a2459987fa) (w 0x167610881fe8b37 0x167e187869b0565 0xdd41b8821503f5 0x168e2d980a08b43))))) (q (q (q (q (w 0x17402f80e9001d 0x30c08286ea80bf 0x58401b8123017a 0x7cc37382ad0ada) (w 0xc0436386870dc2 0x15a2061c6e30dda 0x1b3c18a40e987ea 0x15b42b786dd05ae)) (q (w 0x13429b80e900fa 0x1b9c15680c30aae 0x1b1c34386e103e6 0x121426f407d8602) (w 0xe9c09483af08d6 0xca403e856b075a 0x58415e86e3067e 0x7cc37382ad0ada))) (q (q (w 0xc0436386870dc2 0xf5420183aa80fb 0x1a041968351051e 0x1f42b2834f069a) (w 0xab42b686e702c2 0x1b1c37181f3057a 0xa6418086870dc2 0x30e11b86e080fb)) (q (w 0xb0414b807d0dd1 0x48e11a86e080fb 0x48c324807d0185 0x1b1c14b855f0d0e) (w 0x1b1c1df812280fb 0x1a1c03e826b0dc2 0x192414b407d8ad2 0x1a02091c67d05f2)))) (q (q (q (w 0x135c37a4315851a 0x4a40a986a5069a 0x5841a7832d0756 0xa3c15386e70c2a) (w 0xa5c37482990246 0x1b1c343807d0602 0x1b1c14b86810dc2 0xe44308428f8dc2)) (q (w 0x29437582350206 0x58414786c102aa 0x1b9c37482ad0c2a 0x1a1c37080c303e6) (w 0xa5c03e83010d8e 0x18441d886948723 0xc0435284d707a6 0x5841c8829900fa))) (q (q (w 0x1b9c37482ad0c2a 0x184c14b80c303e6 0x1b84343807d0602 0x1d1434041618d8e) (w 0x48c14b832902c2 0xa3c34386e10d8e 0x58607783628247 0x8c611883e70d19)) (q (w 0x7cc0e7824f0c21 0xc0437086c704d6 0x30c343812300fa 0x8d203ec6e1046a) (w 0xdec1f140c38b3a 0x93e0ca86948247 0xeb2147c26f0759 0x53613783a7029a)))))))) (q (q (q (q (q (q (q (w 0x9bc0a681390759 0xe460428524829b 0x3561ba80d506dd 0xe721f3c1f906e9) (w 0x113c07a439d899a 0x121609781508807 0xcdc19c83490c35 0x3ae075838c89bf)) (q (w 0xdd22cec2390e85 0x13f210ac371042a 0x141200ac015003a 0x5600a855b0022) (w 0xe9a2d2c01d0cc9 0xe42a4464984de 0xdc233ec5cf0ad2 0x3ac0c443838706))) (q (q (w 0x1122075c21506e2 0x402343c0c7081a 0x1cd41e9468d819a 0x1b06193834e8d2b) (w 0xdc209dc1ad0275 0xb342a74387870e 0xa8c28b42cd8596 0x12b419146c78a9a)) (q (w 0x1b7c0fe43238822 0xb5c30341fd858a 0x17ca166c2cd0a86 0xc7c2da45f38de6) (w 0x168606985a08d97 0xb42254c3af0951 0x46407e42cd859a 0x96412d81ce8233)))) (q (q (q (w 0x96e0d7859684b3 0xb46184807d0e45 0xb022cbc1ed056d 0xb2c2ae46cf809a) (w 0xfa60f283e88dc3 0x1b8e042815b0949 0x19ee18f867b09e5 0x5207ec0bd01f9)) (q (w 0x40a00ac25304ba 0x1a403040b98172 0x13f4043855e80d3 0xb7c15440878d12) (w 0x1a2600e85aa85bf 0x1bea274c30509d1 0xc1c29c46e78606 0x1a1618286848a73))) (q (q (w 0x1ca2374c30109e9 0x70438946eb8d92 0x1a1e04686868ddb 0x1c221d1c3310745) (w 0x21415246f18606 0x396072838a854b 0xd1215dc2bb03fd 0x8fc28a46f3863e)) (q (w 0xcec39b46f58bee 0xdc410a838c8df7 0x1c0631480a0871b 0x18b2383c1ed06cd) (w 0x28431486250762 0x1c2619b80a08c5b 0x16ea236c43b08d9 0x7cc15447138762))))) (q (q (q (q (w 0x1ca606981008e3f 0xdc2161c04d0585 0xb12073c38d01ce 0x139c399438d83d2) (w 0xad425483e489cf 0x13d4335849909ca 0x15ac36085668953 0x1cb609781528ad7)) (q (w 0x150a39ac3fd00f9 0x14da39bc0470072 0x28201ec03d008e 0x100c1f8461b8c36) (w 0x7960f286468807 0x191a0f0c1e10c8d 0xb0437c81e509a6 0xa6432344d384de))) (q (q (w 0xe1e06883868e73 0x1cee0ad8071036d 0x1a2a252c15d0949 0xb4c240474388c6) (w 0x1c960b587248e8f 0xe4a247c19d091d 0x1cd41bb83df086e 0x1600280ca886f)) (q (w 0x32e16a82d3090d 0x1607a800501f1 0x1d1a07ac29f0e2d 0xee4191471785aa) (w 0xb437643238762 0x1d1e25e83628773 0x10da3a4c2390465 0x19ac26b83db0dae)))) (q (q (q (w 0x10c20044378e6a 0xdf621c837c8daf 0x10e6180807909c1 0x1b5a3a5c23f0ced) (w 0x9dc1de46d7807e 0xd1c0ea835884ef 0xc9439e4345868a 0xd1e14f830c864b)) (q (w 0x9de1cd8277073d 0x24c19083b50735 0x5c20643bd8956 0x1316262837e8e9b) (w 0x1d3e20884b70689 0x4d23a8c15d0a75 0xb2c30244838906 0xf741e947538c8a))) (q (q (w 0x11c426b81b707bb 0x101c214804a8eab 0x1d5e20685908097 0x120e047802b0905) (w 0x5643acc1110375 0x69623681a48eb7 0x1992236c0190095 0xb2c38a475d8026)) (q (w 0x33408a81008e2b 0x45634485548203 0x37e22d80df0a39 0x1aba344c01d00c9) (w 0x48405046af814a 0x1b24312411f823e 0xdae1b587408243 0x189628a82cb0a0d)))))) (q (q (q (q (q (w 0x18fa364c6e10add 0x1642370c5490346 0x8fc27547418902 0x1d860b4848e8ebf) (w 0x119a37ac6f50ced 0x57427047638252 0x38a3b2c56d0aaa 0x38e1f083e50416)) (q (w 0x169a1f0c48f0195 0x10a40244767808e 0xd1a024c02d080e 0x1d442a64347847a) (w 0x16ac0ae85f48853 0x168c0ae87008ea3 0x15e42eb86788b47 0x177433c47698bf6))) (q (q (w 0x1bca3b5c5830c42 0x1a142b7476d814a 0x124413446858ba6 0x1dbe042852e84d3) (w 0x1dc603c80850a31 0x1dce29182a30be9 0x1dd631f82d70a91 0xc261848653061d)) (q (w 0x181a3a2c7450dd5 0x11c30346858d0a 0x19ac36647778ba6 0x3560fc80d48d9b) (w 0x134a15dc2130575 0xbfc07a44d38672 0xc8e048832281eb 0x13121bec33306f9)))) (q (q (q (w 0xc0425943338666 0x12ce18385a48603 0x165a17fc2ff068d 0xcd419143038606) (w 0xbf617e87148647 0x1bf202bc08100ad 0xc7c31c43358002 0x13163638544868f)) (q (w 0x6660cc803902f5 0x10e2066c0cd0141 0x1e429b4597831a 0xba416045a58102) (w 0x5be237816e8c73 0x23e0478091073d 0x6ea048c1690eb1 0x12042c886510ec2))) (q (q (w 0x10f438581eb090e 0x156a0f5c66b08e2 0x1b24237c5670606 0xc7c38346fd8aba) (w 0xa4e14982f28e2b 0x8d22b1c0790ac5 0x188c154475984ae 0xc1c2f8476180fa)) (q (w 0xc1430143078ad2 0x9ac09243058ad2 0x1f41fe83068ef3 0x4923bdc235060f) (w 0x1d8414b826b0c46 0xc1c3bd824704a6 0x1cd4182407d80fa 0x41c07f407d80fa))))) (q (q (q (q (w 0xc1e052868a860b 0x18ba39ac12b0d15 0x188a183c5b9060e 0x8641b7476187fa) (w 0x1d9603e87648433 0x13ee03a806b09f5 0x15742ad86f10acd 0x1f402382b48ef7)) (q (w 0x1dfe00985148efb 0x15b428c81950549 0x1d92152c07d0abe 0x1c428b4781832a) (w 0x1f43b184a88a2f 0x1f4327873a8953 0x1bee19b86fa8c9f 0xbca34cc07d0d31))) (q (q (w 0xc0a0e4c1c70392 0x1ac4386473b892e 0x1f438c87050872 0x29422680fa8e1b) (w 0xe442fc444d80fa 0xc9c10d82928ec7 0x117c29c42938912 0x13a222fc07d047e)) (q (w 0x11c25444e9844a 0xfe41638195054a 0x65438642a587fa 0x17e42ae83910c0a) (w 0xff416383f9054a 0x1af42748684854b 0xfc438c867704a2 0x1f42b7860702e2)))) (q (q (q (w 0xff430b82c700f2 0xa96152856f0bee 0x18d21e3c13d078d 0x1af415985f103da) (w 0x98403e82c70e32 0x57c05181548953 0x98437886348147 0x9843be856882bf)) (q (w 0x1c6435e8297058e 0xa94301807d054a 0xc2e32f830a854b 0xa92274c06b0a2d) (w 0x7241574517862e 0x197e28b82a5051a 0x1844342c7230a5d 0xa64163877d80fa))) (q (q (w 0xa9428b865f07f2 0x157a28bc3f5054b 0x16962d2854500d6 0x199a32fc11d0205) (w 0xf0417a466785de 0xf0624483270436 0x15223c1c3f70bf1 0xfd4301478587ea)) (q (w 0x198e03e86628f0f 0xa943c383f50ad2 0x1f418585448f0f 0xb1c14b826107ee) (w 0x1e0c1528667054a 0xfd43b7430b854a 0xc2e15287870616 0x1522168c2d10a45))))))) (q (q (q (q (q (q (w 0x184403e87050102 0xc5c28b8299058e 0x145c30846678616 0xa96152866705de) (w 0x199e03e82990d09 0x145c18582c7054a 0xc2e06f81ba854b 0x138228bc3fd05ed)) (q (w 0x14da270c07d01be 0x1ee274851900f6 0x1ec28b86e109c1 0x145e1fe860289d3) (w 0x13a2342c01d0899 0x33217bc2f707f6 0x1dcc16840cd826e 0x1f435b42d18bce))) (q (q (w 0xc0c001804889d3 0x122c24a822b0566 0x7b411f8311093e 0x104181404980fa) (w 0xa7c24c823b0dda 0x1ba433b86f10536 0x142224ac07d0d76 0x1f42f3855f0eba)) (q (w 0xa7c12086788d6f 0x6740d081110536 0x1c3425286bb0cee 0x17d42ad85ab0a0a) (w 0x1f42f485d50aee 0x154402484fc8cf3 0x1252024c5670ab2 0x1d7c28785130a16)))) (q (q (q (w 0x12635b86790092 0x3360c480cd030d 0x1441ca82c70091 0x12615282f707fa) (w 0xb1c02486f50c2d 0x1261fc807d07fa 0x1bf41dcc29b0771 0x12562b685610ef6)) (q (w 0x21a024c65f0091 0x1261fe80490cbe 0x17e4163874b0a0d 0xe4432f807d0bca) (w 0x1261fe80490bf2 0x142e03e873b00c5 0xb402281450ead 0x1bc428586b108e2))) (q (q (w 0x7425287190cd6 0x183c30a855f0b5e 0x18242ec857b0bce 0x104134450b80fa) (w 0x67426381eb0aa6 0x10e4252829b053e 0x156c3a885ab0e0a 0x17542bb85f50bde)) (q (w 0x7c428583950bd2 0x1af424a41eb80fa 0x8ec11e87050e32 0x1bb2134c07d09d2) (w 0x12cc13444958536 0x7c4285839503d6 0x1f4163804907fa 0x17dc259856e83d7))))) (q (q (q (q (w 0x1f402481f103d6 0x5143b441eb87f2 0xa7c11d86b108e2 0x19ac08581090536) (w 0x129438286770e32 0x164c03e86050b5a 0x181c1fe85f907f2 0x12416381eb0bca)) (q (w 0x120c14683c68093 0x1c8409482970756 0x984181855f008a 0x10cc38c86f10d7a) (w 0x17642f3860f0b5e 0x1f41fe8395058e 0x1d8c02482a50ee2 0x12602483fd07f2))) (q (q (w 0x2940f5c41302a9 0x1d021e3c15d04d3 0x1c8c150829d028a 0x175c29283910dc6) (w 0x11c403e85790bf6 0x1f438c866b0d62 0xc5c25482968723 0x15a218bc04907fe)) (q (w 0x180a254c07d0d12 0xc5e1fd8049062e 0xa5a274c2990ef9 0xc5c2f884e902be) (w 0x12430182c70092 0x10fc192848e8093 0x8ec14d86b3090e 0x1e421c86770e0a)))) (q (q (q (w 0x128c25782ff0aae 0x169c0ae84f509e2 0x15d41af8395058e 0x17442df85c70b82) (w 0xa4c2e585c50ba6 0xff403e82a50092 0x173a0afc2a50b9e 0xe942d0431787fa)) (q (w 0xc960698185052e 0x3ac0c583a5052d 0x1bec154832500b2 0x34c17b82ed07fa) (w 0x84c35c40eb8092 0x135417942ed8436 0x12407582ed064b 0x1640c240eb82be))) (q (q (w 0x4a407d80bd0316 0x15a418380a5003a 0x57c2f8862f0b72 0x1054278841303e2) (w 0x3ac1fe86c109e6 0x18f403e82f70092 0x94043405987fa 0x37c0da81b7020e)) (q (w 0xdc0c3818d00b6 0xa5c13083a5056a 0x11c438c86bd058e 0x1354157807d0cd6) (w 0x86c10e821306de 0xbdc26a82f3042e 0x12402c81c902be 0x173a02cc3fb004b)))))) (q (q (q (q (q (w 0x16e01282a507f2 0x3ae31780a50b71 0x18bc2dc86850ad1 0x1f405e81f10be2) (w 0x16c17683f906e6 0xbcc109821b004a 0x164024829309aa 0x164a02cc517004b)) (q (w 0xb1c10082ed0722 0x1642fc83250b86 0x16b415286070092 0x1261fb8025804a) (w 0x9402cc3f50b9d 0x5240d2405b854a 0x1f4355868882bf 0xeb4231851a8317))) (q (q (w 0xb1c378826107e2 0x1f426341a580fa 0x85e1fa80248393 0x15042ad803b0391) (w 0x1b9c2a4421b8bca 0x1f438c86bd0ad2 0x169410d86030c6a 0x85e02482c7042e)) (q (w 0x6ec23886a502a9 0xf0210dc15d014a 0x13f210ec02507ee 0x1daa03fc53700fe) (w 0xc3c17f819b0536 0x1f423a84a1036e 0x86c085810903d6 0x18bc308815d014a)))) (q (q (q (w 0x804163863d0a92 0x6ea10dc5b90be2 0x2043084293860a 0x7c41fa821b0a92) (w 0x12426a82f505da 0x16c10b8025043a 0x199c398404980fa 0x20630186350de2)) (q (w 0x6962fc81a50c1d 0x116c0d286730611 0x69603e8329058e 0x18bc2b480a50315) (w 0x62e31e85b902ba 0x85e30a80790ad9 0xb1c30880810be1 0xfd41f6848905de))) (q (q (w 0xb42040c049004a 0xbbc04083f5034a 0x6961638049004a 0x6942d686f10b6d) (w 0xca41d3826105a2 0xfac02482ef058e 0x17c20d2c081004a 0x7ec35c81f10316)) (q (w 0x16c1788081034a 0x941f683f50092 0x1dc4308405b80fa 0xbbc1fa805b0103) (w 0x13b2024c0250092 0xfcc024405b80fa 0x13ec03f4025804a 0x1fe2f985f48093))))) (q (q (q (q (w 0x1820c5c07d0d29 0x1f4032406180fa 0x69603e831280cb 0x18a10dc07d061d) (w 0x1f415b406380fa 0xa9603e82b2843b 0xc32157c07d0621 0x1f415c42b380fa)) (q (w 0x8ae03e822a856b 0x8ba114c07d0451 0x1f434b422f80fa 0xae603e8664856f) (w 0x1afa168c07d0cad 0x1f438742ed80fa 0xbc603e870485df 0x1c0a179c07d0dfd))) (q (q (w 0x1f439042f580fa 0xc1e03e866a85ef 0xfc2184c07d0cdd 0x1f4278430d80fa) (w 0xc4603e8718861f 0x13ca189c07d09e9 0x1f40f8432580fa 0xdce03e867483e3)) (q (w 0xe121c8c07d0cf5 0x1f4334438580fa 0xeb603e86e2874f 0x1a21e0c07d0ced) (w 0x1f4277406980fa 0xfb603e84e687d7 0x12921f8c07d08cd 0x1f4328443f80fa)))) (q (q (q (w 0x100e03e840288cf 0x15a244c07d0d5d 0x1f4366405780fa 0x129603e871a8943) (w 0x167a0b7c07d02dd 0x4c032407d80fa 0x139e1fc863a898f 0xa7614e82a1090d)) (q (w 0xa8611d82c9055d 0x11f2274c03900c5 0x11f2016c275005a 0x192140c281004e) (w 0x9c030447d84a2 0x94418640278066 0x13be358831089db 0x18da061c0c3046d))) (q (q (w 0x125c15a44f1863e 0x13ce09785ce892f 0x18a27ac3070ae1 0x45c34644fb8022) (w 0x143e267830e8a17 0xc4228bc0710c9d 0xec034439d873a 0x136e26d830c8a37)) (q (w 0x86a162c1f90589 0x12f419245418596 0x102e09f840a8ae3 0xd12261c0b50985) (w 0xb2c1e0414f829e 0x164e16b83c0868b 0x2cc06e81470da5 0xd40dd80270066))))))))) (q (q (q (q (q (q (q (q (w 0x2ce1d883ea804f 0xbb2013c027036d 0x15c41b3414780d6 0xfae0ae85d085db) (w 0x173a2b8c06b0a99 0xdf22cfc603008e 0x17be1f185a1841e 0x17ce39686a90e4d)) (q (w 0x6fc0e183610bb5 0x168607085a08c9f 0x8ba328c2e90585 0x45c0504657803a) (w 0x149c038855e822f 0x1b1430646658ee2 0x19a637081b88ccf 0x182a335c6c90abd))) (q (q (w 0x19ac1e045638ac6 0xdc606983708cdf 0x84611b82110469 0x3941c5809b0275) (w 0x3960f982368137 0xe0a09dc1af0681 0x1dc22f40d181a2 0xe0e046871c8683)) (q (w 0xe221c5c3310985 0x704016409b8136 0x6b40d48708805b 0x6b60ae85548353) (w 0x48a125c24b0469 0x1dfc2b74123832e 0x17e433185c4832f 0x8fc1e043898abe)))) (q (q (q (w 0x6b42b6445f80ee 0xfae1f585a68987 0x19ce2dc815d0c79 0x1c9a33ac4a30625) (w 0x19bc2af467782ba 0x15a400e85f08cdf 0x14f40d185d28cf3 0xe8c1c5467b8326)) (q (w 0x45e08d81168d0b 0x5fc0ca812f0c85 0x8f4065417d82fa 0xe0a0bfc21b034a) (w 0x5ec0bc800901ae 0x1560eb805482f7 0x14f216cc20f05b1 0x1cdc2e1803b007a))) (q (q (w 0xf60ad85248077 0x921c1c7670b59 0x82c1b045258df2 0xc7c2e542038406) (w 0x1b2c2db420b8b9a 0x190e0ed82808a7b 0x1a2612a82530ded 0x1a3628880750ad1)) (q (w 0xfa62cd83e9039d 0x15a22cdc01108f9 0xc3234ac5110022 0x193432a459b8b36) (w 0xfe42a4464d8e4e 0x49e04b81268d2f 0x136c17883cd05f9 0x40c1c7834a879b))))) (q (q (q (q (w 0x10a40a9853a8697 0xf7410d438f8d2e 0x118435284a309ae 0x16942a7854d071e) (w 0xfd421483fd0a8a 0x1a5c262438f8d2e 0x13163a2829687bb 0x1f41c7800b0905)) (q (w 0x64c0ce83dd0daa 0x15142d283950a7e 0x150c1fe82cd04c2 0x153c34b84c504de) (w 0x169416683cd07ea 0x153c262826f0a86 0x15341fe854507ea 0x152203ec5490d2e))) (q (q (w 0x16920c9c54507fa 0x151a1c7c54907fa 0x7a41b680bd06ca 0x63425c82bf030a) (w 0x135c16382cd07be 0x15341e9818b078a 0xff42a2807d063a 0x1a5c21483f50a9e)) (q (w 0x1f61d583af0a92 0x15142a182cd0da9 0x15241fa83fd04de 0xbc215fc261006e) (w 0x54c2d286a50eaa 0xff42a2854d0252 0x10a429d83f50a9e 0x1f21b2c5490d2e)))) (q (q (q (w 0x63433d8187057e 0x1f61b2854907ea 0xfd41fe826f0599 0x1f41e283af0756) (w 0x152434b84290a9a 0x11dc251821b06ca 0xff42a2807d036e 0x1b1c2a486970852)) (q (w 0x15241fe8545071e 0x1a5c363407d8d2e 0x1e142a741938326 0x1a5c21442bf85ea) (w 0x153403e854b057e 0x73a03ec1930d2e 0x122c11441938422 0x137c0c942bf893e))) (q (q (w 0xa9634d82a48327 0x1821b2c3fd0b89 0x39c394438f8dae 0x76434240e781a6) (w 0x12840a480dd04fe 0x82426d84f50612 0x161433a821b034a 0xa8c0b580850bbe)) (q (w 0x139c32040858a62 0x59c27a4085810a 0xff430941498216 0x722042c63b010a) (w 0xe2c1e841678082 0x136c215805482d7 0xb5c18984a50b26 0x9fe0ad84da80ab)))))) (q (q (q (q (q (w 0x6660cc869f09d1 0xf16247815d09b5 0x1c5c240829b05e1 0x43c12182410126) (w 0xc1c238843d0122 0x7d612381f48127 0x72426d817305ed 0x90e1e584da82e7)) (q (w 0xe7a037c06f098d 0x100423d812d04c6 0xdfc19984bf0982 0x75400380e1016a) (w 0x113c37980fb0806 0x133419284b1061a 0xc7c17682070622 0x91e1fe852e825b))) (q (q (w 0xaca131c6c10109 0xa3c04242b3857e 0xafe1f48646851f 0xdfe27f80130b55) (w 0xf3628980130be9 0xb720f0c1e10109 0x2120f2c02503ca 0x13b403142dd8752)) (q (w 0x63418284668753 0x46438043058312 0x15c403a81ab0a26 0x15b40c4814b060a) (w 0x16c27284e28233 0xea202dc30707e2 0x3841be41ab803a 0x13f403884f8860b)))) (q (q (q (w 0x20c03a85188753 0x55c0bd40758752 0x212041c0b1025e 0x4dc042417b84de) (w 0x9be1d58084826f 0xcb2193c3270109 0xe94042432d872a 0xe861d08084874b)) (q (w 0x212136c26d0109 0xe5419543a98df2 0xeae37580848657 0x212138c39504e1) (w 0x53404243bb8776 0xf763238084829b 0x18b21efc6490109 0x134c04243e9872a))) (q (q (w 0xf0e1e1808487e3 0x212012c0250109 0x33404244298cfe 0x1fe1ca807e819b) (w 0x126a04dc3950135 0x1104042442b872a 0x11ee29280848883 0x2120bec39502f9)) (q (w 0x131404243958e72 0xafe15f80848917 0x7f2042c1e50109 0x37c27a41e582f6) (w 0x129609782f68937 0x12e6192831f0e8d 0xc3225fc19507c5 0x134413b44c18e86))))) (q (q (q (q (w 0x1b60368554898b 0xa64269c0df05e9 0xa6417844df8b76 0x138c16b820c89c7) (w 0x1b629d806d0a76 0x1b42d784df04f9 0xb641f1406d865e 0x134a16bc3b10e66)) (q (w 0x16ea16cc2990792 0x9f613e82d90556 0x121c0c8849d09e9 0xecc1da82430796) (w 0x9be094826e8487 0xb6628e80710aa9 0x9da197c0df004d 0x104426884b7029e))) (q (q (w 0x53e0ab81590876 0xf4213bc10b0e9d 0x5421dac15d0cba 0x7242aa40a7814e) (w 0xb0401b82d90797 0xebc137449d82f6 0x194001832e84df 0x84c156851d00c2)) (q (w 0x11e42d485730b62 0x86c253842704a2 0xb642d982df0b5e 0x155424e82c70532) (w 0x45432f858a8427 0xdc1a0806309fe 0x16e42aa821308f6 0x86c25382510b56)))) (q (q (q (w 0xb642d982df0b5e 0x84e24e82c70532 0x84c24e85b30629 0x103c14e421387ba) (w 0xcbe0f9872a862b 0xcbc2d982ad09bd 0xb4c32d835a865f 0xbc418783730412)) (q (w 0xcfc1fc85bb0e26 0xa6416c85a90b62 0xd062dc827d0b5e 0xab2197c32f0b71) (w 0x90c0af435b8b66 0xc2405a80dd03b2 0x37c18587250942 0xb2423885bb0a3a))) (q (q (w 0xc1c1b9835b0d76 0x16c414c85ad05e2 0x14416c85a90ae6 0x57e13e85af00da) (w 0x1b6425081d905b5 0x16a42d884df01be 0xc3c32d806d00a2 0x16bc17883730412)) (q (w 0x16ec16c829904fa 0x57e1ad815f0562 0x14f2121c4df0419 0x57c18e835d0682) (w 0x9f42d786bb0b5a 0x16e416c8299041a 0xd0405785b485b7 0x12bc12183c90b6e))))))) (q (q (q (q (q (q (w 0xc4425d830f099e 0x124c38b84b505b6 0xcbc2d5823d038a 0x16c41b986bb0b5a) (w 0xb6414c82f105a6 0x804106827d0b5e 0x87a057c5a902be 0x3405781f70702)) (q (w 0xcbc2d5823f09fe 0x16b416382390b72 0xa6435d82f106e6 0x9f42d7806d05b2) (w 0x282036c20d02be 0x5740db40af8172 0x7de1aa83d082bf 0xf7a100c2e10d9d))) (q (q (w 0x1302106c337067a 0x7c41a4861b014a 0x27c04c8339066e 0x12e210fc5b3013a) (w 0x684083838b086e 0x6dc21e84f5017a 0xa7c1e885630526 0xc1c17a865b08e2)) (q (w 0x1d84305857d061e 0xdc430f8629041a 0x8341f4833b066e 0x26404f85a30d6a) (w 0x9a4187420d813a 0x8340f883490c36 0x16cc19c83370b46 0xfe404f809d0132)))) (q (q (q (w 0x90e1fc85a2841b 0x182c17a82a30a51 0x1ad41fc86290ec2 0x9a604f809d0132) (w 0x27404f80990485 0x7fc3a4424384d2 0x158c37885eb0782 0x18a410f83710c3e)) (q (w 0x484094826107f2 0x17f416582430882 0xcec0e68337041a 0x26435a87610c16) (w 0x14a2090c09f013a 0x65418384710e4a 0x4842e487610c16 0x27c04e80990d6a))) (q (q (w 0x188c1fa83f90c52 0x27615282ae8133 0x12204fc3f30c7d 0x125a024c06700ba) (w 0x171402ec655008e 0xa1c02f41218bf2 0x189415741cd8396 0x7a404e420d8a12)) (q (w 0x27611a82370472 0x87e04c826d0495 0x180a121c3a105b9 0x21c134c5cf0cc6) (w 0xe1c050427d8ad2 0xf0c04a816d0176 0xa9604c83f304fa 0x18fc16dc2cb0139))))) (q (q (q (q (w 0xb7604386110c06 0x5b405d81a90309 0x9f41b683a5012a 0x98416e83f3054a) (w 0x78c1df8237043e 0x8d41368211039e 0xdb408240958132 0x49c09c82428177)) (q (w 0xefc05d810306be 0x2ee04c826d046a 0x17ec2e1838f0d65 0xb2c16a85d70af2) (w 0xdcc13c84170eee 0x19bc1e083130392 0x87c04383890176 0x73c0e88239046e))) (q (q (w 0x10d411a826d0422 0xc0204ac099012a 0x17ca01dc1210076 0x15bc28c855702b6) (w 0x17c166803b0aaa 0x98421a804f0112 0xee1fa81e9010e 0x157c2ae86c90139)) (q (w 0x4408682d08177 0xf62d68507007a 0x44086815b05a1 0x14d42de85150243) (w 0x14240908526824f 0xf409382db0b5e 0xfd401d81f10176 0x8d411b823904be)))) (q (q (q (w 0xa2c0e58261010e 0xa5404a8271050e 0x162431583148077 0x13ac16485350bc6) (w 0x7240b3800306e6 0x8e4308809d0572 0x95c13080bb0c06 0xdca01ec03b046a)) (q (w 0xf41f986110ca6 0xec11a823904ae 0x19201dc6db0cca 0x1444308869500ee) (w 0xf6189841703e2 0xc0a0802b0669 0x7241c2839f0d4e 0xb642db853d0572))) (q (q (w 0xc3c26785730b52 0xd9a032c3110976 0xc4425d86350dca 0x40c08383ac80ef) (w 0x14aa04ec52d012b 0x199c04e831f012a 0x194196834f00ee 0xd3c0f48261007a)) (q (w 0x5ec01d832d046e 0xf41df8234807b 0x9ac125809904d6 0x10ac2ab403d8132) (w 0xe7c1b3812f017a 0xc4436184cf0976 0x15542b38565061e 0x7a415e834f007a)))))) (q (q (q (q (q (w 0x9840bd832d046e 0xee01d80c30076 0x30c01ec7790469 0xf2032c0990076) (w 0x19ec233403d8132 0x40c02481cd020e 0x33c00783f70632 0x9342998255020a)) (q (w 0x26421a81250516 0x8dc36d8435009e 0xc2a007c2350422 0x11c412a868900ea) (w 0x3c0f883fb060e 0x3e01d8065046a 0xee04c82ad052d 0xaa2024c099039d))) (q (q (w 0x264340404f8132 0x1de04c80a080cb 0xb9a04ac0990559 0x26412c409d8132) (w 0x2ee04c86a08143 0x1c7a067c0990461 0x26406641218132 0x47e04c811e819b)) (q (w 0x45a092c0990b1d 0x26404241178132 0x49e04c82be810b 0x2ba09cc09905bd) (w 0x190c01a40998132 0xa3a057c2090066 0x70c2ca416d8652 0x3c14b41a98382)))) (q (q (q (w 0x6fc07e82ec8397 0xfe42f040fd8386 0x8bc1148021087e 0x6fc0de8313091a) (w 0x3f4083811d0a06 0x123432b85588043 0x7c40df81bd0626 0x40a010c5d50042)) (q (w 0xf6c1e840fd822e 0xd340778351036a 0x1784345864f02ba 0x11c426b84630976) (w 0xc3418882ed07f2 0xd7c0e181bf060e 0xa640e540ef83e2 0x178c07e80ee836b))) (q (q (w 0x3be094813707ea 0x176204ac0950395 0x5741fe81850b2e 0x2f42ac83f90bc2) (w 0x3f60df81c305da 0x178c2eb870b0bb1 0x3bc07e418587fa 0x135c0da83d281df)) (q (w 0x5741d881a90996 0xfe41fa85e10bc6 0x14fa077c0ef0042 0x22401b803900be) (w 0xa4411c82570cda 0x1941088235051a 0x1c40e582990bb2 0x8407785bf0a42))))) (q (q (q (q (w 0x17c09086a280bf 0x1484038805d0bae 0x3bc2df81c1037e 0x862ac80210396) (w 0x49a02ec285019d 0x72a02fc32706ba 0x61202ec1f900ba 0x7040df805f07ea)) (q (w 0xe12010c0210bb6 0x17842f180898762 0x70c01083f907ea 0x70c04440218382) (w 0xf742eb40898382 0x7040df82990e16 0xfd42f183fd0bb2 0x47c11f8502819f))) (q (q (w 0x17540a583930566 0x7841d5836d06d2 0xb8c1f883a9058a 0x1b3c02682c7013a) (w 0x2760bd81bf037a 0x16fc0ca84390ab1 0x6fc38585d7013a 0x178c02b853f0382)) (q (w 0xff42ec83f9019e 0x5ec245409d87ea 0x274194870b0bae 0x17641fc81c1037e) (w 0x2241fa85e307fa 0xfd42f085e302ba 0x862ee802107f2 0x13a044c50f073d)))) (q (q (q (w 0x46c081409d83ea 0x8601085a8819f 0x3be00c804500c5 0x2e404c81a70199) (w 0x3600680228133 0x13dc0fc821905f1 0x9ac26a82c08047 0x286050831a8173)) (q (w 0x173a07ec1f90751 0x18fc2dc863d0cee 0x3ac33981548237 0x47e18784130b72) (w 0x3ac0a5c1eb061d 0x6a60798154830b 0xc3c21f84130572 0x6d6339863d0b72))) (q (q (w 0xd4c1a181d3079d 0x54c3568060837b 0x14bc03884a8837f 0x1820e0c5f10ad2) (w 0x40404c803700e2 0x15241a681c103e2 0x14bc037851b0a22 0x30c27685f10ad2)) (q (w 0xd5a037c2630c06 0xc7c31a4099896e 0x706010868e8203 0x20e1c021080d) (w 0x8420640018042 0x73e010840e839b 0x12020e2c0210389 0x8435941d18042)))))))) (q (q (q (q (q (q (q (w 0x786010848683a7 0x10120f1c0210801 0x8413d41eb8042 0x82601083d883eb) (w 0xe8a10cc0210d0d 0x8438b421f8042 0x32e01080ca8453 0x1b5a117c0210e99)) (q (w 0x8402542318042 0x38e01080e28097 0x11b2121c0210905 0x8414e424b8042) (w 0x9560108280849b 0x5fa013c021004d 0x8419a417f8042 0x156010805484b3))) (q (q (w 0x4b212fc021071d 0x84049412d8042 0x9ee01083e08127 0x2ba13ec02105ad) (w 0x1aec04f40218042 0xdec0588112813f 0x27e3b7809e815f 0x6162dc818503e1)) (q (w 0x9c2c6800300c1 0x129c23c8251084e 0x16e4297821b08b6 0xb0436f82c70076) (w 0xa640bd85830c42 0x86a013c07907ba 0x108c24f803300a6 0x145c0348431085a)))) (q (q (q (w 0x1524297807902b6 0x18440138037009a 0x15a42dc83dd0532 0xee09c83dc804f) (w 0x5ec01380538582 0x1e601b81c880d3 0x8042a4806b00d2 0x9e2b4817b004e)) (q (w 0x30a034c22500c5 0x14bc0ad8185086a 0x1ae2dc802700de 0x1be184826f05ed) (w 0x1a3209cc299052a 0x9403380810142 0x136a012c02700d6 0x9b401280610cb2))) (q (q (w 0x105c012c129052e 0x19cc09c831305ee 0x1ae2b485b90c7a 0x105c2b4802505ed) (w 0x56c29740258626 0x1842012c5b9004a 0x9414c82ab013e 0x96013860300d6)) (q (w 0x9e0dc817501ed 0x157c29b85930add 0x2060bd82c080d7 0x1b6409881e303a5) (w 0x36c10c409f82a6 0x2860f6870706c2 0x36e37984b10649 0x13d40d081690811))))) (q (q (q (q (w 0xc1c238843d08ce 0x76c164825481ef 0xd4019821b034a 0xc23084250946) (w 0x1cc1778153037e 0x69402280208007 0x105c25180610436 0x1b52010c073084a)) (q (w 0x4d402282c9072e 0x107c22981e3038a 0xa41418031083a 0x1cc01a803303be) (w 0x27c12140298282 0x69402282c903b2 0x10b425380610436 0x5040148421084e))) (q (q (w 0x1374230846b07aa 0xa8c03980030042 0x860f184088007 0x119a014c12d0971) (w 0xc32018c1a300aa 0x13cc2dc403388c6 0x1324348815e806b 0x8ac10283c080ab)) (q (w 0x186189848d0476 0x2ca039c04103c5 0x2b4089409f8596 0x10fc345818f0322) (w 0xb8403d412d82be 0x3402741358cca 0xc6c03d800d80ea 0x13e3328067026a)))) (q (q (q (w 0x79c11a82710109 0x199418d82eb024a 0x3403d804f00ce 0x3603d80670cca) (w 0x91c12e80710ad1 0x36332800d00ea 0x782027c3b1097d 0x4740f840678822)) (q (w 0x1d615e81fe80e3 0x26004800b05d9 0x7c2005c19504fd 0x10d40f8407b8526) (w 0x47633085f8810b 0x1c9c041c1b30105 0x1a7418384710d32 0x22c07d41258622))) (q (q (w 0xbcc289408b811a 0x15ba09ac5d10ada 0x10f42a941398f02 0x56e097812c8283) (w 0x3d40b5c1a102d5 0x57c1d8843d09ea 0x1ddc2ba83eb0ba2 0x128c08e80470706)) (q (w 0x135c18684790626 0xcfc1fa81c9060e 0x4bc263812c82eb 0x17ec2e186050b5a) (w 0xc4c20b81750af2 0x3b4186846308f2 0x7423e412d801a 0x34186812d03e2)))))) (q (q (q (q (q (w 0x63c1da80a8825b 0x154c22183570766 0x78c0f584b703c2 0xef2054c10b039e) (w 0x3ee07d8177039a 0x5d609683270695 0x173417f84950de1 0xb2c2a085c70ba2)) (q (w 0x11c02087770542 0x4b40ba81c9023a 0x4761fa83130946 0x3408e84b303e1) (w 0x11e40af85ac823b 0xfd4303830d032a 0x1d8c096c5c30c0a 0x439f411d823a))) (q (q (w 0x4761fe811c8003 0x17da02ac19500a9 0x17042fa85ab0cee 0xfac17a85d282eb) (w 0x1d4426d41778ba2 0x4742e085f7032a 0xc28f411d87ea 0x15d42e3829900ae)) (q (w 0x174c2d383eb06ca 0x193430b40038ba2 0x8d411c80df0cda 0xff402381cb0532) (w 0x4741fa81cb0006 0x72a001c00d025a 0xc1344057813a 0x2a407d4003801a)))) (q (q (q (w 0x113c0458043007e 0x6ac084810b061a 0xaba030c0f500c2 0x5fa04ec23b05aa) (w 0x58c20880a9849a 0x18ac03040fb813a 0x186183849f0bee 0xfb41f182d506f9)) (q (w 0x1840ca83b1087a 0x22c013810b0212 0x1394186844f08f2 0x50434c4061860e) (w 0x17a42bb85f70462 0x17bc1f6411d803a 0x6541d8812d887a 0x18408581090c2e))) (q (q (w 0x11e408e808b004e 0xc1c272830d089e 0x1861908266804f 0x10b435884710259) (w 0x13641e8408b885e 0x67413d838b055e 0x12d208ec3a7053e 0xed432583570452)) (q (w 0xb440878111023a 0x174c1d883a7053e 0x17442ba85c7067e 0x8fc00983eb0b4e) (w 0x14041fa85c50b82 0x19140ca82b6823b 0x10fc2de412d879a 0x12ac03041418d32))))) (q (q (q (q (w 0x58e0e281d10926 0x97a096c1410259 0x55c2348409082e 0x20e088810f0106) (w 0x1a4c06481cd0891 0x4d4021803f0106 0xf34322812f021e 0x189c2c385bb0a26)) (q (w 0xc3412884c68107 0xef422e80a68193 0x57417740a7888a 0x131a09ac5bd025e) (w 0x13fc08781110116 0x4740ca835f0ae6 0x8a4053408b8762 0x2d40ee808d01ae))) (q (q (w 0x1a4c124864b0662 0x22c097815d076a 0xcfc09a81950762 0x4741fa812d0106) (w 0x5742f9408b86be 0x20c045837f032e 0xd7c08e83f5025a 0x16ac09285f68107)) (q (w 0x4741af80830bd2 0x1ac413e408387ea 0x22e239827903ba 0x664124864b076a) (w 0x6541d8812f0cee 0x185c2d784330026 0x182430a85e70a12 0x4462cd85128027)))) (q (q (q (w 0x6ac18884cd004d 0x9c2cd8504804f 0xfd400980830222 0xc158833f023a) (w 0x1244030401386be 0x58a030c1d30956 0xf4c04e80f50536 0x11dc265865b0946)) (q (w 0xcfc0dd847108ea 0x17042e380030562 0x20e2e883b10b8a 0x135c14f819d02d5) (w 0x15d4183817709b6 0x17442e983b107d6 0x17141fa85d30106 0x20e1af833f07d6))) (q (q (w 0x1914313835f0249 0x4462fa84b30b76 0x3d4169822900c1 0x1ac42518733013a) (w 0x11c423984770996 0xf8a030c3b10b62 0x2c408980e109de 0x18421e872f0e4e)) (q (w 0x15cc2de81950762 0xd7c158833f0b62 0x11c4352872c80c3 0x121208ec15d0376) (w 0x63c08980ad0066 0x16240ae801f0322 0x73405340338c56 0x1a2c0bc80ad01ae))))))) (q (q (q (q (q (q (w 0x57c23886a508ca 0xcfc021803f0066 0x16240ae812f06be 0x4bc08e81bf0c56) (w 0x73c065403382ba 0xfc046829f0662 0x9241da864b0086 0x6541d880550d26)) (q (w 0x184097815d0066 0xfd4088835f004e 0xc009801f0106 0xb540164013867e) (w 0x192c021841b053e 0x65402a84cb0492 0x1fc2fb8471025e 0x15dc0ba85ab0ea2))) (q (q (w 0xfd408880130bd2 0xe404540138106 0x19dc12483b50c96 0x10cc0ca83b100aa) (w 0x182430a86170b5e 0xac404183f50026 0x7e2e780138006 0x82425683210111)) (q (w 0xdc33e863904c2 0x19cc0df858306be 0xcfc00180350b72 0xffa00fc01f0026) (w 0xa009c01f0026 0x49a00fc01300be 0xffc00183270446 0xc36d801f0026)))) (q (q (q (w 0x173c00fc3fd0027 0xce0ae84a4804f 0x18f401380130286 0x4e0068263003e) (w 0x16f42c4862b02b5 0x78414d817e803f 0xd3a013c09d01ea 0xfe0098035865a)) (q (w 0xc0e4803703c9 0x4e0098217007e 0x72416380370101 0x10e0e5829905e2) (w 0x85c30a80130006 0x2b40aa4013807e 0x67406e84130226 0x10fc21c830f0192))) (q (q (w 0x15d42e383f50ba6 0x4c1f585a70b82 0x5740b9405581da 0xc02a805f8426) (w 0x170202ac013007e 0x1540f8805f0966 0x156009803f0006 0x1714219824f09b5)) (q (w 0xc02f85cf00aa 0x1560068013007e 0x5ec14c815d00dd 0x15402fc1cb0426) (w 0xe001803f0026 0xfdc001401387fa 0x4c18384710236 0xec09084288007))))) (q (q (q (q (w 0x3400140138396 0x16e433981728007 0xf1201dc05907ea 0x9c2d383eb03ee) (w 0x174c2e585c10762 0x127c2e385750ba2 0xc01d830709ae 0x15618283e2807f)) (q (w 0x19142dd84b30249 0x8c429c40618c4e 0x2b405281130812 0x57c345818f0322) (w 0x16f43158589025e 0x5a4182406f8c66 0x1c9c21e83e30ae6 0xec433b809d032a))) (q (q (w 0x5d4030814100de 0x139424f8471007e 0x104c1898417060e 0xc1af803b061e) (w 0xf8c0b485a0807f 0x1c9c34c843d07ca 0x185430b83b1032a 0xfc030c5c50af6)) (q (w 0xec183847109ca 0x11c02d403f86be 0x11e32286050ea6 0x35407681250b75) (w 0x17443228195008e 0x38a023c35f0c4e 0xd1435d829b053e 0x16e18384e50596)))) (q (q (q (w 0xf44059835504f5 0xfac1bb829f02be 0x7e41b781770b4e 0x172c1d8805b0b86) (w 0xcac2e385750ba6 0xc1c26b847106be 0x1fe331860680df 0xb54070857906f9)) (q (w 0x1c341f182fd02d2 0x65434c8727087a 0x1394238807f0762 0x8c4204407f860e) (w 0x5f4048810f031e 0x16242de801f02be 0xddc05e804f0c56 0x3b41b783750282))) (q (q (w 0x1bc03f80d503f2 0x11c41af832b008e 0xc3c209830709ca 0x184001830d0832) (w 0xec183847109ca 0x91200fc03f06be 0x2cc1e083790126 0x11fc114802701ee)) (q (w 0x115422b845908a6 0x87c10183c0807f 0xf440d0827b0536 0x5740af873d02ee) (w 0xe6c017803f0266 0x133c25d843d037a 0x11e425184d7095e 0xe14183830f0622)))))) (q (q (q (q (q (w 0x82c18683b10626 0x17442e685d30b96 0x16f201fc5c70aea 0x7c01f86450066) (w 0xd8a019c0030076 0x1022023c0c106f6 0x11c2dd815704be 0x136c20b84bb0162)) (q (w 0xc4c18f83110d32 0x189c2c386310c6e 0x7c01f8033032a 0x152023c0030076) (w 0x139416a816502d2 0xc1c34c870d09b6 0x19a027c581032a 0x16d42d88573037a))) (q (q (w 0x5940b481230a7a 0x12bc16a82d302ba 0x136c02784d709ca 0x654183830f0e1a) (w 0xfc01980470762 0xce001803b003e 0x2c4110827500cd 0xfb421e81bd0246)) (q (w 0x139425784bb09b6 0x1a641c2847109ae 0xc1c1878311032a 0x185430686170762) (w 0x183c2e2857b0c12 0xec00f80330cce 0xce1fe801f8006 0xcc31f83f7003d)))) (q (q (q (w 0x2c42c1837c803f 0xfb410784db02ca 0xc1c27283e301c2 0x1a6431e83b1032a) (w 0x6f413a876a8077 0xec317831f070a 0x5941f1820f01c2 0x135c27284af0162)) (q (w 0xc3c34c84db07da 0x173c0ca83b1060e 0x7c00180330c7a 0x1ddc1fa859e803f) (w 0xee02c85d28067 0x204163839505e1 0xb84040403f806e 0xfd42a7803f0c2e))) (q (q (w 0xcc01b803b0072 0x18e42a4403f803e 0xdc01d803902f6 0x18fc01f801f0066) (w 0x2019c1c9007e 0xc0c0b382b5059e 0x18c24c801903da 0x54a000c313082e)) (q (w 0x6602080a30816 0xfac0af81a10392 0x17442e585c30b4e 0xc3c20985c70aea) (w 0xcc001830708e2 0x37c3934039803e 0xcc18384710072 0x78c2c880f68073))))) (q (q (q (w 0x11c421e8017045e 0xac125403b860e 0x144015c2f70572 0x169c2ba83d705f6) (w 0x3f405c83170b82 0x53404086df0652 0xac4019800302f6 0xdc1f5801f0072)) (q (w 0x65427040038392 0xe00680330006 0xac0e4401f87f2 0x2e005852e8057) (w 0xcfc0e582a70325 0xe616383c08067 0xbb201fc3b100b5 0x133c1cf8261071a))) (q (q (w 0x34c0f84047861e 0x15607f81f0809f 0x7c202cc10303e1 0x3340f8405b820a) (w 0x19e08b81f080c3 0x7c2037c0e703e1 0x142c0f8407f8232 0x20e06781f08103)) (q (w 0x15a2044c65f03e1 0x136a045c3f50006 0x22c2b78195001a 0xfcc00185570986) (w 0x8b8c7e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2535583483127539207611893380538394),(1,16644522015),(2,747805852612901954708832616486),(4,58830448975883),(5,1080932634005528608),(6,33),(7,1728719),(9,123709756661874),(10,1085491219280551951),(12,231980593754575915399220515361355706439375796165664795),(15,16174759967),(16,30225064149929771279728650),(17,9298240006267967594703),(18,16107659378),(19,1010265462141227400649450840096),(20,20605366676720917908702815054700265506),(21,1825612476386348095703738531176476),(22,247616118444883924500303011850),(24,37782621648639761320222746),(25,136904701501640),(26,15705366643),(28,121502545084448),(29,2535600812170845502468571661484047),(30,123709756694735),(31,309521584070616984753105756192),(33,8080606212086321905695),(35,66194370739048437453832234),(36,14228750536),(37,27202970916779489044348938),(39,129205167022126),(41,1013430326775726194),(42,11812552750),(43,15772426447),(44,1441838),(45,1392686),(46,132506923524303),(47,120410415767666),(48,6936818037214422122542),(49,1288047087694594062),(50,14564360399),(51,132503232192558),(52,86441184830811531334901786),(53,9298167905233420943390),(54,14563565622),(55,9298240006267967332398),(56,132503030603822),(57,14351976735605900140554),(58,1053958324973297819),(59,12081004712),(60,10402136095),(61,1441245343005392928),(62,1277980),(63,9150427327159079993390),(64,132503701921838),(65,16174620718),(66,15772114990),(67,15033565217),(68,16174424110),(69,16107651196),(71,203417369329699),(72,1441218403963764753),(73,2535600812172690388554471153336337),(74,16711803084),(76,1837526379173314600),(77,8855504637148823773299),(78,12987070831176561827872),(79,4612231017211466883163),(80,7342497225312352008643822783447050),(84,8276094665860160089348510792810521),(87,20771398481735502201922978649685114896),(93,1013431426891784399),(97,15705260239),(99,10994520702001000833034),(100,43432857034769),(101,15053106169082507141192),(104,1085496717980688557),(109,517972787999858726),(111,2031673),(114,14698537165),(116,2072606),(117,131956830756903),(119,10551947481160811274251),(122,12987052816778052313120),(125,479138343840596640478122039811007288967193),(128,1080992561147732067),(137,247603725700719154157431570448),(138,113253321924623),(143,136355549855791),(155,102816485367922),(156,1135043449498894366),(157,1139531114798792861),(161,1843254),(162,14020966716625668972576),(163,68722698215453),(164,25841274978329),(165,3758546982),(167,4126125166683064173639764228620411048397471778),(175,1441218405239021600),(176,109411771653782901061181479),(179,50029926801427),(182,1053968771340189810),(183,30789479956497),(189,14698569842),(197,36574286124867380446691360),(212,11437233557518913232911),(213,355810211233259546),(214,8120639518),(218,1117024652137594911),(222,113652235457531251960594505),(224,32342455257719094366240786),(225,218255339962378),(228,2147737626),(229,1769679),(230,222653386473482),(231,224852409729034),(233,1747451636638908488),(240,1837523629186318408),(250,63140865398124028221031242144504447048),(254,1053962723422486682),(262,871585958248666644077842006032),(264,1695949),(266,129207784546474),(268,2140029502325308669962),(270,1558296054712582170),(278,13318999609771288756258),(279,14942074387581001416719),(296,3547423),(300,17531416866987304116437002),(301,1139531114798727325),(315,487304289940056460222226387314046782455842),(324,136355885244595),(327,124259512238194),(336,12986944727088460570656),(348,2147737614),(349,128657693171867),(353,990912328102273181),(370,1139531116141191322),(374,58830449360938),(376,53332488683552),(378,563016481593032760),(380,129207314809039),(382,563013731606028348),(383,12987052816778924777545),(385,12765628834750780792858),(387,413),(390,432),(391,420),(392,416),(393,428),(401,37783396502000237560561704),(402,424),(404,15705358563),(405,15436898419),(406,15705333875),(409,37480722140563735033741346),(418,563003285842821152),(419,9298212923639857995875),(428,1621361843598065704),(437,130305953980587),(456,517972787932479526),(462,63779392602162),(470,53330005327897),(475,13651153627726985224245),(476,2454453842597533747582325095989275),(477,136904366006386),(480,53332488618016),(482,1012672735531866478068896120864),(483,1896081970489122863),(485,3624140826),(486,9150512881256066441231),(499,1058470171944542378),(502,563016481593065532),(513,26391433527334),(520,15089887040847405711394),(521,3449143),(522,3481903),(523,3514655),(525,13651153631026661179442),(533,102815746965619),(537,136354475016249),(540,53330340937759),(541,14794739135668052885538),(542,1441220608355901472),(543,66524144861216),(549,3350827),(550,463901001343385614),(551,3547439),(552,76473708738656327737770163),(557,16643465271),(559,436899746691670033),(561,3547447),(563,4026925088),(567,104580717400684026562592794),(572,3547457),(580,463901001410535438),(583,15089999657227509891106),(586,2454453842597533747582325095989266),(588,3514715),(589,16643391520),(593,3514721),(599,3449191),(600,3481959),(601,43433863675935),(604,517973337956999210),(605,3416427),(606,3481963),(609,16643465246),(610,990463861641951598581708652594),(615,3449203),(621,4026990624),(632,9150638968851158327395),(634,3758489632),(637,10551749296938616569873),(670,1053968764360220726),(693,127001244287006),(712,14905419600110645796898),(716,16174022710),(717,25840670990353),(718,13892198475),(722,15033663521),(781,1035926881885814886),(796,1139531116342124698),(808,1139531115805499549),(818,1835041),(819,8634112177563386011744),(820,11807051246232075108384),(821,1135030266030170142),(824,12765709902292852490266),(825,16644964409),(828,131955220144143),(833,11142297321521979711530),(837,1396182408629731366),(861,563003285842886688),(865,1053905541636317214),(868,1135026959375114270),(871,990912328639144093),(872,648548036309671951),(877,15772377295),(878,1135043453391888414),(887,16174932169),(888,481935743771099215),(901,563003285842837578),(902,37783396411922744837668895),(904,1441220603993653277),(905,1116961434917298230),(906,109412029908202684592807978),(922,11437526324480443850790),(926,13208413748962376736809),(935,59485386955573298366970991795922845730),(936,136353266909241),(937,9298276025712023183453),(940,16174932113),(941,1441182120080048145),(946,136343468638238),(950,108203104088588605979025455),(954,1135039057962475613),(957,8634058124470709272606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2536600,get4 s2536600 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2536600 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x18ba051c0e50129 0x4c426240a78202 0x22a056c1c10876 0x2e00685cf0016) (w 0x8b41ac408b87ea 0x2fc08486828163 0x13d40ce82768167 0x12bc1838471036e)) (q (w 0x5643a740b9861e 0x22c00181388183 0xe00680030aae 0xa045c48f0131) (w 0x16e4001c00b07f2 0x2540e380328017 0x2c00f85548067 0xff433540038006))) (q (q (w 0x7e04e80a88017 0xa04ac1710005 0x2140014025804a 0x81c0cd8332810b) (w 0xfba04cc19f05da 0x18e417282890136 0x1340d7813b05d2 0x41c24d409b8006)) (q (w 0xdac228409d80b2 0x194409d82e90c72 0x26c001804d035e 0x26e042809d0b4a) (w 0x96c2d2867300f5 0xc18384710136 0x10ac001407b87fe 0x2a61f9807a8137)))) (q (q (q (w 0x1ea066c31f0c65 0x4dc00140a38146 0x34e0d38002819f 0xa027c04f0005) (w 0x60c001404d809a 0x35e0c4800281ab 0x31a070c1870005 0x60400140c7812a)) (q (w 0x39604a821881c7 0x12073c6cf0005 0x2540254005812a 0x18603080028097) (w 0xa076c2c30005 0x25412c40d181a2 0x1be037800281ef 0xa03fc07f0005))) (q (q (w 0x25405040038102 0xae04a802a8103 0x18d200cc0950031 0x12c0344095810a) (w 0x11c16381310782 0xac4028804d01da 0x7bc0f4830d04a2 0x564089404b85da)) (q (w 0x19a4388814508be 0xdec02585490eea 0x18bc31f80a70972 0x16e42c186210be2) (w 0x15a418384e508e2 0x21404a80a90c22 0x12e00680a3017a 0x184431f80310a91))))) (q (q (q (q (w 0xdc02685830c42 0x1ec02583f30136 0x14ea025c025001a 0x15cc2d885bd0062) (w 0xb0411c80388063 0x7cc024826b046a 0x12c01cc6ef046e 0x14621984da8093)) (q (w 0x384069808300ed 0x1c4c1cc40698006 0x10e203dc53d0b7a 0x51c25c80c9015e) (w 0x18c431b85f50c8a 0x1f40af86270ada 0x63405e8077027a 0x1de027830708e2))) (q (q (w 0x1ec03b80970361 0x133c04783f500d2 0x1240fe8261061e 0xc070818d00a2) (w 0x1aa001c04f0096 0xfd411a82390392 0xfd402540498096 0x130c1e6806280d3)) (q (w 0x41c03881bb087e 0x1a4018805900e3 0x94418384710096 0xdc0268049061a) (w 0x1c4439e809880d3 0x199c02885450972 0x18342bd860f0866 0x12c403485af0c2a)))) (q (q (q (w 0x134183832508e2 0xa3c02780bd0006 0xe2001c04f0652 0xe6025800301aa) (w 0x1a63078667008d 0x18ca03bc4f10c61 0xfd403b83b1068e 0xc3c1ce84cf073e)) (q (w 0x1a401c81fd04c2 0x4a402780bd0096 0x18201cc00301aa 0x35407180390106) (w 0x16ba001c04b0006 0x1c4018403980e2 0x11c420b803907ea 0x15402483070626))) (q (q (w 0x12c04d8037009a 0x19c02a40318006 0x214018816d019e 0xe006804b0006) (w 0xe00183f90095 0x16408386730375 0xc6006830d08f2 0x38201cc15f0b71)) (q (w 0x63406b40498252 0x10fc08380588097 0x16b438a85aa80ab 0x1c542f840598b6a) (w 0x18631a862f0c06 0xc2033c43f0aa9 0x1bc061406987e6 0x1c603480030656)))))) (q (q (q (q (q (w 0xeec0078065052d 0xc403880850652 0x17c40408634801f 0x7240208045014e) (w 0xc9425e832b00de 0x3c01285690c06 0x3e006800300d2 0x32c1e0403187ea)) (q (w 0x244049848f037a 0x10fc0af831f0762 0x17fc30086070a0e 0x11e430285790bf6) (w 0x12c418384d7061a 0x16741764041864a 0x1dc31b80bd068a 0x10402a805b0c8a))) (q (q (w 0x214018800f0112 0x24420840418006 0xa6c0f08479087a 0x904186837b053e) (w 0x13fc04f86bb068a 0x16dc2dd85ad0b7a 0x22402085730b62 0xc0428031001e)) (q (w 0x1c2c13981e08083 0x8cc1bd81e90822 0x1d6c0eb823903ea 0x1aec1a281450482) (w 0x19143a985130c6e 0x15431385870c0a 0xc34183847909ca 0x214018800f0112)))) (q (q (q (w 0x123a020c0410006 0x1c340f084790122 0x904186829f0536 0x13fc35d82cb068a) (w 0x15542dd85ad0b7a 0x22402085730b62 0xfe40018031001e 0x15430a4041801e)) (q (w 0x3c02083f90b5e 0x1060078089010e 0xc7c013873d091d 0x17fc300860702be) (w 0x179430285790bf6 0x127c18684790b5a 0x11619284b1060e 0x1bc407782650101))) (q (q (w 0x1d4c2fa863700ee 0x12f4186825100aa 0x31a032c045064a 0x9c17e80d90896) (w 0x16f4389805901de 0x16c42db85bb0b56 0xc34128804500ca 0xc9425e8307093e)) (q (w 0x9c39e83c4808b 0x15b42b7855b0d86 0x15542a885610aca 0x12c4183849f008a) (w 0x1040018031064a 0x1c440154027810a 0x18142bc860702ba 0xae18684790bca))))) (q (q (q (q (w 0x9cc11e807303a5 0x3bc15083030de2 0x17d431b86bb068a 0x189c2c386450ea6) (w 0xc34128802b00aa 0xc4c24c8307093e 0x59c24a870a8057 0x7b415080f50d76)) (q (w 0x16ec2d685ab0b7a 0x127c01585b10b6e 0xa841dc402b860e 0x1dec23782f105fe) (w 0x15b42ae86c90ab6 0x1264013802b0ac2 0xc41838313093e 0x9e04280410006))) (q (q (w 0xfd430b80190001 0x3bc06e80e50e2a 0x94423184bd087e 0xc34192843302ce) (w 0x179c307861500a2 0x1834304857b0bf2 0xc01385af0abe 0xfe40428041001e)) (q (w 0xb02000c00d001e 0x411a803d0176 0x11c20d80cc8007 0xe40c680e10252) (w 0xc1c23886350c7a 0xfdc1fe830f099e 0x2f402781fd04c2 0xe00080030136)))) (q (q (q (w 0xc000817b00a5 0xfdc1fe806e8007 0xc061800f8656 0x2f403040198002) (w 0xff40078325097a 0xe00080030032 0x11c403f804b0071 0x41fe8003060e)) (q (w 0x3e033856c8007 0x41fe80030049 0xdc0e485688007 0xe00083fd0006) (w 0x6b42b787110a6d 0x3400140198ada 0xcb41a7800107f6 0x3404e4001809e))) (q (q (w 0x94000805a8007 0x47c000c00307f2 0x542013c3f30007 0x12015c12b02ae) (w 0x111c2c884670342 0x180c0b381c3045e 0xae433c80170046 0x15a42c1863f06be)) (q (w 0x1619284150c42 0x18d405980c10171 0xac0028023814e 0xc3c20a84b10826) (w 0x18bc31f80eb064a 0x9c2c186210b72 0xc1e480010656 0x8ba018c00d0007))))))) (q (q (q (q (q (q (w 0x18742c8868b0262 0x15da01cc5810c6e 0xcc40f48029046e 0xc7c1c880db05da) (w 0x1134341801d0072 0x104c0158325082a 0x1dc0a74039861e 0x119c21f80d90c4e)) (q (w 0x23415c80f109ea 0x133c19284b10072 0xfd40184039861e 0x41e3830e807b) (w 0x104c3a881548083 0x144a022c01d061e 0x4402085f50eb2 0x4020c2b9003a))) (q (q (w 0x77404540478062 0x2ac17a83d10097 0x186c1d8815d02be 0x15fc30c86310c66) (w 0xc1c23884d7008e 0xcac01880d1007a 0xf4402583d2808f 0x57423884d702be)) (q (w 0x104c024868a8097 0x29426d830f031a 0x11c2b2856d035a 0x59c2d640478002) (w 0xae408a803b0db6 0x16c42aa85bd0b76 0xf400080470ae6 0x10fc085804a8077)))) (q (q (q (w 0x186431886330762 0x418380410afe 0xdec00380208083 0x70422684b905da) (w 0x1cf41cd87350262 0x159c2b786c3014a 0x15842b286dd0ada 0xc9425880410aa2)) (q (w 0x418784cf0826 0xf8c107802c800f 0xbc07b813f07da 0xc4c20b80630012) (w 0xc3c267839b09ca 0x135c19284b1037a 0x32c1f64009860e 0x3dc0e785af027e))) (q (q (w 0xbc004801707fa 0x1c4c2db839b037a 0x1ec2de853d0b76 0x15cc2d885b50aaa) (w 0x135c25884cf000e 0xec1838325061e 0x2601e80310002 0x8e400a82570419)) (q (w 0x436d8015846a 0x2d405f80b0802f 0x22010c489089a 0x26006803107f2) (w 0x9c31780a50009 0x4004813d0656 0xfcc08f40058b72 0x1884011863e804f))))) (q (q (q (q (w 0x9c08f83c90b06 0x12c420a813d014a 0x142dc862f064a 0x100a002c0090002) (w 0xfe40024023814a 0x9c21f8630804f 0x42c183804a805b 0x431983b1005a)) (q (w 0x9c31886190afe 0x112016c00507ea 0xae40088027002e 0xc4c25180a5000a) (w 0x122008c001005a 0x15b400c868b01a6 0x2940048011004e 0xc3c209830708e2))) (q (q (w 0x141fa8001005a 0xfc36d85ac8013 0x50c15c85af022a 0x42aa85b106be) (w 0x2401385bd0b76 0x1a004c00507ea 0xfd4004800507f2 0x1d643684007800a)) (q (w 0x1c2aa82b9022a 0x160068001000a 0x12a003c7590a19 0x1e400240098762) (w 0x1574005821c8023 0xdd41f3800b83d2 0x5e1958005006e 0x95c17c800b0465)))) (q (q (q (w 0x2f4011810d09fa 0x1401b8001002e 0xfe400c400b8aca 0x8541ba81fb009a) (w 0xcac002844d017a 0x1264005830708e2 0x4400085650626 0x6609881cc802f)) (q (w 0x3c261859102a2 0x156c00b801b07f2 0x1264209802b0016 0x15940528313061e) (w 0x400885510ac2 0x7a433885988017 0x95c17c82330b5a 0xc4c2d584ff0932))) (q (q (w 0x15542de81ab0b36 0x1401b80010016 0xfcc0da40038006 0x3a4000800307ea) (w 0x1c31740038006 0x4c40e040078bda 0x841d8873d0736 0xc3c26783b7089a)) (q (w 0x1db4052839103aa 0x1aa005c3250962 0xaec03a81ff01ce 0x2a00bc23904a6) (w 0x8d2005c5610aa2 0x5e11b8211002e 0xd9c07883f9001d 0x2c00b855b044e)))))) (q (q (q (q (q (w 0xc942b786c3097a 0x159405285670722 0xc00280110ad2 0xa41c8400b8002) (w 0xf5c1f980388023 0x13ec0d58007014a 0x41868251006e 0x13d405b80ac800f)) (q (w 0x1db426780f1087e 0x4405f830f095e 0xc3423180a50056 0x8400c868a802f) (w 0xac00b80f90b22 0x3141868463089e 0x12bc3b681d50022 0x1b0c0528391061e))) (q (q (w 0x15942a885610ace 0x1400583d7000e 0xdc1e580030002 0x3cc21f4003800a) (w 0x1600e85f5008a 0x3a400083f50369 0x118c0d4400787e6 0x2e22d830d0936)) (q (w 0x15a400084b30be1 0x2608580088023 0x3a008c3f90021 0xc1c2b085510012) (w 0x262b780110ada 0xc19f80010572 0xfe433c4011800e 0x400280110002)))) (q (q (q (w 0xcfc00080090022 0x2a002c0070006 0xc00280010066 0x2e2b480098572) (w 0x46005805d0009 0x1b742b684c30315 0xfe42af866b0532 0x1400380570396)) (q (w 0xd4008800b0012 0x12cc2aa40038006 0x72c00180010b56 0x6da001c00300da) (w 0x42408580fb091e 0x16238849f003e 0x94001c00d0005 0x1a004c3f5000f))) (q (q (w 0x12cc000400b87fa 0x148c1d685aa8023 0xae200bc0110bce 0x442d5814b01e6) (w 0x5c01283f901be 0x4633280010006 0x15bc18380050759 0x400485610aa2)) (q (w 0x15542af855b0cca 0x1600580110a32 0x1852005c3f9000d 0xc1fc804300be) (w 0xc0028013000e 0x9400a82b8800f 0x4183816f093e 0x37c00480070006))))) (q (q (w 0x582002c0050016 0x12ec0a583db0646 0xc1c18881090096 0x15bc00787650292) (w 0x14642aa856b0ada 0xcfc00285510ac2 0x2c06f80090002 0x52c2aa40038006)) (w 0x142aa8565014a 0x400580df0006 0x1a 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h31 h32 h55 h56 h59 h61 h67 h69 h75 h95 h96 h107 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u68 := (R u75 (R u67 (R u65 Z116 65) 67) 75)
  have u71 := (R u75 (R u67 (R u65 Z125 65) 67) 75)
  have u83 := (R u75 (R u67 (R u65 Z128 65) 67) 75)
  have u99 := (R u75 (R u67 (R u65 Z129 65) 67) 75)
  have u11 := (R u75 Z512 75)
  have u76 := (R u107 (R u75 (R u67 Z547 67) 75) 107)
  have u79 := (R u107 (R u75 (R u67 Z556 67) 75) 107)
  have u91 := (R u107 (R u75 (R u67 Z558 67) 75) 107)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2536600 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z1905,Z3317,Z4128⟩,⟨(R u32 Z793 32),(R u34 Z2135 34),Z3635,(R u32 Z793 32)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R u63 Z2392 63),Z3902,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨Z1478,Z2782,Z4007,Z1478⟩⟩,⟨⟨Z362,Z1958,Z3432,(R Z4145 u56 56)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2241,Z3760,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1227,Z2511,(R Z3926 u76 76),Z1227⟩,⟨(R u32 Z1515 32),Z2946,Z4031,(R u32 Z1515 32)⟩⟩,⟨⟨Z631,Z2026,Z3496,Z4165⟩,⟨Z1032,(R (R Z2325 u111 111) u125 125),Z3813,Z1032⟩,⟨(R u18 Z1297 18),Z2597,Z3949,(R u18 Z1297 18)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z2997,Z4053,(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R (R Z747 u11 11) u31 31),Z2064,Z3578,(R (R Z747 u11 11) u31 31)⟩,⟨(R u18 Z1089 18),Z2359,Z3866,(R u18 Z1089 18)⟩,⟨Z1404,(R (R Z2721 u55 55) u61 61),(R Z3973 u79 79),Z1404⟩,⟨(R u98 Z1836 98),(R (R Z3198 u61 61) u64 64),Z4099,(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u34 Z1916 34),Z3323,Z4133⟩,⟨(R (R (R Z828 u76 76) u79 79) u96 96),(R u98 Z2151 98),Z3665,(R (R (R Z828 u76 76) u79 79) u96 96)⟩,⟨(R u32 Z1184 32),Z2435,Z3909,(R u32 Z1184 32)⟩,⟨(R (R Z1497 u95 95) u125 125),Z2800,Z4015,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z414 1),(R Z1979 u55 55),Z3445,Z4150⟩,⟨(R Z941 u3 3),(R u107 Z2254 107),Z3765,(R Z941 u3 3)⟩,⟨Z1235,(R (R Z2537 u81 81) u97 97),(R Z3933 u76 76),Z1235⟩,⟨Z1533,(R (R Z2960 u123 123) u125 125),(R Z4036 u91 91),Z1533⟩⟩,⟨⟨Z639,Z2040,Z3524,Z639⟩,⟨Z1046,Z2331,Z3830,Z1046⟩,⟨(R u18 Z1306 18),(R (R (R Z2641 u99 99) u119 119) u123 123),(R Z3957 u56 56),(R u18 Z1306 18)⟩,⟨(R u98 Z1736 98),Z3071,Z4058,(R u98 Z1736 98)⟩⟩,⟨⟨Z778,(R Z2088 u43 43),Z3595,Z778⟩,⟨(R u82 Z1119 82),Z2365,Z3875,(R u82 Z1119 82)⟩,⟨(R u32 Z1412 32),Z2732,(R (R Z3977 u56 56) u79 79),(R u32 Z1412 32)⟩,⟨Z1852,(R u128 Z3214 128),Z4106,Z1852⟩⟩⟩,⟨⟨⟨Z308,(R u98 Z1932 98),Z3328,(R Z4137 u56 56)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2158 98),Z3697,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u32 Z1199 32),(R Z2459 u64 64),(R Z3914 u56 56),(R u32 Z1199 32)⟩,⟨(R u32 Z1502 32),(R u128 Z2905 128),Z4022,(R u32 Z1502 32)⟩⟩,⟨⟨(R Z484 u2 2),(R (R (R Z2005 u99 99) u111 111) u119 119),Z3463,Z4156⟩,⟨(R u18 Z981 18),Z2276,Z3789,(R u18 Z981 18)⟩,⟨Z1251,(R u34 (R u18 Z2557 18) 34),(R Z3937 u76 76),Z1251⟩,⟨(R Z1552 u96 96),Z2966,(R Z4042 u91 91),(R Z1552 u96 96)⟩⟩,⟨⟨Z671,Z2044,Z3546,Z671⟩,⟨Z1058,Z2339,Z3847,Z1058⟩,⟨(R (R Z1363 u31 31) u59 59),Z2647,(R Z3961 u79 79),(R (R Z1363 u31 31) u59 59)⟩,⟨Z1799,(R (R Z3093 u59 59) u64 64),Z4063,Z1799⟩⟩,⟨⟨(R u32 Z783 32),(R (R Z2115 u73 73) u97 97),Z3614,(R u32 Z783 32)⟩,⟨Z1132,Z2375,Z3883,Z1132⟩,⟨Z1447,(R (R Z2748 u119 119) u125 125),Z3981,Z1447⟩,⟨Z1877,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4110 u56 56),Z1877⟩⟩⟩,⟨⟨⟨Z315,(R u98 Z1943 98),Z3339,Z4141⟩,⟨(R u82 Z909 82),Z2223,Z3739,(R u82 Z909 82)⟩,⟨Z1214,(R u128 Z2481 128),(R (R Z3919 u76 76) u79 79),Z1214⟩,⟨Z1510,(R (R Z2933 u59 59) u61 61),Z4027,Z1510⟩⟩,⟨⟨Z621,Z2011,Z3489,Z4161⟩,⟨(R u82 Z1009 82),(R Z2302 u61 61),Z3801,(R u82 Z1009 82)⟩,⟨(R (R (R Z1282 u73 73) u81 81) u91 91),(R u98 (R u82 Z2583 82) 98),Z3943,(R (R (R Z1282 u73 73) u81 81) u91 91)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2978,(R (R Z4046 u56 56) u91 91),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩⟩,⟨⟨Z707,Z2052,Z3561,Z707⟩,⟨(R u18 Z1081 18),Z2351,Z3860,(R u18 Z1081 18)⟩,⟨(R u32 Z1399 32),(R Z2673 u56 56),(R Z3967 u79 79),(R u32 Z1399 32)⟩,⟨(R u34 Z1811 34),Z3194,Z4085,(R u34 Z1811 34)⟩⟩,⟨⟨(R u32 Z787 32),(R u34 Z2128 34),Z3619,(R u32 Z787 32)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2379,(R Z3895 u76 76),(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R Z1469 u31 31) u61 61),Z2761,Z3997,(R (R Z1469 u31 31) u61 61)⟩,⟨Z1892,(R u128 (R u127 Z3295 127) 128),Z4124,Z1892⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),(R u34 Z1906 34),Z3318,(R Z4129 u56 56)⟩,⟨(R u32 Z794 32),(R u34 Z2137 34),Z3637,(R u32 Z794 32)⟩,⟨(R (R (R (R Z1180 u71 71) u83 83) u95 95) u119 119),(R u63 Z2396 63),Z3904,(R (R (R (R Z1180 u71 71) u83 83) u95 95) u119 119)⟩,⟨Z1490,Z2783,(R Z4009 u56 56),Z1490⟩⟩,⟨⟨(R (R Z401 u68 68) u71 71),Z1959,Z3434,(R Z4146 u56 56)⟩,⟨Z926,Z2242,Z3762,Z926⟩,⟨(R Z1232 u96 96),Z2512,(R Z3928 u76 76),(R Z1232 u96 96)⟩,⟨(R u32 Z1516 32),Z2948,Z4032,(R u32 Z1516 32)⟩⟩,⟨⟨Z632,Z2029,Z3500,Z4166⟩,⟨Z1038,(R (R Z2326 u111 111) u125 125),Z3816,Z1038⟩,⟨(R u18 Z1302 18),(R (R Z2615 u55 55) u59 59),Z3951,(R u18 Z1302 18)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z2998,Z4055,(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R Z748 u31 31),Z2074,Z3579,(R Z748 u31 31)⟩,⟨(R u18 Z1094 18),Z2362,Z3868,(R u18 Z1094 18)⟩,⟨(R u32 Z1406 32),(R (R Z2722 u55 55) u61 61),(R Z3974 u79 79),(R u32 Z1406 32)⟩,⟨(R u98 Z1837 98),(R (R Z3199 u61 61) u64 64),Z4101,(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R u34 Z1917 34),Z3324,Z4134⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2152 98),Z3680,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u32 Z1187 32),Z2450,Z3910,(R u32 Z1187 32)⟩,⟨(R (R Z1499 u95 95) u125 125),Z2802,(R Z4017 u91 91),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z423 1),(R Z1982 u55 55),Z3456,Z4151⟩,⟨Z970,(R u107 Z2255 107),Z3773,Z970⟩,⟨Z1239,(R (R Z2538 u81 81) u97 97),(R Z3934 u76 76),Z1239⟩,⟨Z1534,(R (R Z2961 u123 123) u125 125),(R Z4038 u91 91),Z1534⟩⟩,⟨⟨Z643,Z2041,Z3525,Z643⟩,⟨Z1048,Z2332,Z3833,Z1048⟩,⟨(R u82 Z1319 82),(R (R (R Z2642 u83 83) u119 119) u123 123),Z3958,(R u82 Z1319 82)⟩,⟨(R u98 Z1739 98),Z3086,Z4059,(R u98 Z1739 98)⟩⟩,⟨⟨(R u32 Z780 32),(R u107 Z2091 107),Z3596,(R u32 Z780 32)⟩,⟨(R u82 Z1120 82),Z2368,Z3880,(R u82 Z1120 82)⟩,⟨(R u32 Z1413 32),Z2736,(R Z3978 u79 79),(R u32 Z1413 32)⟩,⟨Z1860,(R u128 Z3215 128),Z4107,Z1860⟩⟩⟩,⟨⟨⟨Z309,(R u98 Z1936 98),Z3333,Z4138⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2160 98),Z3703,(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1205 u56 56),(R Z2460 u64 64),Z3916,(R Z1205 u56 56)⟩,⟨(R u32 Z1503 32),(R Z2908 u119 119),Z4024,(R u32 Z1503 32)⟩⟩,⟨⟨(R Z588 u11 11),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3465,Z4157⟩,⟨(R u18 Z982 18),(R Z2297 u61 61),Z3794,(R u18 Z982 18)⟩,⟨Z1256,(R u34 (R u18 Z2560 18) 34),(R Z3938 u76 76),Z1256⟩,⟨(R u32 Z1617 32),Z2968,(R Z4043 u91 91),(R u32 Z1617 32)⟩⟩,⟨⟨Z690,Z2045,Z3553,Z690⟩,⟨Z1064,Z2341,Z3848,Z1064⟩,⟨(R (R (R Z1364 u11 11) u31 31) u59 59),Z2655,(R Z3963 u79 79),(R (R (R Z1364 u11 11) u31 31) u59 59)⟩,⟨(R u34 Z1801 34),(R (R Z3094 u59 59) u64 64),Z4064,(R u34 Z1801 34)⟩⟩,⟨⟨Z784,(R u34 Z2119 34),Z3615,Z784⟩,⟨Z1135,Z2376,Z3884,Z1135⟩,⟨Z1453,(R (R Z2750 u119 119) u125 125),(R Z3983 u91 91),Z1453⟩,⟨Z1880,(R u128 (R u127 Z3291 127) 128),Z4111,Z1880⟩⟩⟩,⟨⟨⟨Z316,(R u98 Z1948 98),Z3341,Z4142⟩,⟨(R u82 Z910 82),Z2235,Z3745,(R u82 Z910 82)⟩,⟨Z1215,(R Z2483 u111 111),(R Z3922 u76 76),Z1215⟩,⟨(R u32 Z1512 32),(R (R Z2934 u59 59) u61 61),Z4028,(R u32 Z1512 32)⟩⟩,⟨⟨Z622,Z2013,Z3491,(R Z4162 u56 56)⟩,⟨(R (R Z1021 u68 68) u83 83),Z2311,Z3803,(R (R Z1021 u68 68) u83 83)⟩,⟨(R (R (R Z1285 u73 73) u81 81) u91 91),(R u98 (R u82 Z2586 82) 98),(R Z3944 u91 91),(R (R (R Z1285 u73 73) u81 81) u91 91)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2989,(R Z4048 u91 91),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩⟩,⟨⟨Z713,Z2055,Z3572,Z713⟩,⟨(R u18 Z1083 18),Z2354,Z3861,(R u18 Z1083 18)⟩,⟨(R u32 Z1400 32),Z2678,(R Z3969 u79 79),(R u32 Z1400 32)⟩,⟨(R u34 Z1812 34),Z3195,Z4093,(R u34 Z1812 34)⟩⟩,⟨⟨(R u32 Z789 32),(R u34 Z2131 34),Z3620,(R u32 Z789 32)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2381,Z3896,(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R Z1470 u31 31) u61 61),Z2762,Z3999,(R (R Z1470 u31 31) u61 61)⟩,⟨(R (R Z1900 u69 69) u97 97),(R u128 (R u127 Z3296 127) 128),Z4125,(R (R Z1900 u69 69) u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),(R u34 Z1910 34),Z3319,Z4131⟩,⟨(R u32 Z796 32),(R u98 Z2145 98),Z3639,(R u32 Z796 32)⟩,⟨(R (R (R (R Z1181 u71 71) u83 83) u95 95) u119 119),(R u63 Z2398 63),Z3906,(R (R (R (R Z1181 u71 71) u83 83) u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),Z2787,Z4011,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R Z403 u71 71),Z1962,Z3437,Z4148⟩,⟨Z935,(R u107 Z2250 107),Z3763,Z935⟩,⟨(R Z1233 u96 96),Z2513,(R Z3930 u76 76),(R Z1233 u96 96)⟩,⟨Z1525,Z2958,Z4033,Z1525⟩⟩,⟨⟨Z633,(R Z2034 u56 56),Z3505,Z4167⟩,⟨Z1039,(R (R Z2328 u111 111) u125 125),Z3817,Z1039⟩,⟨(R u18 Z1303 18),(R (R Z2616 u55 55) u59 59),Z3952,(R u18 Z1303 18)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3015,Z4056,(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R (R Z749 u11 11) u31 31),Z2083,Z3589,(R (R Z749 u11 11) u31 31)⟩,⟨(R u82 Z1109 82),Z2363,Z3873,(R u82 Z1109 82)⟩,⟨(R u32 Z1407 32),(R Z2725 u61 61),(R Z3975 u79 79),(R u32 Z1407 32)⟩,⟨(R u98 Z1839 98),(R (R Z3200 u61 61) u64 64),Z4104,(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨Z288,(R u34 Z1918 34),Z3325,Z4135⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2154 98),Z3686,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u32 Z1190 32),(R Z2456 u64 64),Z3912,(R u32 Z1190 32)⟩,⟨Z1500,Z2805,Z4018,Z1500⟩⟩,⟨⟨(R u1 Z424 1),(R Z1983 u55 55),Z3460,Z4152⟩,⟨(R u18 Z971 18),(R u107 Z2257 107),Z3774,(R u18 Z971 18)⟩,⟨Z1245,(R (R Z2539 u81 81) u97 97),(R Z3935 u76 76),Z1245⟩,⟨Z1535,(R (R Z2964 u123 123) u125 125),(R Z4040 u91 91),Z1535⟩⟩,⟨⟨Z654,Z2042,Z3540,Z654⟩,⟨Z1051,Z2333,Z3835,Z1051⟩,⟨(R u82 Z1323 82),(R (R (R (R Z2645 u83 83) u99 99) u119 119) u123 123),Z3959,(R u82 Z1323 82)⟩,⟨(R u98 Z1740 98),Z3087,Z4060,(R u98 Z1740 98)⟩⟩,⟨⟨Z781,(R u107 Z2093 107),Z3602,Z781⟩,⟨Z1129,Z2370,Z3881,Z1129⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),Z2745,(R Z3979 u79 79),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨Z1866,(R u128 Z3217 128),Z4108,Z1866⟩⟩⟩,⟨⟨⟨Z310,(R u98 Z1937 98),Z3335,Z4139⟩,⟨(R u82 Z906 82),(R u107 (R u75 Z2200 75) 107),Z3733,(R u82 Z906 82)⟩,⟨Z1211,(R Z2461 u64 64),Z3917,Z1211⟩,⟨(R u32 Z1504 32),Z2912,Z4025,(R u32 Z1504 32)⟩⟩,⟨⟨(R Z590 u11 11),(R (R (R (R Z2009 u71 71) u99 99) u111 111) u119 119),Z3467,(R Z4158 u56 56)⟩,⟨(R u18 Z983 18),(R Z2299 u61 61),Z3799,(R u18 Z983 18)⟩,⟨Z1260,(R u34 (R u18 Z2561 18) 34),(R Z3939 u76 76),Z1260⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2969,(R Z4044 u91 91),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩⟩,⟨⟨Z694,Z2046,Z3559,Z694⟩,⟨(R (R Z1070 u69 69) u81 81),Z2343,Z3854,(R (R Z1070 u69 69) u81 81)⟩,⟨(R (R (R Z1366 u11 11) u31 31) u59 59),Z2656,(R (R Z3964 u79 79) u91 91),(R (R (R Z1366 u11 11) u31 31) u59 59)⟩,⟨(R u34 Z1802 34),(R (R Z3096 u59 59) u64 64),Z4079,(R u34 Z1802 34)⟩⟩,⟨⟨(R u32 Z785 32),(R u34 Z2122 34),Z3616,(R u32 Z785 32)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2377,Z3885,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1455,(R (R Z2752 u119 119) u125 125),Z3985,Z1455⟩,⟨Z1881,(R u128 (R u127 Z3292 127) 128),Z4112,Z1881⟩⟩⟩,⟨⟨⟨Z320,(R u98 Z1949 98),Z3412,Z4143⟩,⟨(R u82 Z912 82),Z2236,Z3756,(R u82 Z912 82)⟩,⟨Z1218,Z2488,(R (R Z3923 u76 76) u91 91),Z1218⟩,⟨(R u32 Z1513 32),(R (R Z2935 u59 59) u61 61),Z4029,(R u32 Z1513 32)⟩⟩,⟨⟨Z628,Z2016,Z3493,(R Z4163 u56 56)⟩,⟨Z1023,Z2320,Z3806,Z1023⟩,⟨Z1288,(R u98 (R u82 Z2587 82) 98),Z3945,Z1288⟩,⟨(R u34 (R u1 Z1663 1) 34),Z2991,(R Z4049 u91 91),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z719,Z2057,Z3574,Z719⟩,⟨(R u18 Z1087 18),Z2356,Z3863,(R u18 Z1087 18)⟩,⟨(R u32 Z1401 32),Z2679,(R Z3971 u79 79),(R u32 Z1401 32)⟩,⟨(R u34 Z1813 34),Z3196,(R Z4095 u56 56),(R u34 Z1813 34)⟩⟩,⟨⟨Z790,(R u34 Z2132 34),Z3632,Z790⟩,⟨(R (R (R Z1176 u71 71) u83 83) u95 95),(R u63 Z2385 63),(R Z3897 u79 79),(R (R (R Z1176 u71 71) u83 83) u95 95)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z2776 u56 56),Z4002,(R (R Z1471 u31 31) u61 61)⟩,⟨(R (R Z1901 u69 69) u97 97),(R u128 (R u127 Z3298 127) 128),Z4126,(R (R Z1901 u69 69) u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),(R u34 Z1911 34),Z3321,Z4132⟩,⟨(R u32 Z797 32),(R u98 Z2148 98),Z3641,(R u32 Z797 32)⟩,⟨Z1182,(R u63 Z2402 63),Z3908,Z1182⟩,⟨(R (R Z1496 u95 95) u125 125),Z2788,Z4013,(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z411 1),Z1971,Z3439,Z4149⟩,⟨(R Z940 u3 3),(R u107 Z2252 107),Z3764,(R Z940 u3 3)⟩,⟨(R Z1234 u96 96),Z2525,(R Z3931 u76 76),(R Z1234 u96 96)⟩,⟨Z1532,(R (R Z2959 u123 123) u125 125),(R Z4034 u91 91),Z1532⟩⟩,⟨⟨Z634,Z2039,Z3521,Z634⟩,⟨Z1044,Z2329,Z3823,Z1044⟩,⟨(R u18 Z1305 18),(R (R Z2620 u55 55) u59 59),Z3956,(R u18 Z1305 18)⟩,⟨(R u98 Z1735 98),Z3017,Z4057,(R u98 Z1735 98)⟩⟩,⟨⟨Z777,(R Z2086 u43 43),Z3591,Z777⟩,⟨(R u82 Z1115 82),Z2364,Z3874,(R u82 Z1115 82)⟩,⟨(R u32 Z1411 32),(R (R Z2726 u55 55) u61 61),(R Z3976 u79 79),(R u32 Z1411 32)⟩,⟨(R (R Z1850 u68 68) u99 99),(R (R Z3201 u61 61) u64 64),Z4105,(R (R Z1850 u68 68) u99 99)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R u34 Z1922 34),Z3327,Z4136⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2157 98),Z3692,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u32 Z1196 32),(R Z2458 u64 64),Z3913,(R u32 Z1196 32)⟩,⟨(R u32 Z1501 32),(R u128 Z2903 128),Z4020,(R u32 Z1501 32)⟩⟩,⟨⟨(R u1 Z426 1),(R Z1984 u55 55),Z3462,(R Z4154 u56 56)⟩,⟨(R u18 Z974 18),(R Z2275 u76 76),Z3787,(R u18 Z974 18)⟩,⟨Z1248,(R u34 (R u18 Z2551 18) 34),(R (R Z3936 u56 56) u76 76),Z1248⟩,⟨Z1536,Z2965,(R Z4041 u91 91),Z1536⟩⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u79 79),Z2043,Z3543,(R (R (R Z670 u69 69) u73 73) u79 79)⟩,⟨Z1053,Z2335,Z3837,Z1053⟩,⟨Z1343,(R (R (R (R Z2646 u83 83) u99 99) u119 119) u123 123),Z3960,Z1343⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3092 u59 59) u64 64),(R Z4061 u56 56),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨Z782,(R u107 Z2102 107),Z3613,Z782⟩,⟨Z1130,Z2371,Z3882,Z1130⟩,⟨(R (R (R Z1445 u76 76) u91 91) u96 96),(R (R Z2747 u119 119) u125 125),(R Z3980 u79 79),(R (R (R Z1445 u76 76) u91 91) u96 96)⟩,⟨Z1868,(R Z3228 u125 125),Z4109,Z1868⟩⟩⟩,⟨⟨⟨Z314,(R u98 Z1942 98),Z3337,Z4140⟩,⟨(R u82 Z907 82),(R (R (R u107 (R Z2217 u99 99) 107) u111 111) u123 123),Z3735,(R u82 Z907 82)⟩,⟨Z1212,(R u128 Z2473 128),(R Z3918 u76 76),Z1212⟩,⟨Z1509,Z2922,Z4026,Z1509⟩⟩,⟨⟨Z618,(R (R (R (R Z2010 u71 71) u99 99) u111 111) u119 119),Z3488,Z4160⟩,⟨(R u18 Z985 18),(R Z2300 u61 61),Z3800,(R u18 Z985 18)⟩,⟨Z1268,(R u98 (R u82 Z2577 82) 98),(R Z3940 u79 79),Z1268⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2972,(R Z4045 u91 91),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩⟩,⟨⟨Z695,Z2047,Z3560,Z695⟩,⟨(R u18 Z1077 18),Z2345,Z3858,(R u18 Z1077 18)⟩,⟨(R u32 Z1395 32),(R Z2670 u56 56),(R Z3965 u79 79),(R u32 Z1395 32)⟩,⟨(R u34 Z1810 34),Z3177,Z4083,(R u34 Z1810 34)⟩⟩,⟨⟨Z786,(R u34 Z2125 34),Z3618,Z786⟩,⟨(R (R Z1153 u31 31) u55 55),Z2378,Z3886,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1464,Z2753,Z3993,Z1464⟩,⟨Z1886,(R u128 (R u127 Z3293 127) 128),Z4113,Z1886⟩⟩⟩,⟨⟨⟨Z353,Z1955,Z3417,Z4144⟩,⟨(R u82 Z914 82),Z2240,Z3758,(R u82 Z914 82)⟩,⟨Z1224,Z2499,(R Z3924 u76 76),Z1224⟩,⟨(R u32 Z1514 32),(R (R Z2938 u59 59) u61 61),(R Z4030 u56 56),(R u32 Z1514 32)⟩⟩,⟨⟨Z630,Z2020,Z3495,(R Z4164 u56 56)⟩,⟨Z1027,(R (R Z2323 u111 111) u125 125),Z3810,Z1027⟩,⟨(R u18 Z1293 18),Z2594,Z3947,(R u18 Z1293 18)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z2994,Z4051,(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨Z720,Z2063,Z3575,Z720⟩,⟨(R u18 Z1088 18),Z2357,Z3864,(R u18 Z1088 18)⟩,⟨Z1403,Z2700,(R Z3972 u79 79),Z1403⟩,⟨(R u34 Z1815 34),Z3197,Z4097,(R u34 Z1815 34)⟩⟩,⟨⟨(R u32 Z791 32),(R u34 Z2134 34),Z3633,(R u32 Z791 32)⟩,⟨(R (R (R Z1177 u83 83) u95 95) u119 119),(R u63 Z2390 63),(R Z3901 u91 91),(R (R (R Z1177 u83 83) u95 95) u119 119)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z2779 u56 56),Z4005,(R (R Z1473 u31 31) u61 61)⟩,⟨(R (R Z1903 u69 69) u97 97),(R u128 (R Z3316 u96 96) 128),Z4127,(R (R Z1903 u69 69) u97 97)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
