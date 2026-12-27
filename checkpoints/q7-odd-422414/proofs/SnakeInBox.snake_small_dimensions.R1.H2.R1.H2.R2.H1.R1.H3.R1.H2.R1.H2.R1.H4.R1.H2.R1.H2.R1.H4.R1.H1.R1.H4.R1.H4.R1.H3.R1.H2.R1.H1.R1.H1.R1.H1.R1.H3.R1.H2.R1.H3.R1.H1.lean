import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2577738 : Store4 := (node (node (node (node (node (lf 1138823) (lf 106115490054320) (lf 8121147447) (lf 1138823)) (node (lf 47832447000599) (lf 1712209) (lf 3195173) (lf 47832447000599)) (node (lf 2214830097) (lf 1810525) (lf 737315) (lf 2214830097)) (node (lf 101717107859607) (lf 1071986469458493610) (lf 1597530) (lf 101717107859607))) (node (node (lf 13355901063) (lf 1679561) (lf 1121530463204868280) (lf 13355901063)) (node (lf 7896026202252887867526) (lf 133605092925651) (lf 113259361976336) (lf 7896026202252887867526)) (node (lf 1368227) (lf 6376087631) (lf 13825065006) (lf 1368227)) (node (lf 136901614297241) (lf 7584211023) (lf 133054732320846) (lf 136901614297241))) (node (node (lf 1171471) (lf 15638012103) (lf 139104664527069) (lf 1171471)) (node (lf 12550627475) (lf 65426915254343) (lf 113259898847256) (lf 12550627475)) (node (lf 102266058326154) (lf 1941733) (lf 128655075131446) (lf 102266058326154)) (node (lf 1548349) (lf 132507192107185) (lf 16912449626) (lf 1548349))) (node (node (lf 7674638256168252833928) (lf 14832771277) (lf 909375) (lf 7674638256168252833928)) (node (lf 10805797015) (lf 5973401625) (lf 10469720092) (lf 10805797015)) (node (lf 1466419) (lf 1908841) (lf 138550948364346) (lf 1466419)) (node (lf 138551150198940) (lf 134156727763122) (lf 138555109113976) (lf 138551150198940)))) (node (node (node (lf 1204363) (lf 581699) (lf 13798705064518622036022) (lf 1204363)) (node (lf 12282175639) (lf 5436448785) (lf 3342697) (lf 12282175639)) (node (lf 4362346521) (lf 8389369885) (lf 16107044899) (lf 4362346521)) (node (lf 100617260679318) (lf 68727060930667) (lf 16107044931) (lf 100617260679318))) (node (node (lf 9597722763) (lf 1876173) (lf 8389615707) (lf 9597722763)) (node (lf 119307817394325) (lf 1089987672217763986) (lf 128652524994576) (lf 119307817394325)) (node (lf 10773348927599370633250) (lf 576512435524665424) (lf 16107044910) (lf 10773348927599370633250)) (node (lf 136351858475160) (lf 7449731119) (lf 15369683030) (lf 136351858475160))) (node (node (lf 9731956871) (lf 14027399305) (lf 139104597409980) (lf 9731956871)) (node (lf 103914386186389) (lf 119311441748167) (lf 128653061865496) (lf 103914386186389)) (node (lf 4058562945784431853606) (lf 15638225063) (lf 138550679928886) (lf 4058562945784431853606)) (node (lf 68723570860085) (lf 1085498367919587536) (lf 16242221170) (lf 68723570860085))) (node (node (lf 12013723795) (lf 15906480269) (lf 1949918) (lf 12013723795)) (node (lf 14966595735) (lf 136903762043081) (lf 133051376877596) (lf 14966595735)) (node (lf 133602945163411) (lf 16712016073) (lf 12885639232) (lf 133602945163411)) (node (lf 4228341815) (lf 68727597867123) (lf 4228341815) (lf 4228341815)))) (node (node (node (lf 1597587) (lf 1630403) (lf 66527500640313) (lf 1597587)) (node (lf 118209782161559) (lf 132505178579089) (lf 83572547584016) (lf 118209782161559)) (node (lf 12953329821) (lf 121510263619740) (lf 16644333688) (lf 12953329821)) (node (lf 35737953558553) (lf 139104127639757) (lf 16644595832) (lf 35737953558553))) (node (node (lf 13624270987) (lf 14430052551) (lf 8255332411) (lf 13624270987)) (node (lf 7969822190145161576584) (lf 16443416787) (lf 85772107743256) (lf 7969822190145161576584)) (node (lf 100066766635142) (lf 576512435256164384) (lf 105565330604086) (lf 100066766635142)) (node (lf 4501284810151336230938) (lf 1958123) (lf 136353804124246) (lf 4501284810151336230938))) (node (node (lf 927820697673220230) (lf 58829979639883) (lf 1056887) (lf 927820697673220230)) (node (lf 103914654638229) (lf 999917878962176150) (lf 10940022812) (lf 103914654638229)) (node (lf 1450033) (lf 16040878247) (lf 113262180548666) (lf 1450033)) (node (lf 68723839311925) (lf 1085497268139327664) (lf 133056611369066) (lf 68723839311925))) (node (node (lf 14161436819) (lf 4058707078566841499662) (lf 8658067521) (lf 14161436819)) (node (lf 122056529363094) (lf 136903761928345) (lf 12214255651) (lf 122056529363094)) (node (lf 1089973376418857106) (lf 59930564976683) (lf 133053792796736) (lf 1089973376418857106)) (node (lf 35738221944865) (lf 139104664576213) (lf 35738221944865) (lf 35738221944865)))) (node (node (node (lf 10134610055) (lf 11953940565911115726914) (lf 136904835801273) (lf 10134610055)) (node (lf 12282159239) (lf 1080978823360086160) (lf 100065222246416) (lf 12282159239)) (node (lf 106113677893785) (lf 778331) (lf 12482723886) (lf 106113677893785)) (node (lf 66524816023577) (lf 1080994218402152652) (lf 13825163342) (lf 66524816023577))) (node (node (lf 86321394720907) (lf 14430036103) (lf 2072701) (lf 86321394720907)) (node (lf 10537361547) (lf 16443482325) (lf 102264782405656) (lf 10537361547)) (node (lf 7046897705) (lf 860261) (lf 117659958689846) (lf 7046897705)) (node (lf 103366643826858) (lf 4722875450107926216784) (lf 15704342618) (lf 103366643826858))) (node (node (lf 114910844559503) (lf 1053955576127045770) (lf 1007727) (lf 114910844559503)) (node (lf 8117414157133615939732) (lf 1777753) (lf 105563585773596) (lf 8117414157133615939732)) (node (lf 35737416572945) (lf 130857454813350) (lf 128655343566906) (lf 35737416572945)) (node (lf 106115557187741) (lf 134706483585203) (lf 136355548954736) (lf 106115557187741))) (node (node (lf 116558434312338) (lf 131405532684431) (lf 1056881) (lf 116558434312338)) (node (lf 1318945) (lf 4501428942933745877066) (lf 12886237248) (lf 1318945)) (node (lf 65424767508519) (lf 131407546245291) (lf 13826023502) (lf 65424767508519)) (node (lf 4722659250934043246624) (lf 1135041812513980628) (lf 4722659250934043246624) (lf 4722659250934043246624))))) (node (node (node (node (lf 1204359) (lf 106115490054304) (lf 7986896983) (lf 1204359)) (node (lf 10268893331) (lf 7583965263) (lf 3326245) (lf 10268893331)) (node (lf 4362346525) (lf 8389369947) (lf 1335386) (lf 4362346525)) (node (lf 101167352135846) (lf 1062978719843958954) (lf 1876163) (lf 101167352135846))) (node (node (lf 13356032135) (lf 1745097) (lf 136904768684216) (lf 13356032135)) (node (lf 1253401) (lf 118211795902611) (lf 117657408552976) (lf 1253401)) (node (lf 1400995) (lf 14967038159) (lf 737326) (lf 1400995)) (node (lf 136902151184537) (lf 7584210991) (lf 136353267253326) (lf 136902151184537))) (node (node (lf 43433863553039) (lf 13490512009) (lf 139104664527037) (lf 43433863553039)) (node (lf 12550627467) (lf 4353854988144777773126) (lf 117657945423896) (lf 12550627467)) (node (lf 128654337392778) (lf 2007269) (lf 131953610063926) (lf 128654337392778)) (node (lf 35738222026797) (lf 132507192074417) (lf 15705350250) (lf 35738222026797))) (node (node (lf 10403094675) (lf 14027432077) (lf 778303) (lf 10403094675)) (node (lf 10805797007) (lf 8120901657) (lf 15369207836) (lf 10805797007)) (node (lf 63225878470707) (lf 13282196222757233557544) (lf 13087801408) (lf 63225878470707)) (node (lf 4362592315) (lf 1099011914909499570) (lf 4362592315) (lf 4362592315)))) (node (node (node (lf 1335435) (lf 614467) (lf 2039929) (lf 1335435)) (node (lf 14429659287) (lf 7583965201) (lf 3342709) (lf 14429659287)) (node (lf 4362346513) (lf 139103053717661) (lf 16107462768) (lf 4362346513)) (node (lf 1515577) (lf 68726792478765) (lf 16107724912) (lf 1515577))) (node (node (lf 10403029131) (lf 1876181) (lf 8389615675) (lf 10403029131)) (node (lf 6789122479188201341064) (lf 7852466261) (lf 131951059927056) (lf 6789122479188201341064)) (node (lf 1867938) (lf 423388948413939744) (lf 16643981358) (lf 1867938)) (node (lf 136352328261784) (lf 16175194347) (lf 128657222615126) (lf 136352328261784))) (node (node (lf 13892722831) (lf 15638143177) (lf 139104597278908) (lf 13892722831)) (node (lf 121506572230805) (lf 119311441748119) (lf 131951596797976) (lf 121506572230805)) (node (lf 4058562945784431853582) (lf 16040927431) (lf 105565599039546) (lf 4058562945784431853582)) (node (lf 68723570860077) (lf 1085498367919587504) (lf 16644874360) (lf 68723570860077))) (node (node (lf 14161207443) (lf 8707854109071898132620) (lf 8658067577) (lf 14161207443)) (node (lf 14966546575) (lf 119311441666201) (lf 136349911810076) (lf 14966546575)) (node (lf 133603213598867) (lf 136905372803273) (lf 15369502784) (lf 133603213598867)) (node (lf 4228341807) (lf 112434528969722038816768052) (lf 4228341807) (lf 4228341807)))) (node (node (node (lf 873787397950750854) (lf 1663171) (lf 4722911483303528431672) (lf 873787397950750854)) (node (lf 12282159251) (lf 132505178546321) (lf 85771570872336) (lf 12282159251)) (node (lf 10805780625) (lf 138553297895580) (lf 16912449571) (lf 10805780625)) (node (lf 66524816023607) (lf 139104396091597) (lf 16912449603) (lf 66524816023607))) (node (node (lf 11476885643) (lf 14430101703) (lf 8255266907) (lf 11476885643)) (node (lf 1269787) (lf 14832836821) (lf 10939990040) (lf 1269787)) (node (lf 3825541159) (lf 1859683) (lf 12214362166) (lf 3825541159)) (node (lf 4501284810151336165402) (lf 16040943823) (lf 138552827412566) (lf 4501284810151336165402))) (node (node (lf 1187857) (lf 129206509478091) (lf 1056879) (lf 1187857)) (node (lf 121508719763613) (lf 972895731106496662) (lf 10469359644) (lf 121508719763613)) (node (lf 35737416622097) (lf 15235342503) (lf 117660227125306) (lf 35737416622097)) (node (lf 35738221912093) (lf 1990771) (lf 136355146301546) (lf 35738221912093))) (node (node (lf 7748434236364146507923) (lf 4058707078566841466894) (lf 8658034801) (lf 7748434236364146507923)) (node (lf 122056529363086) (lf 1117012018962530504) (lf 12215148598) (lf 122056529363086)) (node (lf 4094107701) (lf 4501501009324950700106) (lf 136352327729216) (lf 4094107701)) (node (lf 4722659250934311747632) (lf 139104933028053) (lf 4722659250934311747632) (lf 4722659250934311747632)))) (node (node (node (lf 11208351879) (lf 1646787) (lf 136905574121688) (lf 11208351879)) (node (lf 14429642887) (lf 1080978823225868432) (lf 102264245534736) (lf 14429642887)) (node (lf 106113677893777) (lf 778327) (lf 12885426222) (lf 106113677893777)) (node (lf 94300641405253634983526424) (lf 1135037413930598604) (lf 15369617486) (lf 94300641405253634983526424))) (node (node (lf 112710479126669) (lf 7896134315035445444742) (lf 4722929499901061333084) (lf 112710479126669)) (node (lf 12550643867) (lf 14832803989) (lf 105563317338136) (lf 12550643867)) (node (lf 1400875) (lf 958565) (lf 12214550582) (lf 1400875)) (node (lf 103366643826842) (lf 4722875450107926216752) (lf 16107044954) (lf 103366643826842))) (node (node (lf 6493974569610265067656) (lf 14027432139) (lf 1007679) (lf 6493974569610265067656)) (node (lf 8117414157133615939724) (lf 5973401685) (lf 13087506460) (lf 8117414157133615939724)) (node (lf 62126769446929) (lf 127558517047462) (lf 131953878499386) (lf 62126769446929)) (node (lf 139101174472891) (lf 133605898215603) (lf 138554572243056) (lf 139101174472891))) (node (node (lf 116558702747794) (lf 8781650092566125297806) (lf 8657969217) (lf 116558702747794)) (node (lf 35736342732825) (lf 4501428942933745877018) (lf 1597603) (lf 35736342732825)) (node (lf 4353710855362368126998) (lf 130307900334251) (lf 14362001475) (lf 4353710855362368126998)) (node (lf 106115557171377) (lf 1135043461982748884) (lf 106115557171377) (lf 106115557171377))))) (node (node (node (node (lf 1335431) (lf 106115489988768) (lf 7986896951) (lf 1335431)) (node (lf 100615582834835) (lf 5436465169) (lf 3211577) (lf 100615582834835)) (node (lf 35736342700049) (lf 6241869853) (lf 1876131) (lf 35736342700049)) (node (lf 101167352135830) (lf 1071985919098699946) (lf 15704342595) (lf 101167352135830))) (node (node (lf 109960827576454) (lf 1876169) (lf 8389615731) (lf 109960827576454)) (node (lf 48932092911641) (lf 133605092909203) (lf 9664413712) (lf 48932092911641)) (node (lf 1466531) (lf 1827031) (lf 1876014) (lf 1466531)) (node (lf 105565532897432) (lf 7449960527) (lf 138552290541646) (lf 105565532897432))) (node (node (lf 9731956875) (lf 14564335817) (lf 139104664395965) (lf 9731956875)) (node (lf 837755303000948874) (lf 4353854988144777773078) (lf 10201284632) (lf 837755303000948874)) (node (lf 1053944578863022218) (lf 16040927459) (lf 133053121708086) (lf 1053944578863022218)) (node (lf 35738222026781) (lf 132507057856689) (lf 16107044965) (lf 35738222026781))) (node (node (lf 12013707411) (lf 15906611405) (lf 4722915986902753198142) (lf 12013707411)) (node (lf 14966595739) (lf 136903762043093) (lf 128653330300956) (lf 14966595739)) (node (lf 102816619585683) (lf 16712081641) (lf 113262583201856) (lf 102816619585683)) (node (lf 4362592311) (lf 133605831098546) (lf 4362592311) (lf 4362592311)))) (node (node (node (lf 1597579) (lf 680003) (lf 66528440393785) (lf 1597579)) (node (lf 100615582834823) (lf 114912858316945) (lf 3342711) (lf 100615582834823)) (node (lf 10805813401) (lf 139103053652125) (lf 16241680498) (lf 10805813401)) (node (lf 35737953558581) (lf 139104396091627) (lf 16241942642) (lf 35737953558581))) (node (node (lf 10403045515) (lf 1026937276964864194) (lf 8255332459) (lf 10403045515)) (node (lf 7969714099905612644488) (lf 14564368595) (lf 136349106503696) (lf 7969714099905612644488)) (node (lf 1368103) (lf 576512435524665376) (lf 16912449582) (lf 1368103)) (node (lf 1531963) (lf 1974511) (lf 131955757547606) (lf 1531963))) (node (node (lf 13892706443) (lf 14564270217) (lf 139104060407996) (lf 13892706443)) (node (lf 103914386186381) (lf 122610110881991) (lf 136349643374616) (lf 103914386186381)) (node (lf 4058562945784431820814) (lf 16040927399) (lf 12482797626) (lf 4058562945784431820814)) (node (lf 68723570860061) (lf 1085498367919390896) (lf 16913309820) (lf 68723570860061))) (node (node (lf 12013756563) (lf 1695823) (lf 8658067569) (lf 12013756563)) (node (lf 87971266216078) (lf 136903762043033) (lf 138548935098396) (lf 87971266216078)) (node (lf 837769598262853778) (lf 1117024664621449416) (lf 128655746220096) (lf 837769598262853778)) (node (lf 4228309039) (lf 139104933028083) (lf 4228309039) (lf 4228309039)))) (node (node (node (lf 9597689991) (lf 1728707) (lf 136905641238745) (lf 9597689991)) (node (lf 14429642899) (lf 941365585509941392) (lf 10939924496) (lf 14429642899)) (node (lf 12953329817) (lf 138553297830044) (lf 16912769148) (lf 12953329817)) (node (lf 66524279136281) (lf 9298240007368016167116) (lf 16913031292) (lf 66524279136281))) (node (node (lf 13624369291) (lf 118211393151111) (lf 8255266875) (lf 13624369291)) (node (lf 50031738724379) (lf 16443449557) (lf 10200924184) (lf 50031738724379)) (node (lf 3825606697) (lf 16309379299) (lf 13087719478) (lf 3825606697)) (node (lf 103916399648939) (lf 1958095) (lf 827482) (lf 103916399648939))) (node (node (lf 97316511015053) (lf 129206509461643) (lf 1056831) (lf 97316511015053)) (node (lf 6936696433977169445004) (lf 999917878962077846) (lf 100066027552796) (lf 6936696433977169445004)) (node (lf 62126769446959) (lf 16040648871) (lf 12482986042) (lf 62126769446959)) (node (lf 68723839311917) (lf 4501537042520552914994) (lf 138554169589866) (lf 68723839311917))) (node (node (lf 86321931657363) (lf 4058707078016750108686) (lf 1056889) (lf 86321931657363)) (node (lf 122056529330318) (lf 977398781112287384) (lf 12483584058) (lf 122056529330318)) (node (lf 7852204085) (lf 4501501009324950503466) (lf 138551351017536) (lf 7852204085)) (node (lf 4722659250934311747616) (lf 1135043461982863588) (lf 4722659250934311747616) (lf 4722659250934311747616)))) (node (node (node (lf 13355835527) (lf 1679555) (lf 136905574121656) (lf 13355835527)) (node (lf 14429905047) (lf 1728595) (lf 105562780467216) (lf 14429905047)) (node (lf 106113677861009) (lf 778319) (lf 548910) (lf 106113677861009)) (node (lf 106115288719513) (lf 1957999) (lf 128656685744206) (lf 106115288719513))) (node (node (lf 112159850864778) (lf 7047159881) (lf 4722929499901061201980) (lf 112159850864778)) (node (lf 102814874558611) (lf 16443416725) (lf 10201096216) (lf 102814874558611)) (node (lf 58827831894059) (lf 1876195) (lf 12214640694) (lf 58827831894059)) (node (lf 103366643761306) (lf 4722875450107926020144) (lf 16241279066) (lf 103366643761306))) (node (node (lf 7674566190327676371080) (lf 14832738507) (lf 974959) (lf 7674566190327676371080)) (node (lf 8117414155484147122316) (lf 5973401673) (lf 113260167282716) (lf 8117414155484147122316)) (node (lf 132504104607889) (lf 130857454583974) (lf 133053390143546) (lf 132504104607889)) (node (lf 139100906021021) (lf 134156727894226) (lf 136355683172466) (lf 139100906021021))) (node (node (lf 116558702772373) (lf 8781650092566125265038) (lf 1056833) (lf 116558702772373)) (node (lf 2214830105) (lf 4501428942933745811482) (lf 13825761358) (lf 2214830105)) (node (lf 101717107957927) (lf 1071986469458690250) (lf 14362894422) (lf 101717107957927)) (node (lf 106115557171361) (lf 8121147507) (lf 106115557171361) (lf 106115557171361))))) (node (node (node (node (lf 1597575) (lf 106115221553312) (lf 7986667575) (lf 1597575)) (node (lf 10268893319) (lf 62127843434513) (lf 3342661) (lf 10268893319)) (node (lf 2214797329) (lf 68725718605853) (lf 15704809578) (lf 2214797329)) (node (lf 101167352037526) (lf 1941613) (lf 15705071722) (lf 101167352037526))) (node (node (lf 109961364447366) (lf 1745101) (lf 8389615723) (lf 109961364447366)) (node (lf 119309428007063) (lf 963886882651390098) (lf 15369109520) (lf 119309428007063)) (node (lf 1859747) (lf 1827023) (lf 15704342574) (lf 1859747)) (node (lf 136352328261814) (lf 7449960495) (lf 14362034262) (lf 136352328261814))) (node (node (lf 113809185431691) (lf 15638077641) (lf 139104597410012) (lf 113809185431691)) (node (lf 121506840682651) (lf 122610110882003) (lf 15369175064) (lf 121506840682651)) (node (lf 61026184060971) (lf 15638225095) (lf 136351656640566) (lf 61026184060971)) (node (lf 68723839311931) (lf 132507057660081) (lf 16108003440) (lf 68723839311931))) (node (node (lf 10403111059) (lf 14832738445) (lf 1958111) (lf 10403111059)) (node (lf 10805764239) (lf 119311441764505) (lf 131951865233436) (lf 10805764239)) (node (lf 133603213631667) (lf 16175145161) (lf 117660629778496) (lf 133603213631667)) (node (lf 4362592303) (lf 2007157) (lf 4362592303) (lf 4362592303)))) (node (node (node (lf 1335443) (lf 811075) (lf 66528306077785) (lf 1335443)) (node (lf 118207768879239) (lf 132505178595473) (lf 3219847) (lf 118207768879239)) (node (lf 10805813393) (lf 138553297895628) (lf 16643981347) (lf 10805813393)) (node (lf 35737953558569) (lf 132507057873101) (lf 16643981379) (lf 35737953558569))) (node (node (lf 11476787339) (lf 1630279) (lf 8255332443) (lf 11476787339)) (node (lf 7969822190145161576596) (lf 14832804051) (lf 138548129792016) (lf 7969822190145161576596)) (node (lf 12282290311) (lf 576512435524599840) (lf 102266795671606) (lf 12282290311)) (node (lf 4501284810151336230954) (lf 16175194319) (lf 133055269191766) (lf 4501284810151336230954))) (node (node (lf 13892706439) (lf 15638012041) (lf 1056891) (lf 13892706439)) (node (lf 121508719730843) (lf 999917878962176198) (lf 138548666662936) (lf 121508719730843)) (node (lf 4058562945234340462606) (lf 16040878279) (lf 13087752250) (lf 4058562945234340462606)) (node (lf 35738221977629) (lf 1085498367650955440) (lf 131957099724906) (lf 35738221977629))) (node (node (lf 14161240211) (lf 4058707078566841499718) (lf 1056893) (lf 14161240211)) (node (lf 999887088542466190) (lf 136903762026649) (lf 1335342) (lf 999887088542466190)) (node (lf 1089971177395601554) (lf 1925227) (lf 131954281152576) (lf 1089971177395601554)) (node (lf 1581121) (lf 136905641320661) (lf 1581121) (lf 1581121)))) (node (node (node (lf 11208302727) (lf 1859779) (lf 136905641107641) (lf 11208302727)) (node (lf 118209782145171) (lf 1080978823360118928) (lf 9664053264) (lf 118209782145171)) (node (lf 12953329809) (lf 1826911) (lf 12214255662) (lf 12953329809)) (node (lf 35737953443865) (lf 1135039063399416036) (lf 117661569302606) (lf 35737953443865))) (node (node (lf 13624500363) (lf 13893165191) (lf 8255135803) (lf 13624500363)) (node (lf 10537361555) (lf 14564368533) (lf 100065759117336) (lf 10537361555)) (node (lf 7046832169) (lf 8929278099347788546210) (lf 113261912113206) (lf 7046832169)) (node (lf 103916399648923) (lf 1974385) (lf 1876058) (lf 103916399648923))) (node (node (lf 97316511015049) (lf 927853687049044106) (lf 1007735) (lf 97316511015049)) (node (lf 8117288054694580748428) (lf 999917328870719638) (lf 102265050841116) (lf 8117288054694580748428)) (node (lf 62125695688721) (lf 130857454813382) (lf 15369453626) (lf 62125695688721)) (node (lf 68723839311901) (lf 134706483716275) (lf 133057014022256) (lf 68723839311901))) (node (node (lf 117108525703317) (lf 114912858300615) (lf 8658034753) (lf 117108525703317)) (node (lf 122056126677134) (lf 1117012018828214424) (lf 12885426211) (lf 122056126677134)) (node (lf 1499191) (lf 4501501008774590709802) (lf 13825065027) (lf 1499191)) (node (lf 4722659250934311682080) (lf 1117027414004498644) (lf 4722659250934311682080) (lf 4722659250934311682080)))) (node (node (node (lf 11208417415) (lf 1745091) (lf 136905573990584) (lf 11208417415)) (node (lf 118209782145159) (lf 63228026216531) (lf 13087408144) (lf 118209782145159)) (node (lf 864779649611399312) (lf 6376087639) (lf 1597486) (lf 864779649611399312)) (node (lf 136902151184567) (lf 7584211051) (lf 131955220676686) (lf 136902151184567))) (node (node (lf 112160656171146) (lf 14564270279) (lf 4722929499900524331068) (lf 112160656171146)) (node (lf 102814874558603) (lf 1761367) (lf 13087473688) (lf 102814874558603)) (node (lf 129205167022219) (lf 1908965) (lf 15369420854) (lf 129205167022219)) (node (lf 102816283967642) (lf 4722875450107657584688) (lf 16643981402) (lf 102816283967642))) (node (node (lf 7674638256168252850316) (lf 15906480331) (lf 974911) (lf 7674638256168252850316)) (node (lf 8117414157133615890572) (lf 8120901719) (lf 117658213859356) (lf 8117414157133615890572)) (node (lf 16107577488) (lf 130857051930790) (lf 136351925076026) (lf 16107577488)) (node (lf 139101174472861) (lf 134156727894194) (lf 138554706460786) (lf 139101174472861))) (node (node (lf 1237015) (lf 8781650092016033906830) (lf 3350935) (lf 1237015)) (node (lf 35736342732817) (lf 4501428942383386017818) (lf 14362632278) (lf 35736342732817)) (node (lf 101717107957911) (lf 1071986469458690218) (lf 737347) (lf 101717107957911)) (node (lf 106115288670369) (lf 8121147479) (lf 106115288670369) (lf 106115288670369))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x178e0ab815b0a35 0x178c24b81550939 0xe8418e826e8bc7 0x914116426f8506) (w 0x179e0a981f88bcb 0xd5a146c28d04f5 0xbac11645e9866a 0x79c0f285168bd7)) (q (w 0x17be21b84648bdb 0x17922f8c18b0309 0x17ce13e85e584b6 0x7e22fac1670371) (w 0xc1427345f782aa 0x2dc07945f98b76 0x17f60e284e68bf7 0x17fe14581070661))) (q (q (w 0xb52300c1eb0a35 0x10d42aa408f811e 0xc6c2d346038866 0x101c2a346058632) (w 0x100429c460787fe 0x9fa303c6070b62 0x4f40a545f38be6 0x79c0f185188c13)) (q (w 0x183616f83308c17 0x130c182810d09bd 0xcbc16f82e30b4e 0xefa307c0f90662) (w 0x7e419886118822 0x4940b580128c27 0x185e04e80f68c2b 0x52230cc1c703e5)))) (q (q (q (w 0x71c0fa461b82aa 0x187e1c683c88c3b 0xf82310c2ed0845 0x22c07a462387da) (w 0x189e04580f08c4b 0x18a62be84ff0025 0x1582315c1e303ed 0x152a316c5550852)) (q (w 0x11f42b4462f88fa 0x160428180128c63 0x14542ca80128a07 0x158c27c80128c67) (w 0x153c27a801289f3 0x18d605b80b909eb 0x17aa0f0c1e10405 0x141400945eb85ce))) (q (q (w 0x111a31bc22d0a0b 0x178231cc3410686 0x14da31dc5b307fe 0x14c231ec5a30802) (w 0x4a31fc567080e 0x16c2320c53509e6 0x190e2b385390326 0x151a322c4070a91)) (q (w 0x1202323c53905be 0x12060948485091e 0x3ca242c1a10309 0x1926061848f809a) (w 0x14562e685150255 0x192e29f84f30255 0x146629781ed0a31 0x13cc29b86490025))))) (q (q (q (q (w 0x109421e44f38a6a 0x16a427f812a8c93 0x48c09281b889ff 0xd041a184488c9b) (w 0x1936326812b0c9f 0x154e2a983ff0abd 0x4a6094847f0905 0x30423fc08301e1)) (q (w 0x19461f6841e8907 0x194e19e834307bd 0x13e232ac02f037d 0x1342904657809a) (w 0x48409281888cb3 0x30c06085028cb7 0x195e32b85648cbb 0x197e108821505ad))) (q (q (w 0x17b429881ed0a35 0x15cc1fe85708bdb 0x14c420085728cc3 0x159c20185708cc7) (w 0x199e1ce84688ccb 0xdfa334c3ed07bd 0xc6c197466b866a 0x11c423585728cdb)) (q (w 0x19c61b285da8cdf 0x106a339c29f05f5 0x11ec2b9467587da 0xe4c1e6447388e6) (w 0x11f423a85728727 0x156421b85b88cef 0xffc2d446798c06 0x714276467b8b96)))) (q (q (q (w 0x1094232467d838e 0x15a414f85708cff 0x1a0e1d485648d03 0x12040cd46858a36) (w 0x13bc28f80128337 0x197c32d80128903 0x15e427e80128a3f 0xcf41a183dc89fb)) (q (w 0x11e423a85d88cb7 0xcfc1a1841c8d0f 0x2140b281848d13 0x91412583ce810b) (w 0x173c1d38528848b 0xe8c1cf85268d17 0x89c14d45278d16 0xfa4209429b8446))) (q (q (w 0x8de11b827c8d17 0x1a360e6813d0365 0x3c2347c1630361 0x7d2348c08b021a) (w 0xe2421d46938206 0x1a5e05b80f08d2b 0x53a34cc3410735 0x50c0df469b827a)) (q (w 0x93612680248d3b 0x9f234fc389087d 0x5440fb46a18042 0x6440c984cc8d47) (w 0xc6418e85988d4b 0x1aa602780f48d4f 0x1aae01980350709 0x1ab601780310709)))))) (q (q (q (q (q (w 0xdfa357c19303f1 0xe3422346b1871a 0x1ad615a83f68d67 0x104a35bc2b90899) (w 0x48c34e46b987ce 0x54c255469d837e 0x1aee0aa85298a52 0x11a2294c5e30a51)) (q (w 0x6542b9427984f2 0x1af618b8468832b 0x9fa35fc3890779 0x136213fc3b50466) (w 0x8c16b46c1839a 0xacc11646c3803e 0x159402786568d8b 0x1b1e11a82d68caf))) (q (q (w 0x106a364c13d0a95 0x58c1ea46cb87f2 0x12fc259801287ab 0x176013805c8967) (w 0x11141fd46cd808a 0x1b3e0d48202888b 0x1b2e20d83430d95 0x622368c04501e5)) (q (w 0x59c0df46d382ce 0x1b5e1f684468dab 0x1b66237847d0ae9 0xc5236dc23f0475) (w 0xcc2189c313044e 0xae41ee43158516 0x1b7e0e2862a8dbb 0xf92335c3b10cd5)))) (q (q (q (w 0xff423246e182ce 0x1b9623784648dc7 0x10dc33946e78632 0x1ba61ec83f68ce7) (w 0xe6a375c47703e9 0x11ec232439b84ca 0xe8414182708ddb 0xe7c1c483728ddf)) (q (w 0xd941e74373884e 0x46410146f188ce 0xe6e1cd83c88de7 0xcc237ac25106ed) (w 0x5401346f7850a 0xb5a00ac06100be 0x119237cc3230466 0x44c07a46fb8752))) (q (q (w 0x1bfe0b383de8dfb 0x13be29284ef0255 0x1496022811301d9 0xcb2380c3050659) (w 0xc0c196470385c6 0x11408b80ec8e0b 0x1c260ef82028e0f 0x1bca385c3090659)) (q (w 0x121c10c470d83b2 0x121e01183588433 0xcba387c3b308d1 0x10a423242818502) (w 0x1c4e09f86148e23 0x1c560e680b50361 0x1c5e167802105a1 0xcb238cc1090659))))) (q (q (q (q (w 0xa0c1de471b8206 0x1c7e16c832c8e3b 0xb0a390c31905f1 0xeac23442c38636) (w 0x1c9614183288e47 0x8ea393c3b108d1 0x1ca61ab83590046 0x106a395c36d06ad)) (q (w 0xc0c390472d86ca 0x1cbe05982fa8e43 0xbda398c303065d 0x1cce16782d70122) (w 0xf3239ac3fb07b9 0x2d417e47378522 0xdc12b4739886e 0x6ea39dc37f06fa))) (q (q (w 0x1cfe05d873d83b2 0x3d23a0c3650791 0x1d0e23380f1005a 0x9ca3a2c05101ed) (w 0x6440fc4747845e 0x61400f81828e93 0x1d360cf841e8e97 0x5c203dc06500f5)) (q (w 0x4840984171824a 0xa9e10a82a68263 0xfe21fbc34307ed 0x49c19b43f98686) (w 0x8ee108823a866f 0xaa20b7c12502dd 0x48c0a042a9842a 0x50e09181428283)))) (q (q (q (w 0xfd212bc21304ad 0x4940b643f58686 0xfee1a183fa82db 0xe620a2c1230289) (w 0x84c12c43998682 0x179610985e484b3 0xe521b6c33f06d9 0xd041cb43958682)) (q (w 0x14a60f78528872f 0x1b6a35ac3430d69 0xd0c37446db8422 0x111615c84448dd3) (w 0xfaa1b1c33906c5 0x674325433b8676 0x1b1e19186c687d7 0x18622ffc4790bfd))) (q (q (w 0x11e418a41e383c6 0x1a36215868c8c33 0x183a373c4290dcd 0x10a417c46058c0a) (w 0x1d3e23e832c8c1f 0x1c123a8c31d0661 0x11e41dc47538632 0x1d5e18c82fa8eab)) (q (w 0x184a3acc40708c9 0x14095461388ee 0x10262468408800b 0x4a090c1210025) (w 0x48c0094127824e 0x49609280128247 0x4a246c50d0025 0x1344009450b8a16))))))) (q (q (q (q (q (q (w 0x1436288801289a3 0x4a283c5070025 0x2c0954013892a 0x3e007812a8017) (w 0x1412095c4fb0255 0xcf419b44958b06 0x13ee15886e8866f 0x49a222c3430889)) (q (w 0x160c0954127842e 0x12362c6848c8257 0x1342282c58b0a15 0x164428644d189b6) (w 0x141e2c3850689b7 0x78a009c49f0025 0x76c32641e388e2 0x142e0f5868c893f))) (q (q (w 0x1812286c31d0ddd 0x11bc3a9451188ea 0x19ce18f86728c0b 0x492346c07107bd) (w 0xa9a374c00b000a 0x1192346c3dd0d1a 0x94417c46ef8866 0x1d4e00c80a085f3)) (q (w 0x1d6e004806f0d39 0xbfa3aec1c70c55 0xabc36e42ff84a2 0xf7c15883e48dbb) (w 0xdce12883728ebf 0x11a2377c3a50ddd 0x1a641e44761875a 0x1d8e1da84688d33)))) (q (q (q (w 0x4a23b2c0bb0375 0xfbc39641d583aa 0x1d9e097812087df 0x2e4079802901ad) (w 0x26404981268ed3 0x1db603582a68ed7 0x50a3b7c12f030d 0x3cc0df8771805e)) (q (w 0x1dd60eb81f68ee7 0x6123bbc0030189 0xe6a3bcc1690126 0x5842f8439b86ca) (w 0xd9435183ce8be3 0x1dee15282d68d47 0x183a3bec23905ad 0xebc234460f84a2))) (q (q (w 0x1e0605a82fa8eff 0x11923c1c42f0dc5 0x12407a47858742 0x1e2621684648f0f) (w 0x11923c5c15f040d 0xe64223478d885e 0x18c03c478f87e6 0xb5a031c0df01b6)) (q (w 0x40c3a74791803a 0x1e56142832a8f27 0xb423cbc29d05f1 0x8b23ccc3250116) (w 0x11a23cdc30b061a 0xa7417d479d864a 0x1e860ae82048f3f 0xf2a3d1c32505a9))))) (q (q (q (q (w 0xb523d2c3cd048e 0x8e404747a78116 0x17a61d885e8811f 0xec43d4c33506f9) (w 0xfc415083dc8f57 0x1ebe04882d48f5b 0x1df230fc3ab0c3d 0x4a4244477d813e)) (q (w 0x1ec611882ce8913 0xd6234ac3e90d29 0xcc23d9c35f0482 0x97439d47b58506) (w 0xb5239dc3350f52 0x5bc0df47a98472 0x4fc05f81bc8f6f 0x1eee03681848f73))) (q (q (w 0x187a3adc0710eb5 0x59c0c1461f86ce 0x1efe12882708f7b 0xcba245c1290915) (w 0x57410347c18612 0xa0614086a28f87 0xcba351c09b0f51 0x8c09847c58506)) (q (w 0x6223e3c35906ae 0x26409787c982e2 0xe6e1d6839a8f97 0x1f3611882e905a9) (w 0x1d1a3e7c2d9083d 0x1d1e07b82d50082 0x8b22f2c2ad0bc9 0x1ea23e8c2e905ca)))) (q (q (q (w 0x8fc39447d3813e 0xbbc11647d586ae 0x68c10347d785e2 0x7c0c081308fb3) (w 0x8c421182d506b6 0x1f6e0b281888303 0x61a3eec3250e4d 0x3c23efc4190692)) (q (w 0xec43e347e18166 0xa0c1c487548fc7 0x1f96084874e8eab 0x6ea3b7c08d0edd) (w 0x77418847e782ce 0x1fa61f686d70892 0x1fae025810f01e5 0x1fb61da823306ad))) (q (q (w 0x1fbe21181a10f8d 0x19223c7c78f0459 0x88c18847f187d2 0x1fd60ed81b88fe7) (w 0xcea3fbc01b0261 0x25c168433b8916 0x103c1dc448b854a 0x94c14647f98876)) (q (w 0xa3615282d084a7 0x6123fdc1110409 0xd943f747fd8112 0xda420d47ff88ce) (w 0x200e15682a89003 0x1be2402c3230ec5 0x1caa033c06f00ce 0x11a2403c3570496)))))) (q (q (q (q (q (w 0xa7c16248098646 0x1e9e2f587a6858b 0xbf2405c09301e1 0xa0c1df480d860a) (w 0x204615a83f8901f 0x22407a4813883a 0x117c22a868a902b 0x206602580f4902f)) (q (w 0x1ae00f806b0241 0x1d3a40dc4330a81 0x4ec0a5481d8606 0x2086184874e903f) (w 0x151a411c0f90c31 0x55430941998332 0x151c17184b68c27 0x209e04584b6904b))) (q (q (w 0x209a414c305065d 0x209e2a3864705c6 0x17ca415c3350709 0x1b1c11a82d5055a) (w 0x1afe1cf86be905b 0xc6e170831b0661 0x7da34fc4270d3d 0x5d421e482f82aa)) (q (w 0x1e4a0bac1d103ea 0xa441c94831860a 0x20ce37b85368727 0x1d5a41ac2a50df1) (w 0xab41ee4837860a 0xab41534839856a 0x20f6193870e9077 0x19023b6c2ad0ed9)))) (q (q (q (w 0x95a41fc0c30182 0x21061c2837f04be 0x1192421c16b0375 0x93c00a484588fa) (w 0x11e4194406180c2 0x10ea127c283063a 0x1fe4127440f881e 0xa0c1ce854708f2)) (q (w 0x7416a424f8712 0xec42a0443b81ea 0x1262127c24f0ff3 0x79c29881171046) (w 0x150c1d788329047 0x3e408b84991046 0x50a411c1e70a62 0x1fe2419c1b90186))) (q (q (w 0x1fe61d685430d3e 0x211e0de806d0371 0x142a162c4030589 0x94417e450b816a) (w 0x212e19983769093 0xb5235ec3b50d79 0x492426c2cf00d6 0xdda427c0690032)) (q (w 0x96c14a4377827a 0x214640182d484b7 0xf92034c0690249 0x179416a485382da) (w 0x56c3ae427d84fa 0x4c6098835e8bcb 0xb5a42ac1090989 0x3fc36f427984f2))))) (q (q (q (q (w 0x1b1c15682d481ff 0xed411b4235846a 0x1b7e0a08384846f 0x12ca42bc09501e1) (w 0xd7a42cc4c3012a 0x8cc098485b8466 0x217e132831090bb 0x172a430c44b0892)) (q (w 0x5543a448638d12 0xcf419f87ec8e93 0x9fc13e86f890cb 0x90416a427d8466) (w 0x10c0a642418496 0x21a61d586de90cf 0x6ba353c6bd0d4d 0x13ec22446bd827a))) (q (q (w 0xde60de81bb06f2 0x21ae00d801d06bd 0x21b604c80930c51 0x28600080090141) (w 0x1a2437c86d01ed 0x21c60c381830132 0x21ce04180870a05 0x8da43ac0410299)) (q (w 0x2e40794237809e 0x21e61f686fe90ef 0x9741c181b502d9 0x6d61c884470892) (w 0x6d410a87d10d19 0xfb41ef83dd00e2 0x1fa40b6487b9072 0x6d441c887b0682)))) (q (q (q (w 0xfb41ef83dd00e2 0x106c19f86e8836b 0xf7410a8071036a 0xe120dac3ed07be) (w 0x166212fc37f04be 0x11e43da43858c0a 0x14ec20385a68f6b 0x20e604581a48fd3)) (q (w 0xeec14181550ac9 0x1424643bb8772 0x13d243dc5c90016 0x155c005887d800a) (w 0x2c002850290ff 0x145e0f585169103 0x13ba441c29f0ead 0x21fa442c64b03da))) (q (q (w 0x7a428b487f801e 0xd0c115868c83d3 0x1aa619386a88a2f 0xaa2443c19d1109) (w 0xc1c34f4889855e 0xae41fb488b83ae 0x13e2446c44d0892 0x15ac002800b001e)) (q (w 0xf7c3af83fa911f 0x1806300854a9123 0x224e04180c101ed 0x62244ac2510ad1) (w 0xa14197489780da 0x30406184f89133 0x118414287be9137 0x1ecc11d446188c6)))))))) (q (q (q (q (q (q (q (w 0x221e443888e8f7f 0x1e1a44ec33506bd 0xabc153489f8226 0x2286192844b07c2) (w 0x6ea35bc6b707ed 0x79c27748339066 0x148a443c8871147 0x118424c48a5860a)) (q (w 0xfd635b83f4914f 0x1ade142828b0b3d 0x22a6181830509d9 0x11a2455c1210311) (w 0xb5c036818906aa 0x274192851f00de 0x20de22d8836915b 0x12c2457c52309a6))) (q (q (w 0x1312458c4eb05c6 0x1802459c5bf05c6 0xb8c38046018c16 0x12e426b85550abe) (w 0x182e443846308aa 0x182c380c1eb09dd 0x3e405c8601033e 0x22b4192802d01ea)) (q (w 0x115437b460b813a 0x2d441b46f788c6 0x20de0f5852309a6 0x157c456c2e30ded) (w 0x22d625c85510936 0x12d424b88ad0cb1 0x14445a81eb0a56 0x27419282d50466)))) (q (q (q (w 0x1be414e88368cb3 0x125c37b8520906f 0x7ae04e883703d6 0x91224bc6f91169) (w 0x17fc2ad4245875a 0x125c15682f7048a 0xb640f584b90936 0x67c0ff81170cb2)) (q (w 0x3c407c86010222 0x221c231860b0c2e 0xdb20f5c09d064a 0xd6c1af8241075a) (w 0x1df411c818907b6 0x27419287cb025e 0x18020f5c1eb0006 0x14da0f5c1eb033e))) (q (q (w 0x135a0ffc541114e 0xe341e54241860a 0x7a60f581e8848b 0x146224bc0b710ad) (w 0x215a0f4c1eb03d2 0x21420f5c3250182 0x16fa28cc6c30046 0x7fc29d4521915a)) (q (w 0x17fe04e851e83ff 0x147a305c8a3111d 0x27419280450092 0x74428877c8cb3) (w 0xd7237bc0c30a3e 0x67c442435d8762 0x7fe02181fe8efb 0x14da41bc01d01ed))))) (q (q (q (q (w 0x7fe0f6849903fe 0x20da42bc0690e89 0x182a41bc3250136 0xf6c1ad477d8efa) (w 0x131429084a49147 0x7b429d45218b32 0x1b5415448a78a46 0x185c17b802f05a2)) (q (w 0x2c06182250456 0x22b6192809d0a3e 0x209e0f688271045 0x120624081ed0c81) (w 0x209e2318455104d 0x134c29588a50e05 0x11a407b8827096a 0x120406181bd005e))) (q (q (w 0x221c2318455115a 0x3e43be81e9064a 0x209e30581fd0222 0x1be60dd80710df1) (w 0x1524381c3090e05 0x7b425b84d50a8e 0x3e4443846308aa 0x3dc37c8050914b)) (q (w 0x209c00480c1012a 0x7f408b81e9064a 0x1c0c29546f98c16 0x115425a84d30a5a) (w 0x3e43be888708c6 0x1b4a269c60b0222 0xc242e0452d825e 0x1482381c8a909c2)))) (q (q (q (w 0x20dc05987030eae 0x116c15482ad05aa 0xc08b80f9110e 0x134c452809b0a5a) (w 0x1be4192877d0222 0x148614e81e90c16 0x1c5c16c87030659 0x3e423184550a42)) (q (w 0xc9430586f90222 0x117c22a84128a43 0x1d5e17188168827 0x148436382350551) (w 0xc9426988a50a5a 0x182c088877d03d2 0x8d637c809b0006 0x1ad417b82b30895))) (q (q (w 0x1c5c16b86d3047e 0x89400244d38d86 0x1b0e156852185ee 0x62444484fb0895) (w 0x1b0c16a80230da6 0x26c001832509a6 0x7b441288228047 0x50a231c46308aa)) (q (w 0x22bc05981bd06f2 0xacc1884379853a 0x1124225871704ca 0xb8c20983e706f2) (w 0x8c23184b50a56 0xc94443818b08d2 0x182c0fe81110efa 0x7a411a86f90002)))))) (q (q (q (q (q (w 0xaa436981a88047 0x6c16b82d5055a 0xc9404d80f5003a 0x17fc240423583d6) (w 0xbc0de42ad864a 0xab21bcc0c301e6 0x221c0ed8379046a 0x7ac3be860b064a)) (q (w 0x200a11ac1e90046 0x1b3c16b82d50a5a 0x7ac3be860b110e 0xc9404d80f5003a) (w 0x1fe2231c1e90046 0x7b426a8549060e 0x11a40c488a709de 0x118c0db81c108aa))) (q (q (w 0x3d4078801b0176 0x7a401183250136 0xeac2a14455846a 0xc1c22d81ff049e) (w 0x7b42a488a709aa 0x13427781ed09e6 0x3cc1bc81d9008a 0x30c078809d08d2)) (q (w 0x182c19281eb055a 0x8c22a82350efa 0x213c0dd402383d2 0xfb422441e981e6) (w 0x7a61bc81e883ff 0x3b211ac2650731 0x1cc2127c0c10106 0x8d422542ad8516)))) (q (q (q (w 0x98418842358892 0xefa1ccc2b90f36 0x88414c44558746 0x11f40fc4297852e) (w 0x11241cc844c8533 0xd941d683ca8733 0x118e21b878088b7 0x8b2240c6a70fc9)) (q (w 0x1a9c40e44b58526 0x1064125836c89a7 0x92c11f85e88833 0x11bc23a85e089e7) (w 0x14b60cf818289f7 0x21c2361c19f0845 0xb8426646c78242 0xb8c26146f985be))) (q (q (w 0x24c44b880a8987 0x1be426185b08e2f 0x1be618284628987 0x18a2398c2510ba9) (w 0x30c060877d8a3e 0xef23c0c09d0c2e 0xbd420d415b82b6 0x8941a1822b067e)) (q (w 0x150c14185368ff3 0x203621b880c902f 0x119240ec47908a9 0xe9c3044823874e) (w 0x209608181f68c13 0x85c19b4827838a 0x1ae10a806a866f 0x22223b6c2cb0ed9))))) (q (q (q (q (w 0xeb43a0483780de 0x213e04e886c8e83 0x9fa30bc3250c2d 0xc9c11b427f8646) (w 0x1d76238875c846f 0x1afa3f5c3270fd5 0x3c37446bf88da 0x1fc623587f08dd3)) (q (w 0xb1234fc46d0d3d 0x21c44f431f863e 0x9161d5824490db 0x1c5242dc3b510b5) (w 0x185c43747158852 0x1f1623c87c490df 0x1f2a39ac65b0e69 0xc943d347cb8006))) (q (q (w 0x179623d85e48f4f 0x1d2213ec32304f9 0xed442e474983ca 0x2086081882090bb) (w 0x1b8a366c0010d99 0x11e43c246e388d6 0x222618c832e8f0b 0x52a0bac47102e9)) (q (w 0x11e41dd489783ce 0x20b6003882c8777 0xcc2445c47b1115 0x79c2fb489f88ea) (w 0x1d1e1928746914b 0xcb2140c3ad0501 0xdc12b48a78632 0x1ba2454c37d06fe)))) (q (q (q (w 0xc743e246e98256 0x22b61d287548f8b 0x1ed2418c3191061 0xed413e47b5863a) (w 0x1d2623d874884fb 0x1b323c0c3250f01 0x109437146cd822e 0x1bd61d286f48dc7)) (q (w 0x1bba18ec31d0f09 0xec439d46ef8642 0x1e1623787c08e77 0x20b21ddc3a30775) (w 0x11ec45247c18646 0xa0623e8280905b 0x1e4243fc55710fd 0x121c11d47918032))) (q (q (w 0x1dfa243c5e9066a 0xa1425745e9864e 0xa1426e48a58b4a 0xd0445448af8926) (w 0xd041e548b58452 0x640c343cb867e 0x22e605b880a916f 0x136245dc06f07c9)) (q (w 0x1ecc1b648bd81fa 0x1eec405436d86b2 0x1b7434648bf8126 0x230e183869e9183) (w 0x502462c08901e1 0xde1bf837d006e 0xd8a0a0c1110e11 0x54435f43638912))))))) (q (q (q (q (q (q (w 0x1c2635c84488913 0x1072463c3050cd9 0x3c26d48c986ca 0x172c465c0050016) (w 0x1efe3df835e919b 0x197a3ddc0930f75 0x1c314884f064a 0xf1e1e3837c919f)) (q (w 0xb42468c6b90895 0x4427a48d38562 0x235e0b3889091ab 0x173246cc2870d7d) (w 0x236e2e585c907d2 0x136c31983e910f5 0x236c002800b001e 0x2c007812691b7))) (q (q (w 0x48246ec33d000a 0xc0c34f48df801e 0x238e18487c491c3 0xcba472c1d70d3d) (w 0x1ba40df48e78206 0x23ae1d8838091d3 0x612476c1c10d3d 0x23be0b387bd003e)) (q (w 0x1b12478c6e90309 0xb4416b865f047e 0x22de00d88b68d8b 0x6121fcc16707f1) (w 0x204c36148f3812e 0x204e16f832c8d87 0x216247ac4290879 0x12ca42cc2bf0136)))) (q (q (q (w 0x14263800b001e 0x1d6c1f048f7898e 0x2c002850691f3 0x48a47dc5c3001e) (w 0x224247ec00f000a 0x24060cf88ff91ba 0x3c005800509f9 0x1c040d949038b36)) (q (w 0x11241e2841c920b 0x18263808608878b 0x192a1e2c3c50401 0xd943e349078306) (w 0x237448381771213 0x2c002812b0242 0xf141a186e9001e 0x240c3ca8012878b))) (q (q (w 0x1a9c007800b000a 0x108c18080f905b2 0xf0422688630406 0x5741e283c3075e) (w 0x23ea1d7c40b0402 0x1c041d584ef0d7a 0x1af21e1c1630862 0x13bc0b184310e02)) (q (w 0x7041e186b111f6 0x21ec09181db10fe 0x1446e86e90cd2 0x102c431800f0016) (w 0x48448383af0256 0x2c374800f000a 0xebe095840b10c6 0xdd21e1c3ed0839))))) (q (q (q (q (w 0xdd621a813d074e 0x1a3a0d9c4350365 0xeb43e343c58862 0x2374358c3650d1f) (w 0xebe1d78795833e 0x1562483c1db0891 0x5ea485c431085a 0x11920bdc163080a)) (q (w 0x3f4248490d88ea 0xac01e490f8202 0x4a06cc0df01b2 0x1a9c19440df8016) (w 0x244e02182709223 0x119243dc00f10f5 0x1c040d849158d4e 0x246615a83fa922f))) (q (q (w 0x16ba1eac29f07a9 0x1f3a48dc405080e 0xcfc20d47cf87ce 0x178c2b7491d8686) (w 0xe9c2ce491f8d76 0x11dc2ec49218752 0x87c39a492388f6 0xbf2492c217042a)) (q (w 0x7440ea4927886e 0x7560f480f083a3 0x103c19441e98176 0x1fae05d87ea881f) (w 0x60a494c0b708fd 0x21ac3df492b8dd2 0x11561b08454925b 0x7d2368c0b90da1)))) (q (q (q (w 0x115c21e440d881a 0x4440ea440d881a 0x7d2497c1d90176 0x1c0423249318e02) (w 0x24d638089149267 0xa9e1f2875f054d 0xab23e7c7cf0879 0x73448b42ad88da)) (q (w 0x24e61eb8356926f 0xa4c3eb83ef0459 0x7da1f7c6f10522 0x1f142cb46f188fa) (w 0x181c1f784689277 0x17ba49ec57d0b52 0x11f4413493f8e02 0x250e21889329283))) (q (q (w 0x112a1e2c7010789 0x20a42d3494587da 0x5543ae482989be 0xdd61288374928f) (w 0x1c040f181790291 0x5e638088228293 0x5b20f1c3350369 0xeac1e6482380e2)) (q (w 0xcdc1ad43cd871a 0xccc37a435d86ba 0x1efa37ac1691122 0xa4425a47bf866a) (w 0x12d623e862a8523 0x1e6a2d7c3fd0b5d 0x19441e189450496 0xd9c14983ce8497)))))) (q (q (q (q (q (w 0xda417884228527 0xe1c1ba43678342 0x225e0218896879f 0x16e24a4c19303e9) (w 0x13524a5c4270852 0xa14336494d8326 0xcb416f85a30cdb 0x254621285bc929f)) (q (w 0x254e1ff84030bb9 0x140a388c3a90e21 0x2c45549558c0a 0x1ba4095800f000a) (w 0xb6c14482189157 0x5640fc421985ba 0xc0c47a4159831e 0x101c2018544831f))) (q (q (w 0xb6e21489508513 0xb7621384250ba1 0x13ba47ac7c50b9d 0xa042cf49518752) (w 0xcba4abc3a90746 0x10bc2e049598e06 0xb7c256495b8bbe 0x167a4a7c94f065a)) (q (w 0x18324aec3a5073e 0x150a306c4eb115e 0xa0c25548af86ca 0x256a35bc6b70942) (w 0x160c39442db85b6 0x160e19e8225067e 0xcc418182850b31 0x66425b495b865a)))) (q (q (q (w 0x65425d41998d4a 0x248423241958d4a 0xd9421146a589de 0x108c15a83f892bf) (w 0x23f21fcc3651192 0x7fa47ec12b0016 0x1ba242fc94510be 0x23743344961923a)) (q (w 0x10bc21985d092c7 0x207e40f81bc92cb 0x259e2ec838d0ba5 0x21ea4b4c1930bed) (w 0x23f41bf496b8b92 0x1c721bfc46711ba 0xe443eb471d82aa 0xd04374496d842e))) (q (q (w 0xe8c1c6859e92df 0xcc24b8c3a91242 0x1e342eb49738d6e 0x25de0f1892092eb) (w 0x25e62cc84330b39 0x192a4bdc5b70dd1 0x160c374497d880e 0x23f24bfc2bf08ce)) (q (w 0x260615f84670b06 0x6fa44bc153112d 0x394193897f1302 0xcae16c832a81cb) (w 0x18324bfc47d111d 0x167a306c94f060a 0x60a4a7c3a90746 0x2606002800b0242))))) (q (q (q (q (w 0x260e2b280430939 0x193c4c2c6e90375 0x26261888638930f 0x22ac4c5c2290456) (w 0x263e1d48902931b 0x1292444c3031111 0x1ea4c8c4af0606 0x75c2ed4993857a)) (q (w 0x434414499589ce 0x3e42cb84a3050a 0x20a619280e5064e 0x20a423e83250acd) (w 0x25242ec40e581ca 0x39608980e49053 0x135c2ad81d70501 0x231c2aa42818ac2))) (q (q (w 0xa14463c10d09ae 0x252607c85510936 0x4340a9882709b9 0x13824cbc3a90942) (w 0x54c232843701fe 0x17bc25240ff880e 0x3fe277840701fe 0x126426a8153104d)) (q (w 0x265c277810d01fe 0x180427f83271292 0x3fe23e80e509de 0x169426e830912ad) (w 0xa4c24349498752 0x3fe08980fe92af 0xc9c342893f0ad1 0xf542b8493f8a96)))) (q (q (q (w 0x1cb22b8c3e707da 0x18c418285710656 0x1594142810d09b2 0x19dc23c856f064e) (w 0x127449f844f0db2 0x14c431f84ff01f2 0x44c07280ff0a96 0xa1407c88c681ff)) (q (w 0x13fc24d83270aa2 0x4cc0cd432b81ca 0x7e40a681cf03a6 0x20bc140413383ee) (w 0x135c2b0830903ae 0x73e089832a8337 0x92c17782170d19 0x7de344865107da))) (q (q (w 0x1372125c113132d 0xa060e2849310ce 0xcae2cc80b509b9 0x245a140c2810c55) (w 0x124c25281c5016a 0x4b40b0828102a6 0x4340748187030a 0x684193824b01f2)) (q (w 0x13bc30080ff039e 0x10c099428181ca 0x14042cc84a502a6 0x10dc08684e10b6a) (w 0x5dc07c80a30502 0x73c193824b0816 0x394277860101fe 0x10ac2e041cf8226))))))))) (q (q (q (q (q (q (q (q (w 0xa0616f88308497 0x17ba227c67908c9 0x20c42cc450187fe 0x168c16f810d09ba) (w 0x44c30685548ae3 0x12922dac0f9021a 0xa0625684930502 0xa14288882709d5)) (q (w 0x16d42b8810d0502 0x180427f81cf064e 0x1292140c11301ca 0x44c07c810d0c1a) (w 0x13bc193828102a6 0x73e23e81cf09fe 0x15a424e83050cd9 0x434089856509b2))) (q (q (w 0x73c27f80f9064e 0x14461c6837e8503 0xe041e687a504b5 0x15b212dc467071a) (w 0x4ec0a8825b027a 0x4b4021814f029a 0x44c2b28187093a 0x6842b7832701d2)) (q (w 0x114c36c867708f2 0x3fc0e7854b0502 0x396072860109de 0x3fe26a840109d5) (w 0x2112072c32501c9 0x4a410c41cf880e 0x1ba447e81b88253 0x1944177885e8433)))) (q (q (q (w 0xbc4243881084b7 0xd9423388c90846 0x25240eb85a48503 0x10b42de42f189ba) (w 0x23fa1c0c9650b72 0x17dc4ca445382ce 0xadc03d448783ea 0x185203dc0b10156)) (q (w 0x37a2b8c1bb0f72 0x1ea06fc005001e 0x2343a58187002e 0x119c46e8908802f) (w 0x8b41b5842280f7 0x844098408d8fae 0x119c10b800706d7 0xfcc1b3822c8b6b))) (q (q (w 0x68434487d7083e 0x17de374898087e7 0x92a300c00d11a9 0x78c2e7424b886e) (w 0x1682306c5db0bae 0x119c1c9462b87fa 0x18c623b89688727 0x1662336c73b0899)) (q (w 0x79c422472d864e 0x1dd23d2c3a90e97 0x21cc07648118206 0x1382413c0bb0f72) (w 0x1f543ff485f9022 0x11f43f4846490cf 0x13bc39683a903ce 0x209c43585708fd3))))) (q (q (q (q (w 0xcd42c084670176 0x21cc3ba84e090e7 0x17040f3847d0216 0x209c02485708eeb) (w 0x217c2b8c5810176 0x109c2dc8775094a 0x11f42aa85c105b6 0x39427787e903ce)) (q (w 0x181c3d2872c8eeb 0x209e0f387588fd3 0x1ee4076808709f9 0xbc23dcc24f0176) (w 0x15443dc84dd0206 0xbc60f383a91242 0xc9c17881e7039d 0x204426f41cf8082))) (q (q (w 0x73e0e784fe90bf 0x1352439c0bb1309 0x14fc23e88731022 0x73e0f381cf0a92) (w 0x73c27f87590a5d 0x13bc0f3847d05e2 0x73e193804101ca 0x1ee416f882109b9)) (q (w 0x24842cb85a50b46 0x79c23247b98752 0x1ee4303874a9023 0x1542410c041064e) (w 0x181c41086fb8df6 0x79c23e8327039e 0x18ca0e7c0e509de 0x143194821810e)))) (q (q (q (w 0x2082439c5cd0186 0x93c0de80ed027e 0x4fe2ea824f10e6 0x73c21484330ac2) (w 0x73e3ba80e50082 0x207a410c4290e95 0x101c42f88738176 0xbc40f3847d1042)) (q (w 0x263c0a5485f864e 0x217c07581bd0276 0x208209dc32703ce 0xea4439485f8752) (w 0x4ca439c3270a6e 0x28c43984d50206 0x14f420581e708fa 0xc9c29b83a909e2))) (q (q (w 0x207e075881e8267 0x2082099c13b0265 0x4ee30383270f72 0x119c19a886b0e25) (w 0x1c4c34585a08e27 0x14dc2d182df0326 0xea449085970af2 0x6f4232860708fa)) (q (w 0x181c09d80eb0376 0x11f421483270266 0x1dd407284ef03ce 0x10cc4134133839e) (w 0x169409f83a908fa 0x207c2d98549064e 0xc9c2d283a903ce 0x1dd407284ef0266)))))) (q (q (q (q (q (w 0x10a437d4133839e 0x14bc2b08407064e 0x11f43ba813309fe 0x2282099c4ef03ce) (w 0x119c420413b92de 0x40c0858492827f 0x394127813a839f 0x6ea09dc1ff07da)) (q (w 0x7fc09d80eb12de 0x4fc00281268277 0x193c0de88470186 0x15e4336424f864e) (w 0x23f2336c3a912e2 0x156a127c24f0c9e 0x11f41c3838d0e3a 0x1e342ae468b8752))) (q (q (w 0x79c23e844f03c6 0xea42aa852f080e 0x15441d4844e8df7 0x1a2c384444f864e) (w 0x64c16f868b88fa 0x101c19385510abe 0x154437d844f0a5e 0x13fc2978407064e)) (q (w 0x79c23e81330c9a 0x1a24478413389de 0x253a227c0890342 0xfe616d846507f2) (w 0xc9c326c9210e95 0x254c2d785b08df7 0x224419e88aa8b5f 0xc9c4c745b182ce)))) (q (q (q (w 0x79c23e870988ca 0x2242d882db0e27 0x113c04485b10b5e 0x1dd609781268b63) (w 0x193c3c6c0891155 0x66a2d8c4ef0b62 0x79c23e84d70206 0x155c3bc85f68337)) (q (w 0x18060d0876f0c02 0x1e9430084030ab9 0xc9c2a884ff09de 0x180609985b10cf2) (w 0x18043dcc55308c9 0x13bc1d481e708fa 0x16c419385510cf2 0x7dc12d46018266))) (q (q (w 0x3b212dc55d03ef 0x1de427a80b90d5a 0x66c2ae83350ede 0x119c0d087110806) (w 0x154404481e708fa 0x1ee42aa8561064e 0x79c23e85610852 0xc9c2a883a90aaa)) (q (w 0x1e94217825a8337 0x1542356c5550342 0x21f2388c3270f4a 0x1c6a3d2c5570172) (w 0x11f43d284d70482 0x21d407642418aaa 0x61c3bc812d0482 0x15441d4808903ce))))) (q (q (q (q (w 0x62c3454241864e 0x1c44217855d0482 0x1554356855f05be 0x9060cd83270aa2) (w 0x154c20181a104b5 0x13fc300819b0482 0x39427781330b62 0xe3c39b4133864a)) (q (w 0x101c377419b88ce 0x173c2d6859f0b76 0x5540f3847d0a86 0xfbc10b89088483) (w 0x246c49e84a284b7 0xa22251c467080e 0x128c29c849904b6 0x119c12083cb0df6))) (q (q (w 0x906193815302a2 0x96e2ed84270b9d 0x252c2e084330ba9 0x1bba120c2410b63) (w 0x173c2cf85bb1236 0x119c48446018a86 0x90409d83370c02 0xc9c0aa81e708fa)) (q (w 0x128c232413b89de 0x4ec297855b0cf2 0x5540a881e708fa 0xc9c490813302a6) (w 0x181c422413b89de 0xc9c303864c8483 0x10cc2dd46018b62 0x1ba4419464d8b9e)))) (q (q (q (w 0x206c29d468b8c9e 0x13bc34586008d5b 0x180433c88448c03 0x79c490813b0c0e) (w 0x16b209dc32709de 0x11f44a785430eb2 0x1ca2300c15503ce 0x116c14981bd06f6)) (q (w 0x15e425080eb06ca 0xc9c23383a905e2 0x12641b2895681d7 0x119c3a584a30512) (w 0xc9c300815302a2 0x14e4251884485e3 0x79c30080eb05e2 0x3ae193815302a2))) (q (q (w 0xbc62ed84290b75 0xbc423383cb0431 0x3ae0aa815101d6 0x11f44a782f108c9) (w 0x866303815503ce 0xbc619a86e90ebd 0xfa40f8c1f10c91 0x8b417885a1070a)) (q (w 0xc0c16f819b0526 0x15e42d285a30942 0x54c23e83a90b2e 0x119c0a882190796) (w 0xbc6178822c86f7 0x79c3f4837b0481 0x1384081870a8483 0x16fc252857105be))))))) (q (q (q (q (q (q (w 0xdee23e85c10b4e 0x119c1e5829305e1 0xdec21484af0336 0x86412082db124a) (w 0x4cc0a9815101d6 0x4ec19380e509de 0x66e4a7874a81d7 0x3ae09d824f01d5)) (q (w 0xf341c682470731 0x128c42f8561048a 0x153c2ad85510aaa 0x4ec07585570a5e) (w 0x54c0aa8151064e 0x22aa075c4ef0266 0x4ee04481550b8e 0xfa416f81f1114d))) (q (q (w 0x16942d085a30606 0x11f41d485970b32 0x5441e5878c83e3 0xaf4057421988ce) (w 0x6843eb808d083e 0x4cc10c813a811b 0x3ae19280eb09de 0x4ce2ce83890b3d)) (q (w 0x2c47e88dd027d 0x10a42db813b864e 0x138209fc5151296 0x4fc3894219904a) (w 0x2534275413f89de 0x14ec0c985be8483 0x14dc0c985a2848b 0x93e4be84fe848f)))) (q (q (q (w 0x4fa15ec6450b65 0x11f410c413f849e 0x25844b1421983ce 0x20bc08184e905b7) (w 0x10e40f3847d0c1a 0x139a178c42f0866 0xb643a781030e4a 0x66c23e890305e2)) (q (w 0x6d44b6844686f7 0x139427482f107da 0x10bc1bd8301060a 0x8644c5819b0866) (w 0x66e0ee81c1064e 0x209423e824103e5 0x1f120dac1e708fa 0x66c0da4219860a))) (q (q (w 0x6d20cdc1dd0382 0x66c03d81dd0382 0x258c4ba419b89de 0xcb423e82d912c2) (w 0x139c08181e708fa 0x253c41485f90b76 0x150c27383270206 0x6d60aa81e708fa)) (q (w 0x11f427082450d25 0x9060ee81c103ce 0x2c002800f09a1 0x119c0a883cb05e3) (w 0xcb416f88ca86f7 0x9041bd8103060a 0x54423383cb08fa 0x190c349424183ba))))) (q (q (q (q (w 0x6d403d824109be 0x79c23e81dd0336 0x1bc20cdc1c109de 0x66c43f41b583ce) (w 0xc94127813f01d6 0x6140b383f8827f 0x11f40d083270112 0x66e09f84ef03ce)) (q (w 0x145446d818f0b6d 0x2240e084531156 0x4fc075819b08fa 0x774044898c8337) (w 0x21fc09f80eb0336 0x113c33d88aa81d7 0x3ac09f83250112 0x4fe05c852481d7))) (q (q (w 0x92c27781e70e11 0x1d2a0cdc47d01d6 0x3c28242418496 0x1192127c00b000a) (w 0x40c26e437b8496 0x7ce23e81f2870b 0xf9c1ea43cd838e 0x166429b85a10892)) (q (w 0x11641d4897712e2 0x11f440884ee87ab 0x19e40f185bc87d3 0xf541f484370862) (w 0x3ac0d684ff09de 0x1ae21eac19b064e 0x168c123844905be 0x1d2c23e83a912e2)))) (q (q (q (w 0x1c9418088d0848f 0x16ea1f4c2df08fa 0x16dc39683e90a22 0x19e42df824507d3) (w 0x66c1ea8247086e 0x6b427f84ef064e 0xa044a7424581d6 0xdec0d083271242)) (q (w 0x3ac27781e708fa 0x3c0924247848a 0x5840d880b30a4a 0x62c25081850ede) (w 0x22426983cd0216 0x6c60e383270af2 0xcd40d781611121 0x71c0d881f1028e))) (q (q (w 0x1cb42d185a505be 0x119c1d485831242 0x904125832703ce 0x3ac27f84ef048e) (w 0xd9c1cc4147848a 0x112433683f50e82 0x25c4490894f0af2 0x6c623383a90b06)) (q (w 0x16f20f8c3270e96 0x7c421b843103ee 0x25ec0c241f18342 0x19e42df83e90316) (w 0x6c40f8874b086e 0x9140a383270112 0x3ac0d684ff09de 0x6c62338036828f)))))) (q (q (q (q (q (w 0x7c61ee882307bd 0x110c0fbc6e907bd 0x16dc2de83350362 0x1d2c21b84310cf2) (w 0x51c0cd8327131e 0xc9407581ad09de 0x12642da83ee828f 0x119c1e584070512)) (q (w 0x2240d088f08337 0x90623383cb0336 0x1de43ef883b07b9 0x6841f683c30ca2) (w 0x9162a185d70112 0x90620184070482 0xc2c49380b509d5 0xf3c22342478602))) (q (q (w 0x168c12883f1048e 0x1cec3594247864e 0x16fc12385d312ce 0xa4c1c9822d07e2) (w 0x16bc2c885d9095a 0x119c19382410cf6 0x54c0aa815107fe 0x1ffc36d83568483)) (q (w 0x119c19b87cb06ca 0x1b6c49c4247864e 0xd943b788c90846 0xc9c23382470527) (w 0xdee04481a1030a 0x85c006821310d1 0x2341c7845a8727 0x66c044837b0726)))) (q (q (q (w 0x1412046c4670796 0x6843bc876f0016 0x2342e385430bae 0x5540a88403080e) (w 0x51c0d684ff02a6 0x23607284ef01d6 0x149402486f509b5 0x94449380b301da)) (q (w 0xc9c2d185bf027a 0x4ec2e9419b8112 0x16fc25683030336 0x181c31d867b0b5e) (w 0x54c1ff8457011a 0x3ac0a384ff0482 0x2322046c0e509de 0x14440d0824707da))) (q (q (w 0x6b403d81a10d12 0x94442581f080f7 0xfb40f18541027a 0x6b4144853b0a6e) (w 0xc9c203845708ba 0xcdc22a835682a7 0x1a241bf419b88ce 0x16340d083f30722)) (q (w 0xd9c141823b0336 0x6b423e85a10f96 0xd241ee419b864e 0x1de41e186511076) (w 0x6840c3819b07da 0x1ec12281530112 0x91a03dc403080e 0xa4c0d083270502))))) (q (q (q (q (w 0x61419381ad08ce 0xca20a9c0890342 0x71c18182830f9e 0x16842ef85bd0bae) (w 0x1a320cdc32708fa 0x107c20e82ef0692 0x141440784fc83c7 0x2bc0128993027e)) (q (w 0xd5c1b084150162 0x66c3bc81e307ae 0x54c1b3876f0476 0x2240d08187030a) (w 0x11f4233807b12fa 0xc9c201845708ba 0xffc33d88ca80f7 0x3ac27f808d00f6))) (q (q (w 0xc940a380e509de 0xd94233886680f7 0x39600785f6811b 0x15a203dc07b111d) (w 0x1f543f740eb8866 0xc7c2b4413f88ce 0x23417687fe828f 0x54e18284d8811b)) (q (w 0x152a0cdc3ff0639 0x10d42e841e38862 0x17520f8c90b0aba 0x1b8c2d2423b885a) (w 0x7c60f886a48483 0x7c4144832509fd 0xd843aa88ae83e3 0x1ea122c1a30c42)))) (q (q (q (w 0x19fa0f8c1f1093e 0x24842a085d5080a 0x24840f88789048f 0x91429c428189de) (w 0x10142a385370a92 0x2484140828907fa 0x1ec27781f1048e 0x916192891a83e3)) (q (w 0x9142de86ef0ba1 0x7c60f885450b42 0x17542e783af0ba5 0x5040d188cc848b) (w 0x17e439c855a848f 0x2d4406428189ce 0xa041d7855f09d6 0x1ec23a8479048e))) (q (q (w 0x13ec338813e848f 0x4fe23784790b2a 0x9442cf83af0b45 0x1ec192813f048e) (w 0x91419b847508f2 0x7c423c847508de 0xebc2dd424580f6 0x11e4192813f0b7e)) (q (w 0xcdc0f8824508ea 0x2342ed413f80f6 0x11bc23c859509f6 0xcdc09f81f1093e) (w 0x3c153408d80f6 0x10d42ce413f8dd2 0x100446641f18aa2 0x14ea123c3eb048b)))))))) (q (q (q (q (q (q (q (w 0x16fa140c5bf0802 0xa9a144c5d30866 0xc9409f42938dd2 0x142c2df413f91ba) (w 0x157c2e985e109d6 0xd26215855885df 0x15821b3c46f0a29 0x176a1bdc435084e)) (q (w 0x173a1bfc47908de 0x1a621c7c55b027a 0x894114833f052a 0x4fc46e85168723) (w 0xe6637488fe8727 0x23604683250725 0x4f40d781610ff9 0x70433c88fb10fe))) (q (q (w 0x3920d7c19d0406 0x16bc23240e58256 0x13bc08a81ae8727 0x1f0a0d7c07b011a) (w 0x119c1c8411d823a 0x1afa1e6c0e50723 0x4543c543d58506 0xe4445543d7833a)) (q (w 0x67408e8089093e 0x6bc03d808d023b 0x1ba4383849487d3 0x80c00b8185036e) (w 0x21408a808907ae 0x128200bc19d0e1a 0x5a042c59f02ae 0x1ec04681af07d2)))) (q (q (q (w 0x1c042ab80e4811b 0x5c08e81af910e 0x1ec0468885035e 0x23741a081b0802f) (w 0x92c316407b8276 0x256208ec465011b 0x10ac2ef41af8d6e 0x10942ae41b18862)) (q (w 0x24320d8c1b10ac2 0x6de29b85a30802 0x1292125c28108c9 0x237445a43d78852) (w 0x5c1f4c4670276 0xf5e1eb84ae802f 0x14121f5c3ff0b45 0x10a42db43ef8746))) (q (q (w 0x5e193801687e3 0xfce26581090add 0xfd62a184010bb1 0xa4e00788dd0525) (w 0x93a1fcc00f1101 0xb8c2d1424f8b8e 0x10cc424441d8982 0xfe62db83f8884b)) (q (w 0x1242215c2e30abd 0x107414284ad05c6 0xe4a142c32d065e 0xebc09d813f12ca) (w 0xa0c180824f0c72 0x13fc1708331065a 0xc9400b88f707f2 0x21fa09fc3271206))))) (q (q (q (q (w 0x10b63808393893e 0x10b4193898f027d 0x37e25380de827f 0x13fc1fc850110fd) (w 0x263c0cf8325119a 0x2ec4c3442d864e 0x10b60ef842d0873 0x243c25881070925)) (q (w 0x23dc07e82f08887 0x10b4229c98b089f 0x392216c13f002e 0x10b621681411316) (w 0x114c0ef843910fd 0x5c09f842d0e02 0xb8c2f0413f911e 0x10ac25c442d899e))) (q (q (w 0xcb418188a48857 0xc2427344398662 0xc0c21644538bb6 0xb842d9442d850a) (w 0x5741274455899e 0x10b6216843888af 0x13fa21cc7030f89 0x1a24072445987fe)) (q (w 0x1ec1e6445b833e 0x80c10381d908ae 0xf361db8111064e 0x130c1fc87050a29) (w 0x128e22d8325002e 0x169a1f5c3eb0b2d 0x16aa258c5bf07fe 0xbbc1ff84df0a16)))) (q (q (q (w 0xbbe258863b0aa6 0xc720bec17d06d9 0x394481824f0cf6 0xf361938325079a) (w 0x12c625180f903c1 0x134e26080fd09b9 0x116c04683cd0961 0x1b8c1cc887a879b)) (q (w 0x145446689210722 0x12c6193815d00f6 0x240c466819b049d 0xc0c267419b89fe) (w 0x137e4c88107098a 0x13a626186b70652 0xc9c10284b10335 0x12c6192808d01f2))) (q (q (w 0x248427dc6e312d5 0x1ec28a88cd0732 0x1ee23383cb064e 0xe662d683ff0bb1) (w 0x139a177c66b05dd 0x66a280c4cb01fa 0xf3425881fb00f6 0xc9c192808d08b6)) (q (w 0xea427d407b8946 0x237448188cd11ae 0x2ec0de419b8a2a 0x23dc07e84e283f7) (w 0x113e0ec83cd889e 0xc9c03d845b0335 0xd04454839080f7 0x57c37488dd0452)))))) (q (q (q (q (q (w 0x8040748117030a 0x3a619384670406 0x129c01780490c6d 0x3b411282290456) (w 0x6f40bf81650dd2 0xf3408380bb0e7e 0x3a407c88f70256 0x5c251887f089e)) (q (w 0x10fa03dc07b0e02 0xcb2074c5a50266 0x223a099c7030886 0x1e203dc13f00f6) (w 0x35606a80db0576 0x1f0a06dc37b0691 0x1ba4334413f8236 0xeac1c680368337))) (q (q (w 0xb7411d85de8403 0xdec06d85d48477 0x60c1a883e481b7 0xb7614586be8577) (w 0xd2614581570d7d 0x256a1bdc3030f89 0x10b44c885c11166 0x1ba44804391850a)) (q (w 0x113e15a83e2885b 0x128e0f7807b0ec5 0x1b4c0cf835111ad 0x49a258c167030a) (w 0x2332285c097013e 0x1d8227dc51509f6 0x175a288c1ef00f6 0x168228bc5db0dc6)))) (q (q (q (w 0x4bc3be42418482 0xd3436145258f92 0x168a29cc19f08d2 0xcfc1ab42418482) (w 0xa0c28b85d88aa7 0xff42ec42418482 0x15c631585a28a2f 0xc422c1c23305a9)) (q (w 0xd0431c844903be 0x237a2c6c3430452 0x1686005812b000a 0xd140c3876d07b9) (w 0xfb41e18651069a 0xd3c3d682f68787 0x169e16882d7047e 0xb4416b823f05ed))) (q (q (w 0x9fc10985f2847f 0xfda2dac233076a 0x3921fbc6b511a6 0x2242072c1db0c9e) (w 0x484296417d82fa 0x4ac3748005001e 0x1d8c4b9452d8016 0x14b6344852c8b7b)) (q (w 0x11a415d800b00d5 0x1ef40b3818510c6 0x11a41a8889080d7 0xbc215dc1670f7a) (w 0x110c14242f189c6 0x14443c543518e06 0x16b22e8c1110b7f 0x6ba2ebc4cb05c2))))) (q (q (q (q (w 0x1ec2e884430ec6 0x139a0d7c51103de 0x16ea145c4930516 0x13a419845d18d3e) (w 0x2e424744e98d6e 0xcc4385828a891f 0x12bc18a85da8517 0x22dc363428b8516)) (q (w 0xc5607880f50172 0x1b1a2efc4430515 0x4ac3bc83150132 0xc7218ac1170da2) (w 0x45c0f042ef85de 0x1b1c09788708be7 0x183604c87868c03 0xcb428082ef09a5))) (q (q (w 0xbbe2618703011a 0x1834368812b0d8d 0x1ec0d781171172 0xc243f8462183de) (w 0x123431984d109b6 0x6bc31085f28c57 0x13440e6862a835f 0x3d20e6c4f50c66)) (q (w 0x134a2f9c659013a 0x18861968501063a 0xbca012c0250161 0x86c10f80250a5a) (w 0x1de445b86c70a3e 0x22407880f5005a 0x5c40c24025822a 0xbce08a88b90112)))) (q (q (q (w 0x9608a802503c2 0xc563bc83150189 0x18cc2688161126d 0x2cc45f818509ea) (w 0x6c407880f5005a 0x94436831505e6 0x22407880f5005a 0x7bc03d81af022a)) (q (w 0xb8c0838954804b 0x12cc26d80130c66 0x22e4012819f033a 0x6be0f7807b0222) (w 0x3c4179c17f1201 0x1218ac1110172 0x1ec18a81af0cf6 0x14b6012819f03de))) (q (q (w 0x156208ec9210239 0x126c2aa855108c2 0x1aa4391811d0e02 0x26408880f50082) (w 0x1ec0128315035e 0x130c29684e903de 0x264354819f033a 0x4440128315035e)) (q (w 0x148208ec1ef00f6 0x47416a87910542 0x3d400e819f033a 0xc540d781110132) (w 0x4760f7807b004a 0x113a0bec33502f9 0x6be16b823f06a6 0x110c0cf84a30721))))))) (q (q (q (q (q (q (w 0x476012819d023a 0xc56221870f0721 0xb402880670a3d 0x10b624a842c889f) (w 0x45c30688b90da2 0x5f61d8817c88c3 0xbbc38084130abd 0xf9c1fd8227072a)) (q (w 0x1bc07a83e10096 0x10b404981691016 0x45c306818b028a 0x7bc03d811d08c2) (w 0x674261851102fa 0x9a0bec025033e 0x9e02d805f0492 0x5f402282f301e9))) (q (q (w 0x1ec08e8117004a 0x6bc38b405b83de 0x17cc0b482a50916 0x7bc03d805b013a) (w 0x45c012819f033a 0x1c04371405b823a 0x123426d84f50c66 0x15743ab855e823b)) (q (w 0x5f638084b90ac2 0x7bc03d876306a1 0x940ce819f0222 0x92605c80f0835f) (w 0x274078844f01e9 0x4761f7811c85df 0x253c43f870109f5 0x47405c80f3009a)))) (q (q (q (w 0x14442ef811d9172 0x1ec3e582ef0986 0x940cf819d03de 0x4720d7c1af00b6) (w 0x188208ec1170c1a 0x24c07a87030096 0x4740be81170362 0x7bc03d81af0a22)) (q (w 0x16bc0ce84c30316 0x6c602d8025033e 0x9c22b83a309f5 0x73402280f30056) (w 0x5f408b860d0362 0x1ec0d78511023a 0x6740cf805b03de 0xca20d8c0250316))) (q (q (w 0xb444a782d90482 0x3c4381806f00ce 0x5f40d8809d0be6 0x6bc08b8511023a) (w 0x62c0ce819f00b6 0x960f7807b004a 0x123442782c50a05 0x5a02dc09300fe)) (q (w 0x22c42c4017862e 0x5f61d8882a823b 0x21fa0d7c1a3048d 0x1c0438a41b183ba) (w 0x90600688ce839b 0x6ca123c2bf0f01 0xecc12941b38e02 0xb1618c86f884a7))))) (q (q (q (q (w 0xab2179c10f0da1 0x79c2f342ad8632 0x5660f28158862f 0x16d21a8c4350d79) (w 0xc942f943958646 0xce619c836287df 0x5e21b1c16b11f1 0x11740a44179886a)) (q (w 0xfee1d4871c8293 0x52a209c1ed0c61 0x794357414b8752 0x63e237818e885b) (w 0x103a206c4510819 0xc643c1440f88ea 0x113e19286248633 0x441204461822a))) (q (q (w 0x5ee380817a8483 0xd42190c3210849 0x11ec1fd43518e02 0x1096380894087f7) (w 0x1032216c4770859 0x1bdc07a440d88be 0x1aa251c1eb01e2 0x12c2035c2bb0816)) (q (w 0x7f423481bb01c2 0x24aa070c16700d6 0x38408a87f90a72 0x3860f7807b004a) (w 0x45c08880f90515 0x3840fec1150986 0x67c0fe40e18a22 0x6f2070c0e10a22)))) (q (q (q (w 0x76407981fd8ee2 0x3842df428b8176 0x224261805a8577 0x183407980f1008a) (w 0x18cc34a848c80b7 0x30426d85070a0a 0x183411d805b0186 0x17da11dc28b0e06)) (q (w 0x8ec34488bf0256 0x940f7807b0576 0x1ec39380e10a22 0x204c314412b83de) (w 0x16c06180c109b6 0x1ac095405b8c1a 0x1ae01281ef00f6 0x764095c15f0409))) (q (q (w 0x67426185110266 0x94070806b033e 0x1c0c1e6805a8267 0x94035819d033e) (w 0x7bc03d80e10266 0x1cfc0bf80f080b7 0x7bc03d805b0176 0x16e03580e1004a)) (q (w 0x1ac02d81671201 0x1341c8405b804a 0x90430b88b70242 0x45408b80f9057e) (w 0x2740c28165030e 0x38c28c824680d7 0x59403580e1813a 0x14e404e8187030a)))))) (q (q (q (q (q (w 0x185a035c09d030e 0x149c27d40e383fa 0x67c18a819f0046 0x44408b811500d6) (w 0x144401281ef00f6 0x74428406b80b6 0x1ac25141338f22 0x27401281ef00f6)) (q (w 0x24040c2406b80b6 0x16c04e806b02ce 0xc142494025804a 0xcb42fc8619094a) (w 0x1ae24f802480b7 0x7bc03d876100b5 0x130c08b811101f2 0x41c25c405b822a))) (q (q (w 0xe8c4a141fd8936 0x1ac127887f12d6 0x1d8c481406b8b5e 0x1ec3b0806a8477) (w 0x16f2035c45b03de 0x7bc03d811701f2 0xaee22c88cc8517 0x16c18ac19f0785)) (q (w 0x1ec012806b08d2 0xde40a1405b83de 0xca21bcc1db0bea 0x77c09543918d6e) (w 0xf061e082048257 0x21fc15d86791265 0x1ac234839d06f2 0x9402d81ef00f6)))) (q (q (q (w 0xc540f7807b0e4e 0x7bc03d806b08d2 0x20dc362405b804a 0x2234225826501c6) (w 0x76c327809d07ee 0x304097851e80d7 0x1b4c2fa81bb0066 0x2740ed806b02ce)) (q (w 0xa7416288b280d7 0xb64458842b05a2 0x7bc03d806b0516 0x44402d809d004a) (w 0x7bc03d8727022a 0x1ae0f7807b0ec2 0x1c430b827910ad 0x5c4001800900da))) (q (q (w 0x61415f824101ca 0x38e08b809d033e 0x67c07183c308d1 0x940f7807b00d6) (w 0x19640af406b80b6 0x38e0ed81eb040a 0x67411f822b001d 0x38c29288bf00de)) (q (w 0x3c407a802d057e 0x1c9c1bc40e3813a 0x22fc45b851e81cb 0x27407880f5005a) (w 0x196409580c482bf 0x27407880f5005a 0x4ac15285a68257 0x274071846901ca))))) (q (q (q (q (w 0x38e3b0815f033a 0x16c035815f033e 0x16e0f7807b004a 0x1802035c15711b1) (w 0x26435440e5917e 0x16e02d84ee8133 0x1cca095c1650249 0x126a0abc211043e)) (q (w 0x1d0c062419d855a 0xd3c16b419f81e2 0x9e60168776840b 0xb5c1a9891907c5) (w 0xa9438b848b02d2 0x3d401682790efa 0x9e615f809d01e2 0x622145c1c11209))) (q (q (w 0x4bc11c84191146 0x3d43be87910f52 0x57c45c80f10172 0x8b2156c2bf013a) (w 0xab413c42bb8f62 0xab636e873484f3 0x112446e834103ed 0xc56218855a83ef)) (q (w 0xde62ec82df0b59 0xc821e1c4310abd 0x59447943f7816a 0x86c10a815688b3) (w 0xf8415a823e82af 0xa942458169012e 0xad6083849c847f 0x12362a581090971)))) (q (q (q (w 0x120a251c10f1015 0x2443be44a58226 0x12c60ee81e88123 0x6f40dd81650245) (w 0x30405d84d08377 0x9ea261c0c30973 0x11e02382550766 0x140a12ac2b50975)) (q (w 0x13fa13dc4f5086e 0xece16c82df05a2 0x1f6a274c4370b75 0x24425944fb812e) (w 0x14460b281be8123 0x24436380a30355 0x1542048c2bf02ae 0x54c2b441578862))) (q (q (w 0x15a417f856482a7 0x93405542ff8ada 0x13a42ad40ab815e 0x13a608688c4849b) (w 0x103618181c70819 0x18a228cc1250d39 0x1b445d40918122 0x42c08484908a43)) (q (w 0x30c08184b88923 0xa3c02344b99136 0x149608184d0808f 0x1272296c6dd061d) (w 0x73e0e784d90202 0x245a29cc08d1265 0x169e0fa855d8be2 0xf92099c0030265)))))))))) (q (q (q (q (q (w 0xb3a2dac169054a 0x6aa2dec2150422 0x49436381890112 0x154c40341898242) (w 0x86c108872a8aa7 0x125609384950312 0xcdc093850b0ef5 0x59c06186548a17)) (q (w 0xfbc1774247848e 0x12642f2852e85df 0x1ac2ec45bf8a92 0x17842e984ad0a56) (w 0x26c3c3452b8b46 0xa3604a828c8bbf 0x179625581050995 0x107a043c0870d51))) (q (q (w 0x694344441f834a 0x3040618504834b 0x10ee04d843a8bcf 0x17c62e3858b0459) (w 0x85c10a801110a5 0x17de0e3869e8be7 0x15021c6c38d1151 0x65429846218802)) (q (w 0x169419085c0832b 0xe842e746258baa 0x10b42af462992ba 0x17462e885b8885b) (w 0xb52315c13d0295 0x1762316c01d0032 0x1bba235c46b08da 0x41c19646318802)))) (q (q (q (w 0x1a9c25084c1083a 0x44436c832e8c6f 0x3a231dc6a701f2 0x1b64074c565038e) (w 0x159408584a08c87 0x192608584a88c8b 0x187232ac6a7065d 0x21435f461d8e02)) (q (w 0x13f417986b709de 0x1ce2042c59d0b3e 0x21b4254466b8d4e 0x18242b685070216) (w 0x10405c80b709de 0x3e404580f501e2 0x19c642a85688cdb 0x19ee2b681090991))) (q (q (w 0x174233fc6a70659 0x176a2e8c569038e 0x18842e9468b8e4a 0x118e23184e48c43) (w 0x88e1108223061d 0x142349c3ad0f39 0x21b428346958c5a 0x192408482f30992)) (q (w 0x1a6635388988c93 0x1a52352c6630dcd 0x22c07880f50172 0x43405c88c48d2b) (w 0xb8c3e984bb0a3e 0x1c04352809d065a 0xe942b986d9064a 0x1bba28fc6a70ad2))))) (q (q (q (w 0x43434a46a58cc6 0x244c2574695864a 0x1abe35385a5114a 0x1cec19a82650a59) (w 0x1ace19982ac8a5b 0x18235ac1ad0a71 0x57408d83d10fb2 0x186133826504c2)) (q (w 0xaea08dc6a70dc9 0x1a9c30742bb8cb6 0x2574314859c87a3 0x1a9c38084650c1f) (w 0x183c23586b48c53 0x1a7c31046b58d4e 0x103429546b987ea 0x6b413c80f9021e))) (q (q (w 0x71c18086b9064a 0x147a206c6b50626 0xc94146827901f2 0x15942b68663035a) (w 0xc4c18086b5081a 0x103634983010ba2 0xa34088843b0109 0x942774085864a)) (q (w 0x96353846b0c7a 0x4dc207850f0671 0xca41dc86bf047a 0x7240e582830712) (w 0x16c35c83f50c42 0x1ad401286a708d6 0x183c0d6808d0602 0x96296840d0d26))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1867911),(5,1867915),(7,1867923),(9,657604719695413264),(10,62871522110311706454532236),(11,1826969),(17,14429921343),(18,41875712506512215824925410205155434555),(19,53198639705774138227523718),(27,1071986469458690234),(35,8892389111500119351435),(45,106115154051166),(46,515043508537341656271311437958),(48,75264524597062424673362065),(49,66498742345056558871937164),(51,118211392790675),(52,873796744135131270),(53,4612194984014454841361),(61,8228072085981321756719),(66,40380168729692924353199844756303093838),(67,113810192146567),(70,16912957563),(71,999917878961709191),(72,614085361952911191579049377878),(76,113811735707783),(80,963870386017198219),(85,55616491349509745386061958),(106,56825417187140972361957516),(108,66498447197151379519078544),(109,138554170097787),(111,1179664),(112,4908892834447809662257727370649746),(113,76473708675603182967513248),(114,8191228168222102782090),(116,343044507442773455231107445382045843963963),(117,105561371533376),(127,1116992773615968284),(141,563017031550353470),(142,118207634554904),(144,873790146729820294),(145,873792345753075846),(146,873796743799586950),(147,124804368777350),(148,16617155297192223428673112734328700945),(149,7158178974346951868550),(152,1071980969417162886),(153,8929224049000266719367),(157,15772451039),(159,1085473625417687185),(160,139101174431901),(161,15704875146),(162,128655344099466),(163,7084067686645966045206),(164,309520977762821076142776508458),(165,2914864813214439653390),(169,105563586011200),(171,927843786075037774),(172,4722659247084745785361),(173,38689795687284129957158929),(175,999917327125766304),(182,102266796662930),(183,133053122240658),(184,133053390676114),(186,37783433282878050847334432),(188,4722897966455855734831),(189,517946396499173398),(190,133606435012778),(192,75264192578196443431100617),(196,74960559017599351705911430),(199,68727262109756),(202,9150449851754151936057),(204,1116992773347090489),(205,1139547611231715554),(206,56220363837385566910365728),(207,72241508914100322320957586),(210,1121522214183026840),(215,106115288473719),(216,139100905775162),(217,481918149437243418),(218,292766964349526048),(219,614080525880423112216727371838),(221,58639839069354975732777094),(230,562999985160208413),(231,105563586428961),(232,123617277192009961460531234),(234,8191228170421394473114),(240,9298028310144627245212),(241,864793391291850816),(244,8191228170421394473117),(245,118210050654355),(248,1053955574985613390),(249,292768064666533936),(251,139104597467324),(253,103366643761309),(254,837753103238774817),(255,1139547611231781052),(256,1139543212648317114),(258,8818566106408799584406),(268,508956790973792285),(273,16913244361),(282,1139544862251368636),(283,13960339591),(285,1818702),(287,74962366933644158732271763),(288,13087727702),(290,16643973175),(291,8966085996559346000006),(292,999887088743792779),(293,614073270333257064481047658558),(294,131953878589552),(295,1966192),(297,8670969627573977489550),(298,864774701003046945),(299,113263389532298),(300,128656686538890),(301,1135039063197180016),(303,1071985919098724522),(311,62127709175878),(316,5111781311830805474112487497851040),(317,837749804301860987),(318,1026938926433222798),(319,118211393175694),(320,136351656632410),(322,614080524773717556881561190432),(324,136355146326136),(325,851247403742085146),(326,1094496769738989715),(328,8892357580805304238225),(329,16309321942),(331,131955422773392),(332,292768064398032928),(333,131955691233424),(339,1094498968627724434),(340,133055135768722),(342,9298276039463033086162),(346,864770297587572761),(349,601705962445645255844908597442),(350,1135024766056366199),(353,531473140380483654),(354,50033282474013),(365,139104933011672),(366,563012083009323025),(375,8191322743262978130054),(376,1277980),(377,122056327962763),(380,36876185524866912287866959),(383,579418205149367337196844482586),(393,16913244316),(394,1080966173405634672),(395,4722659247634904252433),(396,4722911481653858361406),(397,576508586428203033),(398,549504033309188158),(399,517963990832963606),(400,481935743771074586),(405,927827290380263451),(411,16242262243),(412,36271648728982117673140258),(413,2434178864865468816020628893401122),(420,563012083009314833),(424,481918149437308975),(430,133056477839526),(433,1099011915446182035),(435,2064513),(437,1071980969215836294),(438,1117024664956977318),(441,4612194984015730270287),(442,3984978655114472939567),(443,36876296263881447094837295),(444,1117024663345430617),(445,563012081935835168),(447,16913399937),(448,16242262139),(450,927827290380312609),(454,76473450493254742402777292),(455,8855491099955487432747),(456,72543149884024840212152408),(457,16980123706),(458,8412692696942423695502),(459,138554573168874),(460,1117024663345487984),(461,76171514199766513722564816),(471,139104932995265),(473,999914576064487513),(477,7600923311626445979695),(480,8892407134144026869920),(481,1116994970424639603),(482,517946946456313882),(483,72846562340430664796029105),(485,132507124932784),(486,10470228001),(487,8744238626131537256495),(488,4612167954171159003215),(490,563012083009577008),(491,138548129783824),(500,15772410062),(501,1117010369157455950),(503,968374535937212561),(504,15368953979),(505,1080969473886650401),(506,1117024661198004336),(507,3948017612972643278877),(508,90),(509,508966136822898735),(516,15053083661530871545910),(521,4464621008333423632416),(524,131957033476281),(526,1117005967486820430),(527,9187577545776577298584),(530,35738087718941),(533,1116994972370542650),(534,74960263297668294092652576),(540,1134992875588280352),(545,85772108693537),(546,136355885326525),(551,118208238657678),(553,1135039057962598493),(554,1135024764043100249),(555,106114751537264),(556,968376736571383955),(557,16711688375),(560,118210453250190),(561,579403090403656071765643903035),(569,136352327802993),(575,999887088542490771),(576,50583440990233),(577,999901932352118931),(578,1121496924475826326),(579,5111761478491907553588130760482848),(580,797205861105492048),(581,8966117537701804040339),(582,864793393237540897),(583,999912927468429451),(584,83572547919905),(586,614090803816240464929762656390),(587,999917325514940563),(591,16980123835),(593,8191178613780848468113),(594,999901931882307729),(600,9335052407079487930525),(601,684627416971264024),(602,292766965087731744),(604,864793943195303969),(609,102814740168732),(616,702641815480746012),(617,927827295346475041),(621,1116972981198831736),(623,1134990678645514273),(628,999899733127544985),(631,46),(633,133606435135689),(634,837749804301860922),(636,864771402066083904),(637,968376736504135827),(638,927821796849270862),(639,1753174),(640,1080949682677350433),(641,80273610948698),(642,1080944184179867760),(643,1053922586415644778),(645,579424553117143850369313489030),(646,62127709175822),(648,842273747041992851),(650,2064508),(651,1117024656970113136),(652,70729318626414208538984582),(656,133605830647955),(658,5756041752418271633441),(659,16108044399),(660,131951059542065),(662,9298253517066514055362),(668,76169189401042688831897659),(681,9150666055327558607046),(686,55313890820063541456216090),(696,1117025762320244814),(705,999917878962151574),(710,139103590580417),(720,1867943),(723,30409133081970023036149760904057323546),(727,136355683942519),(728,16913350779),(730,1094498968694874259),(734,122060287959235),(735,623978001565707162109170073632),(747,1080981568514555993),(751,999917325514842247),(753,105562780868657),(754,8855121781696299016225),(755,1080966725309087856),(756,1974479),(757,8412692696941886718105),(758,12886392895),(759,38689980154717171209453627),(760,1080980472493310064),(761,133603750527158),(762,1094478076094898346),(763,4612194984015327404091),(764,131951865233501),(765,999887088743768206),(766,8855139778499468304443),(767,8191322743262038540422),(768,873799495061749898),(769,12483256427),(770,68725584363552),(771,136353804632183),(772,481917598943272974),(773,1572927),(774,999899733328797831),(775,131957100494959),(776,316949224232560298457716695088),(777,2454451369739659004851612786483232),(778,8965991420966902775942),(779,118209782169742),(780,508958440845213713),(781,34156212980577554080808998),(782,4722929468561154310176),(783,1139543212648169673),(784,1117021362663121002),(785,1139547611231568050),(786,9298212968720438624282),(787,999917325514915993),(788,72544183180916146723274811),(789,32341680539510592244146190),(790,999917878961627271),(791,105565599572026),(792,38690090821669164511903799),(793,1134987379708313724),(794,837755852756664378),(795,74961001559291693955252302),(796,16980418780),(797,1134995627320246352),(798,1117005969500332110),(799,963875885588340800),(800,819735405792378934),(801,41875550224947931546752533128700084283),(802,927847086018904097),(803,1117010367546597430),(804,70730351508969946721296417),(805,1490998),(806,131957099815024),(807,16980418748),(808,1139547611231617208),(809,16309330098),(810,70374918848544),(811,864771402401169472),(812,968374534997680271),(813,16309330130),(814,102814740168794),(815,122060220686486),(816,1117025761380720704),(817,1116998272918937664),(818,1089988770453708864),(819,1818735),(820,1139547611231699122),(821,414381198463688733),(822,4746633557618780649205592716869665),(823,136352327803005),(824,105563317551137),(825,4243165518152532975642),(826,1139547611231748312),(827,16644571265),(828,15704998011),(829,1053947876122378273),(830,1134992872366907451),(831,70374918914080),(832,1089976668779077696),(833,927847083804196911),(834,113262583472192),(835,16644964481),(836,16711983288),(837,623994320071933517206301376591),(838,1099011914909532372),(839,132506722255030),(840,999917325313589401),(841,1974487),(842,7969961827022645960848),(843,999887088743792787),(844,576511335140163601),(845,33249407921889691792883726),(846,1053945129088532618),(847,563012083009683516),(848,71939277558301695017074823),(849,122060287959175),(850,5030513005691547492048169886810174),(851,95),(852,113810192121991),(853,1071985919098314891),(854,128655075270710),(855,76169927342866529786609711),(856,136905372745910),(857,9298276039462697451619),(859,131955220938833),(861,1080943079768596527),(863,563012083009585200),(864,7084252354570109820987),(866,68916963067816319242567830),(867,7158165463545855164550),(868,7084387452663326171179),(869,9298280542513307254996),(870,62871522186868501603516555),(871,9150454358654328242328),(873,1094477526070509718),(874,1094477526070542490),(875,1139547611231781084),(876,16913006721),(878,133605831188693),(879,8781708649256550088842),(880,1094498968359362743),(883,563014831990071358),(884,1867955),(885,4464404833902378024992),(886,36876591438814822623879230),(887,4722897966455654572094),(888,292768064666468384),(889,869298094524833945),(894,999883239983292558),(895,1099011914909311159),(896,516155),(897,16912711773),(902,869297544769020057),(903,15772401871),(907,999899733731573907),(908,4722789871818059030553),(911,977351494192562208),(912,563017029738184778),(913,16175161566),(914,4722875441310759321679),(915,1925342),(919,5719040153687721467986),(920,9298212923638247186507),(922,9298276039463033012434),(925,8966180598542350532802),(926,869297544366366874),(928,136905372827856),(929,131402378166411),(930,67102983740807103183405190),(931,534855082416361340200658010191),(932,4169256924873861890073),(934,1121530462130938039),(936,576509136184401952),(937,7896026202252887867535),(940,38690127728669760617431095),(941,128657021952147),(942,562985691509030944),(944,1974494),(945,1818831),(946,103366643826845),(947,873798944232194186),(948,8191345248616529952907),(949,124806851911818),(950,14564352151),(952,15704875151),(953,8634076128429630292122),(954,1022417731935420554),(956,133603012305043),(958,67102135172563114608607318),(959,16175055055),(962,563001635836788765),(965,1080970025790341264),(967,5132066196407620016681475903127746),(968,999917328870269063),(969,423388948413816861),(970,136905372475577),(971,63775338472162517446254671),(972,118761685926041),(973,9335079443521531822237),(975,7785075489943191248922),(976,1085473625686147217),(977,118761685827734),(979,8412683683694915371161),(980,999917878961684615),(981,133606502392010),(982,1139544311555875029),(983,8191327264457341984921),(985,130857051955366),(986,62128313196576),(987,8929066404872709161106),(989,101167351947411),(991,73451025250231382111993990),(992,71939498950755776856178823),(994,62128581632032),(995,130857454813366),(997,133053390708871),(998,1121518367435989142),(1000,9187505488733838868674),(1001,999917878961954951),(1004,1121502421899804825),(1005,842273746773524627),(1006,1925335),(1008,122056529330203),(1009,129208187371702),(1010,423388948413816857),(1011,1094478076094898330),(1013,113812004118673),(1014,127558517186767),(1017,121509726724252),(1018,1139516821147631786),(1019,12215181455),(1021,106115489988765),(1024,136905573990601),(1025,133055471313042),(1026,1761487),(1028,15973671119),(1029,999899733328871571),(1034,999899733328863374),(1035,1080977172481056822),(1036,999912927468372113),(1038,508963937866612783),(1041,116010960470195),(1046,508942495779250208),(1047,38689795484596856615723040),(1048,50033685176349),(1050,1094492920843780243),(1052,968379485417554071),(1053,119311374639250),(1054,1925327),(1055,842273196279382070),(1057,1094478076094660755),(1062,67103352950434546278785162),(1063,100615448510550),(1065,8966135548799832473746),(1069,124259244040358),(1070,1017931727178743942),(1072,1139544860371943580),(1073,15369437304),(1074,15369691343),(1077,130857051480199),(1078,122056059527303),(1079,8191178612130775646294),(1083,999887088743727243),(1084,9335174031210079281335),(1087,1523770),(1089,4501523518525920698394),(1090,1491007),(1092,576529477887721504),(1093,4612194984015260295197),(1095,1572928),(1096,1135043461848514738),(1097,999901931882307726),(1098,864749957629435968),(1099,4058639516323945988113),(1101,864793943195304000),(1102,1094505567106941094),(1103,544987237864570912),(1110,563012083009781839),(1113,136349643128921),(1116,999899733328896147),(1118,864776894657339417),(1119,999900284628238483),(1120,1099011914909589718),(1121,4612194984015260254237),(1122,999899733328871577),(1126,2031736),(1133,138555110080629),(1134,227),(1136,563012083009675324),(1137,563012081130143773),(1138,4612194984015327404061),(1139,4722789871817522159645),(1140,125356876316826),(1141,129758144315562),(1142,851249056633938012),(1143,1094477526137757831),(1146,8855491055973680406560),(1147,1245208),(1149,1917034),(1150,1867947),(1153,1687630),(1154,549472143847800858),(1155,1139544861982597307),(1157,128655343706227),(1158,4501550554418611208254),(1160,70374918914128),(1162,576527830432464958),(1166,16711983320),(1167,1080969473349263407),(1168,128656685785135),(1169,136355549028417),(1171,3468402267055859392538),(1172,999887088743817363),(1174,8781668110263102259343),(1175,999905782857687197),(1176,4722659249834733010976),(1178,576527830432464955),(1181,7896134267199508103200),(1186,1139547611231649980),(1187,4612194960923368480800),(1191,131955220668463),(1192,909391),(1199,136905372663992),(1205,1982578),(1212,128656685883470),(1215,1572993),(1217,7600923328665922953231),(1218,125356943564954),(1220,1139536614034866332),(1223,13825335343),(1224,138548129538064)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577738,get4 s2577738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x139a1dcc2a502d9 0x3a21fbc5cf07ee 0x15b2074c1ad011a 0xce2206c56f0d3e) (w 0x19243e2440f847a 0xcea21dc3210b9e 0x18743ae8175026a 0xe2c380867f0556)) (q (w 0xfca09ac43f087a 0x171409a80f90c4e 0xf4c34f83250a12 0x5d60aa84ee826b) (w 0x1d74084866d0991 0x2cc09a85cf02ea 0xa340d6808d0876 0x3a6074840d064a))) (q (q (w 0xca44568137081d 0x15bc2b682830d7e 0x7240e584f70aca 0x3a409ac6a7038e) (w 0xc04189852d0816 0x15ba074c0250d26 0x1a4c074846d08e2 0x1b741a2841a81d3)) (q (w 0xd141ef41378572 0x7263a6841b02da 0x141a0e5c3250d45 0x2e40e582ab8642) (w 0x80c0d180d50166 0x7241f3843d0382 0x4dc042830f04ce 0x6b404683010e4e)))) (q (q (q (w 0x4441928469051a 0x9407486930626 0x106c1a383dc804b 0x3a61dc83de810b) (w 0x9209bc74d07ba 0x214167402588de 0x9601283f8810b 0x12bc34a8107099d)) (q (w 0xa340e5863305e6 0x176c18083130f8a 0xc9401285a50d26 0x183c36c8538804b) (w 0x18820e4c6a7035a 0x7241fa86630bee 0x1d840d6810d04f2 0xbdc29683130602))) (q (q (w 0x72601282230566 0x9e633f869f07e5 0x4d413c87250b9d 0x102c176839b0c86) (w 0x234180852d0392 0x98411482d9035a 0x1b6401282b3061e 0x31c07a41358d4e)) (q (w 0x1e42063c09d0c2e 0x72635384fd0f3e 0xbec283829d0f21 0x92c0e486a70642) (w 0x2cc05c80b70cce 0x16c230808b01e2 0xc0417b86a70232 0x88c189808d0e02))))) (q (q (q (q (w 0x4d4012846f0566 0x8a41cd4119835a 0x115c00a41c984c2 0x132c33f81070956) (w 0x1a9c23787250222 0x98418089030392 0x88c18982d904ce 0x46417682b3061e)) (q (w 0x562968135004a 0x5208cc41507b9 0x2cc3124015864a 0xc94086808b01e2) (w 0xc4c18082f70a5a 0x5401282b30446 0xbb438c84ce826b 0xc042ba86d9026a))) (q (q (w 0x1a9c012801505b2 0xc040e4868a8497 0x13ba0e4c6a70b4a 0x7241bf80610d5e) (w 0x17042ea8251074a 0x4d429682d90b4a 0x54189830f0496 0x6ca00ac0250566)) (q (w 0x13742ce81c5027a 0x118a012c5650656 0x18635387010dde 0xa34168809d10a5) (w 0x11cc491856e826b 0x198c08180fe8367 0x92e17c86208393 0x9e635388b30659)))) (q (q (q (w 0xae619e833f0f8d 0x13ba17cc7e50981 0x86407f4025804a 0x1cbc30b42fb87ea) (w 0x24414e811f008a 0xbec04e82d105de 0xa3433b82bf0c52 0x139a048c6a70396)) (q (w 0x1adc21284eb0c26 0x47e353860f0e02 0x47c26c82190add 0x13bc1778113123e) (w 0x1e6414e806105f6 0x19dc0d686790122 0x9614680250396 0x13842dd81750849))) (q (q (w 0xbba012c0250ad2 0x24d2030c1cb051a 0x9407c80610392 0x183c33b81ad0cf2) (w 0x166416284dc804b 0x1d8418080248123 0x1e9c20e82f8804b 0x166c2b2879b0462)) (q (w 0x47e353830d0602 0x17c20bac7c507e9 0x27416a82310f8a 0xc34185830102ea) (w 0x3e4030824a8643 0x19dc18089150642 0xc3418582bb053a 0x1a9c380860f023e)))))) (q (q (q (q (q (w 0x47e338827880c3 0x16dc3cd82310f4e 0x6b433c830100c2 0x9418687610cee) (w 0xc42012c325002a 0x1cec19a82650f5a 0x92e0e2893080c3 0xf7a110c2210fe5)) (q (w 0x1c9c01242bb82da 0x124412a4025864a 0xc861a0873a84ab 0x274234834b05a9) (w 0xd1c41c82d48657 0x1944195816d0cd2 0xcae14683ed0836 0x9600a8025035a))) (q (q (w 0xcee23c847d0add 0x4d2012c3250049 0x119209ac2cf069e 0x1a1c31b844302ea) (w 0x22c36686a70e02 0xf7c1a7812705aa 0xc44130826702da 0xc040e58135055e)) (q (w 0x16c0d686670cf2 0x1a9c234828d0d0e 0x99e11080250ec2 0x77c08883c108d1) (w 0x5401281df0892 0x77c11a434784ce 0x54012834704ce 0x99e23a88cc846b)))) (q (q (q (w 0xd1e0cf808b0d9d 0x45413c82fb1229 0xa74048834701f2 0xc04343805b026a) (w 0x6b433386790e02 0xa343b08235088a 0x246353802508d2 0x3c412180cb0159)) (q (w 0x444367808b0f4e 0x1114012879b061a 0x8d41a180150122 0x16c3b086868123) (w 0x1a9c0128091015b 0xb5400f81308123 0xec419a82310f66 0x5403080908197))) (q (q (w 0x7de1a181f6826b 0x77c0fb80cb0459 0x9409a830d0616 0x1a1a065c091002a) (w 0x244065805b0e46 0x24619286a7004a 0x2441f688dd026d 0x9600a81ad004a)) (q (w 0xcb2048c3850ac9 0x32e35386770392 0x4d62b284810981 0x4de2cd86ef0b85) (w 0x47e2db85eb023d 0x15bc0fbc10309cd 0x1a9c1968091063a 0x1a9c048832c846b))))) (q (q (q (q (w 0x15b441884e48487 0xb562fe856e84f3 0x3e446280b3124d 0x9e435382510cfe) (w 0xc0411a80cb0486 0x1d840d982d90e02 0x94159822105ee 0x32e00a8061086e)) (q (w 0x32c2b4879309c1 0x1a9c01282d90602 0xc7417c85648197 0x4dc19685eb07e6) (w 0xfd209bc6a705b2 0x8d6353863d0e4a 0xc0406386590721 0x8d411f81b30d4e))) (q (q (w 0x31e0d982d90602 0xd6c07c87430ecd 0xb24196816d0aa6 0x196c1ef876d054a) (w 0x17ac19e8343067e 0x1c041808137018e 0x6cc01282d9035a 0x54065830d0ec2)) (q (w 0xbda063c6a7086e 0x17aa09bc2b309e6 0x9406381370642 0x47c00a80cb061a) (w 0x1d840d980cb061a 0xc9401280150602 0x77c08886ce818f 0xbdc00b87608197)))) (q (q (q (w 0x47e01282b30442 0x3c415282050a41 0x3e40458469033e 0x1a1c35381ad065a) (w 0x88417b811f064a 0x9415982d90602 0x44407180ca823f 0xc940638015023e)) (q (w 0x77c327830d0bd6 0x9408f8015018e 0x32e0ef86ce818f 0xc4413282610e81) (w 0x38e01280c70566 0x24408fc28307e5 0x1a9c19d832d0652 0xbb416c80e3026f))) (q (q (w 0x38e1808025018e 0x67e35384d30659 0xcb419482830a01 0x167a0cfc6a7033e) (w 0xebc0cf847907ee 0xbb416c830101c6 0xfe401280c7002a 0x196c3cb85c281c7)) (q (w 0x38c3cd85b70b36 0x540d683010cf2 0x1a9c01280c705d2 0xeac46e837c81c7) (w 0x4de17682d9026e 0xcb40cfc479049d 0x4dc1d783cd0d4e 0x99412e82ed05b2))))))) (q (q (q (q (q (q (w 0x5407182b30622 0x38e01280c70602 0x193c0ef87e50ad5 0xba4071879b098e) (w 0x9416c80c705da 0x563538301002a 0x9610e821f061d 0x6b400a82410be5)) (q (w 0x11dc2ba4015857e 0x20ba063c66f0bc2 0xd3c15640e383ce 0x91c3be4137859e) (w 0x4d20d9c2bf013a 0x185434e4135883a 0x4bc04f86d2840b 0xcc05e8122813f))) (q (q (w 0x15b2110c5f50fce 0xc9434842358d4a 0x1acc1b9423f8176 0x15842ad83d1053a) (w 0x90e18085510ab2 0x27c37f84450441 0x33c06987728443 0x11a409b83db0eca)) (q (w 0x5418986930486 0x8d60638234826f 0xacc13cc23f05ed 0x1a4c1218223026e) (w 0x4de19280150626 0x12ca156c1751229 0xab4248810905e6 0x8fc0e58135046a)))) (q (q (q (w 0x9e42f680c70c1e 0x1cd41528221064a 0x90c11181370dba 0x16c418980150602) (w 0x48c0dc40c78d26 0x20b205ec615017a 0xc0439741358316 0x5541ea41378d4e)) (q (w 0x152c2ad84ef0373 0x8862a885590ac2 0x18ea11ac0f90e91 0x2ec0ea810f0d6e) (w 0x2f605f80bc8487 0x2fe18082430441 0xfcc33d869f0ae9 0xbcc35b86550922))) (q (q (w 0x3cc3b881bf0c2a 0x140e086d9047e 0x8a405f80cf01a6 0x81205fc3010442) (w 0x4dc34e40bd817a 0x7c169829d07b2 0x8e404f835f083e 0x33c05e40d38442)) (q (w 0x5c00580d3040a 0x88411480bf08ce 0x2fe1808242817b 0xb1c166811906ad) (w 0x2c10240d388ce 0x34c05f80cf000a 0xc3c1148221017a 0x5406388dd0dba))))) (q (q (q (q (w 0x2f634985b10626 0x16ec1c483fb0a45 0x16642e085690b72 0x24ba05ec693017a) (w 0x12243fd40bf864a 0x156c47685510506 0xc0405f85590ac2 0x1a4c1898015017a)) (q (w 0x1f142ad40bd8a5a 0x31e3e88800817f 0x21fa067c30d0f36 0x18405e40d3802a) (w 0x15a4377856c80c3 0x4de353890c8233 0x1a9c3078979036d 0xc0437788f4836f))) (q (q (w 0x40c27241bf8cee 0x6fe33b81bf0dde 0x13842dd828311cd 0x1a9c33b8301037e) (w 0x5d208cc6770232 0xc040db81190392 0x1bf208cc5ed0d26 0x18408c41758116)) (q (w 0x754087828480c3 0x77418080bb047e 0x18435380bd0cee 0x3e40f4411981a6) (w 0x18406981dd0232 0x34c24f8325017a 0x23740cd4061817a 0x2f403081a50233)))) (q (q (q (w 0x6dc17682da836f 0x2120dbc0bd00c2 0x1f4443082af064a 0x76c483864f04ca) (w 0x1841f680d3036e 0x193c0634085817a 0x1e6c18683ed03ba 0x18404281dd0c9e)) (q (w 0x2fa030c0bd01a6 0x40c2a883010ec2 0x5426b83250a96 0x8c43d7848c810b) (w 0x157c2a58477065e 0x1f1205fc6a70506 0x156c05f82eb091a 0x2143cd83250ec2))) (q (q (w 0x5418085570aa2 0x17d2042c061017a 0x6ca019c7e70066 0x2160308085013e) (w 0x242da834f0a15 0x18423480850006 0x2161928727064a 0x1a9c04280ad00c1)) (q (w 0x1c7c1954085864a 0x18bc05e80850602 0x542a584d70206 0x2141f680cf0d4e) (w 0xc9400a8557017a 0x2b646e8878813f 0xebc2ad847900b5 0x18404280ad013e)))))) (q (q (q (q (q (w 0x1863538015017a 0x11dc31887ab0b0d 0x1904109856303ca 0x1c00680110dc2) (w 0x2162c88217042a 0xc4417b80a70e19 0x87c10d85bd0cbe 0xfb40428325043a)) (q (w 0x153c01283dd0882 0x85c10a85810af2 0x177200ac01500c2 0x151a012c401080a) (w 0x96012854507fa 0xbf2030c6a70661 0x1a9c13840858d4e 0x29e3538272813f))) (q (q (w 0x1862056c6a704e9 0x1a9c3ac40bd8d4e 0x31e3538746817f 0x227a067c6a70f09) (w 0x1a9c3c940d38d4e 0x5e635381788367 0x1bb203dc6a700f5 0x1a9c02d41b78d4e)) (q (w 0x6fe35382fe80b7 0x17ba0e4c6a70c25 0xc1c33541d58d4e 0x6409941e584a2) (w 0x1e2c02b87d88267 0x22c08a84610162 0x61202bc1a305da 0xc943bf40b1813a)))) (q (q (q (w 0x2ec08780f08347 0x86e193876283d3 0x72210fc3230b05 0xce20e4c45d08be) (w 0xe8c48a41398272 0xea448a422188f2 0xe405c80d68487 0x6de0f381b684e3)) (q (w 0x6da139c11501e1 0x23bc07041b78746 0x9d605e856e81c3 0x1ed213cc895013d) (w 0x9d424e428585c2 0xc94070818684eb 0x13e2070c09b0182 0x95a14ec09b012a))) (q (q (w 0x6640ca425d84ba 0x66630881f8832b 0x35a0fcc1d90379 0x24ec2d6407580ea) (w 0xabe17d8280855b 0xace2d584070a81 0x1baa163c3a309dd 0xe9c48a42c98326)) (q (w 0xe0434081be859b 0xb3e182866a837f 0x19fa169c6090b9d 0x10bc1fc42eb85be) (w 0x7ea17cc96b05ef 0x7743b241fb83ba 0xbf616c87b485f7 0x25aa17fc50d0b49))))) (q (q (q (q (w 0xbe448a43118806 0xca618889148643 0x19fa0a3c1470acd 0x182c48a432b8e06) (w 0xbd4210432d92fe 0x8941a1822b067e 0x22404e817f0dd2 0xbd61d1832c82ff)) (q (w 0x116c466847500b5 0x119c404801480b7 0xcc616080a6865f 0x156c2b0819d0aa9) (w 0xce608b8818833b 0x99a0b0c16106a1 0x5fc0c34267875e 0x1b5432988fc82ff))) (q (q (w 0x854370433b82ce 0x60a1a3c123024e 0x10cc1fc417f82fe 0x5541c7418391f6) (w 0xd3e02d897e8697 0xf72146c3250519 0xcbc460435187da 0x57e192815e865f)) (q (w 0x5d21adc0b70945 0x11ec0714175864a 0x9c6087827081c7 0x1ea1afc10d1251) (w 0x99c4bf407b869e 0xd3e2de884c84cf 0x186a123c001048d 0xc94177437d83ce)))) (q (q (q (w 0xdfe380862a85df 0x121a09bc3ff026d 0x1c042d341e783ce 0xdf61d1837c870b) (w 0x57a1c5c3ab0719 0x3ac2b640e181c2 0x161421a854c81d7 0x1604219858682bf)) (q (w 0x41ca834e871b 0x217442d886b0466 0x172400a84468467 0x3521a7c3430682) (w 0x10c255438f8052 0xd361a684228723 0x245212fc8fd04bd 0x1d7425743958802))) (q (q (w 0x9621cdc49b093a 0x1cc42e042598062 0xbfe2d285db05fe 0x150c2b781930bb1) (w 0x97e12f838a8327 0xfea1c5c37b0aa9 0x1d2426043ab870e 0xb8c25d43b98a6e)) (q (w 0x135c0eb85608783 0x104c14441d78cfa 0x43c30642898c9a 0xf561d3893487a3) (w 0x155a13bc277078d 0x6ca1e3c5b7086e 0x47c48843d985b2 0x1c9c33c411f8cfe)))))))) (q (q (q (q (q (q (q (w 0x15bc141856487b7 0xf7e141855a87bb 0xfb419783350cf1 0xcbe04682f907b6) (w 0x23419786390231 0x1b4311432f85f2 0x1adc03043db80de 0x14007827a87cf)) (q (w 0x62c05843f58016 0xfde02d86ce8163 0x15620b1c1630399 0xc820e6c55b073e) (w 0x7142b243118622 0x16c06541c589ba 0x13140c885688197 0xfa41d288fa8643))) (q (q (w 0x19406b440d9206 0x56e143815a81af 0x1482207c01709d1 0xb9c1684413866a) (w 0x5e2150c3250542 0x23f20a4c13d0292 0x2c27c44158ad6 0x15ac00d8511083b)) (q (w 0x4cc20e441f8c2e 0x107c3ed83250ad6 0x105404e833b0c2e 0x10761d8889c882b) (w 0x15a220fc01b003a 0x15cc305897f0632 0x108e00480788633 0x34a04cc0f90131)))) (q (q (q (w 0xc9c11d442585be 0xc2618488e48477 0x180221dc2df0585 0x64350443d8832) (w 0xc8e191870e887f 0xd0c17c86ff078d 0x1bc19d42f9867a 0xa9e0b386e1054e)) (q (w 0xfd21bec12d06f9 0xea419643c7878e 0x182c0cc80d287eb 0xdb2069c15503de) (w 0x25426d4199825e 0x11407744418136 0x12c13e44458172 0x101c3ee84fe888f))) (q (q (w 0x2e405b84da8893 0x3fc07e82ae88b7 0x1a4c27f42af8b46 0x8d4277445f880e) (w 0x15cc22f85d9099a 0x8642d142358802 0x22c086827d01fe 0xa042e5840709fe)) (q (w 0x3e4200845f0bb2 0x1a642d1427d82ee 0x3fc2348305076a 0x8d408b8111095a) (w 0x101c27f832508a2 0x5dc07c84010502 0x9fc15740ff84fa 0x110422d84cd006a))))) (q (q (q (q (w 0x3cc07a809b0116 0x13fc192845f01fe 0xd62008177080e 0x134220883509b5) (w 0x104286404d809e 0x8d6045827281ff 0xa9416b822f0159 0x124022844109b6)) (q (w 0x944020832508ba 0x25ac01a804d0b46 0x174c20384ff080a 0x10040bb82810892) (w 0x4740838012806b 0x1f02026c0950136 0x216c42e87f7003e 0xfb40748350815b))) (q (q (w 0x78400a876881d3 0x188c20b812700f2 0x39c0b683e110a6 0xb2c17282ed064a) (w 0x78203cc0950136 0x114419540e790ee 0x105c073811103c3 0x49c0b683e10c46)) (q (w 0x26c16582d910a6 0xc944028079012a 0x10144b581ad048a 0x1e60bb840709fe) (w 0x39e16c845107cd 0x9f62cd87b50b8d 0x44407880b70575 0x1b41f1427f864a)))) (q (q (q (w 0x3d401680c5054a 0x39a140c32501e2 0x6b413f8281022e 0x25ac03c845f100a) (w 0x5dc20384ff080a 0x9ac02c829681cf 0x81c12c80cd072e 0x44407880f50406)) (q (w 0x39c1f6841703c2 0x9f400a865f0fa2 0x117c16c83250e4e 0x13fc122880500f2) (w 0x2374202896b080e 0x1e6087844480b3 0x18cc282894709f1 0x2dc06b83e4819b))) (q (q (w 0x1f44066803b054a 0x17cc17985df034a 0xc9400a81e1021e 0x117c0d6840512d6) (w 0x13fc12282ed05b2 0x237402c8177080e 0xed4119405989de 0x3a402c40cd90ca)) (q (w 0x237419282e5019a 0x10144b581ad048a 0xf9c0bb840709fe 0xc9422888dd019a) (w 0x91417282d908be 0x1660bb840709fe 0x1432066c37b0ad1 0x16c44240d784a2)))))) (q (q (q (q (q (w 0x3120f0c60b01cf 0x80e19a84130d56 0x444103c325092d 0x46e1d0811a8467) (w 0x96602d889b0829 0x1efa13ec3290acd 0xe3c079427f8762 0xabe05a84d88503)) (q (w 0x1a14305897f04f9 0x25aa13ec38100b6 0x7bc19642bb883a 0x9c621182708597) (w 0xb9624c86990a6d 0xcae26580810a85 0x27a19cc3270671 0x22444b5409f86e2))) (q (q (w 0xe3e1f2896a86e3 0x67e0cf826706cd 0x192a133c62312d5 0x67c48a436780b6) (w 0x90e0cf824287c3 0xf8e2648427099d 0xf962d284270b39 0x2fa1f3c08111ed)) (q (w 0x108c01e40bf833e 0xf6031826301b2 0x212031c19f0d31 0x130c0598085860e) (w 0x145447d8251037a 0xfe42d88903000a 0x21417840d991fa 0x173421380b30176)))) (q (q (q (w 0x2840a1408584a2 0x3b40de8325002e 0x170c1fc808501e6 0x10402d80d90b36) (w 0x76446182f0810b 0x115c08b80850382 0x2161fc851511f6 0xfe4042837510fd)) (q (w 0x115c47d83891206 0xfa439340858a2a 0x240c02180df010a 0x167a06cc1ad0726) (w 0x10c06f40ed8722 0x3a404241bd9206 0x6f446e80d90e4e 0x101c12284ff064a))) (q (q (w 0xd9a042c05b06ce 0x216042896b080a 0x5c206cc19f0729 0xcd44b540e987a6) (w 0x6f630a896a82e3 0x5ba131c3d3066d 0xf4c154416f87a6 0x1860cf80608553)) (q (w 0x25aa183c19f0cfd 0xa944b5433587da 0xcde0cf83bc854b 0x24421b3c19f0ca9) (w 0x59c4b54375833e 0x5ae0b5896a82cf 0x7d20b4c16912d5 0x67c1df41f5833e))))) (q (q (q (q (w 0xe4e1e986648723 0x1b2a1cac3d30cc1 0x1b844b543bd87a6 0xfa60cf8750877f) (w 0x25aa1f6c6d712d5 0x67c37744158da6 0x10763bc896a882f 0x1f2a211c19f1269)) (q (w 0x1a344b5444187a6 0x1146245896a8893 0x25aa22bc84312d5 0xf4c46d445b8cd2) (w 0x118e37f896a88bb 0x25aa232c5f512d5 0xd8c4b541ff83fe 0x5e60cf817886c7))) (q (q (w 0x25aa233c94512d5 0x67c18b417d82fa 0x5660cf8158862f 0x15c2235c3d30b5d) (w 0x67c1c2446d87a6 0x4ce1e98132870b 0x92123c24712d5 0x544b5402587a6)) (q (w 0xce019896a802b 0x25aa237c5f312d5 0x8144b5428d851a 0xd761e9835c840b) (w 0x25aa238c6d512d5 0xd444b542938526 0x11ce33a896a86a3 0xc6a125c19f0495)))) (q (q (q (w 0x67c175431b833e 0xf4c0cf832885d7 0xd1e1a3896a8653 0x1eda19dc33b12d5) (w 0xf4c401447587a6 0xe061e9838088ef 0x25aa0f3c19f03cd 0xf6c4b544798ca6)) (q (w 0x6fe1e981be87b7 0x25aa08fc19f023d 0x66c4b541198232 0x56e0cf815a8337) (w 0x7521eac19f07a9 0xf4c18841d5833e 0x67c4444311833e 0x104e209896a88f7))) (q (q (w 0x25aa101c20312d5 0x67c069441f883e 0xb6e16d896a81a7 0x522150c2a112d5) (w 0xa9c4b54149833e 0x9fe13f896a854f 0xb3213ec3d304f9 0x67c17242cd833e)) (q (w 0xb9616a855a833f 0x73a15ac1090569 0x3d4078804b016e 0xf821e9c32701f2) (w 0x7841f0447d880a 0x17fa243c3a50903 0x34403e4489864a 0xb4403980a9056e))))))) (q (q (q (q (q (q (w 0x7ac0b58457054a 0x1902039c325012a 0x941f0407d8912 0x2a61d384ee804b) (w 0x15b42b281e509b1 0x5ae08488f681a3 0xc1a152c47d0a85 0x12432042b785b2)) (q (w 0x7644c242d1808a 0x115e08184ea83b3 0x135a245c27b0845 0x182248c54b0206) (w 0xabc2b4449785b2 0x3e41d786ce855f 0xc7a251c05b03be 0x20416385bb0bae))) (q (q (w 0x20627f805b0c96 0x128c04080e707c1 0x13fc47b840305ee 0xc84052831e8103) (w 0x4240a340a582f6 0x13fc1f380a481cf 0x13fc17088f6814b 0x39e04088f701ce)) (q (w 0xfcc2b682910c3d 0xbdc2b2831d082e 0x51e2b585630ce2 0xc9c1e9844509f1) (w 0x15ac11681470132 0x3e408482b50ac6 0x192c073807f0806 0x23dc2468701014a)))) (q (q (q (w 0x204185830d09fe 0xad419381468133 0x158c2b5822d0962 0x20404c816b0c16) (w 0x3e427f840311ee 0x13e2040c30d0616 0xc9410382f30bbe 0x3e447b82b50133)) (q (w 0x88428240a58102 0xbcc2ef87a109de 0xc9420281df05ee 0x8e0a080230466) (w 0xc94186804d0d89 0x8c18582330552 0x3e4040805b0c96 0x131c08384a6809b))) (q (q (w 0x13405c828081cf 0xc94119802301ce 0x192c0ef808101f2 0x424052402380b6) (w 0x22f2011c02311ee 0xf32026c8f70212 0x40417840238046 0x253c1f0408181be)) (q (w 0x39e00b88f6814b 0x5542f1886d09f1 0xbdc20f80ea828f 0x8861fa851a82f7) (w 0x6c20a81330725 0xbdc11041338032 0x6420a807b0266 0x6632b851b0036))))) (q (q (q (q (w 0x10420f82790ad9 0x1274143851b0752 0x5ec23e86570092 0x146c1d4860b0a62) (w 0x23aa00cc0190cae 0x11c413e8337070e 0x226c1d4826d04b2 0x5f4075401b850e)) (q (w 0x126017803108ea 0x5f42b680d70ad1 0x226c0248221080a 0xedc48f801b0a62) (w 0xc40178045093a 0x195c28d801909f2 0x10341f040198082 0xc9427f8403064e))) (q (q (w 0x13ba00dc1e105ee 0x149427c4049929e 0x4c08584f880f7 0x156c16284e681af) (w 0x5ee00d87268267 0x5f60eb86c10ae9 0xbe419f833d0fc5 0xc040d984e28443)) (q (w 0x11cc1f681b105b2 0x223c1a0833f03fe 0x109c2e684350702 0xb220d9c2210b86) (w 0x7040d884e30206 0x109c2e684350c16 0x223c2e5853f0b86 0xe040d9867908c6)))) (q (q (q (w 0x193c19e82210686 0x8842e184270b9a 0x6ce1f885148363 0x14542db860b0dcd) (w 0x166c13b83568443 0xea41e483cb0b86 0xcfc19e839d0152 0x1812119c4ef0682)) (q (w 0xef40d082d902d6 0xff429f85cb10c6 0x8ac1198221080a 0x16dc28a888f067e) (w 0xcfc19e868e8443 0xd0c19e822108c6 0x11740c785b68443 0x63e28a888f038e))) (q (q (w 0x63c344818b03e5 0x145444781c70c16 0x71c0b08478831f 0x170c0c784ef111e) (w 0xcf41e58151006e 0x145411085570682 0x5e42774161875a 0x131c08481b4831f)) (q (w 0x14fc2e588630342 0x5440c7840507fa 0x8042e183ad0796 0x584447833d09de) (w 0x704327418f835a 0xd3a0c7c161031e 0xcf40c784490346 0x63e0b0822b0686)))))) (q (q (q (q (q (w 0x155c32781dd1311 0x5841158229031e 0xcf41be835882c3 0x5842e3888f067e) (w 0xcf401b85c3027a 0x63e27785570682 0x63c22483b5069d 0x68e1158343067a)) (q (w 0x69648e82ed0349 0x6842cd80230f89 0x172c43185a910ca 0x10141fe84030a7e) (w 0xf8418081610b8e 0xe740d181b10c16 0xda0c7c18f0c72 0xde1a0833d0762))) (q (q (w 0x5842e388e10b6d 0x223c0c78515038e 0xde01b85c30aae 0x10042d481a50b95) (w 0x138a0c7c53f080e 0x42408184c7047e 0x10820d1c037111e 0x223c19f8343026a)) (q (w 0x68c17e81610b8e 0x172c2d487ed0b36 0xcf423183fd0806 0x171c01b833f0686) (w 0xde277818f02c2 0x5842e382f509dd 0x163201bc1b1006e 0xae20b0c0370456)))) (q (q (q (w 0x6ca0c7c03700b6 0xe740c741a382c2 0x63c0d183e0831f 0xc0c16c8374831f) (w 0x166c2db891d0506 0x10042d485cb10ca 0xdc02d853f080e 0x63a0b0c1610a2a)) (q (w 0x5862e3816103c2 0xf241e5815d0529 0xd0419f8229044a 0x9b41d6803702c2) (w 0x17a40b0403782c2 0x1bc201bc0370b36 0x109c1f041618a52 0x5f40eb854a831f))) (q (q (w 0x68e01b81d882fb 0x8b2005c0370015 0xdc00741a5806e 0x1601b8004801f) (w 0x1e9a0d8c0370f1d 0xdc3cd41b3806e 0x76601b88e883af 0x4ea0f9c03711f9)) (q (w 0xdc149413b806e 0x89601b85a08443 0x66a08cc0370231 0xdc12f419b806e) (w 0x2b601b80ac8453 0x15fa01bc037088d 0x7b40c7422b8866 0x164c28e80a90802))))) (q (q (q (q (w 0x2fc2bd418f893e 0x147405481ed064a 0xebc2c984270ec2 0xdda0c7c18f0b1e) (w 0x83c10584ef0152 0x63c2a6836f02be 0x101c192857a82bf 0xeb423483a5065a)) (q (w 0x86c115815f0aee 0x10a4114859282bf 0x63e1d681710afe 0x161409dc13b0ec1) (w 0x82c390415f82be 0x82421d41ed841a 0x824137420f841a 0x57c114c5890416))) (q (q (w 0x57c1da857682bf 0x15da115c32708d2 0xb0a0afc22b02be 0x7b2106c20d0412) (w 0xd9423985930852 0x63c0c1422b8afe 0xffc107418f8436 0x1d842c783250af6)) (q (w 0x7b42bf420f8456 0x8320c7c593031e 0xb64349857b07fe 0x63c08c858f041e) (w 0x8ec2bb418f8452 0xc9c247418f831e 0x63c201820c83db 0x8361378588831f)))) (q (q (q (w 0x15dc105820912be 0x163c25e81a10436 0x63c16c82df05c2 0x8320afc15f0a66) (w 0x82c10485770d26 0x57e10d815f0af6 0xe341df83b10261 0x85c00382150422)) (q (w 0xf4417984f8831f 0x11342ba420986b6 0xa2c136836f01a2 0x34609e82af086e) (w 0x94406883010cd5 0x18ca068c3cf09b2 0x92105c09b012a 0x81c1f7402585ee))) (q (q (w 0xd6c3a2420d821e 0x24c05b80090006 0x85e07e84ec841f 0x414105804507ad) (w 0x2ec2ba80f101e6 0x23407c8595125e 0x3ec1254105842e 0x119c180811e842f)) (q (w 0x176c16584030732 0x7bc2d681c7086e 0x50a08fc1c10752 0xcc153846502e2) (w 0x16b420184070a86 0x882019c55b0382 0x47c01982cb05ee 0x2fa019c3a90bae))))))))) (q (q (q (q (q (q (q (q (w 0xcbc240411f83c2 0x8a60f086e683df 0x7841f0833100c1 0x8ae3ee818280c3) (w 0x101c02c828d0b59 0x8ce1bc8306845b 0x29211dc1e10651 0xbdc24040a583c2)) (q (w 0x97e0f082a48497 0x3be089804b01dd 0xd9c0c681d30251 0xc5c0b08159060e) (w 0x12ac27785c50a12 0x139c2fc81e102be 0x3bc23f80f9021a 0x150c04182730ade))) (q (q (w 0x224c17241298b5a 0x44c086816100a2 0x15bc004800301f2 0x9341f0415983c2) (w 0x253c0acc1590906 0x20c13984ef0252 0x7842a185ad080e 0x20c13981588253)) (q (w 0x5660f084ef129e 0x91420282ed0519 0x586041821e82bf 0xbb40c9810b062d) (w 0x56407784ab02c2 0x150c09484ef02be 0x42e04182730ade 0x17e427383d90add)))) (q (q (q (w 0x17e41194129843e 0x4ce14f813282b3 0x56424281690256 0x4400181290b5a) (w 0x20c13985bb0012 0x42c274880b01f2 0x4a435b83668253 0x13a407c81130bf2)) (q (w 0xc1a085c10b1016 0x139c2fc81030766 0x12142ec805b0ade 0x42c03780b700da) (w 0x2dc2fc41298106 0x934211412b8216 0x58620381598ab6 0x58429381630825))) (q (q (w 0x12aa0b0c55b0b76 0x7dc080856f0672 0x19c085410189ce 0xf6c11940678b5a) (w 0xafc0b085db0266 0x20c2dd810100ce 0x2dc27380030bce 0x4ac09485430216)) (q (w 0xe74101860e80cf 0x2cc2dd8883017e 0x120205fc1e1049a 0x2fc2d6815f0092) (w 0x2dc00185e7049a 0x4ac09485430216 0x253a024c01700ce 0xc1a033c4ef0436))))) (q (q (q (q (w 0x81a05fc5f90a02 0x157410b410181f2 0x6b427382e5016a 0x2d602d856f086e) (w 0x10dc085c06707c1 0x2fa094c1e10b76 0x101411640bf8bae 0x7840ea85ba8257)) (q (w 0x16b4080822c8267 0x4a60948407080a 0x4a42a18325041d 0xc6c2d641618436) (w 0x3e408786b702c2 0x58610d80490996 0x62c277803303e9 0x16b420183f3083a))) (q (q (w 0x1242dd8161040e 0x16c2b7821b0b3e 0xce0f081290a86 0xf82094c45b0355) (w 0x16ec21b80670066 0x24c05a403383c2 0x16ec01980490996 0x14040958132816b)) (q (w 0x12401980b50a86 0x1014039403380ce 0x8ac08540738182 0x784019855b00e6) (w 0xc0e081ba80e7 0x156c06080090022 0x9640c581f50066 0x3e4039854308b2)))) (q (q (q (w 0xcc2ad800303d6 0xbec2fc407383c2 0xfcc30283070bb6 0x156c2dd805b02ca) (w 0x12403985d70066 0x176c1f98604816b 0x6f405f82fb0e7a 0x175c05a832b063e)) (q (w 0x4400180730b5a 0x30402485bb0012 0x150a019c0330ab6 0x7841884049823e) (w 0x2d60f0814c80e7 0xa6205fc1e1029d 0x784378410b83c2 0x4ce0f0814a8257))) (q (q (w 0x36209bc1e1026d 0x78408d40d983c2 0x52e0f082cc8237 0x1a6a0a6c1e10485) (w 0x78423e414f83c2 0x960f0802482c3 0x68a0b1c64d0901 0x183c24041698176)) (q (w 0x64e1928450831b 0x177a0adc3a102b5 0x16c10441a3864a 0x6ee02d816c8357) (w 0xf520dec3b10405 0x16c0c441d3880a 0x75602d84948313 0x14c20f0c5270901)))))) (q (q (q (q (q (w 0x13fa0fac5430b7e 0xe0424041f78476 0x82616c83e88407 0x120210bc18b0215) (w 0x1b242b641e383c6 0xebc14d803c843f 0xf60ef805b0352 0xf401181190195)) (q (w 0x95422180f90282 0x5063938920807b 0x28c09f87950351 0xc7c15d413f80b6) (w 0x7c2dd84ff0bae 0x141403f809b0042 0xcc29381ed0672 0xea4051813f0b3e))) (q (q (w 0x17a03fc4ef0746 0x5740238253007e 0x1394193804b051e 0x3e403f84d30a02) (w 0xea405480fd0146 0x13e201fc4ef0746 0xa3c02382370bf6 0x15bc33d83270096)) (q (w 0x3e401f8685009a 0xe8c05481090146 0x20f4250403f89de 0x2a41d4803f0952) (w 0x141a01fc10709de 0xfc41e84c906be 0x2a407c81ed064e 0x137c33981fc808f)))) (q (q (q (w 0x13fc15d80b30176 0x3cc262801f007a 0x10fc04d80210992 0x11c043804f0d52) (w 0xfc1ce80f90152 0xe84282401f864e 0x263c277402189fa 0x137200fc081003e)) (q (w 0x13bc00b83a90d2e 0x254427e403d8106 0xea417984dc808f 0xf402380e709de) (w 0x21b201ec8f701f2 0x1a14081803d01ce 0x20f400f803f11ee 0x5141d886de807b))) (q (q (w 0x13e0918213024e 0x50c027817b068d 0x48c093836a809f 0xec40a1404f809e) (w 0x122c27a404f809e 0x5cc11e813880bf 0x20e095810b0f6a 0x1202051c12d0169)) (q (w 0x192c12280e7807e 0xc0c281410380b6 0x264417981a30c66 0x1382085c207064a) (w 0x414046842902d2 0x23607e83250206 0x10dc1fb81db09ad 0x3e427580d909c2))))) (q (q (q (q (w 0x16c32580fd007e 0x3e404680cb011a 0x21fc05d81f8811b 0x35206cc3cd03e6) (w 0x141a02ac7fb00aa 0x117c393824f0d3e 0x77c319810b0902 0xcbc07980550382)) (q (w 0x81c19282f3035a 0x42c15540558346 0xc9420281190e4e 0x39c06ac2070a06) (w 0xbcc48180550166 0xfc02d864b064a 0x3e40d1821b020e 0x23406c81ad065e))) (q (q (w 0x6b419780e6807f 0x3d2046c08d01b2 0x39e192809501fe 0x544277808506fd) (w 0x114079802b004e 0x139412880e709a2 0x23422f872709ce 0x36401f84d309c2)) (q (w 0x192c07c83250346 0x37c10d80fd00b6 0x1202013c8f7020e 0xc942de402b848a) (w 0x216093885c807f 0x113c016808700b6 0x142043c325046a 0xb40078087000a)))) (q (q (q (w 0x9c1928235089e 0x1c9c283408781f2 0xc94202843107aa 0x116c13d802a811b) (w 0x49c27a816d011a 0x127c277898f001e 0x192c04381a30096 0x3e4227802d00b6)) (q (w 0x21e0138325046a 0x14c05980d50189 0x15a046c2450346 0x10a424082450d62) (w 0x3c093863307f2 0x68c11a802d00b6 0x13bc227804b0282 0x4941b840d5864a))) (q (q (w 0x1c9c0c140d9824e 0x22c35481410902 0x18b4176824509de 0x2aa06fc325089e) (w 0x1202055c6f30192 0x20421480ab035e 0x3c31983f9003e 0x35411a844f005a)) (q (w 0x21c06f83250116 0x3e402d864b004e 0xc94176862c803f 0x1e8c23b82d6804f) (w 0x19e42404081864a 0xff422b8394810f 0xbb404884ef029a 0x314037804b0f32))))))) (q (q (q (q (q (q (w 0x2ae00f804d039e 0x32638b8353071d 0x192c06ac15f0901 0xea405582d70192) (w 0x13bc07c804b0122 0x1340458325039e 0x7c062806f00da 0x22c19280f901ea)) (q (w 0x1ea025c01f009a 0x192c04883a901aa 0x3e402588c501de 0xc940e784ef000a) (w 0x12e00f804d0116 0x73c025804501e9 0xc9400f804d0116 0x74c150404b81f2))) (q (q (w 0x42428388f709de 0x3c404c82070c6a 0x1400f80f9064a 0x1b6025820d0c96) (w 0x7c045816b0539 0xd841dd850480df 0x69c1c3841b0d62 0xac4093804f0706)) (q (w 0x2bc27787990546 0x7c07c82e700ee 0x89c12b820d000a 0x5ac04c407780de) (w 0x1bc036807700f7 0xbcc025801f01f2 0x1ba036c04b064a 0x12c192807785e6)))) (q (q (q (w 0xda036c06d006e 0x17201bc32500ee 0x8c187822304c2 0x11401c8271002a) (w 0x1407c808b00de 0x7c07c807a8047 0x2dc03a40398096 0x192c01a848080bb)) (q (w 0x1f7409e850680df 0x116c31981c7120a 0x49c00f84f900de 0x13bc00284fd0752) (w 0x17410e8125041a 0x1403c80f90076 0xec41b6406f864a 0x141c17686330402))) (q (q (w 0xf140e98799038e 0x834325806f0552 0x484093801f09f2 0xec02e821d09ea) (w 0xdc002807901f2 0x3e43f0832509de 0x5e4283403b864a 0x49c02784f50706)) (q (w 0x541328207080a 0xe4277803b04ba 0x834325800501f2 0x1b401b802300f2) (w 0x69201cc04b064a 0x5ac32f81b30462 0x1400f810109f2 0xdc011832500f2))))) (q (q (q (q (w 0x8e01c804b00da 0x7c002810101ad 0x22c07c83250492 0x12c011801f04aa) (w 0xde19282d68047 0x3c2011c22b0045 0xc94026808b0972 0x8c002801f01f2)) (q (w 0x95408480988073 0x8c01c823f11ee 0x141200fc0f9003e 0xc9408587c50ec2) (w 0x7ac02781fb003e 0x7ac02987eb09fa 0xbcc0f4809b021e 0x2342404023864a))) (q (q (w 0xee087807e8073 0x362025c20d0109 0x7bc125846f0196 0x83408e803b0116) (w 0xbcc08781a3040e 0x23402a404f864a 0xec0458053006a 0x13f41068641023a)) (q (w 0x68c10384f50096 0x13c19282f3021e 0x11c13d80388077 0xec078833909fa) (w 0xc94179820d0c82 0xe608781a3040e 0x18ca01dc1a30109 0x14140aa819b0eba)))) (q (q (q (w 0x7c01a845f080a 0x120409384f50c82 0x26401d804709de 0xc94179827b0072) (w 0x83408781a3040e 0x127c2d840238046 0x5c24140358cf2 0x5e00b886c8077)) (q (w 0x11e2ce811b0ba9 0x882025c38102c1 0x92a00dc3250036 0x11ac240404f88d6) (w 0x1560e184b480a7 0x126202ec03501d5 0x734240406d85ba 0x1354471854280df))) (q (q (w 0x70409540758a6e 0x47c27f40778896 0x2fc1a580b480f3 0x1fe00d876080f7) (w 0xe42042c14b0ad9 0x1c9a041c2830106 0xe84041408d8036 0x24600d84688107)) (q (w 0x55402ac0550105 0x13e00f804e8107 0x63204cc1f10901 0xf7c2a840ab81b6) (w 0x6c1748180815f 0x2fe30488fa816f 0x23ea062c01f00f1 0x1c40dd40c98152)))))) (q (q (q (q (q (w 0x1522038c45b06a2 0x6c04740cb8452 0x23ec054804a811f 0x183c01540a9811a) (w 0x237403840d58cf2 0x1c410d80d480e3 0x1ea2038c0a9011a 0x1584105863300b2)) (q (w 0x2a600d840709fe 0x4a06ac3490935 0x35402c806b0396 0x2a4277840709fe) (w 0x13fc10380390016 0xc0c0314013880e 0x4c2ed85bb0956 0x4e20384ff0072))) (q (q (w 0xe62dd81e509cd 0x4c21c855b0bb6 0x23ec10d80ab1206 0x6c3b08071011a) (w 0x1c606484808027 0x156c24d842b0179 0x234293804a8153 0x120421a80a88097)) (q (w 0x23ec0098115022e 0x6c3338245011a 0x116c41183508153 0xd1424b84728157) (w 0x86c08b84690d6e 0x2a4009805b0156 0x1372025c01b0096 0x124c10d84ef00d6)))) (q (q (q (w 0x8642e0406b89da 0x86c35b80cf0b4a 0x4c08b811100d6 0x1ae04688fb0096) (w 0x114c10d80630b3d 0x45c088806b0956 0x3d2009c0130096 0x6c07b404b8036)) (q (w 0x1ae00d80f080c7 0x1f4a054c01b01e5 0x6c40540ab8036 0x33e00d886e817b) (w 0x1c5a06ac01b0ef9 0x6c45f40df8036 0x3ae00d88b881cf 0xbca072c01b01c9))) (q (q (w 0x6c30640ef8036 0x3ce00d88c481e3 0x129207ac01b06b5 0x6c1e840f78036) (w 0x3fe00d881481fb 0x51a080c01b0961 0x6c3e641038036 0x41e00d81aa820b)) (q (w 0x8d2085c01b041d 0x1fc009401b8036 0x44600f84fe8027 0x3240888407010d) (w 0x2a2009c013011a 0x7c07c806b0ea6 0x16c009864a810f 0xcb208ec1e30027))))) (q (q (q (q (w 0x44c05041218026 0x4ae1fd8550824f 0x4e62b7839f0ad9 0x234202890b03c1) (w 0x1be046806e827b 0x1bc04686030ab1 0x13bc0aa842c80df 0x4fe009854b0ab6)) (q (w 0x38c0e083ab03fd 0x4fc10d85510283 0x156c009854b027a 0x86c095413f89de) (w 0x156409f85610712 0x156c009854b011a 0xa1c04f412b89de 0x27e44b815b0086))) (q (q (w 0x4ac088840700dd 0x91404681e080df 0x16416d412b878e 0x149c197806f0902) (w 0x31409e812b011a 0x234095832f0a4e 0x16406d81e080b3 0x18fc24040c5811a)) (q (w 0x11ec2b4413d803e 0x1642ba821b07ba 0x4c09c813d0026 0x23402c80db02ee) (w 0x86c02a85a48273 0x102c02c806f0a26 0x13bc09c81550256 0x4e403781550eba)))) (q (q (q (w 0x8c01c412b89de 0x101c27f821b0b3e 0x173c0a486bb065a 0x1bc009812b0bb6) (w 0x149c09c805901b6 0x31201cc08d09de 0xe601c8111080e 0x1662ea809f095d)) (q (w 0x7d201cc07f0071 0x87a037c0390026 0x18d420740c58026 0x192c009848d0922) (w 0x20ec16d40db8072 0x4e60be80e28257 0x15d205bc369016d 0x8c03a40cd819a))) (q (q (w 0x86c01c854900de 0x1d601c864a80df 0x86c277894f0239 0x4f627781b7023b) (w 0x20b43da84111039 0xf0c2188157015e 0x13bc08e8155027a 0x143c04140af8436)) (q (w 0x11b41fe83950abe 0x86c2778013015e 0x247c4c181328107 0x15a410c84d9020e) (w 0x86c2b2808d018a 0x2be03a84ef0026 0x27407481350309 0x15440e284b4818b)))))))) (q (q (q (q (q (q (q (w 0x1eea074c21b0026 0xbf4063411d826a 0x3a4141811d018f 0x86c4a780c50216) (w 0x4e2062c155013a 0x314057411d8026 0xcb2057c07509de 0x13fc2018083065e)) (q (w 0x13bc4a78013015e 0x145c24040838436 0xb540598384815f 0x1aec32c820d0c2e) (w 0x31604e80330ade 0x253c35b80ed014d 0xb540da41338b3e 0x8bc0628133041a))) (q (q (w 0x15bc277809d0102 0x86c019855b0026 0x1d603a8083062a 0x253c27f84030241) (w 0x13bc03a83150436 0x54c3e240758106 0x3161c585608107 0x4863ae81410a91)) (q (w 0x342099c21b0149 0x12ec2b482ef021a 0xb6417181930396 0x15cc3da87dd0ada) (w 0x4c2a585650a62 0x151a09ac21b0072 0x253c01c881701a6 0x83407441398436)))) (q (q (q (w 0x253c2d180d30d6e 0x4d409c81550436 0x152074c07509de 0x34c2af80558a1e) (w 0x4d40aa80e90506 0x86c277894f00ea 0x247c4c1837e81a7 0x15a4068c0d1020e)) (q (w 0x159429887dd0ada 0x86c01c80130a96 0x14dc0a0806e81d3 0x3a4069821b0072) (w 0x1692037c07509de 0x86c2a889470232 0xbfc3ae819c826b 0x474106839b0086))) (q (q (w 0x1bc3ee81350282 0x4c06980e902aa 0x1be03a821b09de 0x86c2b280d10a95) (w 0x34601c80130a62 0x13bc068808d0ad9 0x34e00985690026 0xe429b86470f69)) (q (w 0x262074c06f0436 0x89413f40998436 0x5c41d881990436 0x253c03a83eb0132) (w 0x10942af40998436 0x3a404c828309fe 0x15208ec4ef00de 0x13fc1418155084a))))) (q (q (q (q (w 0x1bc06980e90132 0x14da02ac11d09de 0x86c01c852f0242 0x13bc069815500ea) (w 0x1d409a409980aa 0x3a602a84ef01a6 0x1152062c1410189 0x2243da811d928e)) (q (w 0x26407480c50282 0x13bc03780d300aa 0x44c1cd409980ea 0x29c02080430096) (w 0x55400982c1023a 0x4cc06281410506 0x34c02a80e9065e 0x86c4a7806f09fe))) (q (q (w 0x1ed404c807509de 0x3b41bf404381d2 0xb3c273820d123e 0x1f742dd85cf04a2) (w 0x156c00980390a86 0x562025c21b0b3e 0x12c1cc821b129e 0x18202ac04309de)) (q (w 0x253c2cf86b701da 0x13fc02a832f0436 0x12e02184ef0096 0x139c07e80ef0a09) (w 0x2342e78251059e 0xcc2ad804b0b76 0x10c2a1821b0b3e 0x27c2ac40438072)))) (q (q (q (w 0x3442b6404b8936 0x86c025855080ab 0x4c02a85688097 0x15a40a9888280ab) (w 0x37c09680b502aa 0x10401681d50216 0x4c07980ff0166 0x10c401c864b01f2)) (q (w 0x44410d894f01b6 0x3bc0c440618086 0x1ec0df406f81ea 0x44400980610762) (w 0x3cc059821b129e 0xe432580ff0082 0x23ea030c04301f2 0x4b403081bd029e))) (q (q (w 0x104016818901be 0x253c02680f301fe 0x86c00980db09de 0x192c07c80f100de) (w 0x12a030c0390086 0x247c15d8055017e 0x104220812f003a 0x2e407f80d709de)) (q (w 0x9541d080eb081e 0x86c0098645039e 0xe4021864b01f2 0x3ec265404b80c2) (w 0x1bc02284e701fe 0xcc07c80f10a0a 0x7415d82d280ab 0xb42828441025e)))))) (q (q (q (q (q (w 0x3b448f80f301fe 0xcc02a84ef0bca 0x4c025856f0ab6 0x10c32580f90436) (w 0xb4363404b8072 0x68407980ff01ce 0x134084810680ab 0x3e4078805511ee)) (q (w 0x2e40d080e480ab 0x1540e78255081e 0xe432580f90026 0x17a025c0430096) (w 0x4410d800d0042 0x4441ff804b000e 0x15602585910086 0x40c0c380410145))) (q (q (w 0x68404484ef01fe 0x12fa020c011001a 0x8402a80410212 0x1c008821b001a) (w 0x3e401c864b0b16 0x12c02180130ac6 0x36065853a800f 0x30c003c07f000d)) (q (w 0x4e05d80068023 0x1a01cc0c1000d 0x59c003404183ba 0x12e0ed80068087) (w 0x1a02ac165000d 0x127c003403b8076 0x18632e800680bf 0x1a037c3bf000d)))) (q (q (q (w 0x1d6c0034075882a 0x26641f800680f7 0x1a04fc89b000d 0x76400340a383d6) (w 0x2ce3fa8006814f 0x1a05ac363000d 0x3dc00340b98a32 0x2fe26180068177)) (q (w 0x1a060c5e7000d 0x5a400340c3847e 0x32e34e8006818b 0x1a068c205000d) (w 0x38400340d389f6 0x36e19d800681af 0x1a06fc475000d 0xa9c00340e185f6))) (q (q (w 0x39e123800681cb 0x1a074c259000d 0x12e400340eb8202 0x6600c800681db) (w 0x1202003c18f000d 0x121c27e40ef8b62 0x1522078c0390022 0x3d62a1854100da)) (q (w 0x2b207bc1b709dd 0xd340bf40ad876a 0x1ed441682d90316 0x34c1aa803681f7) (w 0xd7201bc09700f6 0x80a03dc12f0472 0x1cc08840979242 0x2a402280b881a7))))) (q (q (q (q (w 0x3fe0b0809881fb 0x14ea041c0830ac9 0x101429b84d50432 0x40617b825f0902) (w 0x159a081c2390101 0x3ee2cb85ad01f6 0x202083c10f01d5 0xe407f82390136)) (q (w 0x6c4134844c8103 0x75c0b7806501ba 0x20408080e10082 0x98c17b84ff016e) (w 0x10f40554041811a 0x3ec01b848900f6 0x23404880410016 0x284031403789de))) (q (q (w 0x3f405c8113008a 0x14403480628083 0xde039803680cb 0x1502034c0830add) (w 0x13542a485430612 0x23412584050a62 0x8e01b84ff0046 0x11403181270151)) (q (w 0x8e0398022808b 0x32a039c14301bd 0x101407a406580ca 0xdc1c0891f0902) (w 0x8e046802309de 0x18cc27e837b0a09 0x101408d407b8a06 0x264060863309fa)))) (q (q (q (w 0x20617b80390022 0x29a00cc0190add 0xbe30b8489005e 0x16b404681b90b55) (w 0xbc1c985b30b2e 0x3a41c9402f8806 0x24c0c2818b105a 0xbe01780550066)) (q (w 0x72c13180fb1259 0x741ae8419011a 0xc0978601019e 0xdc277802f0002) (w 0x7612584030046 0x213c06a81030559 0xbdc24087030806 0x7400880130072))) (q (q (w 0x19c10d80370046 0x322011c0d3003b 0x74011802f807a 0x1ed406183c0803b) (w 0x15942b780690ae6 0x9600e80248047 0x12042368283018d 0x9400e8053013a)) (q (w 0x7417b80af05ee 0x145c12540338436 0x14c10b80d6806f 0x62417b84ef02aa) (w 0xc6401280110072 0x7401b801d0066 0x74027402580ce 0x5ac00c401d804a))))))) (q (q (q (q (q (w 0x3e405480bd01e6 0x94017801c8067 0x961d68130803b 0x40a00ec07f0039) (w 0xb42017c09b0072 0x16c08b80a902c2 0xdc0058064806f 0x23427789210702)) (q (w 0x45c0284037803a 0x2404a80a300c6 0x24840fb801d006e 0x26277808d0702) (w 0x7402d808d00e5 0x600480030002 0x204078813b11f5 0x49409184050166))) (q (q (w 0x4400e805b0132 0x2600082f70072 0x201bc1170345 0x25a000c009005e) (w 0x427f8403011a 0x26191800189de 0x16c00482630159 0x2004c001003a)) (q (w 0xe040384001907a 0x2427f84030002 0x169402c85da8003 0x222c06040099242) (w 0x2fc04f85070c66 0x7601c801100c2 0x93a017c18b03cd 0x205c0e4403d905a)))) (q (q (q (w 0xdcc2b4404f8a8e 0x82416d40538666 0xf74000801f0aca 0x7c2b2824f019a) (w 0x60c042405580fe 0x13bc02a8663011a 0x16618d84ba80ab 0x114043800301a1)) (q (w 0x402682550026 0x16403f83dc808b 0x15427f808d008a 0x6404f80a880ab) (w 0x15400280e88033 0x99c05a812a80b3 0x1860008043066a 0x18428a805301c9))) (q (q (w 0x42b7808d0ada 0x1fc02c80550aca 0x1dd4094837080a7 0x3a403a81850006) (w 0xe02180e7013a 0x60c00181370acd 0x1a0c0298573011a 0xe000805509de)) (q (w 0x13bc001801f0079 0x5403b4053832a 0x93c0aa801f066a 0x20b202ac4ef0002) (w 0x7440714059803e 0x14f42a4800d0812 0x253c0c8819709e2 0x93c00f82bf09de))))) (q (w 0x6e4264400d8002 0x13bc02c800d099e 0x23402a824f0816 0x93c00f83b90006) (w 0x462006c4ef0006 0xf8c08f40558002 0x2cc285096e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1589363),(1,927848188752363584),(2,135),(3,13087236210),(4,623994323983012583492108689455),(5,139),(6,616566683046324054534106038424),(7,147),(8,1269899),(9,1286299),(10,121510464962674),(11,10268844167),(12,8855301934479769124928),(13,118210453258393),(14,9298240005715929555078),(15,1761313),(16,8855364977177434046575),(17,74962256221649571884302368),(18,1085491768299274374),(19,1121514514984067207),(21,136347630026807),(23,76171181906128715924234272),(25,1080969475967369249),(26,15705055355),(27,118210453184647),(28,1269907),(29,10738671763),(30,1080899648455303200),(31,14497276099),(32,579420623075063791717318795398),(33,12282388594),(34,70730056527723247449604129),(35,76170960639756735444033642),(36,8855256877590492594263),(37,16980123837),(38,105563586494497),(39,41210936157723575162122937133405954080),(41,614090802967753293984307789976),(42,16980582594),(43,1121528263040573593),(44,5111746631070339616434632138547232),(45,1581239),(46,15704481856),(47,2072769),(49,10335993998),(53,10738679958),(54,55011438017770938809368624),(55,124258908299378),(56,15704473718),(58,100616455241842),(60,117655932354615),(61,76171182000698815440535584),(62,968354193495605302),(63,241),(70,235),(71,118761685459079),(72,238),(76,100065961099318),(82,1080977168454828079),(84,10738679950),(86,124259244040374),(88,118209782366265),(93,10268860561),(98,1581213),(100,1917039),(101,128654807089290),(104,8633950009495437492338),(108,76171477094560799264915570),(109,12282183794),(114,124259176734834),(115,118209782046834),(117,139101241344157),(118,105563519238177),(119,138554169540718),(123,67078129066049),(130,136903627710614),(131,139101241319569),(136,704545),(143,67077591982135),(148,76472896883739457244823666),(157,1974507),(160,626472919717040028763824709664),(169,105563586011200),(177,1080992561349132398),(186,118207768830094),(196,9150458859502760444038),(202,1116998272919207993),(207,7600878292671528353824),(210,116561924391106),(219,549504033309073455),(229,14497276039),(231,105563586428961),(269,207),(272,1753202),(277,1761403),(285,67077927714903),(288,13087727702),(290,16643973175),(295,1966192),(301,1135039063197180016),(314,8855301925679783215136),(324,614090803668355699088503988256),(331,131955422773392),(336,968391028141899890),(345,1053959972763656298),(347,14563377184),(350,1135024766056366199),(360,819735406262214710),(373,66526628208672),(382,119304595562528),(388,563012083009462301),(393,16913244316),(420,563012083009314833),(435,6174670880),(454,15705071739),(459,138554573168874),(498,1135035762783248462),(560,118210453250190),(563,1139547609687883890),(576,8188248174),(578,1121496924475826326),(580,968374534997622918),(631,46),(639,1753174),(642,1080944184179867760),(728,16913350779),(771,136353804632183),(805,1490998),(806,131957099815024),(854,128655075270710),(859,131955220938833),(863,563012083009585200),(897,16912711773),(949,124806851911818),(954,1022417731935420554),(1035,1080977172481056822),(1046,508942495779250208),(1134,227),(1149,1917034),(1191,131955220668463),(1212,128656685883470)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577738 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x14dc1f28407036d 0x96c024405980b2 0x11402a8059129e 0x13bc001894f011a) (w 0x14c006c00d09fe 0x11441681628093 0x340ca80490c0e 0xc277894f011a)) (q (w 0x2c401e400d80fe 0xf6000804309de 0x61401c87750251 0x39c04e80cb00ea) (w 0x116000800d0086 0x23402288dd01c9 0xba022c001001a 0x13bc06d81850026))) (q (q (w 0x3402280010086 0x2c3b5402f8006 0xc01e80e5005e 0xca001c001001a) (w 0x34001804d0026 0x119a001c21b00fe 0xd2006c001002a 0x32009c003011a)) (q (w 0x3604883b50096 0x40e5800b01a1 0x340628703056e 0x1ec01b86b6802b) (w 0x54008803906ce 0x1c0c03f8091076a 0xe9c03c800d018a 0x13bc001808d11f6)))) (q (q (q (w 0x914038400d8026 0x360468013001a 0x1fc1da881706cd 0x135429d83050122) (w 0xc009c05b018a 0xd408f400d801a 0x192c088808d0192 0xe001805b001a)) (q (w 0xed4326814112f1 0x16c400084ef0122 0x36046807f00ba 0x17427782890d59) (w 0x3603f800d011a 0x55402386bf0011 0xaf418484d48013 0x2600484070566))) (q (q (w 0x44c00b80bb0031 0x15bc2ba8349093a 0x5600184ef0ada 0xbb4047801d00d5) (w 0x6600180550116 0x101c04c82d10151 0xc01d801701ee 0xacc03682bc805f)) (q (w 0x13fc01780f7080e 0x540aa800d0032 0x66277808d00aa 0xc4014839704d5) (w 0x740d280d100c6 0xbb404781050542 0x15400180010116 0x7400484fe803b))))) (q (q (q (q (w 0x13bc00686b7052e 0x4341898113002a 0x23402a80030032 0x8a004c24f0436) (w 0x54a00cc0090436 0xb7c1758275020e 0x242b9801909fe 0x294122804e8033)) (q (w 0x34277824f0436 0x3600c80098012 0x23400680090029 0x3b4020400980fe) (w 0x7c07581cf002e 0xc00480f90076 0x23406480ef011a 0x24088864b080e))) (q (q (w 0xe409781888013 0x1d406d84850022 0x400480430112 0x3602f80098006) (w 0x6c016805701b1 0x45401d800102ea 0x560048003002e 0x3400a80010441)) (q (w 0x4c115802a8003 0x440288027129e 0x118400084ef0036 0x67a001c0030012) (w 0x253c2d88481080e 0x314006870309de 0x16c00184ff0002 0x3ba000c08d0012)))) (q (q (q (w 0x101c277894f011a 0x24088805b0c96 0x86c03f800d0002 0x2001c2150003) (w 0x10bc00340098422 0xfa003c0010b02 0x36088857d05fa 0x14d42be823b00dd)) (q (w 0x34282401180fa 0x3c002800b0002 0x15e40038021023e 0x400780050016) (w 0x237400380210022 0x3c00280010006 0x1bc29a400d8016 0x3409d838c8023))) (q (q (w 0x100c00840138002 0x23740018001080e 0xc12080248007 0x2446e8005001a) (w 0xe9400984810002 0x3409d85870af2 0x122405640098002 0x1400080090afa)) (q (w 0x16005800f11ba 0x41d3808d0b0d 0x1c00280030902 0x9de) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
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
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h48 h79 h84 h86 h87 h90 h95 h109 h112 h115 h123 h125 h128 h143
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u63 := Z3230
  have u127 := Z3231
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2577738 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1654 u95 95) u128 128),(R u63 Z3025 63),(R u65 Z24 65)⟩,⟨Z522,Z2011,Z3489,Z522⟩,⟨(R u48 Z792 48),Z2329,(R Z3997 u109 109),(R u48 Z792 48)⟩,⟨Z1375,(R Z2750 u125 125),(R Z4084 u109 109),Z1375⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1735 98),(R Z3121 u123 123),(R u65 Z129 65)⟩,⟨Z562,Z2093,Z3906,Z562⟩,⟨(R u82 (R u65 Z859 65) 82),(R u63 Z2396 63),(R Z4022 u87 87),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1430,(R u63 Z2814 63),Z4111,Z1430⟩⟩,⟨⟨Z300,(R u98 Z1828 98),Z3220,Z300⟩,⟨(R u79 Z656 79),Z2178,Z3928,(R u79 Z656 79)⟩,⟨(R (R Z1070 u86 86) u87 87),(R u98 (R u82 Z2586 82) 98),Z4045,(R (R Z1070 u86 86) u87 87)⟩,⟨Z1500,Z2889,(R Z4132 u109 109),Z1500⟩⟩,⟨⟨Z405,(R u98 Z1942 98),(R u63 Z3245 63),Z405⟩,⟨(R u79 Z751 79),(R u48 Z2230 48),(R Z3951 u109 109),(R u79 Z751 79)⟩,⟨Z1235,Z2647,Z4064,Z1235⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z2961 u123 123) u125 125),Z4167,(R (R Z1551 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 (R u1 Z1663 1) 34),(R Z3042 u51 51),(R u65 Z28 65)⟩,⟨(R u79 Z544 79),(R u48 Z2026 48),Z3800,(R u79 Z544 79)⟩,⟨(R u48 Z796 48),(R u48 Z2345 48),Z4009,(R u48 Z796 48)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2755,Z4095,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1740 98),(R u63 Z3127 63),(R u65 Z221 65)⟩,⟨Z604,(R Z2115 u109 109),Z3913,Z604⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R u48 Z2456 48) u176 176),(R Z4030 u87 87),(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1444 u84 84) u90 90),(R u63 Z2826 63),Z4117,(R (R Z1444 u84 84) u90 90)⟩⟩,⟨⟨(R u79 Z331 79),(R u98 Z1838 98),(R (R Z3225 u125 125) u128 128),(R u79 Z331 79)⟩,⟨Z703,Z2198,Z3935,Z703⟩,⟨(R Z1151 u151 151),(R u115 Z2624 115),Z4049,(R Z1151 u151 151)⟩,⟨Z1507,(R Z2906 u128 128),Z4148,Z1507⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1950 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u65 Z446 65)⟩,⟨(R u79 Z757 79),Z2257,Z3958,(R u79 Z757 79)⟩,⟨Z1277,(R u115 Z2681 115),(R Z4069 u109 109),Z1277⟩,⟨(R u63 Z1566 63),Z2966,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 (R u65 Z1689 65) 98),Z3091,(R u65 Z32 65)⟩,⟨Z548,Z2053,Z3895,Z548⟩,⟨(R u79 Z806 79),(R (R Z2377 u109 109) u112 112),Z4014,(R u79 Z806 79)⟩,⟨Z1400,Z2787,Z4100,Z1400⟩⟩,⟨⟨(R u65 Z233 65),(R u115 Z1780 115),(R u63 Z3137 63),(R u65 Z233 65)⟩,⟨Z616,(R u98 Z2151 98),Z3918,Z616⟩,⟨(R (R Z964 u84 84) u87 87),(R (R u48 Z2460 48) u176 176),Z4035,(R (R Z964 u84 84) u87 87)⟩,⟨(R Z1470 u157 157),(R u127 (R u115 Z2843 115) 127),Z4122,(R Z1470 u157 157)⟩⟩,⟨⟨(R Z349 u87 87),Z1866,(R u63 Z3233 63),(R Z349 u87 87)⟩,⟨Z709,(R Z2219 u123 123),Z3942,Z709⟩,⟨Z1182,(R u115 Z2633 115),Z4053,Z1182⟩,⟨Z1513,(R Z2911 u128 128),Z4159,Z1513⟩⟩,⟨⟨(R u65 Z452 65),(R Z1982 u167 167),(R u63 Z3268 63),(R u65 Z452 65)⟩,⟨(R (R u79 Z773 79) u95 95),Z2269,Z3983,(R (R u79 Z773 79) u95 95)⟩,⟨(R Z1286 u90 90),Z2710,Z4076,(R Z1286 u90 90)⟩,⟨Z1620,Z2997,Z1620,Z1620⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u34 (R Z1729 u2 2) 34),Z3117,(R u65 Z125 65)⟩,⟨(R u79 Z555 79),(R Z2062 u112 112),Z3901,(R u79 Z555 79)⟩,⟨Z815,(R u63 (R u48 Z2385 48) 63),(R Z4018 u87 87),Z815⟩,⟨Z1413,(R Z2802 u86 86),(R Z4104 u109 109),Z1413⟩⟩,⟨⟨Z275,(R u115 Z1792 115),Z3177,Z275⟩,⟨(R u79 Z646 79),(R u98 Z2160 98),Z3924,(R u79 Z646 79)⟩,⟨(R u18 Z985 18),(R u34 (R u18 Z2557 18) 34),Z4039,(R u18 Z985 18)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z2880 u184 184),(R Z4128 u109 109),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z389,(R Z1904 u109 109),(R u63 Z3238 63),Z389⟩,⟨Z720,Z2223,Z3946,Z720⟩,⟨Z1199,(R (R u115 Z2642 115) u123 123),Z4060,Z1199⟩,⟨Z1529,Z2948,Z4163,Z1529⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z2003,(R u63 (R u48 Z3272 48) 63),(R (R Z509 u66 66) u90 90)⟩,⟨Z777,(R Z2297 u173 173),Z3988,Z777⟩,⟨Z1350,Z2730,Z4080,Z1350⟩,⟨(R Z1631 u160 160),(R Z3016 u90 90),(R Z1631 u160 160),(R Z1631 u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1655 u95 95) u128 128),(R u63 Z3030 63),(R u65 Z25 65)⟩,⟨(R u79 Z539 79),(R u48 Z2019 48),Z3496,(R u79 Z539 79)⟩,⟨(R u48 Z793 48),(R u48 Z2332 48),(R Z3998 u109 109),(R u48 Z793 48)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2751 u125 125),Z4090,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1736 98),(R (R Z3122 u123 123) u128 128),(R u65 Z130 65)⟩,⟨Z565,Z2094,Z3907,Z565⟩,⟨(R u82 (R u65 Z862 65) 82),(R u127 Z2425 127),(R (R Z4024 u87 87) u109 109),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1439,(R u63 Z2815 63),Z4112,Z1439⟩⟩,⟨⟨Z310,(R u98 Z1829 98),Z3221,Z310⟩,⟨(R u79 Z658 79),(R Z2191 u171 171),Z3929,(R u79 Z658 79)⟩,⟨(R (R Z1072 u86 86) u87 87),(R u98 (R u82 Z2587 82) 98),Z4046,(R (R Z1072 u86 86) u87 87)⟩,⟨Z1502,Z2892,Z4144,Z1502⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1944 98),(R u63 Z3246 63),(R u65 Z437 65)⟩,⟨(R u79 Z752 79),(R u48 Z2242 48),Z3954,(R u79 Z752 79)⟩,⟨Z1248,(R Z2671 u51 51),Z4066,Z1248⟩,⟨(R u63 Z1557 63),(R Z2962 u123 123),(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u34 (R u1 Z1666 1) 34),Z3071,(R u65 Z29 65)⟩,⟨(R u79 Z545 79),(R u48 Z2031 48),Z3849,(R u79 Z545 79)⟩,⟨(R u48 Z797 48),Z2374,Z4010,(R u48 Z797 48)⟩,⟨Z1394,Z2762,Z4096,Z1394⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1742 98),(R u63 Z3128 63),(R u65 Z225 65)⟩,⟨Z612,(R u34 Z2131 34),Z3914,Z612⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90),(R (R u48 Z2457 48) u176 176),(R Z4032 u87 87),(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90)⟩,⟨(R (R Z1446 u84 84) u90 90),(R u127 Z2834 127),Z4119,(R (R Z1446 u84 84) u90 90)⟩⟩,⟨⟨(R u79 Z335 79),(R u98 Z1839 98),(R (R Z3226 u125 125) u128 128),(R u79 Z335 79)⟩,⟨Z704,Z2200,Z3936,Z704⟩,⟨(R Z1153 u151 151),(R u115 Z2626 115),Z4050,(R Z1153 u151 151)⟩,⟨Z1509,(R Z2907 u128 128),Z4150,Z1509⟩⟩,⟨⟨(R u65 Z447 65),Z1955,(R u63 Z3265 63),(R u65 Z447 65)⟩,⟨(R u79 Z765 79),Z2258,Z3959,(R u79 Z765 79)⟩,⟨Z1280,Z2690,Z4072,Z1280⟩,⟨(R u63 Z1568 63),Z2989,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 (R u65 Z1692 65) 98),(R Z3094 u188 188),(R (R u65 Z34 65) u66 66)⟩,⟨(R u79 Z550 79),Z2056,Z3896,(R u79 Z550 79)⟩,⟨(R u79 Z808 79),(R (R Z2378 u109 109) u112 112),Z4015,(R u79 Z808 79)⟩,⟨Z1401,Z2793,Z4101,Z1401⟩⟩,⟨⟨(R u65 Z237 65),(R u115 Z1789 115),(R u63 Z3138 63),(R u65 Z237 65)⟩,⟨Z618,(R u98 Z2154 98),Z3921,Z618⟩,⟨(R u18 Z972 18),Z2488,Z4036,(R u18 Z972 18)⟩,⟨(R Z1471 u157 157),(R u127 Z2846 127),Z4123,(R Z1471 u157 157)⟩⟩,⟨⟨Z353,Z1881,(R u63 Z3234 63),Z353⟩,⟨Z713,(R Z2220 u123 123),(R Z3943 u87 87),Z713⟩,⟨Z1190,(R u115 Z2636 115),Z4054,Z1190⟩,⟨Z1514,Z2912,Z4160,Z1514⟩⟩,⟨⟨Z455,(R Z1983 u167 167),(R u63 Z3269 63),Z455⟩,⟨(R (R u79 Z774 79) u95 95),(R Z2270 u112 112),Z3984,(R (R u79 Z774 79) u95 95)⟩,⟨(R u18 Z1299 18),(R Z2721 u181 181),Z4077,(R u18 Z1299 18)⟩,⟨(R Z1628 u160 160),Z3003,(R Z1628 u160 160),(R Z1628 u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1730 98),(R (R Z3118 u123 123) u128 128),(R u65 Z126 65)⟩,⟨(R u79 Z556 79),(R Z2063 u112 112),Z3902,(R u79 Z556 79)⟩,⟨Z817,(R u63 (R u48 Z2388 48) 63),(R Z4019 u87 87),Z817⟩,⟨Z1418,(R Z2804 u86 86),Z4107,Z1418⟩⟩,⟨⟨Z288,Z1794,(R Z3198 u190 190),Z288⟩,⟨(R u79 Z647 79),(R u98 Z2161 98),Z3925,(R u79 Z647 79)⟩,⟨Z1023,(R u34 (R u18 Z2561 18) 34),(R Z4040 u109 109),Z1023⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z2881 u184 184),(R Z4129 u109 109),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z400,(R u98 Z1932 98),(R u63 Z3240 63),Z400⟩,⟨Z721,(R u48 Z2224 48),Z3948,Z721⟩,⟨Z1202,(R (R u115 Z2644 115) u123 123),Z4061,Z1202⟩,⟨Z1530,Z2958,Z4164,Z1530⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z2008,(R u63 Z3273 63),(R (R Z510 u66 66) u90 90)⟩,⟨Z789,(R Z2299 u173 173),Z3992,Z789⟩,⟨(R Z1364 u155 155),Z2733,Z4081,(R Z1364 u155 155)⟩,⟨Z1643,(R Z3017 u90 90),Z1643,Z1643⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1656 u95 95) u128 128),(R u63 Z3031 63),(R u65 Z26 65)⟩,⟨Z541,(R u48 Z2020 48),Z3582,Z541⟩,⟨Z794,(R u48 Z2333 48),Z4004,Z794⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2752 u125 125),Z4093,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u98 Z1737 98),(R u63 Z3125 63),(R (R Z190 u66 66) u84 84)⟩,⟨Z584,Z2106,(R Z3908 u109 109),Z584⟩,⟨(R u82 (R u65 Z864 65) 82),(R u127 (R u79 Z2427 79) 127),(R Z4027 u87 87),(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1441 u84 84) u90 90),(R u63 Z2820 63),Z4113,(R (R Z1441 u84 84) u90 90)⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z1836 98),Z3222,(R u79 Z328 79)⟩,⟨(R Z669 u109 109),(R Z2193 u171 171),(R Z3930 u109 109),(R Z669 u109 109)⟩,⟨(R Z1075 u87 87),(R u115 Z2621 115),Z4047,(R Z1075 u87 87)⟩,⟨Z1503,Z2898,Z4145,Z1503⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1948 98),(R (R u63 Z3247 63) u191 191),(R u65 Z440 65)⟩,⟨(R u79 Z754 79),Z2252,Z3956,(R u79 Z754 79)⟩,⟨Z1273,(R u115 Z2678 115),Z4067,Z1273⟩,⟨(R u63 Z1560 63),(R (R Z2964 u123 123) u125 125),(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u34 (R u1 Z1668 1) 34),Z3075,(R u65 Z30 65)⟩,⟨Z546,Z2041,Z3857,Z546⟩,⟨(R u79 Z804 79),Z2375,Z4012,(R u79 Z804 79)⟩,⟨Z1395,Z2781,Z4098,Z1395⟩⟩,⟨⟨(R u65 Z231 65),(R u98 (R Z1745 u66 66) 98),(R u63 Z3135 63),(R u65 Z231 65)⟩,⟨Z613,(R u98 Z2145 98),Z3916,Z613⟩,⟨Z917,(R (R u48 Z2458 48) u176 176),(R Z4033 u87 87),Z917⟩,⟨Z1447,(R u127 (R u115 Z2837 115) 127),Z4120,Z1447⟩⟩,⟨⟨(R u79 Z341 79),(R u98 Z1840 98),(R (R Z3227 u125 125) u128 128),(R u79 Z341 79)⟩,⟨Z705,Z2201,Z3938,Z705⟩,⟨(R Z1154 u151 151),(R u115 Z2627 115),Z4051,(R Z1154 u151 151)⟩,⟨Z1510,(R Z2909 u128 128),Z4152,Z1510⟩⟩,⟨⟨(R u65 Z449 65),Z1958,(R u63 Z3266 63),(R u65 Z449 65)⟩,⟨(R (R u79 Z771 79) u95 95),Z2259,Z3960,(R (R u79 Z771 79) u95 95)⟩,⟨(R Z1282 u90 90),(R Z2699 u84 84),Z4074,(R Z1282 u90 90)⟩,⟨(R u63 Z1571 63),Z2992,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 (R u65 Z1694 65) 98),Z3111,(R u65 Z115 65)⟩,⟨(R u79 Z551 79),(R Z2059 u112 112),Z3899,(R u79 Z551 79)⟩,⟨(R u79 Z809 79),(R (R Z2379 u109 109) u112 112),Z4016,(R u79 Z809 79)⟩,⟨Z1404,Z2800,Z4102,Z1404⟩⟩,⟨⟨(R u65 Z238 65),Z1790,(R u63 Z3139 63),(R u65 Z238 65)⟩,⟨Z628,(R u98 Z2157 98),(R Z3922 u87 87),Z628⟩,⟨(R u18 Z981 18),(R u115 Z2525 115),Z4037,(R u18 Z981 18)⟩,⟨Z1478,(R u127 (R u115 Z2849 115) 127),(R Z4125 u109 109),Z1478⟩⟩,⟨⟨Z382,Z1894,(R u63 Z3236 63),Z382⟩,⟨Z718,(R Z2221 u123 123),Z3944,Z718⟩,⟨Z1191,(R u115 Z2639 115),(R Z4055 u109 109),Z1191⟩,⟨Z1515,(R Z2935 u185 185),Z4161,Z1515⟩⟩,⟨⟨Z486,(R Z1984 u167 167),(R u63 (R u48 Z3270 48) 63),Z486⟩,⟨(R (R u79 Z775 79) u95 95),(R Z2271 u112 112),Z3986,(R (R u79 Z775 79) u95 95)⟩,⟨(R u18 Z1303 18),(R Z2724 u181 181),Z4078,(R u18 Z1303 18)⟩,⟨(R Z1629 u160 160),(R Z3013 u90 90),(R Z1629 u160 160),(R Z1629 u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1731 98),(R (R Z3119 u123 123) u128 128),(R u65 Z127 65)⟩,⟨(R u79 Z557 79),Z2064,Z3903,(R u79 Z557 79)⟩,⟨Z820,(R u63 (R u48 Z2390 48) 63),(R Z4020 u87 87),Z820⟩,⟨Z1426,Z2806,Z4109,Z1426⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u34 Z1813 34),(R Z3200 u190 190),(R (R Z296 u66 66) u86 86)⟩,⟨Z650,(R u98 Z2163 98),Z3926,Z650⟩,⟨Z1038,(R u98 (R u82 Z2577 82) 98),Z4042,Z1038⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z2883 u184 184),(R Z4130 u109 109),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z401,(R u98 Z1936 98),(R u63 Z3241 63),Z401⟩,⟨Z722,(R u48 Z2228 48),Z3949,Z722⟩,⟨Z1228,(R (R u115 Z2645 115) u123 123),Z4062,Z1228⟩,⟨Z1536,(R (R Z2959 u123 123) u125 125),Z4165,Z1536⟩⟩,⟨⟨(R (R Z511 u66 66) u90 90),Z2009,(R u63 (R u48 Z3274 48) 63),(R (R Z511 u66 66) u90 90)⟩,⟨(R u48 Z790 48),(R Z2300 u173 173),Z3994,(R u48 Z790 48)⟩,⟨Z1369,(R Z2747 u125 125),Z4082,Z1369⟩,⟨Z1644,(R u63 Z3019 63),Z1644,Z1644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z1657 u95 95) u128 128),(R u63 Z3037 63),(R u65 Z27 65)⟩,⟨(R u79 Z543 79),Z2021,Z3641,(R u79 Z543 79)⟩,⟨(R u48 Z795 48),Z2339,Z4008,(R u48 Z795 48)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2753,Z4094,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u98 Z1739 98),(R u63 Z3126 63),(R (R Z191 u66 66) u84 84)⟩,⟨Z601,(R Z2112 u109 109),Z3911,Z601⟩,⟨(R u82 (R u65 Z866 65) 82),(R u127 (R u79 Z2428 79) 127),(R Z4029 u87 87),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1442 u84 84) u90 90),(R u63 Z2821 63),(R Z4114 u109 109),(R (R Z1442 u84 84) u90 90)⟩⟩,⟨⟨Z330,(R u98 Z1837 98),(R (R Z3224 u125 125) u128 128),Z330⟩,⟨Z701,Z2197,Z3933,Z701⟩,⟨Z1133,(R u115 Z2623 115),Z4048,Z1133⟩,⟨Z1504,Z2901,Z4146,Z1504⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1949 98),(R u127 Z3260 127),(R u65 Z443 65)⟩,⟨(R u79 Z755 79),Z2253,Z3957,(R u79 Z755 79)⟩,⟨Z1274,(R u115 Z2679 115),Z4068,Z1274⟩,⟨(R u63 Z1562 63),Z2965,(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u34 (R u1 Z1669 1) 34),Z3085,(R u65 Z31 65)⟩,⟨Z547,Z2047,Z3868,Z547⟩,⟨(R u79 Z805 79),(R (R Z2376 u109 109) u112 112),Z4013,(R u79 Z805 79)⟩,⟨Z1399,Z2782,Z4099,Z1399⟩⟩,⟨⟨(R u65 Z232 65),Z1746,(R u63 Z3136 63),(R u65 Z232 65)⟩,⟨Z614,(R u98 Z2148 98),Z3917,Z614⟩,⟨(R u115 Z963 115),(R (R u48 Z2459 48) u176 176),Z4034,(R u115 Z963 115)⟩,⟨(R Z1469 u157 157),(R u127 Z2840 127),Z4121,(R Z1469 u157 157)⟩⟩,⟨⟨(R u79 Z344 79),(R u98 Z1841 98),(R u63 Z3232 63),(R u79 Z344 79)⟩,⟨Z707,(R Z2217 u123 123),Z3939,Z707⟩,⟨(R Z1155 u151 151),(R u115 Z2632 115),Z4052,(R Z1155 u151 151)⟩,⟨Z1512,(R Z2910 u128 128),Z4158,Z1512⟩⟩,⟨⟨(R u65 Z450 65),(R Z1979 u167 167),(R u63 (R u48 Z3267 48) 63),(R u65 Z450 65)⟩,⟨(R u79 Z772 79),Z2265,(R Z3982 u87 87),(R u79 Z772 79)⟩,⟨(R Z1285 u90 90),Z2700,Z4075,(R Z1285 u90 90)⟩,⟨Z1606,Z2994,Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 (R u65 Z1695 65) 98),Z3113,(R u65 Z117 65)⟩,⟨Z554,(R Z2061 u112 112),(R Z3900 u87 87),Z554⟩,⟨(R u79 Z811 79),Z2382,(R Z4017 u87 87),(R u79 Z811 79)⟩,⟨Z1411,(R Z2801 u86 86),Z4103,Z1411⟩⟩,⟨⟨(R u65 Z239 65),(R u115 Z1791 115),(R u63 Z3140 63),(R u65 Z239 65)⟩,⟨(R u79 Z645 79),(R u98 Z2158 98),Z3923,(R u79 Z645 79)⟩,⟨(R u18 Z983 18),Z2539,Z4038,(R u18 Z983 18)⟩,⟨Z1479,Z2859,(R Z4126 u109 109),Z1479⟩⟩,⟨⟨Z385,(R Z1900 u109 109),(R u63 Z3237 63),Z385⟩,⟨Z719,(R Z2222 u123 123),Z3945,Z719⟩,⟨Z1192,(R (R u115 Z2641 115) u123 123),Z4058,Z1192⟩,⟨Z1516,Z2947,Z4162,Z1516⟩⟩,⟨⟨Z498,Z1985,(R u63 Z3271 63),Z498⟩,⟨(R (R u79 Z776 79) u95 95),(R Z2275 u112 112),Z3987,(R (R u79 Z776 79) u95 95)⟩,⟨Z1341,(R Z2726 u181 181),Z4079,Z1341⟩,⟨(R Z1630 u160 160),(R Z3015 u90 90),(R Z1630 u160 160),(R Z1630 u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1732 98),(R (R Z3120 u123 123) u128 128),(R u65 Z128 65)⟩,⟨Z558,Z2076,Z3905,Z558⟩,⟨(R Z829 u112 112),(R u63 Z2394 63),(R Z4021 u87 87),(R Z829 u112 112)⟩,⟨Z1427,(R u63 Z2808 63),Z4110,Z1427⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u98 Z1827 98),(R Z3201 u190 190),(R (R Z298 u66 66) u86 86)⟩,⟨Z652,Z2170,Z3927,Z652⟩,⟨Z1069,(R u98 (R u82 Z2583 82) 98),Z4043,Z1069⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z2884 u184 184),(R Z4131 u109 109),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z403,(R u98 Z1937 98),(R u63 Z3243 63),Z403⟩,⟨Z723,(R u48 Z2229 48),Z3950,Z723⟩,⟨(R (R (R Z1231 u84 84) u86 86) u87 87),(R (R u115 Z2646 115) u123 123),Z4063,(R (R (R Z1231 u84 84) u86 86) u87 87)⟩,⟨Z1542,(R (R Z2960 u123 123) u125 125),Z4166,Z1542⟩⟩,⟨⟨Z512,Z2010,Z3328,Z512⟩,⟨Z791,(R Z2302 u173 173),Z3996,Z791⟩,⟨Z1370,(R Z2748 u125 125),(R Z4083 u109 109),Z1370⟩,⟨Z1649,(R u63 Z3024 63),Z1649,Z1649⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
