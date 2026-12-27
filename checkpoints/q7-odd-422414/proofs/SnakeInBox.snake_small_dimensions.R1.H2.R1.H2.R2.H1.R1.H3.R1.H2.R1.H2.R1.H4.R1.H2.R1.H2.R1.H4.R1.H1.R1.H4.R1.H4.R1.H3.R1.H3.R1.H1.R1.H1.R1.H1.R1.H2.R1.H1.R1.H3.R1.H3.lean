import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2083891 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 100617260679318) (lf 127008828350631) (lf 14362001475)) (node (lf 10134659219) (lf 1679561) (lf 4501537041969656250418) (lf 10134659219)) (node (lf 121508719730837) (lf 132505178595533) (lf 8657838145) (lf 121508719730837)) (node (lf 1548429) (lf 119311441666201) (lf 117658213859356) (lf 1548429))) (node (node (lf 13355835527) (lf 136351858475160) (lf 136355549880520) (lf 133054732320846)) (node (lf 5838675991) (lf 1646665) (lf 8121147495) (lf 5838675991)) (node (lf 532497) (lf 63228026216531) (lf 3178845) (lf 532497)) (node (lf 96218677297294) (lf 549489738181656650) (lf 11677491246) (lf 96218677297294))) (node (node (lf 13624270987) (lf 102816283967642) (lf 132507057873101) (lf 15033213024)) (node (lf 963870385950048390) (lf 58829979607051) (lf 136905641107641) (lf 963870385950048390)) (node (lf 56628540153895) (lf 16443482325) (lf 117657408552976) (lf 56628540153895)) (node (lf 132504104607889) (lf 1008927826794610844) (lf 117659958689846) (lf 132504104607889))) (node (node (lf 96216999387271) (lf 106115557171377) (lf 7449927727) (lf 96216999387271)) (node (lf 50031738724379) (lf 44535523139655) (lf 16376496316) (lf 50031738724379)) (node (lf 11745452171) (lf 972895731106496662) (lf 113259898847256) (lf 11745452171)) (node (lf 31339772796951) (lf 106994141370980030466244642) (lf 131953878499386) (lf 31339772796951)))) (node (node (node (lf 1204363) (lf 35737953558553) (lf 127008761233574) (lf 15033983072)) (node (lf 12013723795) (lf 1630279) (lf 134156727894226) (lf 12013723795)) (node (lf 990895282651873420) (lf 132506252353743) (lf 3326211) (lf 990895282651873420)) (node (lf 1433647) (lf 136903762026649) (lf 126454307012636) (lf 1433647))) (node (node (lf 84122371432583) (lf 33539064487963) (lf 4501501009324950503466) (lf 14362124374)) (node (lf 3691175943) (lf 15638012103) (lf 7986896983) (lf 3691175943)) (node (lf 6509797401) (lf 133605092925651) (lf 3342691) (lf 6509797401)) (node (lf 62126769446959) (lf 1810525) (lf 11677679662) (lf 62126769446959))) (node (node (lf 86321394720907) (lf 12953559227) (lf 16175177933) (lf 133055940280416)) (node (lf 101715094446217) (lf 927853687049044106) (lf 136905573990584) (lf 101715094446217)) (node (lf 127005875364007) (lf 1761367) (lf 128652524994576) (lf 127005875364007)) (node (lf 32439284424723) (lf 15034138830) (lf 128655075131446) (lf 32439284424723))) (node (node (lf 113811198697607) (lf 12953518256) (lf 132506789224625) (lf 113811198697607)) (node (lf 50031738707979) (lf 495439394686681102) (lf 1056891) (lf 50031738707979)) (node (lf 15771984011) (lf 66526426882121) (lf 126454038577176) (lf 15771984011)) (node (lf 531455546046693414) (lf 133056612294850) (lf 13087801408) (lf 531455546046693414)))) (node (node (node (lf 1543626759) (lf 66524279136281) (lf 66528037642313) (lf 16241942642)) (node (lf 14161436819) (lf 113812943986823) (lf 2007157) (lf 14161436819)) (node (lf 1745010702) (lf 132505178579089) (lf 3309867) (lf 1745010702)) (node (lf 495422350444281870) (lf 136903761928345) (lf 136349911810076) (lf 495422350444281870))) (node (node (lf 109961364447366) (lf 549472143847800858) (lf 129758144512202) (lf 133055269191766)) (node (lf 118207768879251) (lf 15638143177) (lf 7986667575) (lf 118207768879251)) (node (lf 4362280977) (lf 1744981) (lf 3219847) (lf 4362280977)) (node (lf 11879702673) (lf 12839366271999003951132) (lf 128654538260526) (lf 11879702673))) (node (node (lf 1171471) (lf 1548475) (lf 7584211051) (lf 133056342933606)) (node (lf 828746454143238280) (lf 14832738507) (lf 8255332411) (lf 828746454143238280)) (node (lf 126455515504774) (lf 531473140380385302) (lf 85772107743256) (lf 126455515504774)) (node (lf 133602945163411) (lf 15101305049) (lf 105565599039546) (lf 133602945163411))) (node (node (lf 114908697059465) (lf 811075) (lf 132506722107568) (lf 114908697059465)) (node (lf 102265051635858) (lf 13893197967) (lf 1007727) (lf 102265051635858)) (node (lf 129205167022219) (lf 66526963769369) (lf 136349643374616) (lf 129205167022219)) (node (lf 101717107957927) (lf 1892455) (lf 123158187999296) (lf 101717107957927)))) (node (node (node (lf 9597689991) (lf 136901614297241) (lf 136905372803273) (lf 123159127523406)) (node (lf 116558434312338) (lf 127008023044231) (lf 16443662549) (lf 116558434312338)) (node (lf 794653) (lf 132506252353681) (lf 3293509) (lf 794653)) (node (lf 96218744414351) (lf 67626206978131) (lf 15033172003) (lf 96218744414351))) (node (node (lf 10403029131) (lf 103916399583387) (lf 129207784521898) (lf 15704342618)) (node (lf 118209782145171) (lf 1663051) (lf 4722911483303528431672) (lf 118209782145171)) (node (lf 811043) (lf 14832804051) (lf 100065222246416) (lf 811043)) (node (lf 132503030849681) (lf 123709890863261) (lf 102266795671606) (lf 132503030849681))) (node (node (lf 5301723143) (lf 12953559197) (lf 7449960551) (lf 136355146301546)) (node (lf 972878684850651272) (lf 15906611405) (lf 16443613405) (lf 972878684850651272)) (node (lf 32438747488267) (lf 14564384967) (lf 102264782405656) (lf 32438747488267)) (node (lf 133053390676114) (lf 1859683) (lf 12482986042) (lf 133053390676114))) (node (node (lf 936845489248256136) (lf 1859779) (lf 65428660183123) (lf 936845489248256136)) (node (lf 86322065875085) (lf 53331750412361) (lf 8658034785) (lf 86322065875085)) (node (lf 1941675) (lf 123709622509769) (lf 102265050841116) (lf 1941675)) (node (lf 101167352135846) (lf 4353927053985891008550) (lf 131954281152576) (lf 101167352135846))))) (node (node (node (node (lf 1138823) (lf 1515577) (lf 127558852821190) (lf 14362894422)) (node (lf 10403094675) (lf 1745097) (lf 134706483716307) (lf 10403094675)) (node (lf 846763051944411276) (lf 114912858316945) (lf 3162371) (lf 846763051944411276)) (node (lf 1941693) (lf 136903762043033) (lf 10469720092) (lf 1941693))) (node (node (lf 11208417415) (lf 136352328261784) (lf 1925227) (lf 136353267253326)) (node (lf 47832447000599) (lf 5973286983) (lf 8121147479) (lf 47832447000599)) (node (lf 794641) (lf 50033618214931) (lf 3318163) (lf 794641)) (node (lf 1450033) (lf 549489738181656602) (lf 13087653934) (lf 1450033))) (node (node (lf 11476885643) (lf 1548349) (lf 16175177963) (lf 126458870415456)) (node (lf 1253401) (lf 129206509478091) (lf 136904835801273) (lf 1253401)) (node (lf 30239724199943) (lf 14832803989) (lf 9664413712) (lf 30239724199943)) (node (lf 1080969475564880016) (lf 1843415) (lf 12214550582) (lf 1080969475564880016))) (node (node (lf 113809185431687) (lf 106115490054320) (lf 7449731119) (lf 113809185431687)) (node (lf 6107127827) (lf 495439944778072134) (lf 16376365244) (lf 6107127827)) (node (lf 15772016811) (lf 1777753) (lf 117657945423896) (lf 15772016811)) (node (lf 30239992635415) (lf 133606435250403) (lf 133053390143546) (lf 30239992635415)))) (node (node (node (lf 1597579) (lf 66524816023607) (lf 1908841) (lf 15436636262)) (node (lf 14161207443) (lf 56630687948871) (lf 134156727894194) (lf 14161207443)) (node (lf 8117414155484147122316) (lf 132505178595473) (lf 3350935) (lf 8117414155484147122316)) (node (lf 26941189316623) (lf 136904298930377) (lf 128653330300956) (lf 26941189316623))) (node (node (lf 110510650499207) (lf 32439015923739) (lf 130307900334283) (lf 126458199326806)) (node (lf 5838659591) (lf 14564335817) (lf 7986896951) (lf 5838659591)) (node (lf 4362313745) (lf 133605092909203) (lf 3342701) (lf 4362313745)) (node (lf 62125695688721) (lf 53332555817045) (lf 123156980039726) (lf 62125695688721))) (node (node (lf 10537279629) (lf 106115557187741) (lf 1974509) (lf 136354475212896)) (node (lf 119307280490633) (lf 1053954476615417994) (lf 136904768684216) (lf 119307280490633)) (node (lf 127005338427527) (lf 47834326425623) (lf 131951059927056) (lf 127005338427527)) (node (lf 63225878470707) (lf 1843297) (lf 131953610063926) (lf 63225878470707))) (node (node (lf 783705509597364358) (lf 581699) (lf 132506990739664) (lf 783705509597364358)) (node (lf 102814874558611) (lf 14027448523) (lf 1056887) (lf 102814874558611)) (node (lf 102816082649227) (lf 66526426882073) (lf 128653061865496) (lf 102816082649227)) (node (lf 531455546046693398) (lf 827491) (lf 113262583201856) (lf 531455546046693398)))) (node (node (node (lf 4764852231) (lf 66524816023577) (lf 136905372803303) (lf 16644595832)) (node (lf 7748434236364146507923) (lf 127008023060679) (lf 13724904574675183108148) (lf 7748434236364146507923)) (node (lf 237593) (lf 132506252353737) (lf 3350935) (lf 237593)) (node (lf 495422350444249102) (lf 8265118743802991411352) (lf 11677319203) (lf 495422350444249102))) (node (node (lf 1812062219) (lf 549471593488007194) (lf 129758144512170) (lf 136353804124246)) (node (lf 100615582834823) (lf 14564270217) (lf 2039929) (lf 100615582834823)) (node (lf 6510092313) (lf 6241853525) (lf 83572547584016) (lf 6510092313)) (node (lf 16174686383) (lf 15101305045) (lf 131953073193006) (lf 16174686383))) (node (node (lf 3154255887) (lf 12685107357) (lf 7584211047) (lf 136354877866086)) (node (lf 972861642219094152) (lf 15906480331) (lf 8255266907) (lf 972861642219094152)) (node (lf 126456052375686) (lf 531472590289027094) (lf 10200834072) (lf 126456052375686)) (node (lf 133603213598867) (lf 15101305041) (lf 13087752250) (lf 133603213598867))) (node (node (lf 792713258540826760) (lf 1630403) (lf 1085497268139327664) (lf 792713258540826760)) (node (lf 102265051635850) (lf 936862535504150670) (lf 974959) (lf 102265051635850)) (node (lf 1450155) (lf 123709622509781) (lf 10469269532) (lf 1450155)) (node (lf 101717107957911) (lf 4353927054535982596166) (lf 12885729344) (lf 101717107957911)))) (node (node (node (lf 11208302727) (lf 136902151184537) (lf 136355549880550) (lf 126457662455886)) (node (lf 116558702747794) (lf 7896134315035445444742) (lf 16712114389) (lf 116558702747794)) (node (lf 204817) (lf 8265082710607389065360) (lf 3211591) (lf 204817)) (node (lf 96768768688294) (lf 67626206978123) (lf 100067235512366) (lf 96768768688294))) (node (node (lf 13624254603) (lf 103366643826858) (lf 1941613) (lf 16107044954)) (node (lf 118209782145159) (lf 50033081294923) (lf 4722911483302723125304) (lf 118209782145159)) (node (lf 1315106070263562274) (lf 16443416787) (lf 102264245534736) (lf 1315106070263562274)) (node (lf 12953460881) (lf 15101304989) (lf 105565330604086) (lf 12953460881))) (node (node (lf 43433863536647) (lf 1548445) (lf 7449960527) (lf 133057014022256)) (node (lf 1269787) (lf 15906480269) (lf 16443613373) (lf 1269787)) (node (lf 58827831894059) (lf 14564384919) (lf 105563317338136) (lf 58827831894059)) (node (lf 7852204085) (lf 63229100089443) (lf 123157785346106) (lf 7852204085))) (node (node (lf 936845489248239752) (lf 11953940565911115726914) (lf 4501537042520553046098) (lf 936845489248239752)) (node (lf 121506572230805) (lf 62128917192783) (lf 8658034753) (lf 121506572230805)) (node (lf 1548465) (lf 136904298930391) (lf 105563585773596) (lf 1548465)) (node (lf 101167352135830) (lf 128108608643271) (lf 133053792796736) (lf 101167352135830))))) (node (node (node (node (lf 1204359) (lf 31339772813337) (lf 127558852821158) (lf 1597530)) (node (lf 12013707411) (lf 1745101) (lf 134706483716275) (lf 12013707411)) (node (lf 990878240020267148) (lf 132505178595529) (lf 3187075) (lf 990878240020267148)) (node (lf 1941645) (lf 136904298930389) (lf 123155772080156) (lf 1941645))) (node (node (lf 13355901063) (lf 1531963) (lf 4501501009324950700106) (lf 14362034262)) (node (lf 3691175955) (lf 14027399367) (lf 8121147447) (lf 3691175955)) (node (lf 794689) (lf 63228026183699) (lf 3162467) (lf 794689)) (node (lf 35737416622121) (lf 549489738181591066) (lf 113261375242286) (lf 35737416622121))) (node (node (lf 13624369291) (lf 35738222026805) (lf 15906726093) (lf 128657893703776)) (node (lf 101715094462613) (lf 113813212455051) (lf 136905574121688) (lf 101715094462613)) (node (lf 56628540203047) (lf 16443416725) (lf 123154966773776) (lf 56628540203047)) (node (lf 1466419) (lf 1843407) (lf 123157516910646) (lf 1466419))) (node (node (lf 113811198713999) (lf 12953551032) (lf 1974385) (lf 113811198713999)) (node (lf 6107127819) (lf 495439944778072078) (lf 15839494332) (lf 6107127819)) (node (lf 12550758539) (lf 66526426882133) (lf 10201284632) (lf 12550758539)) (node (lf 65424633258023) (lf 128658297348290) (lf 136351925076026) (lf 65424633258023)))) (node (node (node (lf 1597587) (lf 31339772715033) (lf 66528037642343) (lf 15705071722)) (node (lf 12013756563) (lf 47834057990151) (lf 134156727763122) (lf 12013756563)) (node (lf 990895282651824268) (lf 132506252353741) (lf 3178789) (lf 990895282651824268)) (node (lf 216198623455920142) (lf 123709622395033) (lf 131951865233436) (lf 216198623455920142))) (node (node (lf 110511187435657) (lf 549472143847866410) (lf 130307900334251) (lf 128657222615126)) (node (lf 5838921751) (lf 15638077641) (lf 7986798679) (lf 5838921751)) (node (lf 6509797393) (lf 963886882651390098) (lf 3178869) (lf 6509797393)) (node (lf 62126769446929) (lf 53332555817037) (lf 11677769774) (lf 62126769446929))) (node (node (lf 112710479126669) (lf 12953559227) (lf 16175177933) (lf 128658296356966)) (node (lf 119309428007061) (lf 1679437) (lf 8255332459) (lf 119309428007061)) (node (lf 127005875298439) (lf 531473140380483654) (lf 133050571571216) (lf 127005875298439)) (node (lf 102816619585683) (lf 8657838169) (lf 133053121708086) (lf 102816619585683))) (node (node (lf 927820697673220230) (lf 614467) (lf 132506990739632) (lf 927820697673220230)) (node (lf 102814874558603) (lf 114912858300559) (lf 1056879) (lf 102814874558603)) (node (lf 129205167055019) (lf 66526963769429) (lf 131951596797976) (lf 129205167055019)) (node (lf 531455546046595094) (lf 893029) (lf 117660629778496) (lf 531455546046595094)))) (node (node (node (lf 2617434119) (lf 106115288719513) (lf 132506789404873) (lf 117661569302606)) (node (lf 86321931657363) (lf 118210990497927) (lf 16712114419) (lf 86321931657363)) (node (lf 237585) (lf 123709085524113) (lf 3178821) (lf 237585)) (node (lf 495421800352890894) (lf 9150593986187708924056) (lf 12885426211) (lf 495421800352890894))) (node (node (lf 2885804043) (lf 103916399648939) (lf 129758144315562) (lf 15033172058)) (node (lf 118207768879239) (lf 15638012041) (lf 4722911483303528562776) (lf 118207768879239)) (node (lf 6510092305) (lf 7852499029) (lf 85771570872336) (lf 6510092305)) (node (lf 106114751783057) (lf 123709890928797) (lf 133052584837166) (lf 106114751783057))) (node (node (lf 5301739535) (lf 12953559197) (lf 7584211023) (lf 131957099724906)) (node (lf 972878684850667668) (lf 14832771277) (lf 8255266875) (lf 972878684850667668)) (node (lf 7046832169) (lf 14564384979) (lf 95667712540696) (lf 7046832169)) (node (lf 102266796662930) (lf 15101272273) (lf 113262180548666) (lf 102266796662930))) (node (node (lf 936828446616682632) (lf 1663171) (lf 1990771) (lf 936828446616682632)) (node (lf 102264984453258) (lf 1712209) (lf 70376932425838) (lf 102264984453258)) (node (lf 1548459) (lf 136903762043093) (lf 95667980976156) (lf 1548459)) (node (lf 101717107859607) (lf 4353927054535982596134) (lf 126456722931776) (lf 101717107859607)))) (node (node (node (lf 10134610055) (lf 105565532897432) (lf 131957033582792) (lf 128656685744206)) (node (lf 1237015) (lf 8486430125394151096454) (lf 136355885498580) (lf 1237015)) (node (lf 532505) (lf 1728595) (lf 3342663) (lf 532505)) (node (lf 96768768688270) (lf 67626072694811) (lf 102266258800686) (lf 96768768688270))) (node (node (lf 10403045515) (lf 103366643826842) (lf 1639371844329701452) (lf 16241279066)) (node (lf 819738705199775878) (lf 58829979639883) (lf 136905641238745) (lf 819738705199775878)) (node (lf 1368103) (lf 14832836821) (lf 105562780467216) (lf 1368103)) (node (lf 16174817457) (lf 14832803997) (lf 13087719478) (lf 16174817457))) (node (node (lf 5301985295) (lf 1581121) (lf 7449960495) (lf 136355548954736)) (node (lf 3959660571) (lf 8707854109071898132620) (lf 16443482301) (lf 3959660571)) (node (lf 10994520702000933650442) (lf 14430134471) (lf 10201096216) (lf 10994520702000933650442)) (node (lf 1499191) (lf 106993846205060452603936802) (lf 126456320278586) (lf 1499191))) (node (node (lf 1812127763) (lf 1646787) (lf 4501537042520553046066) (lf 1812127763)) (node (lf 121506572230797) (lf 53331750412305) (lf 8657969249) (lf 121506572230797)) (node (lf 1450125) (lf 123709622509721) (lf 13087506460) (lf 1450125)) (node (lf 828762948696850582) (lf 128108608643239) (lf 136352327729216) (lf 828762948696850582))))) (node (node (node (node (lf 1597575) (lf 66524279136309) (lf 127558852591782) (lf 15033172035)) (node (lf 10403111059) (lf 116561924391106) (lf 134706483585203) (lf 10403111059)) (node (lf 990895282651873428) (lf 114912858284177) (lf 3293443) (lf 990895282651873428)) (node (lf 1062952877965000844) (lf 123709622493337) (lf 10469810204) (lf 1062952877965000844))) (node (node (lf 13356032135) (lf 33539064487979) (lf 4501501009324950700074) (lf 123159664394326)) (node (lf 5838659603) (lf 14564270279) (lf 7986896999) (lf 5838659603)) (node (lf 4362313753) (lf 102158438002440724053245970) (lf 3309923) (lf 4362313753)) (node (lf 35737416622097) (lf 549489187821797402) (lf 117659421818926) (lf 35737416622097))) (node (node (lf 13624500363) (lf 35738222026781) (lf 1941739) (lf 131956428636256)) (node (lf 119307280507017) (lf 129206375243915) (lf 136905574121656) (lf 119307280507017)) (node (lf 100617059360903) (lf 9003002018649834406036) (lf 126453501706256) (lf 100617059360903)) (node (lf 32439284441139) (lf 1761487) (lf 126456051843126) (lf 32439284441139))) (node (node (lf 113811198697611) (lf 12953551024) (lf 132507057856721) (lf 113811198697611)) (node (lf 6107389979) (lf 495439944778039310) (lf 134156258083004) (lf 6107389979)) (node (lf 15772115115) (lf 66526963769431) (lf 123155503644696) (lf 15772115115)) (node (lf 65424633258007) (lf 133056343859394) (lf 12885450816) (lf 65424633258007)))) (node (node (node (lf 106662426919046) (lf 66524279136297) (lf 66527500754985) (lf 16107724912)) (node (lf 14161240211) (lf 98531217821732469624815622) (lf 133605831098546) (lf 14161240211)) (node (lf 1812127759) (lf 123709085556881) (lf 3326245) (lf 1812127759)) (node (lf 495422350444281894) (lf 136904298930329) (lf 133051376877596) (lf 495422350444281894))) (node (node (lf 109960827576454) (lf 549472143847866394) (lf 129207851638955) (lf 131955757547606)) (node (lf 100615582834835) (lf 14027399305) (lf 7986798647) (lf 100615582834835)) (node (lf 6510092317) (lf 1089987672217763986) (lf 3187075) (lf 6510092317)) (node (lf 12953460911) (lf 53332555816989) (lf 126455514972206) (lf 12953460911))) (node (node (lf 13758603405) (lf 12685107357) (lf 1941709) (lf 131956831289446)) (node (lf 119309428007049) (lf 14027432139) (lf 8255332443) (lf 119309428007049)) (node (lf 100067236438150) (lf 531473140380483606) (lf 136349106503696) (lf 100067236438150)) (node (lf 133603213631667) (lf 576514084792107088) (lf 136351656640566) (lf 133603213631667))) (node (node (lf 927837190347636870) (lf 680003) (lf 132506990543024) (lf 927837190347636870)) (node (lf 85772310036618) (lf 14027448463) (lf 1007735) (lf 85772310036618)) (node (lf 129204361715851) (lf 66526963769417) (lf 133051108442136) (lf 129204361715851)) (node (lf 531454995955236886) (lf 958565) (lf 12885639232) (lf 531454995955236886)))) (node (node (node (lf 4764917767) (lf 136902151184567) (lf 136904835915977) (lf 13825163342)) (node (lf 117108525703317) (lf 127007486173319) (lf 136905641320661) (lf 117108525703317)) (node (lf 532509) (lf 132505178546321) (lf 3195205) (lf 532509)) (node (lf 97318524510375) (lf 51133398278219) (lf 14362001443) (lf 97318524510375))) (node (node (lf 5033287691) (lf 103916399648923) (lf 1062978719843958954) (lf 15435874394)) (node (lf 118209782161559) (lf 8560262142083443769480) (lf 4722911483303528562744) (lf 118209782161559)) (node (lf 352291) (lf 14564368595) (lf 95667175669776) (lf 352291)) (node (lf 132504104607919) (lf 15101305037) (lf 136351119769646) (lf 132504104607919))) (node (node (lf 43433863553039) (lf 1581245) (lf 7584210991) (lf 133056611369066)) (node (lf 972878684850667656) (lf 15906513101) (lf 8255135803) (lf 972878684850667656)) (node (lf 1400875) (lf 119311441748167) (lf 100065759117336) (lf 1400875)) (node (lf 133053122240658) (lf 123709823844560) (lf 117660227125306) (lf 133053122240658))) (node (node (lf 936845489248256140) (lf 1728707) (lf 64329148555347) (lf 936845489248256140)) (node (lf 1286173) (lf 53331750412365) (lf 8658034801) (lf 1286173)) (node (lf 1400973) (lf 119311441764505) (lf 100066027552796) (lf 1400973)) (node (lf 100617327796375) (lf 4353927054535982366758) (lf 128655746220096) (lf 100617327796375)))) (node (node (node (lf 11208351879) (lf 136352328261814) (lf 136355080093896) (lf 131955220676686)) (node (lf 3691192343) (lf 8486466157489704943750) (lf 8121147507) (lf 3691192343)) (node (lf 794649) (lf 50033618231379) (lf 3162451) (lf 794649)) (node (lf 96768768655502) (lf 67626072629275) (lf 105564793733166) (lf 96768768655502))) (node (node (lf 11476787339) (lf 103366643761306) (lf 16175177963) (lf 16643981402)) (node (lf 963853893275631750) (lf 50033081278475) (lf 136905641238713) (lf 963853893275631750)) (node (lf 30239724216359) (lf 16443449557) (lf 113259361976336) (lf 30239724216359)) (node (lf 16174686353) (lf 14832738461) (lf 113261912113206) (lf 16174686353))) (node (node (lf 96216999387275) (lf 576496490458316848) (lf 7449927759) (lf 136355683172466)) (node (lf 6107144219) (lf 1695823) (lf 16376496348) (lf 6107144219)) (node (lf 12550791339) (lf 14430134423) (lf 13087473688) (lf 12550791339)) (node (lf 31339772796967) (lf 106994141352965631956762658) (lf 128655343566906) (lf 31339772796967))) (node (node (lf 5570256915) (lf 1745091) (lf 4501537042520552914994) (lf 5570256915)) (node (lf 121506572181645) (lf 62127843434513) (lf 8657969217) (lf 121506572181645)) (node (lf 1941681) (lf 136903762043081) (lf 113260167282716) (lf 1941681)) (node (lf 101167352037526) (lf 128108608413863) (lf 13826023502) (lf 101167352037526))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ae0d581ad0b3d 0x6ac29b81a90a79 0x6b622a82e28357 0x115430d466185f6) (w 0xaac143466388a6 0x199e25083f28ccb 0x19a632784570b5d 0x19a422984610b65)) (q (w 0x19ae02981908cd3 0xa1a336c3e30805 0x128425a43818702 0x135c27a466f881a) (w 0x19ce0e8800e8ce3 0x19d6250845309e9 0xfd233bc20b03d1 0x9e42184679827a))) (q (q (w 0xc1c143467b84ea 0x5b40d0467d8606 0x18ec1d7858c8cff 0x1a0e1b384b88d03) (w 0x1762342c40b0969 0x18aa343c4d309aa 0x193a344c4a10946 0x18ca345c45108b2)) (q (w 0x1a263448653095a 0x1a362db84a30b4d 0x1a3e25184b10b9d 0x1a3c31984a50b81) (w 0x128425285c68d1f 0x173c25786528d23 0x56c0c846918d22 0x49409085448d27)))) (q (q (q (w 0x1a5e0e9800e8d2b 0x10d234cc40d0975 0x1a760ce869b8082 0x1a7e0ba817909c1) (w 0x132a350c43f08d5 0x125424646a38706 0x96412985d08d4b 0x1aa6301800e8d4f)) (q (w 0x176a355c2530bb5 0x3a356c5d10a02 0x3ac07686af8c0a 0x17a400746b18bb2) (w 0x1ad6304800e8d67 0xedc35bc3b3050d 0x13940bf82668d73 0xddc1c046bb84ae))) (q (q (w 0x3cc00480f086ef 0x188c25285be81e3 0xe0604380c081e7 0x1af62f684b10b75) (w 0x6722dec5bd001d 0x6bc13346bf82c2 0x82c31946c184ae 0x802361c5ed0b82)) (q (w 0x82c32546c58292 0x192a363c5c50be2 0x9ea364c6270946 0x95c13346cb8a2a) (w 0x4ec285850e8d9b 0x143e01e81a08a17 0x8ea367c4950991 0x11aa368c23d0086))))) (q (q (q (q (w 0x5b421a46d38892 0x17f424f85fa8dab 0x16ec25285fc8daf 0x17b425485fa8db3) (w 0x1b7624a848a8db7 0xe8a36fc3e30865 0x125426246e18642 0x13dc27f85fc8dc7)) (q (w 0x18bc209862a8dcb 0x13dc27e864a8dcf 0x17c427c85fc8dd3 0x140427d864a8dd7) (w 0x13e42e746eb8dd6 0x104c2d946ed8b8a 0x6f413346ef8b5e 0x9a2379c2570de3))) (q (q (w 0x1bde13286f582f6 0x40404d46f9842a 0x135c31c41018686 0x183a343c6870bbe) (w 0x101a37dc60b08a6 0x5240d046fd8292 0x17bc19085fa8dff 0x167c23185ea8e03)) (q (w 0x9cc13c84088e07 0x1c1e0bc819a8e0b 0x143e0b5850f047d 0x26a384c5a3001d) (w 0x1c2e041834301f6 0x194a386c5ff001d 0x42a387c64309f2 0x107a388c3bf04b6)))) (q (q (q (w 0x1c4e237846d055a 0x1c5622c84530ca9 0x1c5e25684a70c61 0x1ba432384f90cb9) (w 0x2bc0e681fa8dd3 0xaac15884708e33 0x195422e85b28e37 0x115c22885b08e3b)) (q (w 0x10d41f4471d8e3a 0x16da38fc00b008a 0x1912390c5a706ce 0x10d2391c5ab08ba) (w 0x12e2392c1750306 0x72c117472786d6 0x1cae0e5847c8e53 0x642396c1c508f9))) (q (q (w 0x72c0f7472f8346 0x1cce29785028e63 0x1cd609d80010a1a 0xba39bc40b096d) (w 0x140c00047398566 0x82c2b845038a0a 0x56c2db42098412 0x82c2cf45058bca)) (q (w 0xc1414345718b36 0xfc02084388e77 0x1cfe0a281928e7b 0x7a23a0c43f0865) (w 0x124423e4743828a 0x1d1e1a083c08e8b 0x137a3a4c1cb03d1 0x27c0f5474b887e)))))) (q (q (q (q (q (w 0x1d3e0e581ea8e9b 0x1d460ba817b0339 0x11aa3a9c43b0849 0xd042724755882a) (w 0x1454297851e8eaf 0x16cc0d3854a8a3f 0x12da3acc1890352 0x8442fe475b8922)) (q (w 0x1d7620684b68423 0x11aa3afc33d050d 0xe2c143441f883e 0x1d8e19c82868ec3) (w 0x11fa3b2c3db0bed 0x107426247678396 0x1dae1ec84248ed3 0x8023b6c14f0809))) (q (q (w 0x157c007476f82a2 0x439985148abf 0x72439a451584f6 0x8841324733838e) (w 0x1dce18982868ee3 0x9023bac1cf0401 0x92411f4777839e 0x1dee19f84de8ef3)) (q (w 0x1df631280e10b01 0x123a3bfc3410911 0x127c27a4781839e 0x1e1626b86e08f07) (w 0x1e1e15d82bf0a29 0x1e2615682a5080d 0x137a3c5c3e30911 0x124425a478d8306)))) (q (q (q (w 0x100c244840b0f1f 0x115417d82e48f23 0x1e5607383a48f27 0x1e5e191831f0a29) (w 0x1e661c68387050d 0x1dca3b0c3850ec1 0x37c1d24773861a 0x3a3cdc4d3057a)) (q (w 0xa1a3cec14b02c2 0x4542a8479f889a 0x118c27a47a18a66 0x1e9615c83a68f47) (w 0x122a3d3c4a109e9 0x111c21947a9839e 0x16723d6c3e30f57 0x96413247af847a))) (q (q (w 0x1ece0b887768f63 0xfca3dac6710b39 0x4642ba47b78816 0x1eee10a87b08f73) (w 0x4642aa859f0aea 0xd423dec11f024a 0x117c27a47bf8516 0x1f0e12985748f83)) (q (w 0x92c13247c5875e 0x1f2601384048f8f 0x199a337c66f0b65 0x1f2e2d98669081a) (w 0x16ba3e6c3d90ccd 0x119c26247cb8f96 0x1f461ec87ca8f9f 0xb8a337c66f0b5d))))) (q (q (q (q (w 0xa2c2d247d38516 0xd8c1e747d58f96 0x7ec01181508faf 0x2841a847d983f2) (w 0x1edc26547db8aaa 0x1f7617d83ce8f6f 0xd323efc0e70745 0xae41d047e18516)) (q (w 0x494133859e8fc7 0x1e363c684e28fcb 0x100c20280270535 0x1fa614b84088fcf) (w 0x8c23f5c4210805 0x104c26247ed81ce 0x1f5e17d87d68fdf 0x16723f8c3a9079d))) (q (q (w 0x125426f47f381ce 0xefc09485748feb 0x39c11947f78fea 0x16ac35c87f48ff3) (w 0x1c923fdc5a309fa 0x12543fa84e105a2 0x1ff62d18287088e 0x12223ffc51904f5)) (q (w 0xa2c333480187b2 0xf643c784889007 0x16bc20684a109ee 0x169414587cb0b66) (w 0x128427b84b4900b 0x1fc42724807881a 0x1fc43e283ce8fe3 0xbec27a84d70b3a)))) (q (q (q (w 0x13dc33485af0942 0x5c421a47f18b66 0x2d4058800f058e 0xf84333828906c2) (w 0x9ec28c85230a4e 0xdc41b7836d0aaa 0x135c2ce87f106c6 0x16b42c985a109ea)) (q (w 0x128427b84750b46 0xb342d98669081a 0x16942d484230b5e 0x16dc1e183c70b56) (w 0x123411a84e08fe3 0xb0c21a87b50f1e 0x201420684a109ee 0x19a42d985af0e42))) (q (q (w 0x8d63f885a70b6e 0x148c29383e10ccd 0xda41b2827b0a32 0x1ae426f8491100e) (w 0x16ac1e285a50516 0x16b42c985a1046a 0x19a4166842308ea 0x16bc2d985b7081a)) (q (w 0xa1c3fe87f10b4e 0x8d62d484470b46 0xb9228cc30d083d 0x1f0c2ce466780aa) (w 0xf3a3c7c0e701be 0x48c29b47b589f2 0x107c3b983110b56 0x168c14384470ffa))))))) (q (q (q (q (q (q (w 0x147c13d4235846a 0x167c0e085368a3f 0x7aa3e1c1250246 0x135c3ca47f1815a) (w 0x1ff614583f28f2b 0x135c402c0e10749 0x1c942ce82b91013 0xea41de857504a2)) (q (w 0x125c22387f509c2 0xd1a405c5a9046a 0x11c1644347812e 0x137a406c4330862) (w 0x204624c880f8766 0x16bc14587d10911 0x204e1d484de8fa3 0x1ed620f82f50f6a))) (q (q (w 0x203c2d587210fa2 0x1f462d385b70b4a 0x1ee626f83bd0f71 0x202c3e883c50b56) (w 0x8d424c8447046a 0x202e3e187128fa3 0xf0c2d584990f71 0x8d622382350fa2)) (q (w 0x1db23dcc6b909bd 0xa5c00781d10842 0x11c2d182c88edb 0x205614283c50fa3) (w 0xa1c40bc2d109c9 0x20560ba85a3102a 0x8d436f83e30862 0x1c843424819888e)))) (q (q (q (w 0x16dc2d1868d0fce 0xae433085a48d0b 0x1db43f582890b66 0x1db602385a30fd6) (w 0x15c23e8c2850fa1 0x1e4425c82970ce6 0x123c2d1868d0e42 0x6f42db84890922)) (q (w 0x1f4417583c708de 0x1b7c02384970eda 0xf8c2188489091e 0x20642d58235088e) (w 0x12e60ba84e4892f 0x125c14382d10dbe 0x111c1f184310b46 0x104c2354497846a))) (q (q (w 0x19ce24a85b68ae3 0x125c40a85ab09f2 0xf8c36f84890862 0xe8a11ac447046a) (w 0x8c0fc449781be 0x13dc2db476d83f6 0x85c26447918ff6 0xf9e13c83e68fa3)) (q (w 0xcb23fdc0850135 0x9cc14f432d84ee 0xa6e139829a853f 0xb22197c277065d) (w 0x9cc14e42c984ea 0xb2e13a82ca853b 0xa3a1f7c3ef0925 0xfb421e428f84d6))))) (q (q (q (q (w 0xc9e1378326887b 0xf7a0aec13702b9 0x4e41ee43df8272 0x4e609c83e087bb) (w 0x1e1a027c04f0e21 0x9bc3cb426d84da 0xf8627e83ce84df 0x2249c4b109e9)) (q (w 0x142400045078a0e 0x4ee286813a8003 0x149213dc51704f5 0x14c413d45098a5e) (w 0x141e291850684f7 0x2286c5230ffd 0x9c41ef40018a26 0xf7613883dc87bf))) (q (q (w 0xf7a09cc2710271 0xfac1ee427187d6 0x4e61f5813887bb 0x3a1efc27907c9) (w 0x182c00743eb84f2 0x145e308800e8a27 0x3a291c57d001d 0x129433b45258c1a)) (q (w 0x14c6021871e8a5f 0x8d4143833b0f71 0x1f2a33bc5a3088e 0x102c26285b70a32) (w 0xf641a683f306c6 0x19dc18e84470916 0x14662d784ad046a 0xd961b483650a19)))) (q (q (q (w 0x1f520fec1fd0b35 0x16bc1e185a7078a 0xda4293813886d3 0x16b42d9880706ca) (w 0x16bc1e185a70b42 0xb3c24a841f0b6e 0x146424884830862 0xb34223842308ea)) (q (w 0x19dc142832d0122 0x1694145845f046a 0x16bc1e185a7078a 0x166c056835286cb) (w 0xb2416884b886d3 0x1b7c2188047078a 0xd96223836507c6 0x146622c82bd0fa5))) (q (q (w 0x75233bc45909e9 0x134c27a471183e6 0x1e1e07085748e3f 0x11ba3cbc2bd0741) (w 0x112420f47cb85b2 0x14045876e8fa7 0x1dbe02180ee8117 0x1f5612081750479)) (q (w 0x39c11747ff811e 0x206615e83a6902b 0xb5c18687910b65 0x206e3e985b28f23) (w 0x123a3bfc3390efd 0x19da40ec48b0676 0x16bc1e185a7095a 0xd942d885a909a6)))))) (q (q (q (q (q (w 0x138c3c783a6903f 0x1dfc24c8489063a 0xaf42d183e5050e 0x16a426983c50b4a) (w 0x206a410c3650b62 0x122433984b309ee 0x1e441b285a307ca 0xda2259c81f1042)) (q (w 0xc7419680910116 0xa2c41082850966 0xf142d385a5095a 0x1c7a045c5af0786) (w 0x116c27a436988b6 0x19ce34684f48967 0x138a40dc4a309e9 0x2ac137481f8306))) (q (q (w 0x208e12a82669043 0xe9c212831d1001 0x138c407878f0876 0x168c14386b90932) (w 0xf142d282bd08b6 0xd942d885a909a6 0x203e048832c9003 0x7fa412c2ff0ccd)) (q (w 0x10ec3b54827829a 0x104c23587e71053 0x20b622784e49057 0x19ca417c22303f5) (w 0x116c26986738786 0xf142d283650b62 0x96408985749063 0x20cc08e859e9067)))) (q (q (q (w 0xb5c1eb838f0aaa 0x20c43fa849509c6 0x7e2418c801076e 0x1c2241ac4c707fa) (w 0x1c2241bc0b90176 0x20c42d448398532 0x20ee2d186b89063 0x112441ec25709c9)) (q (w 0x13ec27b859f0b66 0x20fe41d88311002 0x20cc2aa838f07ad 0x13fc2cf849509c6) (w 0x20ec41888010f22 0x16ca419c83f0b6e 0x20fc2db88331056 0xf142d285a9057a))) (q (q (w 0xd942d885a30786 0x1e4427684e90116 0x11ea1b2c8311002 0xf6423d479187b6) (w 0xa2404e83529003 0x20c625584f49057 0x1ada419c3c30b4d 0x3841d146b78b46)) (q (w 0x1ff622c87fc9077 0x11fa41fc4cf09e9 0x2841a74841838a 0x15d41a281069087) (w 0x36c3c780df09c6 0x211e2678782908b 0xf142d2884988aa 0xd942da85b30b6e))))) (q (q (q (q (w 0x213622a84f49097 0x210a427c7eb0b5d 0x7c0074851893e 0x16bc109869890a7) (w 0x215612486f08d33 0x15d242bc49108f5 0xc6429b8259022a 0x216637886b707ae)) (q (w 0x14dc42c81210b3d 0x212c35b83d70632 0xc841b188509097 0x21461b285b50b4e) (w 0x155242cc7e10b5d 0x212c1b9838710a2 0xdce2db85a3050e 0x1f821c3c8430aa9))) (q (q (w 0x133427a47e18642 0xa24145884e9097 0x16dc24f884c909f 0xdce1b985a890a3) (w 0x16da42dc3d9109d 0x92413347838f06 0x217e42685b290bb 0x137a430c3690b61)) (q (w 0x217a431c49b088e 0x1adc4314865899e 0xdce2d1828706e6 0x169c35bc4a909e9) (w 0xdcc2d8845b0786 0xd942da85a9099e 0x1e321b9c3c50b4a 0x110c23648638936)))) (q (q (q (w 0x21a625985b090cf 0xea41dc84970ae9 0x16d419084cf06e6 0x124426f486b86ca) (w 0x11ec42d82e690db 0x16cc02a845510da 0xc3c16b830d0a6e 0xc8443583d705ea)) (q (w 0x16941b983c30b4e 0x16d42db849f099e 0xe8242dc5a906ca 0x854132486b899e) (w 0xd32437c24b10db 0x111422483e9109e 0x16d42db849f0b46 0x137a427c37306ca))) (q (q (w 0xc844274871893a 0xd942da83c30b4e 0xedc1b2828510e2 0xd8c2d485a506e6) (w 0x207c409484f90b6 0x168c14384990752 0x16cc17d85b5079e 0x16c41f1868490b7)) (q (w 0x16942da868d06d2 0x9ec28d828e8d0b 0x198417284110026 0x104617d8455096a) (w 0x47c2cf87bb0aa9 0x1eee252859b024a 0xeac1d785750822 0xb342d985a10b5a)))))))) (q (q (q (q (q (q (q (w 0xd242db866f07e2 0xbec1e785a9057a 0x20e2208c85b0b66 0xcac21887eb058e) (w 0x16c4223823507c6 0x16dc33786850822 0x16942d4885b0b6a 0x964092859e8823)) (q (w 0xebc27185750cdf 0xbec1e786858752 0x169420884910b66 0x21a42d244118b52) (w 0x139412d85749073 0x1ed242dc3a9075e 0x111c2db83e30906 0x216c3f147b5846a))) (q (q (w 0x8d418e87b50862 0x16d42d48839088e 0x20a424447b58d1a 0xa1c24c83291026) (w 0x20e612d84e49053 0x15d41d488738892 0x168c4148875875e 0x21de0bd846e9053)) (q (w 0x167a43cc3cf05ea 0x15d40de887b825e 0x139416a83bf08de 0x21fe224887d90f2) (w 0xc9a43cc87909c1 0x1d4c43c43278a3e 0x1264194848907b2 0xaf4414887f050e)))) (q (q (q (w 0x147e2da85a308b6 0x120c20f82d50e95 0x1f8c218475387c6 0xa1c42d87530fc7) (w 0x111c11a831d0652 0x16d42d1851f0b62 0x16a42d284110f6a 0xea43e284e48823)) (q (w 0x1ed63ee85b28a3f 0x111c3e2c1670865 0x1d4c3b1874a90f3 0x147c3da88790906) (w 0x16742d88447046a 0x168c20884d709a6 0x10462da85a90b4a 0xd341d082e1079d))) (q (q (w 0xa3e009828e85c3 0xbec22a82e50cc2 0x1d4e42485b68a3f 0xbe401a80590a29) (w 0x100c14482e305d2 0xc9423b84b50816 0xf6c2d78845074e 0x11242128429050e)) (q (w 0x164c2d085ad0876 0xfa415e84cf093e 0xd62d184750846 0x20e223bc4cf0f05) (w 0x11dc22d85b1087e 0xebc2ba87530b66 0x11de2d285ab0752 0x127c28ac4cf0965))))) (q (q (q (q (w 0x1e0e3e1846e8ea7 0xbd43a985b1087e 0x133c42685b3079e 0x16ac23b85b7093e) (w 0x16a42d584110b4a 0x4c000851c8823 0xb9428f83250066 0x133c1d083a50cc2)) (q (w 0xefc143432585f6 0x14762728477877a 0x4942ba859f04b2 0x14da3a9c5a30232) (w 0xbd417e846f037e 0x211621f87528f87 0x37c3c7851d0ae9 0x16c23c7c3a50b46))) (q (q (w 0x115422d85b3108a 0x16dc2d485a5108e 0xd8418e83a0908b 0x166c0d680b70512) (w 0x16c415e84b3094a 0xbec1b88555088e 0xf8c18e87e2908f 0xaf43c747e3846a)) (q (w 0x1d4a3c7c7e30b62 0x1222423c5a9108e 0x126419488498ed6 0x11242d88287057a) (w 0x1d4c2d1843b088e 0x169442385b30b4a 0x111c3a948478b52 0x211c43fc4d30b62)))) (q (q (q (w 0x16d42db87210b52 0x5ec2724847908a 0xb44441c46f1103 0x2034442c431059e) (w 0x16c41f18887888e 0x115422d85af0b66 0x22262d285a308be 0xaf427a84a10a3d)) (q (w 0xdbc22385b109a6 0x146c2d9885b06ce 0x16842d683ad04f6 0xd1a28fc36f06da) (w 0xa1a1a3c4990652 0x147c1a3885b90ea 0x211c1d483af0aea 0x155442285b51112))) (q (q (w 0x168c208872106e2 0x16a42d285b70b56 0x1046285852a868f 0x147e2d587d70b65) (w 0x16c426987bb10bd 0x15d441c85b7088e 0x16ac28f83a9075e 0x10fc434451f8b4a)) (q (w 0x133c2db849f0a57 0x1f5e0df846e8f77 0x1dea3e1c7c3079d 0x3843d7477b867a) (w 0x1eec3e147af81b6 0x21223ddc3630b56 0x134c15e8499066e 0x111c22485b1050e)))))) (q (q (q (q (q (w 0x107a3e1c5a30876 0xd8c43e48458fc6 0x168c3e1877b050e 0x16ac3dd85b51112) (w 0x16a41a3851f0b4a 0x16c422d80348f77 0x1dec4384035887e 0xd8c2db8475006a)) (q (w 0x16a43e185a4806b 0x216a3e1c5b51112 0xeac01a87c30ef6 0x147c3dd83a9075a) (w 0x16942d585a3068e 0x127427040358b52 0xf04092859f04b2 0x10fc140828310e2))) (q (q (w 0xb7c23a83cb006a 0x100a1a3c5b10b66 0xd1a28fc293082a 0x16dc428849f0966) (w 0x1eee0e08266868f 0x100a3e1c2590b3d 0x1ef42cd48478526 0x16d2428c4a51093)) (q (w 0x217a3c7c3470f1e 0x2032428c5b710a2 0xf8c28f485b8502 0xaa4152846a90e3) (w 0xd4438880a90eb 0x16c42da82df0796 0x1c84428852b0966 0xab423644b3868e)))) (q (q (q (w 0x534204487d88de 0xb1c19587090532 0x21c4218880d046a 0x16ba163c5a307c6) (w 0x12cc250844b0f1e 0xb8a3c7c5b710a2 0xf02147c2e5051e 0x120c26f84e104b6)) (q (w 0xa0c43a851f06c2 0x2dc225878f0502 0x128425285af0b36 0x1c841b183cb0966) (w 0xdc42aa83470b6a 0x1f8a259c8510b6e 0x1c862d183e310b6 0x11c23c7c4b30fb9))) (q (q (w 0xcc43cf48518382 0xbd442243318b46 0x16d4259852b079e 0x1e7e3c785b3068e) (w 0xbf429b81bf10f9 0x16cc295879f079e 0x14ae43484b30f1e 0x140c1d2803305d1)) (q (w 0xd441fc801504da 0x143436585270272 0xc7c19183cf05ee 0x16bc22f828b05c2) (w 0xb1e22382c6802b 0xe8403f8331064d 0x1fe2d085ad074a 0xbdc03f876b0a3d))))) (q (q (q (q (w 0x12cc21d83cf05f2 0x16c415e84a309e6 0x16bc252859b058e 0x14ac34685b70942) (w 0xd1c2da878f0b66 0xbd43c1407f85be 0x1e3c2d9807f079e 0xf8c218407f8966)) (q (w 0xaf422385b0858f 0x12ec0ed83ee85ef 0xbe6194848883b7 0x10941ec851f1051) (w 0x10ec22385b1057a 0xb7c44484f4864f 0xbe2198c3470b6a 0x76c25a42f98932))) (q (q (w 0xd341cb866083b7 0x1fc2798326872f 0xcc434684a10b5e 0x20e41a385b50b6e) (w 0x1fc1d785750752 0x146c17d828e864f 0xbdc2d085ad04f6 0xf2c16f80350542)) (q (w 0x13cc03f83ab075a 0x16dc19884a30942 0x139201ac3270b66 0xebc2ba80350cde) (w 0x76a01ac07f0752 0x1424201852d0816 0x1fe1ec85af04e2 0x201a01ac0350b51)))) (q (q (q (w 0xaa420241db8922 0x137411e427b8812 0xe6c1e7428f891a 0xc9e277834c85ef) (w 0xf8c16382d11019 0xd1e24284e08663 0xb7c1e4434d847a 0xac4350439b8796)) (q (w 0x111c40643ab8556 0xeb614085a307c6 0xfbe223825109c9 0x134c2d884d70b3a) (w 0x1382259c0350b52 0x3b411f44b58906 0x16a20b8c1710977 0x202a286c03510fe))) (q (q (w 0x1c221d6c3ad087e 0x24a28dc0b50162 0x1c2434b80eb012a 0x155428d8361052a) (w 0xbec1e7836306e2 0x16dc2d183ad0b66 0xe6c26785b50752 0xf04129817105be)) (q (w 0x143414183cb0502 0x167426985b10966 0xe6e01a85a909ae 0xe6c22384b51019) (w 0xa0414183c104a6 0x16d42d884b30a1a 0x135c26784d30b3a 0x168c1e580350b52))))))) (q (q (q (q (q (q (w 0xe341c3403585be 0xe343ed438786c6 0xc7442c438d86c6 0xeb604887fe8737) (w 0xa2c2d8866d0b5d 0x15417282e7057a 0xc5415682a50a6e 0x59c11f405585ea)) (q (w 0x12d61ee847a8967 0x1a84406841507cd 0xc4c434850d887e 0xa042db849f0b46) (w 0x16a426782df109e 0x217c2da80350b56 0x16a426785b7093e 0x73c0fc451b8b6a))) (q (q (w 0x14dc095859e8a57 0x111c3ad84e08a5b 0x19be12682650406 0x1a8234cc6990b65) (w 0x116c2d785b1082a 0xa343e6470988be 0x9b4218840b0b5e 0xae421f86a10e42)) (q (w 0xe942d8831f0646 0x15d406f879b0746 0x164c2d683a90776 0xf0c2d382a105be) (w 0xd9418987090b52 0xaf403f8424851b 0x16c418f828b0876 0xeac1c3838d08d6)))) (q (q (q (w 0xf5c1b182a70562 0x169c23a85b7051a 0x1c242d483c30d1a 0x16ac28d83650626) (w 0x200c2d7407f806a 0x2034198840b07b2 0xeac21f86a107ae 0x1c2403f84d30b62)) (q (w 0x16dc16f85a30626 0x169c28d83650502 0xd42d585a90786 0x15602a836480ff) (w 0x115401a86730b55 0x152146c07f0b66 0xa2c1c6405588aa 0xa9c158866d0b5e))) (q (q (w 0x1541eb431f86ca 0x122c0e9832c80ab 0xcc41f184d90912 0x364040809a8647) (w 0xdac34c408181ae 0x1fec14740d98aaa 0x94077832d01a6 0xadc14f8003000a)) (q (w 0x364147c283005a 0x15d41e9859f0a5a 0xb7c14183230836 0xc7c02a83bb0b46) (w 0x16dc26b859d0b62 0x16cc2d4828d09a6 0xf0c2d3868d00fe 0xd42d5851b06ca))))) (q (q (q (q (w 0xc8c2d7840d0cde 0x16742d8831f00aa 0x16cc14684d709a6 0x169c34685a900fe) (w 0x16dc16f85a30786 0x16ac28d83650506 0xaf41724035806a 0x1fe25387c080ab)) (q (w 0x9c0a740d98b5e 0x802013c4050806 0x6fc18d428d83b2 0xa1a18fc46d08d6) (w 0xdd414343238832 0x105c423438786fe 0x100c15387e6871b 0xe441c482868a37))) (q (q (w 0xcf416a86648a5b 0x13940bd846c8ccb 0x1392337c43f0826 0x1d4a339c4470e4a) (w 0x132a346c43f0756 0x2340eb46998436 0x1c8611d8709847e 0x16d235bc4cf0d6d)) (q (w 0xd823a9c5a9107e 0x13240ff833b07fe 0xcee10c80b70996 0x20e203fc4cf00fd) (w 0x4d42cf475b888e 0xc7c18b81bd0a6e 0x104c236846b05aa 0x16ac16f843f0cde)))) (q (q (q (w 0x1d6c2ba431f806a 0x2192337c3a9075e 0xc7e2da85a9063e 0x16d418f84ab1091) (w 0x5cc237431f8b56 0x1e3e2d188868f07 0x16a4267831f01b1 0xa141b940d98b6a)) (q (w 0x1154377431f8506 0xf6421946ef88be 0x137c248847b02ea 0xdcc35c844509ca) (w 0xf6440643738b46 0x1314248847b088e 0x168c1b98281082e 0xd406c84cf05be))) (q (q (w 0x16a42da83210952 0x1e7e051859a86e7 0x11fc0e281e303f9 0x4f404e8491097e) (w 0x1a7c15c843683c7 0x78c26f83a90742 0xc8425484cf088e 0x78e254840b07ee)) (q (w 0x167421b80e10f49 0x1d6c1f781750aea 0x15d20fec44709ca 0xeec26e83a30f5e) (w 0x11fc0e281fd0752 0x12a426784c50922 0xa2c1a981e30642 0xdcc2d783e708be)))))) (q (q (q (q (q (w 0x16d42d484a90642 0x1d4a0f1c03501b2 0x78c41941fd88aa 0x14542d440d981b2) (w 0x78e06c85b10b6a 0xe9c06d823f0fe5 0x1094214847902ae 0xaf422d84cf0876)) (q (w 0x96c27285b50b62 0xdce1d483af0aea 0x19841f082a30649 0xdcc17d82bd08b6) (w 0x129c2d784130b66 0x164c2d081e30952 0x16a406c85b10b6a 0x167a06cc0350b56))) (q (q (w 0x85c2aa82a38266 0x12ac2cd83258432 0x16ac2da84cb03c6 0x20ca06cc0d9006a) (w 0x3642da81e30952 0x78e20987b481b3 0x12ac2cd87bd0b55 0x1bbc27a43738b6a)) (q (w 0xd42da85a9099e 0x7f434685b287c3 0xd6420141fd81b2 0xf840fe83e90a36) (w 0x36416f85a306e6 0x129c3f041fd8b56 0x7f403f85ae86b3 0x210a03fc5b50b52)))) (q (q (q (w 0x12a41c7855506c6 0x1fc1bd85a70642 0x16a42da80d9006a 0x36622387e280ff) (w 0x16bc25683550b4d 0xd5c11a40d981b2 0x19b41f182a70a36 0x5a441b41fd8b46)) (q (w 0x8d4154836082d3 0x39c0b3859c8553 0x5a4154831d0746 0x16743d9883682d3) (w 0xc7406d80e70552 0xaa627783a1074a 0xaa415c81690869 0x204c06c416989de))) (q (q (w 0x13bc1588235088e 0x16743c383a281b3 0x204c18e8251077e 0x111411a87f509c2) (w 0x12b42d3838706fe 0x168c06c81fd0b5e 0x36624a84ef05be 0x1314223866f02d1)) (q (w 0x36624a85ab01b2 0x168c22383310fe9 0x169c06c859a82d3 0x5a42d784ad095e) (w 0xd403f85a905be 0x78e0f185ae81b3 0xa8a154c3550911 0xbf42d9853710a2))))) (q (q (q (q (w 0xd5e1e782f505f6 0x131a1b9c1bf08e5 0x1a140f143a1864a 0xfc41f282a883c7) (w 0x96415142a98b46 0xea41d784e30aea 0x155415481e306ae 0xd424a83630706)) (q (w 0x12b40f142a380fe 0x1fc24a83630742 0x169c258859b006a 0x78e2d580d90546) (w 0x96c2ba825710f5 0xa1c3b5877e8547 0x138c270843b05b2 0x12bc2d784170546))) (q (q (w 0x13cc2d183250b36 0x131426482bd09de 0x16c401a807f092a 0x36606c85ab03c6) (w 0x8f20f1c0b3104d 0x3642d442a9839e 0x7f4150801481b3 0x16842d68423046a)) (q (w 0x1fc23a82df0b26 0xd8c2d582e1063a 0x1fdc2aa401581b2 0x168c1c38383088a) (w 0xb8603f80350b56 0xac40b4839b0469 0xc962d3836305be 0xd8c2d583970029)))) (q (q (q (w 0xc940fe85af0516 0xb7c03f803501b2 0x1e7a1abc2e10b4e 0x12341c88555039e) (w 0x16741a8831d046a 0x8d61b184d7064e 0xd5c1d4874b0b65 0x16bc1458235002a)) (q (w 0x36416f832503fa 0x169c03f8035092a 0x36443085a905c2 0x12c03940158b52) (w 0x138412983c083fb 0x111c11ac4950fea 0x5a43b482810506 0x134c26b85b10b3a))) (q (q (w 0x13d423284950b52 0x131437780d905be 0xd403f8015092a 0x36622584e0802b) (w 0x16ac00a85b30546 0x5601a807f092a 0x122a0b4c81f0fe9 0xf64151c489101e)) (q (w 0x92413142e187e6 0xa2c25682e0864b 0x102c18f83c30b4e 0x131420b85af0dde) (w 0x541b2838b092a 0xfca00ac03500fe 0x104c0a8403587b6 0xb8624d828680ff))))))))) (q (q (q (q (q (q (q (q (w 0x40a193c44709c1 0x110c3eb43578096 0x132c10c8026872f 0xe8643182868737) (w 0x4421f0c4cd0ced 0xa0c1e043e581ce 0x103c0a083f48847 0x103e3e185748283)) (q (w 0x1d7a212c21704c9 0x6ec133443785a2 0xa8a23cc24d08e7 0xc0439d4515897a) (w 0xeac3bd82868603 0xb443b1451b887e 0xe6e209839a8b27 0x48c29b81bb0fc9))) (q (q (w 0x131229bc1250b3e 0x714240459b882e 0x46420785368b3b 0x101a207c5ab024a) (w 0x1faa14bc14d052e 0x139229bc4030562 0x16b612d85a18896 0x1986238817f08d5)) (q (w 0x8f2337c321069d 0x28433746778d2e 0x1692346c4a90d0b 0x562078015078a) (w 0xb82207c4d90545 0x95c27284e30892 0x11ba377c5a30832 0x167c39dc44b037a)))) (q (q (q (w 0x1d4e27e85b30a02 0xb542708341050d 0xab423386ef04ae 0x6f423644678b46) (w 0x1d4c233c4670896 0x13e42db85010b3e 0x1bbe2d584fd0b66 0x1d4e26f86650989)) (q (w 0x137a3b1c0e10f09 0x72c3a6476b888a 0x155434285b48ef7 0x13ac1c5838f06ca) (w 0x1bbc1e185a706c6 0x1aec2cf4365802a 0xd942db84fb0d0b 0x16a400a86ef07a2))) (q (q (w 0x5427f868486cb 0x1a160bf84e08b53 0x95c1338265097e 0x1a6408985548ddf) (w 0x16a41dd85750dde 0x13fc27e859f0b56 0x1cea2aac365002a 0xd42d8446788ce)) (q (w 0xf9c14585b50f1e 0x104c20c85af0116 0x169427684eb0816 0x16ac1e185a7078a) (w 0x16cc233859f0a02 0x198201ac0150aaa 0xd4262849b0ee6 0x119c2cf85010b56))))) (q (q (q (q (w 0x542d185550b66 0x1bcc2cf403586ca 0x16dc27b85b309f6 0x98a00ac015006a) (w 0xac421040358346 0xd9626985c88117 0x10e2109c2130b9d 0x55c0ce446787c6)) (q (w 0x15d60d2813a8aab 0xed61dc83b5050d 0x11ba2d4c1b30339 0xcdc24445ab8896) (w 0x94c11f45af867e 0x16de030819e8b67 0x68219bc3370659 0x104c369469982a6))) (q (q (w 0x67c0b981a08da7 0x1cee0dc819e8ddf 0x10e421982d30591 0x1e3e0dd88228f0f) (w 0x1e7e08480830219 0x1e960bd817f09c9 0x1ebe11f808d0475 0x19ba3d9c2d9083d)) (q (w 0xaf41d2466f8952 0x1ef60ad84268f6b 0x13123e0c13d0325 0x102c1fa47c390ae) (w 0x1f6e0d987128f9b 0xc6a2cec59d0401 0x22400747e1859e 0x1f960ea848e8fc7)))) (q (q (q (w 0x10223f9c14903fd 0xc2c2a247f7829e 0x1ffe0d481a70c8e 0x200e21c81790861) (w 0x7140e582410ba9 0x201e16c83c08483 0x63a405c4e309c2 0x5141fb480d8346)) (q (w 0x204e1ed83f4901f 0x102240fc15b0459 0x542413c01f0042 0xf6c23e43ff87fe) (w 0x20ce24a87a89053 0x138241bc41908d5 0x754421c44704a2 0x125424584890122))) (q (q (w 0x10cc1698438908b 0x174029853e85a7 0x2b4258834e908f 0x212608680ee869f) (w 0x213e2f881230a79 0x21462f080dd0b19 0x1ec427c695109d 0x216e14582e890b3)) (q (w 0x144242fc05d0bd5 0x214a0aec15d0a0e 0x14460ce819b007a 0x57c429c23f0f5e) (w 0x11fe190847e90c3 0x1272197c339065d 0x1394431c4e10682 0x21a60f8821e90cb)))))) (q (q (q (q (q (w 0x17b2438c27b0535 0xfba43dc5f50516 0x218e128844710c6 0x1c8243fc2890811) (w 0x1d5c24e488784a2 0x1eae0b187aa8eaf 0x22260af8751047d 0xdc631f83710ac9)) (q (w 0xb92445c77308e1 0x51c100426d84da 0x223e24a84e0911b 0x9be15f82bb04dd) (w 0x10e2448c16d0f0d 0x52c0cf489382da 0xc3c18a8286912b 0x74011819e861f))) (q (q (w 0x1ae41e047e38fc6 0x225e1a0847705aa 0x5d40bc84e50d3e 0x73c128823a9133) (w 0x22760b187409137 0x66a18dc2850635 0xf0244fc17902fe 0x225c27248a185aa)) (q (w 0x104c236489789c2 0x22961fe819a9147 0x20ea453c2b90e49 0x28c3a7483b89ae) (w 0x22a619084808147 0xfca455c317050d 0x130c04548ad894e 0xac4153866c8987)))) (q (q (q (w 0x22be22b84f4854f 0xb1a458c33109c9 0xb1e1f1843902f2 0x105c13d81f10995) (w 0x11dc12d84e69167 0x22de1568420916b 0x22e6243809103b1 0x22ee0d7825704c5)) (q (w 0x76201fc03f0335 0x22f60ff81f90112 0x60c0cd81490e25 0x5bc34e48bf82ea) (w 0xfe01f819e8d3b 0x1f1a460c21b04c9 0x1f0420348c38436 0x231e06e822e918b))) (q (q (w 0xfa2349c45d0d25 0x23c19743e984f2 0x10de13a8436865f 0x20da2c9c2770b25) (w 0x2ec4464305860a 0x5062528140911b 0x5723dec4d50f79 0x13f44264137826e)) (q (w 0xcee1ba833a82bb 0x1521bac27d0a19 0x12ac3e1405588b6 0x10cc02382c88a1b) (w 0x11743de40478862 0x209622a88248f7b 0xf821bac28106e9 0x12a442543e1894e))))) (q (q (q (q (w 0x232602282ca909b 0x19b41f187c90535 0x232e29481388f93 0x542466c2cf0591) (w 0x7fa467c1d9000a 0x23c24748d1803a 0x2356021851091a7 0x235e202827b0841)) (q (w 0x1b7a46cc77f0545 0x104c26348db82e6 0x151417f861891bb 0x238619083a691bf) (w 0x238e1d487630bdd 0x3ba438c8710811 0x58c0cd48e5810e 0x22fe10b88be91cf))) (q (q (w 0x8f2474c03d0ef1 0x2dc0fd48eb810e 0x112c3ab80d891db 0x23c60bc823a91df) (w 0x235a479c00501dd 0x6bc19248f58292 0x8fc02280ee91ef 0x5b442948f98f5e)) (q (w 0x23f6124826491f7 0x68247fc3e70865 0x73c11d490180c2 0x14ac01181fa9207) (w 0x1cb411d4905839e 0x24261b083c8920f 0x1322485c3bb01dd 0x2342486c49b067a)))) (q (q (q (w 0xaac26548d1803e 0xa4417942ab855a 0x243e1c780be8523 0x2192488c1470341) (w 0x2e40fd491382fe 0x245e0a481f8922b 0x132248cc413004d 0xeb4246491b843a)) (q (w 0x24760af87ae875b 0x247e230845d0c99 0x1ff206ec0dd0b05 0x1ef23fec4a707b6) (w 0x6f4131492187b6 0x1254263492384ae 0x56c22e8428924b 0xaf431a492789aa))) (q (q (w 0x135411849298c32 0x1ca626887289257 0x138206ec0e701b9 0xaf43ca492d897e) (w 0x24c6126823a925f 0x24ce25781450e91 0x36249ac24d09c1 0x6f4491846d097e)) (q (w 0x177a49bc44b04ae 0x194249cc4d1099a 0x27c2b1493b895e 0x12ac0f5409f815a) (w 0x2842e0493d8396 0x151204fc09f0aae 0x13d249fc11b023e 0x14c39f494189f2))))))) (q (q (q (q (q (q (w 0xdae1b5868c9287 0x19ae22e815b0cd5 0x1a36005800d01e9 0x240a4a2c0ad03d9) (w 0x5ec0cd494782ce 0x1f40e481ee9293 0x1d9e190876680fb 0x18c24a5c3010d41)) (q (w 0xba4a6c4ab0962 0x1932038c2af00e2 0xb9c172828b057a 0x1d640d585f8929f) (w 0x118c22e861c8357 0x13fc27d865c8eb3 0x254e2be879892a3 0x16041dc86030f31))) (q (q (w 0x6d4133437d86fa 0xee622b873e836b 0xb9a4aac1cf0919 0x227a4abc28b08be) (w 0xf1430a49598292 0x257623a88bc92b7 0x13d23f4c14b0fd1 0x81c285495f88ba)) (q (w 0x3ac354450b841e 0x258e13d828692c3 0x18924b2c20304bd 0x58c36f496781ce) (w 0x25ae033819c92d3 0x1bba413c82710e1 0x1fb4312496d80d2 0x25be1c784c88fdb)))) (q (q (q (w 0x3dc082837d01a9 0x25c608e8562820b 0x18924b9c31908dd 0xea41eb4815902a) (w 0x72c40a497586c6 0x207419649778c62 0x79c1174979891e 0x1556028855483cf)) (q (w 0x16024bdc13d0335 0x6bc41148c7918e 0x25f60ab82309047 0x13d24bfc0a90a05) (w 0x21f423b49818d1e 0x25a24c1c44b09ca 0x18b43158969888e 0x260c317845108a6))) (q (q (w 0x124439b44538c06 0x114e12d84528e6f 0x14424c2c4d70c49 0x5e40c281090f3e) (w 0x54a4c3c4e50c06 0x79c27a4989803e 0x262e4a684f483cf 0x26360e584d11029)) (q (w 0x13924c7c5c10c62 0x12540b4499182f2 0x264e22587f482d3 0x106444549958c66) (w 0x8c42aa81109117 0x189407384d703ce 0x4842a085c10362 0x13fc4ca862e83cf))))) (q (q (q (q (w 0x6c422981e709f6 0x17042eb81cb0c62 0x16041dd81210a82 0x17b40928627022e) (w 0x189426b80e7045e 0xc3c1eb41e78bae 0x261a229c38f0936 0xeec0f382430362)) (q (w 0x4842a081170b02 0x79e2f681250c4e 0x231a2aac97b0e91 0x138a3a4c4d10396) (w 0x80c13248c7892a 0x261e089856292f7 0x223a0f3c6c103cd 0x18b43188995888e))) (q (q (w 0x13d24cbc4d509a2 0x266e257899988c2 0x169c4adc46312b5 0x249e15e8926933b) (w 0x1f60e4807d045d 0xa1a4cfc43b0f79 0x1c6e237871b05b2 0x7a23dec2710f79)) (q (w 0x18b24d0c20f027e 0x2944bf49a38d26 0x50c09f873292ff 0x25fc08849a582b2) (w 0x269e09f873492ff 0x1ccc00088cb0281 0x71440f40018392 0x211436e81418c5a)))) (q (q (q (w 0x102c1fa83d90393 0x11840a28495098e 0x18ba465c5c1095e 0x1740ca49a990ce) (w 0x26b6175846e9357 0x10fc1f188db0862 0x18bc316861511b7 0x169c22b845d08c6)) (q (w 0x49431349af83ce 0x1ccc07486249363 0x26c42f640e98462 0x6a4451862e9367) (w 0x109c0c7843b0346 0xf641f1862d02b6 0xc020e4c62b0392 0x10fc2b887530936))) (q (q (w 0x118c31786e70c2a 0x109e315860308ae 0x1012373c3e31089 0x10161f1848b0e6e) (w 0xef423b84151295 0x18b430a843f09ca 0x115c22e84630c5e 0x109c31647378c06)) (q (w 0x9643be442788ba 0x43c0f6820304c6 0x1df60c781950346 0x252e0a284610462) (w 0x68c205840d1351 0x4400b819307ee 0x68c433401788c2 0x1034009862f0326)))))) (q (q (q (q (q (w 0x4e41fa83f90816 0x5c0f6850b0a52 0x18b44a581590002 0x11842cb86290c02) (w 0x1df44954001828a 0x5c39a401382b6 0x7a40f78159040e 0x18a4300822d1342)) (q (w 0x200bc1450b2e 0x4c31680170396 0x6230814500fa 0x18c43a482590e6d) (w 0x169c2e085d7135e 0x3a2009c9b303ce 0x165c3148601134a 0x13d200bc13f0286))) (q (q (w 0x175c000862b0026 0x26cc0f385a70b82 0x189c31984f90d1e 0x1f600887328027) (w 0x4e2eb89850025 0x223c36e844707bd 0x80c0f48257038a 0x12bc0a283f11196)) (q (w 0x3a62e089770b82 0xf6412b899f111d 0x50e31686dd0273 0x169c2eb86e70281) (w 0x18ac373814303ce 0x79c2d389b301d2 0x17044c580130bae 0x13f40f385a708ae)))) (q (q (q (w 0x26cc00989370c5e 0x95c4cb40e98c4e 0x26cc2eb801301d2 0x3a64a086328027) (w 0x1224048c09103a9 0x13f427a41418dba 0x3a449b862f0287 0x169c2e084af08c2)) (q (w 0x7a64d9862703ce 0x18bc316843f10c9 0x169c22b845d135e 0x4e009824303ce) (w 0x1ccc3128037074d 0x124418e84b702aa 0x18041f1848b091e 0x63c0e285970c52))) (q (q (w 0x6542e081ed0022 0x462eb81e70b4e 0x7a4315801301d1 0x502009c6270d1e) (w 0x1b9c24a862d0272 0x26cc0f385a70bae 0x3a60f4862b0026 0x169c0f484270285)) (q (w 0x4c49b862f03ce 0x2532009c6271366 0x26142e0801301d2 0x10fc23740138bae) (w 0x654019807c81d3 0x3a4316815b1256 0x69431785410632 0x7b40d181a9034e))))) (q (q (q (q (w 0x18a4300825f0a5e 0x51423084fb0b2e 0x150418c80e88067 0x68c0d481a70c5e) (w 0x18b40a0c25f0273 0x4e40c7414389f6 0x69403e413988c2 0x63c0ca81ed006e)) (q (w 0x4e431680378852 0x180411384e50876 0x51423085970c52 0x91c2c083bb0486) (w 0xce0a2852f0066 0xda03ec4fb0281 0x150418c846f0876 0x68c0d481a70c5e))) (q (q (w 0x1f4316815b04be 0x13ec2cb86290c02 0x18ac0e58631135e 0x1a3c2f686c30066) (w 0x79c2d380130c66 0x101203ec5d70b82 0x267c237413989f6 0x1504284831904e2)) (q (w 0x6a40d385750c5e 0x4e4316825f0346 0x71c318807d027a 0x165c31481c50396) (w 0x1b0c019862b09f6 0x4c319868f0bda 0x175c2e081e70b4e 0x1f440f814280fb)))) (q (q (q (w 0x4c31985ed0d86 0x1f62eb81e70b4e 0xa1c13d813d0021 0x13ec30183e3088a) (w 0x18ac4d782270452 0x18cc34786c30066 0x126427281e70b4e 0x91c2c083bb09c6)) (q (w 0x1f412180130bda 0x175c2e081cb0c62 0x18a430080368023 0x14243de40378b2e) (w 0x18b401b813f0276 0x26bc272843b0022 0x18a40e582270c62 0x1b0c019862b0b2e))) (q (q (w 0x79c2d386330d1e 0xeec12282430b82 0x175c03e82470b02 0x258a008c0130bda) (w 0x18c201bc3e30932 0x14241ee803708fa 0x14bc09e813f0276 0x18ac30185970c52)) (q (w 0x138c22284910c5a 0xeec019862d09ca 0x9142c0801112be 0x13ec03e8243048e) (w 0x17042eb85ed0d86 0x18cc00981e70b4e 0x26bc31540118d1e 0xce0f385a708c2)))))))) (q (q (q (q (q (q (q (w 0xde118810f03d9 0x10fc07488110ee5 0xde01b819480fb 0x4f40a284050c55) (w 0x1eb4315410f8c62 0x62e086310002 0x1f630181bd00f9 0x43c01b81570001)) (q (w 0x17040e581c50c5a 0x5c0ad80368003 0x1fb2000c5c10002 0x18bc03e862d02b6) (w 0x72c318800109ee 0x90c37840018b82 0x5e27a84f70c5e 0x634786330002))) (q (q (w 0xde101880d04d1 0x8ac399805b0221 0x18a4300803702b2 0x7840ef820f0b2e) (w 0xcc00083c50c2a 0x17042eb81cb0c62 0x18cc00981e70b4e 0x5c40a40018022)) (q (w 0x1a3c31985d70066 0x1d12008c0010022 0x10fc3a084e107b2 0x8cc0ab815b0c5a) (w 0x18bc4c780178486 0x256c4b384f509ee 0x169c318868f0c66 0x79c2eb80010022)))) (q (q (q (w 0xfd40e440018026 0x12541c784c50816 0xeec2c0401192e2 0xce1218247118e) (w 0x180400889a50461 0x259c2e085970c52 0x71436e83d90066 0x12bc0f281c88023)) (q (w 0x8bc01985c10022 0x462f689670066 0x18bc4b380171319 0x17040e584f509fe) (w 0x26740088631129a 0x79c2d385c10bae 0x462f680010026 0xa8c3b0859b07bd))) (q (q (w 0x111c22786b90766 0x180c12b888f118e 0x440008013092a 0x259c39485c08027) (w 0x27c4bd874e802f 0x170400b82431182 0xce1218728802f 0x4c318894d002d)) (q (w 0x17042eb80010022 0x10d2000c5d7130a 0xc8a008c17302fe 0x4e2378471089a) (w 0x4c00bc3111155 0x16e0258076806f 0x1fcc0fc803f0fc5 0xea43ca407d8292))))) (q (q (q (q (w 0x4e643e8896821f 0x12242d781d10659 0x4fe0a488e68277 0x1aa20a0c49f0c61) (w 0xac423b4143815e 0x5563678925118e 0x1d520cac4770781 0x104421e41a5862e)) (q (w 0x6960d2851c838f 0x86420b83910995 0x77e0b189488393 0x7860c9813d1179) (w 0xc641eb88730f31 0x16042a085630776 0x180c08b8121023a 0x1aa20f2c9b30bda))) (q (q (w 0x17c0fd8105011a 0x33c01480c70196 0x1340d8807b00ee 0x31e30183d70f32) (w 0x169c02e875b1345 0x18544d98001018e 0x150408b85810bae 0x17b408e85630242)) (q (w 0x96c025810c8197 0x416301830f012e 0x31c2d381a90195 0x16042a08563020a) (w 0xf1408b8121023a 0x18bc4d985ed0002 0x45c2c040c783ca 0x17b406383bb0197)))) (q (q (q (w 0x4163c780c79366 0x31c0f2c25708e5 0x1a2c38a864c83cf 0x195c22d862083d3) (w 0x128c254865e840f 0x63609e818c841f 0x8fa113c16b0975 0x52114c18302f2)) (q (w 0x14409e818b033e 0x1a444a418b8346 0x8b60b689008457 0x228a138c4b10fe1) (w 0x682191c18302f6 0x114430f406980d2 0x118430d432d88b6 0x19bc2f743dd88c6))) (q (q (w 0x2b410581ea87eb 0xcf4158839283d7 0x6721fbc4c9098e 0x10160af83f98362) (w 0x155a208c3490791 0x156a109c2090426 0x27a104c2090422 0x201c447409f8692)) (q (w 0x264411d4211918e 0x133c26986568693 0x10f60b2823e884f 0x59c22388f90869) (w 0xc2c0df85aa889b 0x11f612886d088e3 0x23c225bc4610e7d 0x9444a344bb84a2)))))) (q (q (q (q (q (w 0xe5e1858396898f 0x191a284c4d30c89 0x142e3918457087e 0x188228ec1790e11) (w 0x12ca294c61d099a 0x134c30e44b384a2 0x4e4009452f8c2e 0x8fc06c81730936)) (q (w 0x1682009c2510452 0x115c30f413984a2 0x15c29e457588c6 0xd1404d45978bd6) (w 0x121421c40838106 0x8ec3d788f903ae 0x168601e80ee83af 0x8fa2d7c29d06c1))) (q (q (w 0x12ea2ebc2531322 0x75c270451d8a3a 0x13920ebc44702ce 0xc441e046018a3a) (w 0x112c09c834108de 0x203a314c1bf01b2 0x71411746318516 0x1b0e34384f48d17)) (q (w 0x10d4074887d0fc1 0x12942c846d1887e 0x2b42e147098aee 0x9cc20147158c4a) (w 0x231c300473384f2 0x1b9c0b387208c03 0xc2c0df805a8e6b 0x1b3c1c4821080b7)))) (q (q (q (w 0x14b418180748423 0xa405980d70096 0xc0e03180070432 0x109c31c84cd0c79) (w 0x10f6128843c884f 0x422266c0ed12c1 0xc47947378096 0x1d1611487c48e7f)) (q (w 0x40a3a4c1650b65 0x1d3e127823f02ee 0x1d56001800501e9 0x260a3bec1bf10cd) (w 0x96c39b47ad837e 0x1f640fb80d68e6f 0x126c14381c9056a 0x86429684cb0992))) (q (q (w 0x96c1df882c8f7b 0x1ef40aa88bc8f8b 0x55610c825b0f8a 0x1d223f0c2511329) (w 0xc14e474981da 0x18a214ec2c906c2 0xffc1b046299306 0x7fc06b88b90036)) (q (w 0x86435188ed0992 0x111c12d888e87ff 0x2dc1c183fe8fc7 0x1fb612d898287ff) (w 0x191c32184130ef9 0x1fce22b84610e46 0xc0c38c87490d69 0x1fcc24943038432))))) (q (q (q (q (w 0x1a5431380150c96 0x191c23883c8900f 0x1a542e2880709fe 0xc0c1e44807824a) (w 0x45c34a8585100e 0x7aa181c1250c96 0xe5c32341eb8946 0xf2427a84570e46)) (q (w 0x1a5425184fb002a 0xc0e09283030c4e 0x201e07680eb0d69 0x139423b83070521) (w 0x25e4031842d085e 0x8f411d80eb100e 0x1b1c3f8423d8c12 0x8f40e781c50b8a))) (q (q (w 0x1aac3248645132a 0x189c31a84cf09a6 0x16141e484ef044a 0x49418181170d2a) (w 0x191c27f8492847b 0xc0e00a87f308e2 0x142c32381a50c85 0x13d4304845708c2)) (q (w 0x12c434a83030dd6 0x49431380150b8a 0x5563048154834b 0x190c27088db0ead) (w 0x1184391850b0c8e 0x1b2427a830388ae 0x8f400a81550dd6 0x16120aac1a5024a)))) (q (q (q (w 0x4940aa81a5822e 0x55609281a504b6 0xf22183c6930c89 0x135c31a415582aa) (w 0x8f42ed8155085b 0x1e2444b4155824a 0xf1c3d18618847b 0x13fc3d6864688e3)) (q (w 0x1a542c286ab08e2 0x11da238c609022e 0x94430084c5082e 0x45c1c184950b0a) (w 0x12ac32586430c92 0x182423884a5095e 0x18a2238c5c50bb6 0x11c40aa44ef84a2))) (q (q (w 0x1fa238c125002a 0x6e06b81ff0036 0xe0c10c86a30c8e 0x1fe05b86eb09fe) (w 0x191442c82f500a9 0x2194223817f030a 0x7fc40382190052 0x55c09e8903047e)) (q (w 0x17423181910326 0x45c34a85850d56 0x541e386190c6a 0x55423880b70bb6) (w 0x13bc2a24055824a 0x68c0d481a70c8e 0x176c304801500aa 0xb2421a4055824a))))))) (q (q (q (q (q (q (w 0xf1c3e28167088e 0x16143558171034f 0x134c32285db022e 0x4940aa863500aa) (w 0xc1e373830680ab 0x2a41228159134d 0x97c0c88193014a 0x166432086c70222)) (q (w 0x19220acc5c50c0e 0x190c0ac83071062 0x186402e8463096e 0x18d407384d7078e) (w 0x8f42b841598b8a 0x64c09e81450c86 0x1bac27f86470896 0x174231860902b2))) (q (q (w 0x5662e283c70c32 0x56411ec25b0349 0x9163d3864282b3 0x1a4a183c64b08c6) (w 0x22c2238c61900ba 0x18643048307088e 0x2341ab4307878e 0x4f4100828d012a)) (q (w 0x45c34a81930b0a 0x118c2388645060e 0x8941e3861900ba 0x8f405b863509ae) (w 0x540ac83ff00fe 0x4940aa8055044a 0x45c4c1858480ab 0x18240d181a90c8e)))) (q (q (q (w 0x540928055047a 0x1fe22e871e80ab 0x55609781350a69 0x50610781410c65) (w 0x170a0acc75909e9 0x134c316420f86ca 0x34289423d8c4a 0x82c31143078016)) (q (w 0x15d427a420b8b7e 0x18ac254865086af 0x25c06a43658e2e 0x4bc2bf44718712) (w 0x13be0e588a8825f 0x122a285c1750865 0x652048c4890122 0x1384272887d0682))) (q (q (w 0x9e413a8802832b 0x180640b84308b33 0x1802303c50b008e 0xd1c11d46018a16) (w 0xa04167841e868f 0x107e21f80470862 0x242314c4c710c5 0x1c7c2f74633892a)) (q (w 0x125419180d88c83 0x1aae38184f48d2b 0x104c21f87530d41 0x1b26353857a8d8f) (w 0x133c373c6e70bf5 0x1c8e12887348e2f 0x17ba39ac99b0b3d 0x17d42fb873509a6))))) (q (q (q (q (w 0x1eb63c985f88e6b 0x17d23f8c3830dc5 0x17423f9c5bb1336 0x17bc401c4d710f2) (w 0x203e08c857a901b 0xd1a353c9950d4e 0xbca1a3c42f0856 0xf3c08882f500a2)) (q (w 0xd3c1448399073a 0x94c1a380ad06a2 0x17f41b381190af6 0x17442fd880d0d4e) (w 0x10442f784d7099e 0x16ec2fa84af0be2 0xbdc3c942f38fe6 0x25fc365435185f6))) (q (q (w 0x1e4c15d82bf073e 0xd441b6836f0733 0x21142fe841f0bf2 0x16ec2f385950be6) (w 0x17bc26785fb0bd6 0x15ec129834c873b 0xd36088811901b6 0x1a8217bc2f705c9)) (q (w 0xbda1cfc4610f9a 0xd442fc839f05ea 0xbde0a284af08c2 0xbd405280a904d9) (w 0x17e421f839f069a 0x179c2ca85f30732 0x17440a284af08c2 0xf6426785fb09ae)))) (q (q (q (w 0x17f417b836d06de 0x17ec1ce83d90fc2 0x17bc26b84cf0ba2 0x17b41e385eb10be) (w 0x16ec2fa85f105e6 0x16ec2cf87350fe6 0x6fc29e40a580aa 0x2a617a82fd08de)) (q (w 0x17bc15e844b05ca 0x118442f85eb0be2 0x17c427e85f90bea 0x94406c426d8bee) (w 0x17ec06cc4950c66 0x17e437583cd0cde 0x16ec05685f109fa 0x9b41e385ed0bde))) (q (q (w 0x1a2c352426d87be 0x90c392859301ce 0x26543fa85d10832 0x181c1f387e10fe2) (w 0x13a42f7843f0792 0x17c427e85f90dd6 0x1542cf80a504da 0xbac0b980e885e7)) (q (w 0xbde21f87410862 0xf9c3fa8477101d 0x10fc179830505ee 0x1bac27e85f904da) (w 0x17a42cf85f1014a 0xe6c3d640a580aa 0x1fbc3d6426d8bd6 0xe0c13683e9092a)))))) (q (q (q (q (w 0x2942f882bd0792 0x167c42f85eb0bee 0x9b602a85ef00aa 0x17bc2cf807f0bed) (w 0x1fe02a826d0db2 0x1fc1e386bd0c81 0x1542cf85f708ba 0x1aac25586e680ff)) (q (w 0x1fc05287170b76 0x9b602a85ef00aa 0x1aaa179c4cf0bdd 0xf8c40142fd8db2) (w 0xd3617985fb0bde 0x4f443f42fd85fa 0x15413682fc86a3 0x17e2136c07f014a))) (q (q (w 0x1af427a8457072e 0x167c029853d078e 0x104c3be884e85fb 0x167c24984570bf2) (w 0xd342dd83c70bda 0x154052807f04da 0x16ec05683f486db 0x17b41b685fd06ce)) (q (w 0x1542f8826d078e 0x2b41f285ee86cf 0x1d121b6c3c70bda 0x17b4056811101b6) (w 0x17441f185bb078e 0xbf41b385fb06da 0x16ec03f826d069a 0x1caa03fc0a500aa)))) (q (q (q (w 0x1b1c248891907b2 0x9b439185d084db 0x1a542fd891907d2 0x13ac37584fd0bf2) (w 0x16ec052807f09d2 0x1fe02a85e90be2 0x167c23084a71095 0x26642fa40a580aa)) (q (w 0xe0c367426d8b3e 0x17421a6c21905fb 0x12b413684d51066 0x2942fd834d0bda) (w 0xf7c2fb85f500fe 0x11843d340a580aa 0x167c230864084db 0x17dc05285fd0942))) (q (w 0x1f62052c0550bea 0x20fc2f7434d8432 0x167c23084a706cf 0x1542fd85f500aa) (w 0x6db 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,117660227911766),(8,15772238001),(9,1121528811387052186),(10,1425454),(11,1085484072456175761),(13,5050916748836100303610307329335446),(19,1044962122311057582),(25,851243555451494426),(26,106115490054193),(27,9187564032778806100113),(31,96768768655499),(35,1062978719843991756),(39,112710479200404),(42,1008911881325453377),(45,1085481320187043982),(52,932341341542989959),(56,114908562792582),(62,8523269561548874842287),(63,1008911881862496409),(64,7969948304129068834952),(65,134700644655253),(69,136355549880537),(72,1099011914909302966),(79,100065759387671),(81,35667554821614120783503385),(82,70730646958641594439508096),(84,72846488359728658889957440),(99,117660630597718),(101,117658213859393),(108,1121529914053116086),(110,10469466139),(116,132506923434160),(120,12483526811),(121,1117005969500332110),(128,121508719665298),(130,963872585375948886),(135,121502142382139),(151,927827291655487553),(155,19949416053143155257720838),(156,16175038651),(157,73753441132045029659304115),(159,1058472918307438767),(160,136355683942519),(161,64684283546847403920375894),(170,85771571437633),(172,8634004038396240904239),(174,549504033309335631),(180,16712098012),(184,1058449279075721355),(197,3288653839),(198,752127529204400142),(202,72846488503902678422094000),(210,123155772080193),(211,1058464122482696330),(213,8855301942176215605295),(214,508950743660183622),(218,106115489980561),(227,33853944789819433242918946),(228,1121523314298642585),(235,1058449279075926172),(237,1103448436743397464),(239,129205301272742),(240,599219200853962171641084895246),(241,1040432681274515591),(242,1581201),(243,117660227608662),(244,131957100691567),(245,544983388030165042),(254,792719855811936392),(259,1089999766509469807),(260,1116998270905163831),(261,9150512902143969075257),(263,128655075270710),(264,75264598397540171940855961),(265,1116992773347090489),(275,846779546028187787),(276,15906332826),(277,1040445325188653191),(278,8670811983992216232071),(282,75264598451603160558043323),(286,128657222754390),(288,62265952296756033513513011),(290,69521499345714030058520672),(310,576527830633734191),(311,2028466291749516073564784185065478),(312,47832514355250),(317,127008761258150),(326,8929061901822569136274),(327,22199143316502619494680201824810320253914600120465),(328,7674777890850203615367),(331,1044962121035997319),(333,963883583378350214),(334,4665489063924366846437587418677398),(335,1035945575865442438),(337,1099011914909532372),(339,1094503917571219657),(340,1094478076094898330),(341,136903225057464),(355,133606435250378),(356,113263389532298),(357,128656552321162),(361,129207784546474),(368,1121531011081502914),(377,105561371598912),(379,132506923581647),(380,133605831139541),(382,1121529912307941529),(384,1085484072456282306),(385,614085966969245854494410670127),(386,1121528814205788361),(387,126456924520550),(391,1013426478418247825),(397,8265100726655300206736),(399,1013427025824710702),(401,136905372786877),(402,106115422945456),(403,16376488124),(406,131955220668523),(407,133055739748507),(408,73450951463264434129584322),(411,119311374639250),(413,9187518998433074962585),(419,8966176090543468544187),(420,120958897053874),(422,9187514477238912663705),(423,48384350765111),(424,127008760193063),(427,8855364967280755523631),(428,4243215057748501389391),(434,133056343752823),(435,7084126249935675703360),(436,576525630670856271),(437,544998782938046489),(438,73148498597870852788920448),(440,1116976276981891161),(441,1085497268139327633),(442,8929309628392195866825),(443,977399330331181209),(446,8302030247994227081244),(448,963870386218524806),(451,1121515618656944322),(454,1121523315976626377),(464,1121517267186155714),(469,132506923507913),(470,1099011912291991699),(474,1013431425616593053),(476,4169428061659769200654),(494,126457662529583),(495,15705358563),(496,70376462573671),(499,16242229475),(500,16242262243),(501,124804368777350),(503,15772385467),(507,75264635291046463315312792),(508,96218677125262),(511,9187446924894105092249),(514,102816082436238),(519,8966185097194175643860),(520,15034073175),(529,1008927826257715356),(530,136902151209143),(531,16242262139),(534,123153557487675),(539,121510599155912),(542,12550619275),(550,129205234262172),(553,75264672189037659263541393),(563,1094503917571096746),(568,9187437916593593720982),(569,12953550993),(571,121509458231453),(572,12953542801),(574,12550815883),(575,36876591452328370083913778),(585,576527829895405623),(587,549489738181656605),(601,15772115098),(602,876498424405501562999670620242),(603,463901001410535438),(604,15839494315),(605,15906332850),(609,131957033476281),(611,133606434889911),(614,7896048723000072126550),(631,302093037140503958386337341495),(641,14351864145614343323654),(642,9150422825756194070571),(643,14942159955973048975366),(644,1053965466362183771),(645,129758144512189),(646,616564265231199967617458257975),(647,846779546028261515),(648,7158129430352400441490),(649,1035908187906162790),(650,75264598438093461523185876),(651,1089951383434608754),(652,3948067152569081397327),(653,1085496717376848066),(654,1090001414569550006),(655,1085494518957662409),(657,702641815480746012),(658,1053922586415644778),(660,1089999766509543502),(661,1094477526137757862),(662,1121515617918664857),(663,128656685883470),(664,1090000867430719627),(667,9150666051479267909830),(682,435807790605486469834040868919),(687,684627416971264024),(696,1121528814205984976),(698,131955220668463),(713,121510196502728),(715,7600923328665922953231),(716,1925315),(717,1121530463137759433),(718,453136230334535913870138818642),(720,85772310036623),(724,132502896590990),(725,16174940336),(726,16175038621),(727,569517707998579937309006938246),(729,102815746990234),(731,792729752825897095),(734,819735405792378934),(747,120958829699226),(768,129758144512205),(771,129758144512206),(788,136355213959351),(792,292187098568775833105761493039),(816,16175136976),(817,126457662546031),(818,121510599205058),(819,495439944778072081),(820,131956831797359),(821,481917598943272977),(822,1094503917638443206),(823,517963990832963606),(824,576525630872182843),(825,15772385482),(826,576527830633816167),(827,73449401725068866288173190),(828,6161744005855139651682),(829,15839617219),(830,954878033860771985),(831,1058448728514674830),(832,1080949679992873053),(833,38690090871222505516490808),(834,16376103089),(835,15704998011),(836,136354878636151),(838,13087752347),(839,136353804632183),(840,136354878374007),(841,481917598943272974),(843,8965991420966902775942),(844,8486322025257252274310),(845,1062978716085379211),(846,1062978716488294539),(847,1999019),(849,1121523864993988761),(850,136905506832562),(852,963850593868234838),(854,1008911882130563130),(855,80273610948698),(856,707150362641645626),(857,864771402066083904),(858,1008886590141939808),(859,576523981604741207),(860,123709890822338),(861,1802433),(863,96768768458891),(864,1581231),(865,1053944575976980590),(866,1040432131183337622),(868,864795036599402524),(870,1581232),(871,136905506881720),(872,72846451610415629306511504),(873,1121528813870252237),(874,1062978718233223343),(875,1117025761380720704),(876,1116998272918937664),(877,1089988770453708864),(878,136905506963634),(879,1094504467595583658),(880,4501523518525920698394),(881,136905507012824),(882,136352327802993),(884,136355549806721),(885,136354475802753),(886,1117015865105063990),(887,11745411214),(888,16174817468),(889,1974465),(890,12953559224),(891,1581240),(892,12953510041),(893,131956831969391),(894,1044962120432017583),(895,1040432130981970062),(896,1089976668779077696),(897,927847088032440384),(898,15503745190),(899,130303940485286),(900,1116992773615968284),(901,14832328853),(902,927821796849270862),(903,1117019166458519654),(904,837771247530205330),(905,1117025214578606256),(906,117659958722583),(908,842274297670213779),(909,72845935070059668730036400),(910,131957100232815),(911,576525630872313947),(912,1089974476467519658),(914,15772238013),(915,38690090871222504845148185),(916,517946946456313882),(918,6604483882421530288226),(919,797197610338566158),(920,4353949547791886106646),(921,15571148995),(923,120956816408721),(924,119306676412550),(925,1085463728604979342),(926,129207784038539),(927,10470252679),(928,132506923581610),(929,4353895502947090317359),(931,1103505068840812700),(932,12550643851),(933,134156593750236),(934,531455546046693401),(935,102814874550420),(936,12685009038),(937,9187577556774378152130),(938,12483518599),(939,1117027414004564156),(940,128656685785135),(941,15772385437),(942,38690090871222506590363704),(943,995414828352340162),(944,1121520016837673154),(945,4243165518152532975645),(946,8633940980853356912704),(947,302093037177474007727421743159),(948,9187577558973267247304),(949,134156190974157),(950,101167352135815),(951,94018714427538),(952,1116998823077920920),(953,1085491219483205826),(954,1094477526070509718),(955,1094477526070542490),(956,106115422830746),(957,4353949547791953354777),(959,133605831188693),(960,1094498968359362743),(961,132506990543019),(962,4243165518152532975642),(963,1058470171071824010),(964,127007620407462),(965,1099011915513651410),(966,1999068),(967,12953297041),(968,36876591452328371157786706),(969,508960089509019662),(970,50583642390587),(971,4501487489728901693519),(972,1013429226861772953),(973,481935743771074589),(974,8523269556600267137170),(975,990895282651816076),(976,85772108693528),(977,576527830432210991),(978,1802417),(980,1099011914909311159),(981,15772434607),(983,103366643761299),(984,12953518237),(985,74962293182699961126068424),(986,4501487489728901668890),(987,616559428347311871236395253830),(988,1099008066551611586),(989,132504104698001),(990,75263159416391684324647065),(991,4353895520541424082966),(992,752161614132011022),(993,616564265231199969267866681426),(994,1679517),(995,106115422945437),(996,73450914556265487358607560),(997,1085489020191482032),(999,9187577559523492823249),(1000,1121530462130938039),(1001,9150670554527931408584),(1002,12550815898),(1003,132506990542993),(1004,1035929081647349934),(1005,1117025214578606255),(1006,4722875442960026763343),(1007,549489738181656635),(1009,136905507037341),(1010,8966135548799832473746),(1011,70126220951341723301773506),(1012,1040455772629491847),(1013,9150666051479267770566),(1014,132504171708573),(1015,1121530463808970968),(1018,136905507045596),(1019,8523413684433464967302),(1020,549489186278096938),(1021,116560246309013),(1022,4243233079294843084879),(1023,67707557569739948162424879),(1024,8375371313497647243346),(1026,4501419935183594283037),(1027,8264983604474263158880),(1028,414381198463688733),(1029,1099001468609331356),(1031,105563586043968),(1033,35667554925223303713710118),(1036,4501487489178541875226),(1037,576527830633791575),(1038,133605831123122),(1040,2028466291749516060052333485285386),(1041,12953444509),(1042,62127709175825),(1043,8523413693231168536719),(1044,36876591452328371157786674),(1045,896299346894184530),(1046,14765629628),(1047,9150449852305653301398),(1048,576527830231138359),(1049,1121529913046163639),(1050,75264635322574957228515506),(1051,1121528814205796553),(1052,15839494301),(1053,414381199000559645),(1054,15839494337),(1055,576525631207882843),(1056,6604483882421530288210),(1057,16376488123),(1058,1121529913650462902),(1059,113259361722383),(1060,66497856752715635302170762),(1061,576525631207882859),(1062,576523981604872279),(1063,15033958544),(1064,1080966175620202523),(1065,7158183480145401471146),(1066,16174817467),(1067,9039454100151123853394),(1069,4058747614811778531342),(1070,12953542832),(1071,927847080649941007),(1072,873801694353686703),(1073,136355684114619),(1074,136355684122812),(1076,1116998273120755879),(1077,517964540790063178),(1078,106115490046105),(1079,869297544701911193),(1080,8523413693231168536710),(1082,132506990485703),(1083,132506990543037),(1084,15772434619),(1085,8486466149785069477952),(1086,132506990485680),(1088,15839494321),(1089,132506990641360),(1090,1085497268340801741),(1091,133053457809578),(1092,102816082509966),(1093,75264524615080672010715312),(1094,968374537145409671),(1095,136905507045564),(1096,8670987641421523443850),(1097,1058470170803527855),(1099,1062964424447901884),(1100,114912388464811),(1101,133603213631658),(1102,132506923581615),(1103,15906234534),(1104,1008927826794651804),(1105,1121528814205984944),(1106,8597223194668955984042),(1107,15772131403),(1108,36876591447815424607707186),(1110,4243246590093725286470),(1111,576527830432489519),(1113,75264155684704996470218931),(1114,1099008064873840797),(1115,136355549880529),(1116,134704335896755),(1117,12953518255),(1118,1089973376754573478),(1119,72844901926275906343927983),(1120,136902151209113),(1121,1121502422637977753),(1122,70126220825183748526301198),(1123,136905506914492),(1124,128656552321179),(1126,114912791191690),(1127,8929260061856313491623),(1128,101167351849095),(1129,1094498966211616915),(1130,7158129430351393734795),(1131,1117024664487215270),(1132,1099011914909589718),(1133,1094507216374653135),(1134,1121530463808970936),(1135,8265069165717538734161),(1136,4501523517975896342554),(1137,66800235601394356569202717),(1138,85772310077578),(1139,129204428857510),(1140,869297543829381259),(1141,846779546229465235),(1143,136355684163772),(1146,9150666051479267631279),(1147,106115422945455),(1148,914334090999971996),(1149,8670843516337842946223),(1150,12953542840),(1151,1090000867968204970),(1153,1094478076094898346),(1154,1094477526137757831),(1155,465521978325812456370746581090),(1156,8265114238003938115734),(1157,1013431422596300938),(1158,136904030462136),(1159,75263934283242612441890950),(1160,824254950485901447),(1161,136355683729585),(1162,968375087236792467),(1163,1040432681274720431),(1165,9187577545776577298584),(1166,103366643802259),(1167,128658296397871),(1168,4243237584543737667631),(1169,16174817464),(1170,136905507012792),(1171,3984978655114472939567),(1172,1008919573410086987),(1174,1121526065225236665),(1175,481935743771074619),(1176,106115422896298),(1177,4243215040154167599151),(1178,134156257861819),(1179,16712081601),(1180,128655343706227),(1181,1089997561647743031),(1182,517946396499173398),(1183,15033565209),(1185,4058747597217511890961),(1186,531472588544073766),(1188,103915594268838),(1190,133055269232695),(1191,579425455678879381446652977166),(1192,136355549028417),(1193,8302012226449093894172),(1194,1099011913835569335),(1195,463918595744325646),(1196,130307631538351),(1198,837770698042949747),(1202,833236304170287152),(1204,133606435250351),(1205,932341891634380939),(1206,113811198886023),(1207,1121530462734844057),(1209,1085497267669303441),(1210,123709017530457),(1212,1094498968627724434),(1214,770182610516664346),(1216,9150548930944343949422),(1219,117657945423901),(1220,126456052375695),(1225,136905507086556),(1228,576527830432407599),(1237,495439392874512422),(1238,1085497266461565104),(1240,123159664312385)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083891,get4 s2083891 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083891 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17b21b7c9990b3d 0x15410c841105fa 0x18a42e842fd80fe 0x9b42fa439789ae) (w 0x17f42f783970b3e 0x15403f836d05fa 0x20fc2fd426d814a 0x12b42f7859f08c2)) (q (w 0xbf62fa83c70bda 0x17d42f684ad06dd 0xdb602a826d078e 0xdb426b84c70ba1) (w 0x29413685ef05fa 0xa8a052c05500fe 0x9b636784950712 0xe0c05b801b0d45))) (q (q (w 0x17e41e4801b8432 0x1bac02a85f109fa 0x1fe217ec07f014a 0xf6c454436d82b6) (w 0x17b427584e90bea 0xd340e285ef0036 0x1bac2f884fd0bf2 0xdbe02a807f014a)) (q (w 0x17ec36784950275 0x8642fb83df06de 0x13f42fc834d0036 0x1fc05286eb0be2) (w 0x4438d401b80aa 0x1b3c3328437121a 0x10fc1f383050fea 0x17e417e801b05ee)))) (q (q (q (w 0x29437584fd0432 0x1fc02a85e90be2 0x1c643e2809a8037 0x2dc1ff828701aa) (w 0x72410c833b0706 0x12440e288348137 0x20ac0ff40a58902 0x1f14407413b8812)) (q (w 0xc8409d87bd05ef 0x8642fd83e90db6 0xbf62f4809b0bda 0xbf436782f70a59) (w 0x17c42f785e90432 0xbde02a807f0036 0x4ec3de84450c01 0x17ec19086db0432))) (q (q (w 0x17a404d85ed0bde 0xf64052847a8277 0x1b6c26783210276 0x26c2f682190bf6) (w 0x9b2052c5e90bde 0x26c10c80a507c6 0x1fc02a82f70bd2 0x112c054407f8036)) (q (w 0x1e6a04dc2fb0bf2 0x26c17240a5875e 0x17c442f85ef057a 0x17ac2cf85f708ba) (w 0xb041d3409b80aa 0x1c7a054c4d301ca 0xf1c2f685ef0946 0x167c2fb845d0136))))) (q (q (q (q (w 0x15403f85fd0dd6 0x1c0c37583668137 0x15403f86d70bf6 0xf8c223860681cb) (w 0x39604d801b01ca 0x23bc0bd89ad0e49 0x111c27a84570bf2 0x17b42fe84a30b3e)) (q (w 0x17bc2fd84cf078e 0x9b607686b28277 0x26c07286eb0275 0x17e209dc05500fe) (w 0x174446d84d7115e 0x128c2f7859f10f2 0x4ec1f183c70bda 0x1bac2fe809b01ca))) (q (q (w 0x6e02a801b00fe 0x15625584a70b8d 0x15602a893b0b99 0x5203fc1190af1) (w 0x135432b409b82b2 0x1c82072c9390bc6 0x211c0c9413b82e6 0xbde07284f48583)) (q (w 0xbf6126851d10c9 0x48c12184730a91 0x177c0e580e7045e 0xcee31c80e50b92) (w 0x994133821b1225 0x20221b3c259069b 0x39404d436f875e 0x64412b8034872f)))) (q (q (q (w 0x16fc10d815b00ba 0x127c25585cf0b72 0x5419d8759072e 0x9341a640358036) (w 0xd601a801b0677 0x92c1a6c13b04cd 0x90c39782628733 0x86c02e80e70462)) (q (w 0xe5c252865f0c7a 0x6c07285e302b6 0x18842e680150eb2 0x18f2072c0350cae) (w 0x3941cc858f014a 0x6c01a86210cae 0x1d644258644806b 0x19242e284ab002a))) (q (q (w 0x24dc32c4035806a 0x20242f040a58caa 0x1642072c58d0d02 0x39449b85e506de) (w 0x187c49b862281cb 0xaf41b380e48463 0x6c27e84f9014a 0x6c27e84f90462)) (q (w 0x214411940e5806a 0x17840ad81cb0f62 0x18fc10d89370b96 0x13e405284e9002a) (w 0x6c01a80e509fa 0x196c49b865e814b 0x6c27e84f9014a 0xdb431a40a5806a)))))) (q (q (q (q (q (w 0x176c32481cb09d2 0x5405286450b8a 0xd600d833b006a 0x1072052c2bd1049) (w 0x24dc36789250722 0x1d6436140e58436 0xd40728691002a 0x4642c1415b8036)) (q (w 0x8ce34884f48463 0x1d742f2433b8eb2 0x26aa1b3c5dd0bc2 0x51432c86230a0a) (w 0x56c38784f90dda 0x543ac801b01ca 0x96437840e5806a 0x1394450846e828b))) (q (q (w 0xbe412b81bd0896 0x540a281590d1e 0x56600d8937006a 0x6520adc2570035) (w 0x112c272846f05aa 0x56413c815b037a 0x6ec16041598036 0x86c0d188d7027a)) (q (w 0x6c0ad826504ce 0x56407280150eb2 0x18fc25285c282b3 0xb0610d86f6832b) (w 0x40c1b6c0db0221 0xa4c1b0809d018a 0x3163e2847706ee 0x3141b7c1190e11)))) (q (q (q (w 0x5fc42384e10906 0x99c35d81bb02fa 0x26c347825704ca 0x6c0ac82790582) (w 0x26e0728035002a 0x31608c81230a69 0x1ba204dc6870135 0x6c04d86f30582)) (q (w 0x1964269863e8137 0x566091854881cb 0x134c1cbc1230a85 0x34a0acc33b02b2) (w 0x10840a782b50046 0x56401388d70986 0x24c449a870b090a 0x6ec0b9817f0ef2))) (q (q (w 0x99c10d88550d76 0xd4126801504ca 0x842013c01b0136 0x2154374821b1186) (w 0x6c04d824d004e 0x24a41724027806a 0x6ec2a288df00ae 0x186436686f30c8e)) (q (w 0x191400a87590036 0x9e00d86f9004e 0x6a01ac21504d1 0x1bcc00d40578dee) (w 0x566366801a8137 0xd5c1b384d7072d 0x12443ab83e30d22 0x984374820309c2))))) (q (q (q (q (w 0x6ec0bf81730866 0x5402b821b02b2 0x56604d801b004e 0x192c31a84a50ce1) (w 0x15d40ac85c50bb6 0x26c00a821b0dd2 0x99a02bc0570036 0xd1c3c341598496)) (q (w 0x5640b380110e42 0x9c02b824d02e2 0x9c12681d70036 0x1612013c0570036) (w 0x128c3114057822a 0x8540ad826482e3 0x1632013c01b004e 0x1ba427a41d78232))) (q (q (w 0xcee10d898084c3 0xf1c19d82650035 0xcee38e801b004e 0x6c19d88c10dd1) (w 0xd5e04d815b0d0e 0x45413381bb0a89 0x6f407443678b0a 0x139427083410602)) (q (w 0xd5c2cc843f04ae 0xee21cdc0270036 0x14ec2ee85e100a6 0x1b7c1cb84d70b72) (w 0x5fc0dd84e10eae 0x99c0d184f502e6 0x43a029c3c70d1e 0x18d400886bb0572)))) (q (q (q (w 0x1ba413380530bb6 0x5fc36f886480a7 0x86c029866902e6 0x5401387b104ce) (w 0x56c1cd83570036 0x13841618746872f 0x98c0bf801109ca 0x86c02980148587)) (q (w 0xd5c0ad83970586 0x14e1cd801b004e 0x14c22b81d70605 0x56c1cb82c30436) (w 0xd5c013801b002a 0x4642c540538736 0x75e1e3898082b7 0x75c07286830479))) (q (q (w 0x80c0bf84e10922 0x1f1c0ac868f0dd2 0x39612683c71186 0x86c108813b04c5) (w 0x93419d413b849a 0x1c74072813b0dd2 0x26c00d8053004e 0x8c4269815a8277)) (q (w 0x9c38e80e50276 0x39604d80530036 0xbf4008834710f1 0x113412688c302b2) (w 0x230c130413b849a 0x191425884d306ce 0x3942e286270c6a 0x93404d813b0e3a))))))) (q (q (q (q (q (q (w 0x14c00d8027078e 0x17e200dc01b0df2 0x178a013c56d0266 0x156a029c4cf09ae) (w 0x18f204dc125023e 0x14e02985d909a2 0x3962b284d70ab1 0x4ee2e584a50cb9)) (q (w 0x5662b284cf0add 0xf2c0c4801b0135 0x47c0dd853282b7 0x15420ebc2670246) (w 0x6c108c11f0232 0x75a11ec3cb0312 0x6c0ad823d04b2 0x1ed20adc3cb0312))) (q (q (w 0xb2c14841d789a6 0x48c08f8532847b 0x5c60b886148587 0xb2e31f84a30c49) (w 0xbf62c884a30b01 0xc0e2b081290afd 0xcee31784a30cb9 0xd1e2b681290b19)) (q (w 0xae415e82c70bed 0x127c2508650858f 0x194c253865e86af 0x129c310435786ae) (w 0x95c19343678c36 0x175426b8616864f 0x111c3ab8326872f 0x37c2ec439b84ae)))) (q (q (q (w 0x1f6446788bc873b 0xee647c8438873f 0xf362c484ad0b01 0x1cc03b82af0061) (w 0xabe16888c88063 0x6aa038c01900e1 0x77404f41ab8312 0xf9604488ea813f)) (q (w 0x1c9a1fac4b11289 0x1d240d343ff8946 0x10462678766834f 0x222a1d6c1d30759) (w 0x117c318441f8506 0x10be26784ee8857 0x10420e3c3ed038d 0x9f420f43ed8962))) (q (q (w 0x107e256842a8823 0xda215c4b1085d 0xa0c18d4037837e 0x1504251854e8637) (w 0x10de13b8488885f 0x163a21cc11b0a69 0x10e2226c54d022a 0x18da21cc7a10226)) (q (w 0x5cc133445d8516 0x11ee126890308e7 0x3a261c3ff0c7d 0x117c30f44d1839a) (w 0x1862277c6630c9e 0x1512282c64308be 0x67202bc0c500ae 0x19d4321451d82c6))))) (q (q (q (q (w 0x167e22d861a8b33 0x16e62ee84d70c6d 0x19122e3c1bb0871 0x8ba26ac5db09aa) (w 0x3840eb422f81ba 0x99c23d89128b9f 0x74448a45dd849a 0x6740bb80308bcb)) (q (w 0x179e2cc86468063 0x4642bd80eb04d9 0x1884267861684db 0x50e05b81428c03) (w 0x17ba303c09501a1 0x50c2af462989ae 0xca6194848c8287 0x203a314c6290ba1))) (q (q (w 0x4942f54631824a 0x190609285f48c67 0x17dc2f788190bd5 0x35439c80d08c9f) (w 0x9b6092826c8ca7 0x18a232ec1250d65 0x11642924629824a 0x1f4c14346698a26)) (q (w 0x1a2e22187da8d03 0x193234ac87b0bd5 0x117c30e459f8b3e 0x17ea2cfc59f08b2) (w 0x17dc2fa85d11242 0x1a8604688d28c9b 0x14f2176c2ed0591 0x4b60aa857b025a)))) (q (q (q (w 0x25b20aac1db09c5 0x4742b041db828e 0x1a9e0af81a08d47 0x1aae14084450f71) (w 0x1afa194c4990651 0xcac24746bd835e 0x7fa363c1d10d7f 0x19e445e46cb8446)) (q (w 0x9f413987ea8cf3 0x1b6e1ed88ac8daf 0xa1a0b5c16b0d31 0x343f246998c1e) (w 0x11a373c27904ee 0x12942e446ed887e 0x1c0e10485ba8de3 0x1c2e19684550ca9))) (q (q (w 0x14d609081170a69 0x1f7a1b4c4a506d1 0x24a43ca470f863a 0x24fc2b347178c8a) (w 0x18cc30c42c38586 0x1c6609285f68c67 0x4942f7471b8c8a 0x1c8e08e85668e3b)) (q (w 0x18642f581350a7d 0x1c9e38b8634826b 0x156a395c1170b05 0x1cd62bd872f8226) (w 0x154239cc1170b15 0x1bc432c4551823a 0x17ac22d85f68de3 0x1d1e38e86348e8b)))))) (q (q (q (q (q (w 0x1eca3aec2d50f95 0x443ae477d85aa 0x2242d747a185a2 0x1eec2a145af800a) (w 0x12842fa47a78246 0x1c2c30e44a18bfa 0xcac0ea432d865a 0x1eb641180148e17)) (q (w 0x16323d9c64302b6 0x16fa2e7c6550b9e 0x1c42257c61b095e 0xfec24447118112) (w 0x1c2c24547b5898a 0x1592385c7d10912 0x45c2a847b9823e 0x191415e810e8aa3))) (q (q (w 0x894361410f8c32 0x17ac090853e8d87 0x1b944a885f88f7b 0x161449488088dcb) (w 0x6942f847c78c8a 0x1a1c3ef41a58c62 0x116c32247cb844a 0x252427047cd8c32)) (q (w 0x80424289590d3e 0x6c05b814911ea 0x6c403947d38786 0x2d432e804900be) (w 0x1f2c18e83610162 0xb400d81a50526 0xf0c42787170136 0x25405880d2816b)))) (q (q (q (w 0x6c401f800e8fb7 0x35c1b08869052a 0x123c3ed87e5016e 0x2d41ef87cb063a) (w 0x26c23b801b005a 0x213c11283a90e2e 0xf0c3a383c3034a 0x2d621f887c807f)) (q (w 0xf0214ac5050489 0xcc41f182d905f2 0x1364387878a8fb7 0x1f8626b83a90662) (w 0xf0c375864b052a 0x18d214ac03f09ae 0x108a14ac2950786 0x135c3ef44238502))) (q (q (w 0x1fce0dc80b48fe3 0x13d23fcc05f0cb9 0x242250c4d70942 0xf8c3e9880389b2) (w 0x49425048098662 0x6c3f9880909de 0xa1c14a871d0136 0x213c0d283bf077a)) (q (w 0x89401f83c30dd6 0x13f428085f8807f 0xd7c38886a4852b 0x1a963da83608943) (w 0x1c9a388c3c30349 0x1a140cd801502b6 0x2440f8825b0d3e 0x11dc20b83df0916))))) (q (q (q (q (w 0x1b3c11283a90e22 0xf0c01f8495098a 0xb442c9829c8917 0x1da421f888f0e4a) (w 0xf0c24a84230fb6 0x1b3c250848b0fc6 0x3ca01fc225007e 0x13dc30f429d925e)) (q (w 0x13dc32a448b8c46 0x13dc31d45938cb2 0x6540ae463f8c7e 0x153a3dac6350c76) (w 0x11b23f1c4f705fe 0xd841fd84010e0e 0x1dfc19481d50112 0xf0c0db875d0782))) (q (q (w 0x1dfe10887168e0f 0x1c1c00d87270462 0x1c1e11283c30752 0xf7c3f285af091d) (w 0xf0c21182250e0e 0x1d740e080568e0f 0xfc38383390782 0x16bc0ea47078786)) (q (w 0x1df41e083390652 0x108c11287070fb6 0x8c431a41d58786 0x1b0400d877e8463) (w 0x1ba433843298462 0xf0c3ed84ef0b5f 0xea419487db0d22 0x19c61e182310786)))) (q (q (q (w 0x99a0eac03f03aa 0xfc0ea8259036e 0x101c011814e8e0f 0x1c9e20a829306c2) (w 0x1364044887506c1 0xf7c24487e5091e 0x1c1c38784770e4e 0x89434381d50752)) (q (w 0x1c1c3d386348e0f 0xfc0ea82590786 0x1c3e0da82c28e0f 0x1b0e19686e90d85) (w 0xa76361829d0de1 0x1c1c14e87b50c2d 0xf0c11283a90d0e 0x1b0e0de80b4853b))) (q (q (w 0x200a2d7c5750b5d 0x16bc348833107c6 0xf0c1128823002a 0x1ee22d7c4770d86) (w 0x16bc31a88230036 0xf0c01f81d5053a 0xa760ad863483ab 0x18d2383c2151175)) (q (w 0x44c2b347278422 0x1e9e108877f8b0a 0xf0c01f81d50e0e 0x6c0ad877e8f6b) (w 0x1ed61e187b5002a 0x1c5a3dcc1b70fd9 0xf0c1d487f382b6 0xfc3da87b9002a)))))))) (q (q (q (q (q (q (q (w 0x1b0e36184769007 0x5436188030539 0x1ed41e1803f0f72 0x1b0e436870e853b) (w 0x1ed412c83c303aa 0x1fcc00a47b9807e 0x1ee61e183a90f72 0x1eca361c2590d85)) (q (w 0x192c32387e10cea 0x1ee4361801502b6 0xfc0ea87b509ae 0x19d61e1829d0dd2) (w 0x18d431d83710fb9 0xa7437486750c2e 0x7543da825910da 0x75601f83a90786))) (q (q (w 0xa1c19c84a106c1 0xf7c16c841707f6 0x1c2c12b8327111e 0x75424a86cf098a) (w 0x1ae20eac225007e 0x4bc2f5429d86f2 0x108c3ed877c825f 0xdc61538598864f)) (q (w 0xde60ea83d10349 0x1c5c1d582a70bcd 0x26c26b86eb0c96 0xddc23b83d10752) (w 0x1d1c0ea8379077e 0x1f1a153c1d507a2 0xde60ea83a9053a 0x43e1bc83bb021d)))) (q (q (q (w 0xde628d83bf064d 0x192c26b87db0489 0xde432384550dd2 0x75408783c30c32) (w 0x9141b88476848b 0x192c1bc86e90c8e 0x135c0ea810f0786 0xa9c1d48328821f)) (q (w 0x52122c10f0796 0x9641bb815b0e1e 0xa9c0ea8245077e 0x19c2122c10f0796) (w 0xe54193801b0e0e 0x75419e84230782 0x91408783cb054e 0x56c3618014864f))) (q (q (w 0xf2c12283270b5e 0x8c2087c2a7021e 0x8c60ea810f053a 0xddc2b2811f0c69) (w 0x75414e8231077e 0xdec3e3410f821e 0x122418e87ca8463 0x12541d4857107be)) (q (w 0xcf41e082d905aa 0x9160ea810f06f6 0xf3c09782fb004d 0xe0c1b18245052a) (w 0xea40ea810f0462 0xf3c17d8346804f 0x173c30f42458606 0x9c49b824509fa))))) (q (q (q (q (w 0xe0c1b183a90462 0x160a013c1d5021e 0x18d41c185650252 0x754087837b004e) (w 0x754087837f08ee 0x10d4073897c804f 0xb44393824309ae 0xcf41e0880b05b2)) (q (w 0x43c1c1849506f6 0xdfc23b802703aa 0x1832013c1d5021e 0x39c26c843103ae) (w 0x9d430285ff0912 0xea4013827904ee 0x43e2a88734804f 0x17542ec83a90f35))) (q (q (w 0x75601385790bbe 0x19da118c0a50a79 0x57c11f4245844e 0xa9e0a585b6853b) (w 0x3b4181c0eb001d 0xca634b87d4864f 0x5360a680bb0ee9 0x240c15480430605)) (q (w 0x174409285da868f 0x9b6136880686e3 0xa6614c814b0811 0x91611383030489) (w 0x3ae07680eb0e19 0xc0e16c82d10da9 0xde619c834112a9 0x15621a0c3411235)))) (q (q (q (w 0x4942e8437f823e 0x9c1e18370872b 0xf0c03f85da8757 0x6c1bf43cf804e) (w 0x964091853b036a 0xf0c2ed83ab079e 0x1c7c2fb43cf804e 0x4be097861887f7)) (q (w 0x1712204c1250c95 0x18420244a1824a 0x1c8a122c253048a 0x213c122801b024a) (w 0x91638883cf0776 0x1b64375874507f5 0xeec12285ef034e 0x1dc20d3c3cf0e22))) (q (q (w 0x9161e781a7049a 0x91400d81af10c1 0xf0c1e781a7049a 0x9160d78852834f) (w 0xd021fdc24d02da 0x944405433d867a 0xcf61e18495067a 0x57c447817f10a5)) (q (w 0xf0c19e801b04a2 0x2f219ec1a7079e 0x1da419c86a50e7e 0x1ebc1e184231016) (w 0x1b3c10d81790ef2 0x93449a82d9070e 0x12541e7833d126e 0x214c00d4339834e)))))) (q (q (q (q (q (w 0xe1c34281791236 0xefc1dd849504a6 0xd063428266867b 0xeec1298235067a) (w 0x125419c83bf077a 0xdc20d3c3cf034e 0x75601381d50776 0x240a11ac4d30f2d)) (q (w 0x1ea426e82a90ede 0x10c48143398d8e 0x179400740438552 0x6cc00d847d0446) (w 0x73c3ae8681029a 0xcf616a83c306f2 0x20ba1dfc1cf08f9 0x2e407743cf839e))) (q (q (w 0x1f4c1df8329079e 0xf7c19c40b9829a 0x108c1e0833d0172 0x69c0ea83790786) (w 0xca600d82228173 0x94c1a3888d120a 0x7540e780b90776 0x131c0d340b9834e)) (q (w 0xdfa05cc0b90756 0x176c0ad80150e0e 0x9c0d380b90786 0x75423d80b883ab) (w 0xefc1f540b9834e 0x25541958833029a 0x131c1ef414d892a 0x223a0a6c833029a)))) (q (q (q (w 0x1f441c382d904ae 0x2e424a814d0756 0x13e41b440b9834e 0x534218860c829b) (w 0x125430983c30c12 0x1e0424485bd09b2 0x9d430285ff0ba6 0x1c13b800b001a)) (q (w 0x9e01380b904f2 0x2e625284ab0cbd 0x19220a6c01d1221 0x24dc32d41a78786) (w 0x20da16cc4fd03ab 0x220a19cc41102fe 0xce430886b90896 0x18443e788b4867b))) (q (q (w 0x1dcc1c283130936 0x1a9c00a43138c22 0xda60ce8014868f 0x163c18c81150a99) (w 0x10da189c33d0626 0x9e43b9433d84f2 0xdfe4c9831286f3 0xb8e27682b905c5)) (q (w 0xa8c1bc83390d71 0xce624a833d0766 0xdec26284190d71 0xce624a833d0672) (w 0x1582189c31306fe 0xdee2bf83798226 0xdfe0cd89890339 0xeae15e894f0c59))))) (q (q (q (q (w 0x1c821dfc2bd0b91 0x5b41dc43cf849a 0x2e616080b88773 0x2e42fd8125034d) (w 0x47c32440b9929a 0x2e42b7894d0786 0x69e18686d28173 0x1dcc160c44b0ae1)) (q (w 0x69c3b087ef0936 0xf0c1b2430d8c22 0x145a186c30d0823 0x4f405788bd0e92) (w 0xf5c187819308e2 0x8641c783b503c6 0x45c2b7858f0392 0x17342798611023a))) (q (q (w 0xf14310805d0172 0x64e186865b0352 0x64e0c981210a99 0x66c438816307d1) (w 0x1f20f1c1b1054e 0x15bc2a682190362 0x64c00a811d0242 0x64e05c85cd0c22)) (q (w 0xa9e10b86f50849 0x2e42e681930bf6 0xf0c0a041938822 0x22ec00a41938326) (w 0x85c0c9864902b6 0xc3605c85cd0bf6 0x235c1f481af11cd 0x119418683570292)))) (q (q (q (w 0x17342fd815b002a 0xc360c986490172 0x854208c11f0add 0x6dc308835700fa) (w 0x56c00a830d0cb6 0x64c32480b90b9a 0xc340ea407d8bf6 0x2fa03ec5fb00fa)) (q (w 0x21da05cc0030012 0x126c3f741b78896 0x1924092807c83ab 0x64e27a807d8326) (w 0xc36069866500f5 0x23521abc05d0221 0x109c27a44378012 0x11ee3cc83d688e3))) (q (q (w 0x197a176c2cf05d9 0xb2216cc4f905b2 0x1b5418184a58a62 0x111c1f788790966) (w 0xf9c17886fe8607 0x111c43c83030daa 0x131e029842702da 0x3a26bc05f0809)) (q (w 0xd4a26ec06900ce 0x51c26844f98642 0xd4a268c1ff03f6 0x1b842fd451b8512) (w 0x11c1db84e48a63 0x89c1dc453b878a 0xd4a1dcc3c51122 0xe7a1a8c1ef06a2))))))) (q (q (q (q (q (q (w 0x15c423584bf0366 0x165c349439f88de 0x21f40d181b3002a 0x17a41cf8017112e) (w 0x138424d85f1052a 0x6a2a8c5d10dd6 0x21f4155821d0366 0x71a2cbc5e9112e)) (q (w 0x71e2ad8205041a 0x5400d89330c9a 0xa1c16687a10366 0x11bc2b888370bea) (w 0x16542f485bb0b2e 0x17c414a84fd0bf6 0x1bac270849b09ca 0x15442fb42058ba2))) (q (q (w 0x8141cf849b0602 0xa542f486eb09c2 0xd842f6420d8be2 0x21ac0fa831d0642) (w 0xf9c2f782b9080e 0x5cc10687410022 0x199443e82ad0556 0x8141cf8897054a)) (q (w 0x17c414a85fb0bd2 0x13941d486eb09c2 0x420fac6eb111e 0x21f42598879094a) (w 0x17a444b82d50602 0x138424d84e5111e 0x15c41f38878840b 0x241a102c88f040a)))) (q (q (q (w 0x15c42fa83db02e6 0x17ec27584e908de 0x17dc2708491111e 0x17c414a81f5040a) (w 0x7cc48442058dd6 0x5cc009823b065e 0xc04332887d0556 0x7d41028897054a)) (q (w 0x223c2f882950bd2 0x1bac270849b09ca 0x24cc0e389208027 0x5400d85f70ba2) (w 0x5cc0d987a10e42 0x20dc2fa8287059a 0x16ec2cb846f0ae2 0x13942fd849b0026))) (q (q (w 0x17a4375888f09c2 0x17c414a84fd0b2a 0x72c41485f68027 0x5c18085fb0da2) (w 0x13a4248849b092a 0xa542f486eb09d6 0x26240cd41c78be2 0x132410e801b0b52)) (q (w 0x7740e384df0cca 0x17440bd81750bd2 0xa5419185f504a2 0x66e00986eb0be2) (w 0x132410c81290ab5 0x17c42f484df0cca 0x4c12d857b0dd6 0x17da094c19b0b76))))) (q (q (q (q (w 0x22f4368813d1026 0x12fc00b83010bf6 0x16ec094849b092a 0x11b42fa840b0336) (w 0x5d40bd82510646 0x17c414a84ed09d6 0x6dc37585e90026 0x4e2f882950026)) (q (w 0x13fc32381b709c1 0x1612094c0130a02 0xdc3e285450256 0x20dc094849b050e) (w 0x13fc32386090dd6 0x19aa094c0130a02 0x16a432280150ffe 0xc2c17787250a8a))) (q (q (w 0xb8c21a419b85d6 0xbd430c828b0f8e 0x140432186350c4e 0x94434f86ad0336) (w 0xf0444b81d50936 0x13fc32386eb0846 0x1404304866505aa 0x21aa0cdc1290026)) (q (w 0x8d432284350572 0x125432481730642 0x21f415686190ea6 0x18620e3c609060a) (w 0x1d0418086450a32 0x1fd426f83e70936 0x96c44c86430336 0x71c44b82f50646)))) (q (q (q (w 0x13fc32386270c6a 0x4c28086090dd6 0x1b6c322419b8252 0x190c368840b0516) (w 0x5ec191817508da 0x126c00b83010c32 0x1fd427284df0c92 0x1bac276819b0752)) (q (w 0x4a427f86470c12 0x66e00985010c4e 0x182424d8017109d 0x1bac09484ff0c8e) (w 0x1f1a0e3c0130a02 0xf1c01f83e70e82 0x199435686350336 0x944191825b0752))) (q (q (w 0x71c27084df0d3e 0x13fc30486470252 0x4e37580130a02 0x17c427f844b0c8d) (w 0x100c43d403f8026 0x112c14a41298512 0x1b6a009c013007e 0x1b2201fc5f50d2a)) (q (w 0xfa0cdc0e701be 0x17dc1d085fb082e 0x60c223844f118e 0xf0c2f483c509da) (w 0xfe372840b0026 0x6142fb807b0461 0xf4c15a817f088e 0x17bc2f4803f0d72)))))) (q (q (q (q (q (w 0x17e400983c50bd6 0x5ec0c0807a807f 0x11c3b288ac838f 0x71c44785fb07ce) (w 0x17d434a81150a7a 0xf4c2bd8417056a 0x13b41dd86b9076e 0x4c1e283c30bd2)) (q (w 0x7d6372803f0816 0x17bc32788a7074d 0x66c102c5fb0642 0xfc0fa84e50fea) (w 0x17b41e284e90dca 0xfe00985ef0786 0x15ec0cdc1150a79 0x6dc12d831903eb))) (q (q (w 0x66a106c01309ca 0x1ae443e857b037e 0x17a4009820d0776 0xfc225803f0337) (w 0x13ac27487c2807f 0x1d84260876a841b 0x11d41f4820d07a2 0x17ac09483d90bd2)) (q (w 0x4c1e183c5007e 0x17ec336864e841b 0xa2401f84e9041a 0x4c1e183c50d2a) (w 0x7c41c7821c841b 0x17ec24a848d098a 0x101c106831d0642 0x17b41e282890d2a)))) (q (q (q (w 0xfc00985ef0786 0x4c1c7810e83e3 0x125427c85fa841b 0x13ac0f8820d098a) (w 0x4c2f783c30bda 0x8642dd41f1807e 0x83605080ad0ab6 0x4c1e185ed03e2)) (q (w 0x66e225819a83e3 0x7c60f882318dca 0xfa4190812906a5 0xf0c2f684eb0bf6) (w 0x4c1e285eb0bde 0xe3c3974129807e 0x7c40cd86e50996 0x66e01f80130af6))) (q (q (w 0x132c0f8c7c50ec1 0x17a40f842898bd2 0x1d6c106812883e3 0xa240f884c5092a) (w 0xeec01f83c30bda 0xfe118819b0026 0x17442bd83bb0bad 0xfc06d80e701be)) (q (w 0x196a01fc0130bde 0x18ec31788c708fe 0x12ec0e2844b0dca 0x13fc1e184eb09d2) (w 0x13942718491007e 0x2382094c0130776 0x195432d819b857a 0x1b9430f875b118e))))) (q (q (q (q (w 0xfc27f83c509d2 0xf0c09480c70776 0x18ec2f080e70026 0x112c094803f09fe) (w 0x96c00983bb09ca 0x7c608b85908253 0xc6429a420d89f6 0x4c01f8129036e)) (q (w 0xc1c3fe85248463 0x3430185ff0a76 0xf9c20580070016 0x20dc2b8846b0d72) (w 0xf141e184e507a6 0x8c4225828988ea 0xfc009820d0626 0x45c2c640138252))) (q (q (w 0xfc27f81290026 0xfe16882c88027 0xa6a094c4130e65 0x84c381420d800a) (w 0x8c625f88bc8427 0x15c214ac67b0c19 0x1ccc3f342b58ee6 0x4742f842c98826)) (q (w 0x126c01b42cd8136 0xad2168c44b116a 0xdc09a82b583aa 0x104c39981d50896) (w 0x4d418082c0826b 0x4d60ea84130e66 0x247c009805508e1 0xf9c3a081b3002a)))) (q (q (q (w 0x6dc2378173111e 0x1ae442741d58896 0x126c14382c505ba 0x22d410c84388583) (w 0x6fc0ea82c10992 0x112c007846f02fa 0x13820eac6610832 0x5443d7888f0462)) (q (w 0x15400982f68463 0x7541188015123e 0xf9c3a081b30cc2 0x11bc0b981b7111e) (w 0x75411888870896 0x11bc0d981730cc2 0x15622581b7111e 0x5448f872105ed))) (q (q (w 0xf9c3a081b30026 0xf1c1b2846f02e6 0x75622581b7111e 0x8c60db892d0ed9) (w 0x8fc27284770e7d 0x140ea823103b2 0x6dc0b9888f00aa 0x198420c844b08de)) (q (w 0x75600984f480ab 0x182202ac13500a9 0x341e281d98cba 0x15602a80070016) (w 0x1541858309109d 0x8c622c864480ab 0xb0621f867b112d 0xb1621882cf008d))))))))) (q (q (q (q (q (q (q (q (w 0x22d42b081270afd 0x131426484190432 0x1692093c44b0bfe 0xb3e2cf83dd113a) (w 0x17fc01b81310a7d 0x4c60d98860806f 0xde093849b006d 0x17aa16ec44b1109)) (q (w 0x19e201bc055006e 0x1f62171c62107b6 0xb8c12881310e5a 0x180416e861d07b6) (w 0x132c2058419050e 0xb3c01b85610432 0x126c248861b0bfe 0x1254310836707ce))) (q (q (w 0x15409a85eb024e 0x13d206cc0d9006f 0x4d402a8037095e 0x22d409741278026) (w 0x12543fa84190672 0x10fc2ff83e70dc6 0x15409a81270b3e 0x4d402a8127059e)) (q (w 0x4be4228600824f 0xf9c4478251072d 0x15401b843f025e 0x14a201bc127026a) (w 0x49c01b83df01b2 0x17aa01bc13500aa 0xfd202ac2190d46 0x3660a485bf0416)))) (q (q (q (w 0x14ba093c13d09de 0x834146412f87de 0x16fc0a486fd0f12 0x4d630a809d015a) (w 0x82e3f382a50805 0xa9414d80210cfd 0x49c2f5420d8802 0x101c37e83cf024f)) (q (w 0x169430a816d041a 0x22dc10583e30aea 0x13bc19683c30bfe 0x10ac2df420d878a) (w 0x4d428d86210dfa 0x1884190820d0baa 0x22dc10583d907c6 0x5c430a86170bfe))) (q (q (w 0x1694277832d0786 0x13d209ac3c50aea 0x14bc27a420d872e 0x13d409783968537) (w 0xf4c24583c302e2 0x21e2097c3c5026a 0x14bc267862107c6 0x36209ac617072e)) (q (w 0xfd42df40d9827a 0xf5a167c13d0292 0x1ec01680cf076a 0x4d427a40cf8096) (w 0xcc41d9840e826b 0xb761f183c3078a 0xb8e35c802d0101 0xf0c24581710269))))) (q (q (q (q (w 0xfa09ac3c50c36 0x441f784b3008a 0x15fc14783788023 0x17fc1e883bb0d72) (w 0x15fa022c3c50786 0x94c2f582eb822e 0xd8c0aa42ef849a 0x106c022415587ae)) (q (w 0x133c31082ef02aa 0x4d41f884f5072e 0x5c431186170c3e 0x4bc1e2848b0786) (w 0x255424985be808b 0x4541dd857e826b 0xbbe08a857e82ab 0xf1402281550a7d))) (q (q (w 0x122c0b8820c82ab 0xa6a106c3c50786 0x5c412984e5088a 0xf142ff87990786) (w 0x45429f429b87ae 0x554106829b0afe 0x114097848b0ac2 0x11429f811b078a)) (q (w 0x1043a84045878a 0xf8c23387870772 0x16ca0aac16d078a 0x1ef40b6822d01d6) (w 0x37c08840eb90de 0x14430b80eb0afe 0x3ac04e859c81d7 0x1bfc0a4882707b2)))) (q (q (q (w 0x185c30a832102da 0x22a41b6824081d7 0x19fc028882707b2 0x2b40b6862102e2) (w 0x49a106c6150b7e 0x1c842ba85a50492 0xdac2b080eb041a 0x185c0b681550c42)) (q (w 0xf0c0b886230c2a 0x1694277832d09e2 0x3ae1e280450aea 0xc8433789750fbd) (w 0x18540568617024f 0x1e1a0aac3c50786 0x25e40048269032e 0x7bc2f58203038a))) (q (q (w 0x2b40b880d9059e 0xf8c1e283c30c2a 0x18841f188d7027a 0x13c409785bf02aa) (w 0x15d42d284ef065a 0xf1407585d5008a 0xf8c093862081b3 0xf1430b83c30c2a)) (q (w 0x78c03686ee824f 0x27414680050012 0x52446b83e3024e 0x169407585d501b2) (w 0x13c42ba832d09de 0xf141e1812f008a 0x6840a6806c808b 0x8640b181e30172)))))) (q (q (q (q (q (w 0x2e61f48201122e 0x71405c81cb0b7d 0xc8425483d90902 0x67a05cc6150c42) (w 0x209c37740d982e6 0xe5c02286170172 0x2e61e283c30baa 0x5242df80ad0e61)) (q (w 0x12a42ea80b9027a 0xf141e186150c42 0x15610b80548173 0x13d41d486bb0025) (w 0x2e433180eb8f0a 0x175407383970c3e 0x185431084a90c2e 0x3aa05cc3c50786))) (q (q (w 0x12a405c80150aea 0xe5c1e186150c42 0xf1430b85d501ce 0x125412b83408173) (w 0x14fa075c0450026 0x158436681bb0236 0x46e1e280450436 0x231a093c16307f1)) (q (w 0x62c12f82430776 0x16fc056811107ea 0x45c2b0857f0432 0x185408d85eb023a) (w 0x175407380450786 0x3ac10183c50c2e 0x1ec41bd411b8172 0x4be08d83c50186)))) (q (q (q (w 0x15820a6c6f51181 0x1141e2814d025e 0x4742f5412f8236 0x25ba097c3c5025e) (w 0x1140978561092a 0x2e61e2811b0172 0x186c256866309e9 0x46e1e283c30c2a)) (q (w 0x1d82097c3c50c3e 0x1254371814d8d56 0x5561e285ff0a5e 0x1140aa80eb025d) (w 0x99410b834c825f 0x15820b8c013049a 0xd8c1c7866f0142 0x133c0b8811a8317))) (q (q (w 0x185c30f812f0c42 0x46e05c8045078a 0x146c20183d90a19 0xe3c10c85bf015a) (w 0x188419084a9099e 0xf1430b83c30c2a 0x12a428d8402825f 0x124440086150c42)) (q (w 0x5c630a86210952 0x2840b8818b0989 0x133c190812f0ac2 0xf0c30a86170c42) (w 0x4be08d8045078a 0x16fc4aa83ad066d 0x5c61b18615069e 0xcb40b8831d0269))))) (q (q (q (q (w 0x18541c584c10f92 0x46c05c83c50786 0x4bc075804502aa 0x3ae022812f0dc6) (w 0x132c0c589250c41 0xf0c30a861701d6 0x4a075c045078a 0xf8c19684f511fa)) (q (w 0xe2c20e83c50172 0x14aa08dc04501d6 0x12c430d85bf07fa 0x46c367412f895a) (w 0x2e4075812f008a 0x46e1e283c30c2a 0x14bc24a814d0d9d 0x1452097c3c50bfe))) (q (q (w 0x46c36783c3070a 0x46e0758045025e 0xe84097c2511059 0xf142ff84170d72) (w 0x4d607580b9008a 0x124409a87910c35 0x188419084a9099e 0x185c1e186150236)) (q (w 0x13220a6c3c50c3a 0x1140a681558316 0x185408d86210c2e 0x2e443c83c50786) (w 0x185c0aa8044829b 0xf0c30a811b0c42 0x12a42678857078a 0xf0c30a86210642)))) (q (q (q (w 0x46c1ec83c50c2e 0x12fc421411b829a 0x2e4075811b008a 0xa8c34f8886829b) (w 0x4d41ef841d0506 0x46c25f80b90786 0x1540a680eb008a 0x1161e280450236)) (q (w 0x156088834b05d1 0x1dd402e81a90319 0x239432a85b1058e 0x57c0eb83a50bba) (w 0x8ec1d483bb02ae 0x11f425d84e5111e 0x1f5406d804504a2 0x13d205cc3df039e))) (q (q (w 0x12ec44782cb0c7e 0xf1419683c304a2 0x1a844bc40eb839e 0x73c3ea80eb0172) (w 0x6ac0c740b98786 0x1bc10b8077002a 0xf4c0ab817302ee 0x13943d7891d10ca)) (q (w 0xf1419682510976 0x4f40fd8009000a 0x21e3ea80870402 0x11f425d890b09c9) (w 0x1f5405c808704a2 0x3ae08b85ee810f 0x3aa08dc865084a 0x94408d817f10ba))))))) (q (q (q (q (q (q (w 0x4c42640eb8b06 0x5fc13383c30c4a 0x18e407583bb09ca 0x2e41e2832d0c7a) (w 0xeec35d40eb84a2 0x94421285dc8237 0x5042cd8364826b 0x3bc00586b903aa)) (q (w 0x138c11f83d10776 0xcb412883c30d3e 0x22cc35c4141878a 0x1f41b284a90c06) (w 0x148a0a6c3d10786 0x1c005860d0f36 0x6ac015807a82ab 0x5dc00a805d0322))) (q (q (w 0x8fc0ab815f02e6 0x195a015c00f01de 0x10f406d81d7107e 0x5340aa86b90056) (w 0xf4c1d983bb093a 0xfa400980450752 0x5041e28251065a 0x3ac05c8087039a)) (q (w 0x21e1d582e48057 0x17405cc3d705ea 0x127400a87611166 0xf0c13e828310a6) (w 0x1f9c05c414187d2 0xcfc18f842100ba 0xf0c14383a110a6 0xfa41e2832d008a)))) (q (q (q (w 0x5e40bf844f09c6 0x11fa05cc25109ca 0x2e430186110952 0x3ac27180130922) (w 0x2e61e18251026a 0x11ba075c24b0369 0x11a4452414d8616 0x184014807882ab)) (q (w 0x4c6301813082e3 0x17b408b82530b01 0x2098c1310492 0x1eea01ac0c7006a) (w 0x4c401a41778492 0x5dc2f640358372 0xd601a8563023a 0x43dd88bf04d1))) (q (q (w 0xd60dc8035018e 0x16041348215130d 0x31c00081050382 0x17b2082c4790003) (w 0x33a098c105023a 0xd4301801b0632 0x17b406581310ac6 0x45c2f64177820a)) (q (w 0x11ea082c1050317 0x1e416d802d076a 0x1334114418d80ee 0x35c16d8798831f) (w 0x63c014801d00f6 0x6c18c846f031a 0x158c0bb81050b02 0x401a86030262))))) (q (q (q (q (w 0x11e40f34001837e 0x1d3a082c18b006b 0x160406386a9012a 0x17b408e8563020a) (w 0x16040638749006a 0x18aa098c035020a 0x234420385c1096e 0xe3c066808b8116)) (q (w 0x84028800107ae 0x169c03d81a3003e 0xc3c014807500c2 0x17b408e8563012e) (w 0x180c0828581006a 0x5cc11f41778262 0x31c03d81770202 0xc3c0988029000a))) (q (q (w 0x17b408e8563012e 0x180c0828581006a 0x13407f847a8203 0x180c04b830f0202) (w 0x4742b181050b02 0x31c3a780350bda 0x3fe0828581006a 0x8c00e8357068d)) (q (w 0x36c1ea80d3013a 0x158c0148001008a 0x3fc26685ed023a 0xd406381050b02) (w 0x134127810c8203 0x158c301810108f6 0x4142c085ed023a 0x1d2026c035018e)))) (q (q (q (w 0xf4c07e80d3003a 0x158c014804d06fa 0x3fc26685ed023a 0xd406381050b02) (w 0x33404585a6809b 0x8400f81a3071e 0x1ec1eb805100c2 0x3e407d830f00ea)) (q (w 0x158c014804d012e 0x180c07f84cd023a 0xd42f680c70002 0x17b44d881050b02) (w 0x48c3134001806a 0x17b200fc0010a82 0x42a081210236 0x4542c0401f803e))) (q (q (w 0x60008541003e 0x5cc390817f111d 0x8603283c8803f 0xd60af82490489) (w 0x1b3a026c01b0725 0xbc4392408b8a5a 0xb8c22940c78ea2 0x1a2066c4c90936)) (q (w 0x66442940698296 0x109c380864e81f3 0x3fe38a811081fb 0x4a080c2f30bf5) (w 0x7942a541058236 0x4c082858d022a 0x3ac00d41058c8e 0x152c2c6856d0bf2)))))) (q (q (q (q (q (w 0x48c08c811f024a 0xaf433340eb8c8e 0x1efc1b187b68263 0x17ba0bbc28b07b6) (w 0x1e542bc418b8e56 0x7c42fe418d8b06 0x63c25181d4831f 0x65e22587128323)) (q (w 0x163a0ccc4a700f9 0x99a0d4c3bb022e 0x6a4080824d0022 0xfbc1e2842700a6) (w 0x562008c42700a6 0x44324801b023e 0xf3c09281008353 0x19240d4816d098e))) (q (q (w 0x4621380530022 0xc0a0b6c25d0e39 0x133c0b68635078a 0x5b602984270022) (w 0x5b4080860507f5 0x44267842700a6 0x23604685a082db 0x109c39082170735)) (q (w 0x1d7a0d4c053049a 0x34606880d50566 0xbb20e0c3bb07dd 0x59c21341d78082) (w 0x4542c141e380a6 0x70400884cf03cf 0x54213815b0c6a 0x133c2a1805302da)))) (q (q (q (w 0x78c0d441c18022 0xc940dd81c08353 0x18d20d4c0530352 0x7060c5871d0776) (w 0x61c21a803b007d 0xee0b3844707de 0x221a01fc3c50035 0x59e213805302ce)) (q (w 0xe3c1c183910099 0x6a0f1c16d0712 0x114c2a1416d82da 0x70630281210382) (w 0x8640f184c902da 0x133c0d4810102ce 0x14c21388630022 0x4408e81588023))) (q (q (w 0x1aa008c1a90202 0x23dc0b981bb11d2 0x760f9801d064a 0x19a422c843f0529) (w 0x50a029c5130df6 0x1acc04e8177023a 0x27644985a280d7 0x4061e2865d0d69)) (q (w 0x1c34449806b0a49 0x145c1f5810100de 0x272035c5130332 0x144c035866908c2) (w 0x7cc0e7801d0e0a 0x3c13a83eb03ee 0x243c026401d839a 0x11fc354406b86b6))))) (q (q (q (q (w 0x145c1e180110d5e 0x6c08f855e813b 0x1324248809d0d6a 0x9f40f981c500d6) (w 0x73c289819904fe 0x7340fb800f0e0a 0x7600e81f70dde 0x1d2035c01109e9)) (q (w 0xf2203ac07902fa 0x108a03cc2af0522 0x8a203cc0790e9e 0x1e427281851092) (w 0x1e61f3887904a2 0x7dc0e782b1080e 0xaac01280bb11a2 0x2cc141809903e6))) (q (q (w 0x1e2012c1cd003a 0x73c01284cb082e 0x7cc15580bb11a2 0x7405982830132) (w 0xac1eb4025839a 0x105c1f38879026a 0x1d8426580110832 0x73c14082ab004a)) (q (w 0x960f9801d000e 0x441f781390171 0x1c0e286b90057 0x96012801d039e) (w 0x159a03cc1bb04d1 0x1e404ec09b059a 0x2cc01280798586 0x1f200ec01d03e6)))) (q (q (q (w 0xedc09740258952 0x2ee009806a8173 0x24dc0d282890899 0xe40768187037e) (w 0x112c1288165087a 0x2fa080c01d039e 0x18e2097c3870a5a 0x143a09ac63d1052)) (q (w 0x50e00a801d03ee 0x50c0acc2370879 0x13640a04143803a 0x126c01d8187050e) (w 0x33426481c30f7a 0x3b4097818b021e 0x10f40b280b90072 0x2c00181cd039e))) (q (q (w 0x50c2ba8189003a 0xee0f982650202 0x1e2035c02500d5 0x6240f9803b0036) (w 0xee00e81590286 0x2fa039c073109d 0xc287801b078e 0x7dc00e803b078a)) (q (w 0x7600e8159039a 0xee12484730475 0x1f3203cc3c7004d 0xb0a05fc505027e) (w 0x6c3bf80cd8f1e 0x3b6360801502b6 0x132a080c3bf1049 0x183a097c219071e)))))))) (q (q (q (q (q (q (w 0x1d84265413f8252 0x9a410a837a8287 0x6f40a280ed078a 0x56402280ec82b3) (w 0x7600e81fe82b3 0x1e020adc1750eed 0x59600783eb04ee 0x56c154416787ca)) (q (w 0x5b60bc888682b7 0x225a00ec01d03f1 0x162c2a480cf062a 0x47408b81210ad6) (w 0x11cc2fb860d0e36 0x944481817902e6 0x59c0fd40cf884e 0x94402180cf120a))) (q (q (w 0x10c0b340cf884e 0x24140fd82510087 0x9340c54167884e 0x43a0bbc2250d62) (w 0x5dc0598253049a 0x134c21389030eee 0x11cc11140cf819e 0x33c11c80b302ce)) (q (w 0x5dc0bc888e82ef 0x1f5406784270472 0x5dc0ba804282ef 0x26aa021c427019e) (w 0xfc11140cf89e2 0x5e4067888f0a5e 0x8e40ab813d002a 0x56c0b387751136)))) (q (q (q (w 0x226c0af84270086 0x226c11c8473084e 0xfe343842702b6 0x18d2021c53503e9) (w 0x134c38d40cf8a12 0xd220abc3cb0e3a 0x1a1c0b3c2530776 0x55c06785f70e72)) (q (w 0x134c0b3818a82ef 0x1a1c0ab80cf02ee 0x4a01dc6870076 0x125424440cf85b2) (w 0xde49b803682af 0x2362061c0c30599 0x794009416780f2 0x61e005843682ef))) (q (q (w 0x43a029c00700a5 0x4a415a41a98b8e 0x6f6399820a8253 0x4d200fc17b003d) (w 0x7042f741358022 0x9e013828e8383 0x58c221869b0b51 0x14e00580528387)) (q (w 0xc209ac1990269 0x134c30640318362 0x94427141998c0a 0x162c2698582839b) (w 0x4163f1810483c7 0x7be2a784f70a95 0x14402e851d0029 0xb9c22e862483e3))))) (q (q (q (q (w 0x73c34341f3810e 0x1d44133403f807e 0xb7c4238015035e 0x7d60f2805102b2) (w 0x1ba0f3c1e70a85 0x71c03b80190082 0x1c9415c82e505ea 0xb7c0dd82670302)) (q (w 0x1a1c3d181588033 0x4c42c940418bba 0x5dc31f81ef020a 0x128c052865880df) (w 0xcec0f28001085e 0xf2c03780410596 0x118c07683c30de6 0x3741ce404182b2))) (q (q (w 0x29637c843880df 0x118c0c481f50031 0x6602080a502b2 0x46c00c86c10029) (w 0x1f0400e401981da 0x7842768019042e 0x540bf81a3111e 0x13b412b88bb04c6)) (q (w 0x1060fa8019042e 0x1b200cc2a70031 0x640d24017802e 0x5fc0ce40a58786) (w 0x3c0b7873d0dbe 0x1e2c1f1832b0532 0x1d2c2774105867a 0x541e38079020a)))) (q (q (q (w 0x1a2c277410588c6 0x25a42318015078e 0x10d2098c463002a 0x70c0d9846f119a) (w 0x4120acc44302c6 0x162a082c131092a 0x5438d81191046 0x4143e6845b08c6)) (q (w 0x15fa082c3c70786 0x6cc2ff87ed0232 0x18641968759002a 0x4161e183c7020a) (w 0x13ba098c3c702b2 0x4141e3813112d2 0x110416287828263 0xf8c0b7c6ed05a6))) (q (q (w 0x4c400a83dd0aea 0x43a082c3c7020a 0xe40864131820e 0x1dc201cc0f501e2) (w 0x73c04d82110496 0xa4c29b836082ef 0x1e43c68287090e 0x70e25e83608303)) (q (w 0x9dc1398733067a 0x70e0e1848883c3 0x70c1aa84870991 0x100c3fb8035043a) (w 0x74c0e780bd03c2 0x2f41ae8156817b 0xbc06940bd82ee 0x1a5c3a484d70ff6)))))) (q (q (q (q (q (w 0xe0c0ab827706be 0x2f400d82f9071a 0x5fc430402f8786 0x1e4005825109ca) (w 0x1faa069c3c30036 0x1a5c13e82730272 0xbc05e807901a6 0xbc06986b4805f)) (q (w 0x1e9a05ec1d30786 0x2f40e986b50e92 0x30a017c3c3005e 0x44c2c282c30f1e) (w 0x12c16140bd8ace 0x1e4108824f021a 0x2f40e982f90132 0xf0c01782990036))) (q (q (w 0x2f61288348805f 0xe9a017c079005e 0xca40fd40c39252 0x30a069c0190d8a) (w 0x18d42ed864501ce 0x44e07388188187 0x6920abc41504c1 0x5de22784e504ae)) (q (w 0x100c0ab82870f8a 0x55e1e1827706ba 0x4da0e1c5ad06dd 0x10a402c805d01c6) (w 0x1e4c0548113074e 0x139421d81ad04d6 0x8d41d7870904b6 0xaf40e1813b05f6)))) (q (q (q (w 0x55c0ca86f101e6 0xc741e3803b0186 0xee1e1835f01a6 0xec223850b09c9) (w 0x41403c848f0dba 0x1e3201dc02f05f2 0xec01780791172 0x7dc36b818080b3)) (q (w 0x2a6225844f11ae 0x1394061c25b0149 0xbe403c84950152 0x2a602c84890076) (w 0x13c46b89230349 0x1b9c13d8287092a 0x87c227883c81c7 0xf0c13d828701c6))) (q (q (w 0x1a8437382f900f2 0xbc05487e5010a 0x16424484950076 0x6dc00b875081c7) (w 0xa1c22484e5029e 0x13c0bb40178a3e 0x125407180170302 0xbe403c83c3078e)) (q (w 0x2400286e70912 0x1f9404480850d42 0xec01780590152 0x5e0b1837e800b) (w 0x292017c0390261 0x1e40be817b021a 0xf0c0d9801b0132 0x1a8401e80f48077))))) (q (q (q (q (w 0x26404286be807b 0x1de41248472809f 0x21600d82c280b3 0x12540cb844b1101) (w 0x22600280790122 0x112c01d87f50e25 0x1b1c00282f900f2 0x96c0d2403b8112)) (q (w 0x2a608481a48113 0x13c3aa810b0149 0xf0c0ce801b02a2 0x6140bc800505f2) (w 0x1e406184e502fe 0x1e400c80a8814b 0x13940c2803d0786 0x1b2a01ec0790186))) (q (q (w 0xf40ce80a50036 0x5fc0bc80190786 0x1e40b480c309ca 0x2dc027802e807b) (w 0x6436380c3007a 0x8ca01ec2f900f2 0x41434380050dd2 0xec1e18091092a)) (q (w 0x10242fe403b807a 0xf1c2238046807b 0xb4c22284b8809f 0xee01d8079009e) (w 0x155a027c07902d1 0x13d2048c5690e86 0x84c048874d041e 0x5419286910026)))) (w 0x7140e7822107de 0x24600d87a5017a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1753174),(2,133606166773975),(8,1982587),(9,1572993),(10,1425454),(11,1058472368484516015),(12,1581239),(13,15033811097),(14,1121499123901980838),(15,136901748506801),(16,1008923976020402319),(18,16241320023),(19,2709856361877761168782390861778742111221522577),(21,73148314112420116103094322),(23,66498004475307903805456530),(24,788213507405496454),(25,851243555451494426),(26,106665581437103),(27,136905372663886),(28,8117414171427132833938),(29,133605831139514),(30,136354475802744),(31,133606367748219),(32,12953510017),(33,12886179984),(34,16107970638),(35,1062978719843991756),(38,8265118743802991411374),(39,16712098007),(41,126456924618863),(42,33248670146713332513718286),(43,15033663632),(44,12953542810),(45,1085481320187043982),(52,1040445325121503367),(53,133049497796695),(55,102265050603547),(56,14026924169),(57,8265006132916888109192),(58,114358941237384),(60,16309264599),(62,16241320050),(63,102265051160634),(64,7969948304129068834952),(65,134700644655253),(66,15033811088),(67,579425459515887719370183008270),(68,15033958589),(69,9187573035580014395545),(70,98416760938639),(72,614091710215601406254083588206),(77,12886147169),(78,15033958552),(79,83568722632727),(81,35667554821614120783503385),(84,8265132242505634627724),(90,132506923376816),(92,15101173947),(93,133053792829550),(94,14765482162),(95,67707446781233102695817312),(98,10470162529),(99,129206509346991),(101,117658213859393),(102,123158255607960),(103,133049564938337),(104,66800678679089828448092308),(105,9150625515231444877462),(108,96218744406158),(110,10469466139),(114,102264782938136),(116,132506923434160),(117,131956429250672),(118,1835201),(120,12483526811),(124,58639839069351128851603599),(126,73148646090758643333464090),(127,963870381855424526),(128,70728875571255427971072017),(130,16309215343),(135,12886179992),(137,4501487489178541875259),(141,15101075613),(147,129204361502862),(148,9187564045975429062872),(150,105563586429025),(151,1121523865665069209),(154,8929278037766815039538),(156,16175038651),(159,136904701403248),(160,12304603032161595463008496446286600932385466485057705659293775),(161,9187523507529656582328),(162,16174817437),(166,1085497266461343889),(170,72846377854976078946623658),(172,132506923417775),(173,133603213631642),(174,549504033309335631),(178,8965959893568273334406),(179,134156727894237),(180,16712098012),(181,69520134529876093897367686),(182,133056813293750),(183,132506923581646),(184,7674638264415126954119),(195,96768768565387),(197,12886179930),(198,837755298772500508),(199,136352328024184),(200,9150449837458487885911),(201,1089941486756053102),(204,15705071739),(205,36876480731318336772235290),(210,15033958556),(211,1121528813870391501),(212,11879547032),(213,1080969473349263407),(218,106115489980561),(222,8560329705974331482318),(224,9187582054324006756442),(227,114361894051976),(228,1121523314298642585),(230,16376365243),(234,105561304514670),(235,14027415695),(236,8265019652512131661958),(237,113811735830663),(239,129205301272742),(241,128653330440220),(242,1581201),(243,10470162522),(244,131957100691567),(245,544983388030165042),(248,129204428070927),(249,70730646913560511880224782),(254,792719855811936392),(258,4908853213415302579519744004063258),(259,1089999766509469807),(260,1116998270905163831),(264,10470228065),(275,846779546028187787),(276,15906332826),(277,1040445325188653191),(278,8670811983992216232071),(279,702628616106106930),(280,1053965465556934752),(286,579418810166048820720061988999),(310,8265006138965208817798),(311,2028466291749516073564784185065478),(312,47832514355250),(331,1044962121035997319),(334,103366643802266),(335,1035945575865442438),(337,1099011914909532372),(352,1085496716839944380),(353,15033630864),(356,75264524642109967228846280),(360,9187564026181736177809),(366,8966176092743968465090),(368,1121531011081502914),(373,113260167282753),(375,113260167282705),(382,1117010365802012700),(390,4482892896340643333590559902236808),(391,1013426478418247825),(397,1008923428546789520),(403,873801142584434822),(406,131957100494959),(412,1121529914053107933),(424,571996606812477373198469840918),(428,4243215057748501389391),(434,133056343752823),(436,96768432914478),(440,123158188736570),(441,1085497268139327633),(442,8929309628392195866825),(443,977399330331181209),(447,1035927981665935530),(448,963870386218524806),(458,105565599309882),(460,1089977225246589085),(486,1035945572509343772),(494,126457662529583),(495,15705358563),(496,70376462573671),(499,16242229475),(500,16242262243),(502,4280162589091381600311),(503,15772385467),(507,75264635291046463315312792),(511,4722911482202070384665),(514,102816082436238),(520,133051108442209),(527,3837386685927263756335),(531,16242262139),(534,123153557487675),(540,10470228112),(569,12953551019),(571,121509458231453),(572,12953542801),(573,8302025739450220822681),(585,576527829895405623),(587,549489738181656605),(592,123157516656694),(602,876498424405501562999670620242),(609,74958123705056919114154009),(616,58639802162356030840946826),(618,1053965470590263392),(622,62569069289981063516536975),(631,131956832059503),(641,14351864145614343323654),(642,1035951073422860384),(643,14942159955973048975366),(648,7158129430352400441490),(662,1121515617918664857),(664,599221011954885490436028760090),(682,435807790605486469834040868919),(719,128658297176175),(725,16174940336),(726,16175038621),(729,102815746990234),(732,126456320450662),(771,6789108968389319221384),(788,105565599522913),(792,12886179937),(793,123159128309838),(800,126456722931809),(809,6789090952341408055430),(814,864771402066083937),(825,15772385482),(830,954878033860771985),(833,38690090871222505516490808),(834,16376103089),(835,15704998011),(836,136354878636151),(837,1117025214511497391),(838,13087752347),(839,136353804632183),(842,8486466157489234174016),(844,1080980472493310064),(846,1062978716488294539),(859,576523981604741207),(860,123709890822338),(861,1802433),(862,106114617294987),(864,1581231),(866,1040432131183337622),(871,136905506881720),(879,1094504467595583658),(881,136905507012824),(884,136355549806721),(886,1085496717980844236),(887,11745411214),(889,1974465),(891,1581240),(895,1040432130981970062),(898,15503745190),(908,128655746220129),(909,128657894408298),(912,1089974476467519658),(916,517946946456313882),(923,120956816408721),(924,128653330300993),(925,1085463728604979342),(931,15033958490),(932,12550643851),(936,12685009038),(938,12483518599),(939,1117027414004564156),(941,15772385437),(944,1121520016837673154),(945,4243165518152532975645),(947,302093037177474007727421743159),(952,1116998823077920920),(954,1094477526070509718),(957,4353949547791953354777),(960,1094498968359362743),(966,1999068),(967,12953297041),(970,50583642390587),(971,4501487489728901693519),(972,1013429226861772953),(973,481935743771074589),(974,8523269556600267137170),(975,990895282651816076),(978,1802417),(979,15033663640),(981,15772434607),(982,12953296942),(983,103366643761299),(994,1679517),(998,1053965471932342368),(1003,132506990542993),(1012,1040455772629491847),(1016,50583642456123),(1019,8523413684433464967302),(1020,58034896359533268515733601),(1022,4243233079294843084879),(1026,4501419935183594283037),(1027,8264983604474263158880),(1037,576527830633791575),(1038,133605831123122),(1040,2028466291749516060052333485285386),(1041,12953444509),(1048,576527830231138359),(1052,15839494301),(1053,414381199000559645),(1056,6604483882421530288210),(1059,113259361722383),(1062,576523981604872279),(1063,15033958544),(1066,16174817467),(1069,4058747614811778531342),(1070,12953542832),(1072,873801694353686703),(1074,136355684122812),(1083,132506990543037),(1084,15772434619),(1086,132506990485680),(1091,133053457809578),(1092,102816082509966),(1094,968374537145409671),(1095,136905507045564),(1103,15906234534),(1105,1121528814205984944),(1113,75264155684704996470218931),(1114,1099008064873840797),(1115,136355549880529),(1122,70126220825183748526301198),(1123,136905506914492),(1134,1121530463808970936),(1137,66800235601394356569202717),(1149,8670843516337842946223),(1151,1090000867968204970),(1153,1094478076094898346),(1166,103366643802259),(1171,3984978655114472939567),(1179,16712081601),(1182,517946396499173398),(1185,4058747597217511890961),(1193,8302012226449093894172),(1195,463918595744325646),(1196,130307631538351),(1198,837770698042949747),(1202,833236304170287152),(1204,133606435250351),(1205,932341891634380939),(1209,1085497267669303441),(1212,1094498968627724434)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2083891 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x73c272817f06fd 0x24405e825102be 0xf0c002803b009e 0x732002c10500f2) (w 0x2f40028079090a 0xf8c00b403b80f2 0x1e3c4118084802f 0x21603c86ba809f)) (q (w 0xd8405885110151 0x227c24183770802 0x138c2278179030a 0x21413c808909ca) (w 0x141ef83c30036 0x24603c87a500f2 0x5a052c68703a9 0xf0c00d80910f4a))) (q (q (w 0xf0c04e800500f2 0xf0c04e4017810a 0x1b1424284de8123 0xf0c00d807912b2) (w 0x3240e340c3816e 0x75c007806d0126 0x22340bd87510d3a 0x120c07884e503f6)) (q (w 0x19cc3ad8447090a 0x2dc06183df0f1a 0x21400b80910036 0x1e41e183c70076) (w 0x181a002c00504f2 0xe408340178162 0xee00280108073 0x1512036c4dd0341)))) (q (q (q (w 0x4b42c285f10256 0x18401481fc80f3 0x2461e284ee810b 0x1bb41f383390d15) (w 0xedc1ee859f002a 0x106a048c091078a 0xa7c0c282b7111e 0x6c40e3817100f6)) (q (w 0xf0c00086b70bf6 0x1ae41878799005a 0x4c087818b0bd2 0xecc1dd81170d82) (w 0x24e1e28091076e 0xadc27084bf0835 0x20403d829f030a 0xb41e18171038e))) (q (q (w 0xecc1dd86b9061e 0xeec2be89530362 0x1b04087407b876e 0xf141dd809300f6) (w 0x1ec360804280f7 0x255c29f407b8776 0x255c2c440818a8e 0x211c04082ef022a)) (q (w 0xbfc08a858c8103 0x153c206841e8127 0x24c29c85470a96 0x2040218019008a) (w 0x1bdc10d83c30002 0x10e41e28043002a 0x14e203dc07b0776 0x22da040c5cb0202))))) (q (q (q (q (w 0x180a049c2ad05c2 0x1b043fb40b78786 0x2dc42680130082 0x9cc308860d08a2) (w 0x105c34c8287000e 0x1e941db83b30252 0x5ec0bf888f07d2 0x10743fe80368187)) (q (w 0x184430680b70c16 0x11201bc40b04fa 0x1ae420c80110f2e 0x1e941d480c3006e) (w 0xc840bd817f111e 0x38411f85de816f 0x2dc2c583a301b6 0x441dd81730642))) (q (q (w 0xea40bd817f111e 0x250c00a40b78f4a 0x6ec0d785c30a86 0x13d40d180130082) (w 0x5fc44780250022 0x30c31b809102f6 0x178a05bc7a5016e 0x4c02080e1110e)) (q (w 0x5cc15e84f5074a 0x18f401280110752 0x1143d283bb0b1e 0x223c32b87a50122) (w 0x106405b817b02fe 0x223c06180370d72 0xde3d2817b02fe 0xde01b83c30001)))) (q (q (q (w 0x9d435c841711fd 0x223c0b98037086a 0xde3d2817b02fe 0xae415e84350cad) (w 0x188205bc3a50083 0x5fc44780c3878a 0x5cc07080b702f6 0x163c31e80110752)) (q (w 0x5fc44787a50776 0x940ea40b782f6 0x38600c88868193 0x24405b85e30192) (w 0x5fc447801102e6 0x38205bc7a502f6 0x5fc44781d502e6 0x20142f140c982f6))) (q (q (w 0x188422a80410192 0x2dc09483c50cb6 0xea40b9863d0b1e 0x943d280110776) (w 0x1060bd817f111e 0x1d8c2e180a30ac9 0x160c1f685768147 0x86c26284910146)) (q (w 0x1e941dd83a90406 0x5fc4478025006e 0xdc265801902f6 0x259426540a38082) (w 0x238c12380370346 0x15da05bc7a50026 0xeec05b85830ece 0x131424887a50022)))))) (q (q (q (q (q (w 0x5fc4478025006e 0xeec0d440b782f6 0xdc05b812f0f4a 0x17ba051c0410146) (w 0x4bc2b280b7823a 0x125a064c0370032 0x441d480c90642 0x5ec0bf888f0f4a)) (q (w 0x8ec19088408193 0x5cc06485790b06 0x131424880110776 0x223c01287a5006e) (w 0x15e201bc17b02fe 0xea424b40c9910e 0x223c06483210022 0x5cc3d283bb02fe))) (q (q (w 0x1762064c03702f6 0x28c01b80c9110e 0x5fc44781730082 0xde1e1800102f6) (w 0x1063c686bb0381 0x9ba051c3bb0315 0x32641d87950542 0x1d61e9805100e9)) (q (w 0xaec15088210221 0x1ae43f880e7057e 0x15f42bf8579031a 0xea41e285870ae6) (w 0x3861e180010776 0x174405580c90d71 0x17a42f985950bd6 0x38403781170222)))) (q (q (q (w 0xf0c1e2800100ea 0x1be05183bb0752 0xf6415184d9008d 0x102c256804787e6) (w 0x24401385f50d2a 0xecc1dd83c505ba 0x17b41e883d3076e 0x1d62f486b90786)) (q (w 0x17dc03a80110a61 0x17b42f580df0f36 0xea41e183c50af6 0x163203ac0a30776) (w 0x15fc35c845506ea 0xf141e983bb0afa 0x28c22d858a8147 0x9427a81170afe))) (q (q (w 0x28e1dd83c50022 0xf3417e81c90aed 0x1ae422d84f50962 0x15f42bf858b03c6) (w 0x4c1dd83c3078a 0x102c14580468193 0x24401383cd0b12 0x15fc06486b905ba)) (q (w 0xf1405181170afa 0xedc1d983bb0786 0x1d400983d107a6 0xf0c03a80cb00de) (w 0x8ea013c06f0776 0x10a023c23f011a 0x15e2013c3bb004e 0x1ae2037c0df01ce))))) (q (q (q (q (w 0x15f435c40758bd2 0xb403a81170776 0x9e01383bb0086 0x1be06e806f0bb1) (w 0x44202cc0db00b2 0x1b7c0f38081015a 0x211c0bf84e10eae 0x1ec10d826708e6)) (q (w 0x1bdc12b8015008a 0x16436081e50de6 0x6400083bb078a 0x1dc2013c3c3004e) (w 0x6412b8267006e 0x9c087802707a2 0xc8408940278776 0x45c2c1858f0b16))) (q (q (w 0x66c2ef40598022 0x3f402c85d90bc6 0x1394223844b008a 0x440378027078a) (w 0x202cc3c30002 0x1ae00983c300d6 0x1d62cf83e702dd 0x1ce203dc3c505d5)) (q (w 0x5240ef408182b2 0x23439485ca811b 0x20419684ef0cb6 0x118c22d8455002a) (w 0x90c03783c500f6 0x178203dc06b00b2 0x115400a85df02b2 0x1ec2ea846308b6)))) (q (q (q (w 0x17ba035c3c500d6 0x4402c806b040a 0x1bc1e18001078a 0x19cc15c805480b3) (w 0x1ae000817b03e2 0x1b7c15c885b0b71 0x5ec0c181f10ce6 0xe9c0c5407b82ea)) (q (w 0x1ac03d86730572 0x1bc1e18001004e 0x52035c04500b2 0x1ac23184ef12d2) (w 0x1ae0228059078a 0x405284a3031d 0x9c1e18169065a 0x1ae1e2806b00b2))) (q (q (w 0x1be028805d06d1 0x11ea03dc1170bd1 0x1ec2be4081861e 0x64203dc0430102) (w 0x1ec2228687065a 0x43c1e18001078a 0x138c24c88c709ca 0x16602c802700d6)) (q (w 0x1ae0bc817f00dd 0x10a03dc44b00b1 0x1ec272817b12e6 0x1aea021c02700b2) (w 0x10e0218059804e 0x39c2e18019016d 0x1aec3ad80fc80f7 0x9c1e2807b023a))))))) (q (q (q (q (q (q (w 0x23602183c30002 0x5439b87550061 0x484028805d0a66 0x156c2b280e70222) (w 0x2342b085570032 0xc60218027078a 0xcd419983590969 0x141c29085270762)) (q (w 0x1fc415d82bf0a06 0x39c1908113074e 0x15942a9855d0ade 0x2ac05080a70ac2) (w 0x3dc1e283cb0062 0x401280110086 0x640ea40318786 0x23612c877080a3))) (q (q (w 0x1ac41c40918032 0x1e3424a80910bd6 0x28403d811d0222 0xc41e18001078a) (w 0x152018c0270086 0x139408982bd00d6 0x39c3ad825b0ad6 0xf1401885610aca)) (q (w 0x9c02183c30002 0x964463809080d7 0xc4072407b804e 0x1d6c196403180d6) (w 0x9c1e280310b5a 0xffc32c40318086 0x130c2b2406b8ad6 0x227c00a806b124e)))) (q (q (q (w 0x139421d81ed027a 0x96c2488209008a 0x1e340b485ad0eb6 0xc404f84b1004e) (w 0x1ec00983c30002 0x24f42b7406b8086 0x246258877a80f7 0x1ec048811d0bf5)) (q (w 0x404f806b0412 0x10c04680310786 0x87203dc03103ba 0x264017408d83ba) (w 0x46c2228287001a 0x139403d849b0086 0x12c405d402f804e 0xcb4164859e8123))) (q (q (w 0xf1401783e90122 0x1ac01883c30002 0xbe021807b0236 0x106420b84ef0121) (w 0xbc13e82810286 0xf0c00083c5011a 0x10c08d806b0062 0x4742b6402f80f6)) (q (w 0x26602284550bf2 0x69c09f87610251 0x24404c846500ea 0x41e2802f09b6) (w 0x46c03580310786 0x1d2017c04300f6 0xbc046809911ba 0x1ac021807b0236))))) (q (q (q (q (w 0x46c05d83c50062 0x401884b100d6 0x1742017c0430786 0x46c0178559023a) (w 0x46c021402f8086 0x25c0c2810c8063 0x23140f9406b893a 0x211c0d582f5055a)) (q (w 0x20400a83d7054a 0x1a342888799050e 0x11419681090f3e 0x1d6c0bf818502f2) (w 0xf0c1e285ad0f8a 0x13940188043005e 0x1ac01384e30932 0xbc01384e509c6))) (q (q (w 0xc6021825b0086 0x24c03781bd010d 0xfa419681090d1a 0xdc0c28179008a) (w 0x231c16b85ad0eb6 0xf0c1e284e509c6 0xe3c1eb82f50082 0x10c01780270062)) (q (w 0x1e32017c04304b6 0x206a018c283093a 0x4c30186130332 0xaf402a83a6806f) (w 0x3fc020c05d09a6 0x1722021c00100ba 0x4021865903d6 0x7140e7802a8087)))) (q (q (q (w 0xae013802f017a 0xac0b688c7006d 0x67413e80470236 0x4e419683c310c2) (w 0x5e40bf83ef078a 0x9c017825109ca 0x17bc02085f680ab 0x231c00a80590086)) (q (w 0x1141e1800102da 0xfbc1e28139065a 0x8a406d80bd038a 0xbc013825109ca) (w 0x4d431b404180aa 0xc43b088b30282 0x73c01583e904fa 0x13940bf81790082))) (q (q (w 0x1244022832d038a 0xfbc05e80b904a2 0x9c017878d0272 0x940004027878a) (w 0x11bc0aa8432804b 0x1d841fb402b88da 0xc624a808b0d9e 0x8f2020c0190139)) (q (w 0x10e0018281055a 0x4202ac019109d 0xf1402a403f807e 0x7a401f805080ab) (w 0x1461e28040807f 0x108202cc3c50036 0x1a2401f40438086 0x8b439d8043052e)))))) (q (q (q (q (q (w 0x1540318059028e 0xe441c4804c807f 0x15401480d7071e 0x2cc003800309a2) (w 0xa6028803f0432 0xfe02081db0035 0x56a020c42d0bb5 0x73c3c08979011e)) (q (w 0xc033816a8087 0x12c400280008007 0x1f2026c4ab00fa 0x1532028c4ab000a) (w 0x163a02ac11508f2 0xbc00c80550732 0x192400d8410805f 0x4c0c9402f805e))) (q (q (w 0xbc09985fa80ab 0x16d4231805480b3 0x1642b7402f805e 0x4401780c280ab) (w 0x15602a8649005f 0xbe02a802f0035 0x15600880cf0325 0xba02cc0b50581)) (q (w 0x154324405d8366 0x208c2c74055804e 0xbc09281190bf6 0x1944221802a80c7) (w 0x115422f81630cb6 0xae0178621040e 0xf14017c0630c91 0xae02e80550056)))) (q (q (q (w 0x196c22a8045005d 0x3a2015c0550056 0x52c116402f80b2 0x15606c86fe808b) (w 0x171202cc0050055 0x7c3b8405d804e 0x7e126801904ce 0x18e2a781230c95)) (q (w 0x18c34182710b89 0x1ba427081c50922 0x86c0bf823b0d1e 0x215423c84730406) (w 0x934000826504ce 0x7e00f8019004e 0x9c16181bb0025 0x18e01381890036))) (q (q (w 0x9c00982590f4d 0x62400d806304ce 0x52031c0270026 0x99c0098063035e) (w 0x4e00982570026 0x13d200ac1cb045d 0x9c0d240638026 0xc400d821c80d7)) (q (w 0x13840bf844f10c2 0x7c13c8251039a 0x842002c027000a 0x6a018c3cb009e) (w 0x4c41840218042 0x1be23a849c809f 0xaa03ac47507d1 0x1254015407b890a))))) (q (q (q (q (w 0x2060e8802a80fb 0xaa043c47507cd 0x4c249408b8eea 0x23e40e802a811b) (w 0xaa009c01307c1 0x223c01540919206 0x26623a88648127 0xd9204fc4750e41)) (q (w 0x1b8c01540a188ea 0x2960b3802a8147 0xaa008c4750021 0x11d421340a782ca) (w 0x9623a80248157 0xaa059c1690055 0x1401540438086 0xae0088062800b))) (q (q (w 0x2d63cf80f50211 0x6a05bc11900b9 0x12842dd8259036a 0x2dc2bb40b9804e) (w 0x47c02e40b78172 0x17205bc0b70aae 0x17605b85390246 0x2de142834301a1)) (q (w 0x213a05cc31706e5 0xc443eb40bb837e 0x1bc14388b500f2 0x262037c6f30896) (w 0x5341e4409984a2 0x213c2258027037e 0x22205ec0270de6 0xe2044c02704ae)))) (q (q (q (w 0xc6c0d2804b0f3e 0xe62738345078e 0x1bc01c83bd0349 0x2ec04c85ab10fa) (w 0x76201cc44b00b2 0x1e003800b001a 0x22401386f30072 0x24dc0354039817a)) (q (w 0x24a037c03904b6 0x534451859f0056 0x1bc03c81bf005e 0x112c0268039126e) (w 0x4fc02980628057 0x24c0088465001a 0x106405c40538896 0x14c427844b05a2))) (q (q (w 0x1bc49b804d0056 0x25aa015c0270072 0x57c1bf403982c2 0x6c010873a809b) (w 0x1be20b80a280a7 0x1ca203cc45100c5 0x8c4321408981ce 0x176c12180888127)) (q (w 0x1e603c86468113 0xae00c802b0b89 0x201ac6090069 0x114400c85c5011a) (w 0x1354322802b0c8e 0x1e4322408d806a 0x642e2805109aa 0xae046802b006a)))))))) (q (q (q (q (q (q (w 0x9fc0478081001d 0x14602c83c8806b 0x152a02cc0270035 0x7a403140798246) (w 0x23e09285f8811b 0x1eb204cc0a100c5 0x3140a2807908ae 0x1fe203cc3cb109e)) (q (w 0x12432e406180c2 0x18c404d807702e2 0x1861e5884f00c2 0x8fa04dc49f00c5) (w 0x2572050c17302f6 0xf1c0288149003a 0xf0c00d82190786 0x28e0af85b2803b))) (q (q (w 0x222205cc04f0b89 0x1e9a05dc24f01f2 0x99a05ec09d019a 0x22631a885d0112) (w 0x39c1e3803300a1 0x191a019c3c30c6a 0x18643e68455005e 0x14401d8033009e)) (q (w 0x2e2017c3c3078e 0x6c30488fb0f9a 0x176c1278051017a 0x77404481a5005e) (w 0xf0c1e380510076 0x2f405f801a805f 0x171403183c70786 0xbe1e1803b005e)))) (q (q (q (w 0x190c2e2801d0c95 0x2f425384ab093e 0x761e383c300a2 0x213a019c02d08ed) (w 0xbc027c1b1035e 0xf0c05e801b003a 0xf0c48e801a803b 0x19740d88084805f)) (q (w 0x22600d81a5109e 0x22400c8473013d 0xf0c00e83c700a2 0x11e402b402f805e) (w 0x6c0178227034a 0x13c133402f8786 0x27c0d8884e813f 0x23a05cc3c30036))) (q (q (w 0x12c0d240bf82ba 0xf0c00d809f109e 0x2c4019830c8187 0x2d442780950172) (w 0x224006802f0186 0x7400d809f034a 0x25c143400d8786 0x40c05482d5005a)) (q (w 0x17c0c3806100e6 0x3400580090092 0x27c0d2884f0172 0x261e1801b003a) (w 0x6c427805f0ea1 0x1af2005c0090786 0x2c12a805700be 0x2e00483c30036))))) (q (q (q (q (w 0x217412a801500fd 0x13c00c805d0486 0x6c400d400d8036 0x74004800d109e) (w 0xf0c1e380510076 0x1c443b80be802b 0xf43a88183093e 0x25400b80d50706)) (q (w 0x2c00d80890162 0x2400681a50c66 0xf1c028803b003a 0x56438d400b8786) (w 0x18cc22a845b011e 0xec004800d0136 0xf0c00e801b00a2 0x5d42aa4017878e))) (q (q (w 0x17412784ab072a 0x80c00b803d0432 0x340d280150016 0xf1c028801b0012) (w 0x2600e803b0786 0x741e180310139 0x19409340098012 0x5631480408017)) (q (w 0x24200bc009003d 0x944270800502f2 0x241e44005814a 0x2cc03e80048033) (w 0x7601380bc800b 0x44004802500c5 0x1940a480548023 0x1941368888803f)))) (q (q (q (w 0x7400d80450032 0xd42012c84f034a 0x2b40e5848107b2 0x7c3a3805d0642) (w 0x6c01283710032 0x4427984f1003a 0x9642780090002 0x6e402983270175)) (q (w 0x7400d800901d6 0xdc40e58350805b 0x17419080ad005a 0x18cc00f87e90e8e) (w 0x1c6c03a845b08a2 0x13cc00e801b004a 0x69400480010022 0x62008c007109e))) (q (q (w 0x6c42780198016 0x1eac00d401f803a 0x960088087003a 0x2ac00480110131) (w 0x6cc0264025804a 0x440098640805b 0x2c00d40138e32 0x117c319800b803a)) (q (w 0x4401280790c82 0x2c28240138026 0x4c42780250126 0x15a005c0270022) (w 0x9c00580191046 0xac006809e8023 0x44055800b003a 0x2e00e8059004e)))))) (q (q (q (q (q (w 0x3c04080af01a5 0x2c0ed86ef00ce 0x7400d81490e0a 0x11dc296806e801b) (w 0x2c00e80b30f8a 0xf7c01a867c8023 0x49c01c801380ee 0xfc00681b10096)) (q (w 0x2c03580510036 0x244278021000e 0x2dc33e400d803a 0x40c08680770702) (w 0x25410f804b0ea2 0x8ac0ce819f0f3a 0x1ac028801b0362 0x213c01080070016))) (q (q (w 0x36006801d0012 0x3402d801f0119 0x144000803d0946 0x8400a800b00d6) (w 0x600e8009109e 0x4003801100d5 0xe400981528003 0x67c042804b024e)) (q (w 0x1c01080010362 0x6c004806b109e 0x3b40058051003a 0x2bc03380a68003) (w 0x524014808b0dde 0x1e005801d0012 0x101434280830ca5 0x11c0ce829d0182)))) (q (q (q (w 0x57c12880690f5e 0x1440038009043e 0x7400d800b0002 0x1a448e865c800f) (w 0x1443a4815f049e 0x7400d80010016 0x2c0024007800e 0x1e0008007000b)) (q (w 0x10c04880c707bd 0x360af800b0012 0x2840bd891d01dd 0x57c006800306fe) (w 0x7400d800b00a2 0x1382001c0070002 0x93c11d800b00f6 0x6c000815f0006))) (q (q (w 0x3ec0684011803a 0x93c00e87c509ca 0xdc007806d0046 0x87c008887903d2) (w 0x93c48e802d053a 0x341bf817f0e92 0xc004815f00a2 0x7400d8001000e)) (q (w 0xe00080050016 0x28c403815f00d1 0xc000801d0036 0xe0d2800b00a2) (w 0x57c006804f06fd 0x6c000800b00a2 0x400b8003003a 0x4e))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h16 h31 h79 h84 h86 h95 h109 h119 h123 h125 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2083891 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1393 u95 95) u123 123),Z2636,Z4081⟩,⟨(R u65 Z434 65),(R u98 Z1735 98),(R Z2938 u185 185),(R u65 Z434 65)⟩,⟨Z716,Z2040,(R u63 Z3274 63),Z716⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2258,Z3950,(R u86 (R u82 Z1119 82) 86)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1444 u84 84) u90 90),(R (R Z2699 u84 84) u114 114),Z4111⟩,⟨(R u15 Z519 15),Z1799,(R u63 Z3023 63),(R u15 Z519 15)⟩,⟨(R u16 (R u15 Z785 15) 16),Z2076,Z3742,(R u16 (R u15 Z785 15) 16)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2297 u47 47) u173 173),Z4020,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1499 u95 95) u125 125),Z2782,Z4133⟩,⟨(R Z564 u79 79),Z1872,Z3113,(R Z564 u79 79)⟩,⟨Z926,(R u98 Z2160 98),Z3907,Z926⟩,⟨Z1228,(R Z2377 u109 109),Z4039,Z1228⟩⟩,⟨⟨Z332,Z1643,(R u63 Z2824 63),Z332⟩,⟨Z628,Z1959,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z628⟩,⟨(R u86 Z1052 86),(R Z2220 u123 123),Z3928,(R u86 Z1052 86)⟩,⟨Z1344,Z2513,Z4061,Z1344⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1400,(R (R Z2646 u119 119) u123 123),Z4086⟩,⟨(R u65 Z446 65),Z1746,(R (R Z2959 u123 123) u125 125),(R u65 Z446 65)⟩,⟨(R Z721 u80 80),Z2045,Z3327,(R Z721 u80 80)⟩,⟨Z1129,Z2265,Z3955,Z1129⟩⟩,⟨⟨Z172,Z1453,(R Z2724 u181 181),Z4116⟩,⟨(R u15 Z529 15),(R u98 Z1828 98),(R u63 Z3030 63),(R u15 Z529 15)⟩,⟨(R u16 Z790 16),Z2093,Z3774,(R u16 Z790 16)⟩,⟨Z1191,Z2329,(R Z4024 u109 109),Z1191⟩⟩,⟨⟨Z275,(R u86 Z1528 86),(R u126 Z2793 126),Z4138⟩,⟨Z605,(R Z1900 u109 109),(R (R Z3120 u123 123) u128 128),Z605⟩,⟨Z961,Z2170,Z3913,Z961⟩,⟨Z1247,(R u111 (R (R Z2430 u79 79) u109 109) 111),Z4045,Z1247⟩⟩,⟨⟨Z345,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2904,Z345⟩,⟨Z638,(R (R Z1984 u47 47) u167 167),(R u63 Z3232 63),Z638⟩,⟨(R u86 Z1059 86),Z2231,Z3934,(R u86 Z1059 86)⟩,⟨(R (R Z1363 u31 31) u155 155),(R (R Z2539 u81 81) u114 114),Z4066,(R (R Z1363 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1404,Z2664,Z4098⟩,⟨(R u65 Z452 65),Z1779,Z2965,(R u65 Z452 65)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z2053,Z3524,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1153 u31 31) u151 151),Z2269,Z3959,(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1471 u31 31) u157 157),(R (R Z2747 u119 119) u125 125),Z4121⟩,⟨Z542,(R u98 Z1839 98),(R u63 Z3037 63),Z542⟩,⟨(R u16 Z794 16),Z2117,Z3868,(R u16 Z794 16)⟩,⟨(R u86 Z1211 86),(R Z2355 u62 62),Z4029,(R u86 Z1211 86)⟩⟩,⟨⟨Z300,(R u126 (R u86 Z1535 86) 126),(R u63 Z2808 63),Z4155⟩,⟨(R Z612 u80 80),(R u98 Z1936 98),(R u63 Z3137 63),(R Z612 u80 80)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z2195 u47 47) u171 171),Z3918,(R (R Z966 u81 81) u84 84)⟩,⟨Z1277,(R u111 Z2462 111),Z4050,Z1277⟩⟩,⟨⟨Z386,(R u34 (R u1 Z1669 1) 34),(R (R Z2910 u119 119) u128 128),Z386⟩,⟨(R (R Z667 u79 79) u109 109),(R u111 Z1999 111),(R u63 Z3238 63),(R (R Z667 u79 79) u109 109)⟩,⟨Z1069,Z2242,Z3938,Z1069⟩,⟨Z1369,Z2594,Z4070,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1430,Z2690,Z4105⟩,⟨(R (R Z509 u66 66) u90 90),Z1792,(R u126 Z2997 126),(R (R Z509 u66 66) u90 90)⟩,⟨(R u16 (R u15 Z781 15) 16),Z2057,Z3639,(R u16 (R u15 Z781 15) 16)⟩,⟨Z1167,Z2282,Z3999,Z1167⟩⟩,⟨⟨(R u65 Z225 65),Z1481,(R (R Z2752 u119 119) u125 125),(R Z4128 u109 109)⟩,⟨Z554,Z1852,(R Z3094 u188 188),Z554⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2148 98),Z3901,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1218,Z2370,Z4034,Z1218⟩⟩,⟨⟨(R u15 Z318 15),(R u126 Z1542 126),(R u63 Z2817 63),Z4160⟩,⟨(R Z617 u80 80),(R u98 Z1948 98),(R u126 Z3220 126),(R Z617 u80 80)⟩,⟨Z1037,(R u111 Z2201 111),Z3924,Z1037⟩,⟨(R (R Z1286 u81 81) u90 90),Z2488,(R Z4055 u109 109),(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R Z404 u80 80),(R u98 (R u65 Z1695 65) 98),Z2926,(R Z404 u80 80)⟩,⟨Z702,Z2016,(R u63 Z3270 63),Z702⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2254,Z3945,(R u86 (R u82 Z1109 82) 86)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2620 u179 179),Z4075,(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1394,(R (R Z2641 u119 119) u123 123),Z4082⟩,⟨(R u65 Z437 65),(R u98 Z1736 98),Z2946,(R u65 Z437 65)⟩,⟨(R Z718 u80 80),Z2041,Z3317,(R Z718 u80 80)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2259,(R Z3951 u109 109),(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1446 u84 84) u90 90),Z2700,Z4112⟩,⟨Z522,(R u34 Z1801 34),(R u63 Z3024 63),Z522⟩,⟨(R u16 (R u15 Z786 15) 16),Z2077,Z3756,(R u16 (R u15 Z786 15) 16)⟩,⟨Z1182,(R (R Z2299 u47 47) u173 173),Z4021,Z1182⟩⟩,⟨⟨(R u65 Z237 65),Z1500,(R u86 Z2783 86),Z4135⟩,⟨Z565,Z1881,Z3117,Z565⟩,⟨Z934,(R u98 Z2161 98),(R Z3908 u109 109),Z934⟩,⟨(R Z1233 u84 84),(R u127 (R u111 Z2414 111) 127),(R Z4040 u109 109),(R Z1233 u84 84)⟩⟩,⟨⟨Z333,(R (R Z1654 u95 95) u128 128),(R u63 Z2826 63),Z333⟩,⟨(R u15 Z631 15),(R (R Z1979 u47 47) u167 167),(R (R u126 (R Z3226 u125 125) 126) u128 128),(R u15 Z631 15)⟩,⟨(R u86 Z1053 86),Z2223,Z3929,(R u86 Z1053 86)⟩,⟨Z1355,Z2525,Z4062,Z1355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1401,Z2647,Z4092⟩,⟨(R u65 Z447 65),Z1763,(R (R Z2960 u123 123) u125 125),(R u65 Z447 65)⟩,⟨Z722,Z2047,Z3328,Z722⟩,⟨Z1135,Z2266,Z3956,Z1135⟩⟩,⟨⟨Z174,Z1464,Z2732,Z4118⟩,⟨(R u15 Z530 15),(R u98 Z1836 98),(R u63 Z3031 63),(R u15 Z530 15)⟩,⟨(R u16 Z791 16),Z2106,Z3817,(R u16 Z791 16)⟩,⟨Z1192,Z2330,Z4025,Z1192⟩⟩,⟨⟨(R u86 Z287 86),Z1529,(R u126 (R u86 Z2794 86) 126),Z4139⟩,⟨Z606,(R Z1903 u109 109),(R (R Z3122 u123 123) u128 128),Z606⟩,⟨Z962,Z2185,Z3914,Z962⟩,⟨Z1248,Z2435,Z4046,Z1248⟩⟩,⟨⟨(R Z347 u79 79),(R u34 (R u1 Z1663 1) 34),(R (R Z2906 u119 119) u128 128),(R Z347 u79 79)⟩,⟨Z650,(R u111 Z1986 111),(R u63 Z3233 63),Z650⟩,⟨Z1063,Z2233,Z3935,Z1063⟩,⟨(R (R Z1364 u31 31) u155 155),(R u34 (R u18 Z2551 18) 34),Z4067,(R (R Z1364 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1413,Z2678,Z4100⟩,⟨Z455,Z1780,(R Z2990 u62 62),Z455⟩,⟨(R u16 (R u15 Z778 15) 16),Z2054,Z3613,(R u16 (R u15 Z778 15) 16)⟩,⟨(R (R Z1154 u31 31) u151 151),Z2271,Z3981,(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1473 u31 31) u157 157),(R (R Z2748 u119 119) u125 125),Z4122⟩,⟨Z546,(R u98 Z1840 98),Z3071,Z546⟩,⟨(R u16 Z796 16),(R u34 Z2128 34),Z3895,(R u16 Z796 16)⟩,⟨(R u86 Z1212 86),(R u126 Z2367 126),Z4030,(R u86 Z1212 86)⟩⟩,⟨⟨(R u15 Z308 15),(R u126 Z1536 126),(R u63 Z2811 63),Z4156⟩,⟨(R Z613 u80 80),(R u98 Z1937 98),(R u63 Z3138 63),(R Z613 u80 80)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z2196 u47 47) u171 171),Z3920,(R (R Z967 u81 81) u84 84)⟩,⟨Z1280,(R u111 Z2463 111),Z4052,Z1280⟩⟩,⟨⟨(R Z400 u80 80),(R u98 (R u65 Z1689 65) 98),(R Z2911 u128 128),(R Z400 u80 80)⟩,⟨(R (R Z668 u79 79) u109 109),(R Z2007 u119 119),(R u63 Z3241 63),(R (R Z668 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2250,Z3941,(R u86 (R u82 Z1103 82) 86)⟩,⟨Z1370,(R Z2615 u179 179),Z4071,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1439,(R (R Z2695 u84 84) u114 114),Z4108⟩,⟨(R (R Z510 u66 66) u90 90),Z1794,(R u126 Z3003 126),(R (R Z510 u66 66) u90 90)⟩,⟨(R u16 (R u15 Z782 15) 16),Z2059,Z3644,(R u16 (R u15 Z782 15) 16)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2284,Z4017,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1495 u95 95) u125 125),Z2753,(R Z4129 u109 109)⟩,⟨Z558,Z1854,(R Z3096 u188 188),Z558⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u98 Z2151 98),Z3902,(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨(R u86 Z1222 86),(R u126 Z2371 126),Z4035,(R u86 Z1222 86)⟩⟩,⟨⟨Z319,(R u126 (R u86 Z1546 86) 126),(R u63 Z2820 63),Z4162⟩,⟨Z618,(R u98 Z1950 98),(R u126 Z3221 126),Z618⟩,⟨Z1038,(R u111 Z2203 111),Z3925,Z1038⟩,⟨(R u18 Z1303 18),Z2499,Z4056,(R u18 Z1303 18)⟩⟩,⟨⟨(R Z405 u80 80),(R u34 (R Z1729 u2 2) 34),(R Z2933 u185 185),(R Z405 u80 80)⟩,⟨Z704,Z2019,(R u63 Z3271 63),Z704⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2255,Z3946,(R u86 (R u82 Z1113 82) 86)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2623,Z4076,(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1397,(R (R Z2642 u119 119) u123 123),(R Z4084 u109 109)⟩,⟨(R u65 Z440 65),(R u98 Z1739 98),Z2947,(R u65 Z440 65)⟩,⟨(R Z719 u80 80),Z2043,Z3318,(R Z719 u80 80)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2261,Z3952,(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨(R u65 Z129 65),Z1447,(R Z2721 u181 181),(R Z4114 u109 109)⟩,⟨(R u15 Z524 15),(R u98 Z1826 98),(R u63 Z3025 63),(R u15 Z524 15)⟩,⟨(R u16 (R u15 Z787 15) 16),Z2083,Z3765,(R u16 (R u15 Z787 15) 16)⟩,⟨Z1187,(R (R Z2300 u47 47) u173 173),Z4022,Z1187⟩⟩,⟨⟨(R u65 Z238 65),Z1501,(R u126 Z2787 126),Z4136⟩,⟨Z594,Z1882,(R (R Z3118 u123 123) u128 128),Z594⟩,⟨Z935,(R u98 Z2163 98),Z3909,Z935⟩,⟨Z1235,(R u127 (R u111 Z2416 111) 127),Z4041,Z1235⟩⟩,⟨⟨Z336,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2859,Z336⟩,⟨(R u15 Z633 15),(R (R Z1982 u47 47) u167 167),(R (R u126 (R Z3227 u125 125) 126) u128 128),(R u15 Z633 15)⟩,⟨(R u86 Z1057 86),Z2226,(R Z3930 u109 109),(R u86 Z1057 86)⟩,⟨Z1356,(R (R Z2537 u81 81) u114 114),Z4063,Z1356⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1402,Z2652,Z4094⟩,⟨(R u65 Z449 65),Z1764,(R (R Z2961 u123 123) u125 125),(R u65 Z449 65)⟩,⟨(R Z723 u80 80),Z2051,Z3488,(R Z723 u80 80)⟩,⟨(R (R Z1150 u31 31) u151 151),Z2267,Z3957,(R (R Z1150 u31 31) u151 151)⟩⟩,⟨⟨Z185,(R (R Z1469 u31 31) u157 157),Z2733,Z4119⟩,⟨(R u15 Z531 15),(R u98 Z1837 98),(R u63 Z3035 63),(R u15 Z531 15)⟩,⟨(R u16 Z792 16),(R Z2112 u109 109),Z3842,(R u16 Z792 16)⟩,⟨Z1202,Z2331,Z4026,Z1202⟩⟩,⟨⟨Z288,(R u126 Z1530 126),(R u86 Z2795 86),Z4153⟩,⟨Z607,Z1905,(R u63 Z3135 63),Z607⟩,⟨Z963,(R (R Z2191 u47 47) u171 171),Z3915,Z963⟩,⟨Z1273,(R u16 Z2454 16),Z4047,Z1273⟩⟩,⟨⟨(R Z348 u79 79),(R u34 (R u1 Z1666 1) 34),(R (R Z2907 u119 119) u128 128),(R Z348 u79 79)⟩,⟨Z652,Z1988,(R u63 Z3234 63),Z652⟩,⟨Z1064,Z2235,Z3936,Z1064⟩,⟨(R (R Z1366 u31 31) u155 155),(R u34 (R u18 Z2560 18) 34),Z4068,(R (R Z1366 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1426,Z2679,Z4103⟩,⟨Z486,Z1781,(R u126 Z2992 126),Z486⟩,⟨(R u16 (R u15 Z779 15) 16),Z2055,Z3632,(R u16 (R u15 Z779 15) 16)⟩,⟨(R (R Z1155 u31 31) u151 151),Z2275,Z3987,(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨(R u1 Z206 1),Z1478,(R (R Z2750 u119 119) u125 125),(R Z4124 u109 109)⟩,⟨Z547,(R u98 Z1841 98),(R Z3092 u188 188),Z547⟩,⟨(R u16 Z797 16),(R u34 Z2134 34),Z3896,(R u16 Z797 16)⟩,⟨Z1216,Z2368,Z4031,Z1216⟩⟩,⟨⟨(R u15 Z309 15),(R u86 Z1540 86),(R u63 Z2814 63),Z4158⟩,⟨(R Z614 u80 80),(R u98 Z1942 98),(R u63 Z3139 63),(R Z614 u80 80)⟩,⟨(R u18 Z983 18),(R u111 Z2197 111),Z3922,(R u18 Z983 18)⟩,⟨(R (R Z1282 u81 81) u90 90),(R u111 Z2466 111),Z4053,(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R Z401 u80 80),(R u98 (R u65 Z1692 65) 98),Z2912,(R Z401 u80 80)⟩,⟨(R (R Z670 u79 79) u109 109),Z2011,(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),(R (R Z670 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2252,Z3943,(R u86 (R u82 Z1107 82) 86)⟩,⟨Z1375,(R Z2616 u179 179),Z4073,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1441 u84 84) u90 90),(R (R Z2696 u84 84) u114 114),Z4109⟩,⟨Z512,Z1795,(R (R Z3015 u90 90) u114 114),Z512⟩,⟨(R u16 (R u15 Z783 15) 16),Z2064,Z3651,(R u16 (R u15 Z783 15) 16)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2295,Z4018,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1496 u95 95) u125 125),(R (R Z2779 u22 22) u62 62),(R Z4130 u109 109)⟩,⟨(R Z559 u79 79),Z1866,Z3111,(R Z559 u79 79)⟩,⟨Z917,(R u98 Z2154 98),Z3903,Z917⟩,⟨(R u86 Z1223 86),(R u126 Z2374 126),Z4037,(R u86 Z1223 86)⟩⟩,⟨⟨(R u15 Z320 15),Z1606,(R u63 Z2821 63),Z4163⟩,⟨(R u15 Z621 15),Z1955,(R u126 Z3222 126),(R u15 Z621 15)⟩,⟨(R Z1044 u22 22),(R u111 Z2207 111),Z3926,(R Z1044 u22 22)⟩,⟨Z1341,Z2511,Z4059,Z1341⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1730 98),(R Z2934 u185 185),(R u1 Z417 1)⟩,⟨Z706,Z2020,(R u63 Z3272 63),Z706⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2256,Z3948,(R u86 (R u82 Z1114 82) 86)⟩,⟨(R Z1391 u123 123),Z2624,Z4077,(R Z1391 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1398,(R (R Z2645 u119 119) u123 123),Z4085⟩,⟨(R u65 Z443 65),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2948,(R u65 Z443 65)⟩,⟨(R Z720 u80 80),Z2044,Z3325,(R Z720 u80 80)⟩,⟨(R u86 Z1126 86),Z2262,Z3953,(R u86 Z1126 86)⟩⟩,⟨⟨(R u65 Z130 65),Z1452,(R Z2722 u181 181),Z4115⟩,⟨(R u15 Z525 15),(R u98 Z1827 98),(R u63 Z3029 63),(R u15 Z525 15)⟩,⟨(R u16 Z789 16),Z2088,Z3773,(R u16 Z789 16)⟩,⟨Z1190,(R (R Z2302 u47 47) u173 173),Z4023,Z1190⟩⟩,⟨⟨(R u65 Z239 65),Z1503,(R u126 (R u86 Z2788 86) 126),Z4137⟩,⟨Z600,Z1888,(R (R Z3119 u123 123) u128 128),Z600⟩,⟨Z960,Z2166,Z3912,Z960⟩,⟨Z1236,(R u127 (R u111 Z2425 111) 127),Z4044,Z1236⟩⟩,⟨⟨Z342,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2897,Z342⟩,⟨(R u15 Z634 15),(R (R Z1983 u47 47) u167 167),(R (R u126 Z3229 126) u128 128),(R u15 Z634 15)⟩,⟨(R u86 Z1058 86),Z2229,Z3931,(R u86 Z1058 86)⟩,⟨Z1357,(R (R Z2538 u81 81) u114 114),Z4065,Z1357⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1403,Z2656,Z4096⟩,⟨(R u65 Z450 65),Z1770,(R (R Z2964 u123 123) u125 125),(R u65 Z450 65)⟩,⟨(R u15 Z735 15),Z2052,Z3496,(R u15 Z735 15)⟩,⟨(R (R Z1151 u31 31) u151 151),Z2268,Z3958,(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z1470 u31 31) u157 157),Z2745,Z4120⟩,⟨Z541,(R u98 Z1838 98),(R u63 Z3036 63),Z541⟩,⟨(R u16 Z793 16),(R Z2115 u109 109),Z3866,(R u16 Z793 16)⟩,⟨(R u86 Z1210 86),Z2333,Z4028,(R u86 Z1210 86)⟩⟩,⟨⟨(R u86 Z293 86),(R u86 Z1534 86),(R u126 (R u86 Z2799 86) 126),Z4154⟩,⟨Z611,(R u98 Z1932 98),(R u63 Z3136 63),Z611⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z2193 u47 47) u171 171),Z3916,(R (R Z964 u81 81) u84 84)⟩,⟨Z1274,(R (R Z2456 u47 47) u176 176),Z4048,Z1274⟩⟩,⟨⟨(R Z352 u79 79),(R u34 (R u1 Z1668 1) 34),(R (R Z2909 u119 119) u128 128),(R Z352 u79 79)⟩,⟨(R (R Z666 u79 79) u109 109),(R u111 Z1993 111),(R u63 Z3237 63),(R (R Z666 u79 79) u109 109)⟩,⟨Z1065,Z2240,Z3937,Z1065⟩,⟨(R (R Z1367 u31 31) u155 155),(R u34 (R u18 Z2561 18) 34),(R Z4069 u109 109),(R (R Z1367 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1427,Z2681,(R Z4104 u109 109)⟩,⟨Z498,Z1791,Z2994,Z498⟩,⟨(R u16 (R u15 Z780 15) 16),Z2056,Z3633,(R u16 (R u15 Z780 15) 16)⟩,⟨Z1156,Z2281,Z3995,Z1156⟩⟩,⟨⟨(R u1 Z207 1),Z1479,(R Z2751 u125 125),(R Z4127 u109 109)⟩,⟨Z548,Z1850,(R Z3093 u188 188),Z548⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2145 98),Z3900,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1217,(R u126 Z2369 126),Z4032,Z1217⟩⟩,⟨⟨Z310,(R u126 (R u86 Z1541 86) 126),(R u63 Z2815 63),Z4159⟩,⟨(R Z616 u80 80),(R u98 Z1943 98),(R u63 Z3140 63),(R Z616 u80 80)⟩,⟨Z1023,Z2198,Z3923,Z1023⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z2487 u80 80) u128 128),Z4054,(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨(R Z403 u80 80),(R u98 (R u65 Z1694 65) 98),Z2920,(R Z403 u80 80)⟩,⟨Z671,Z2013,(R u63 Z3269 63),Z671⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2253,Z3944,(R u86 (R u82 Z1108 82) 86)⟩,⟨Z1381,(R Z2619 u179 179),Z4074,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1442 u84 84) u90 90),(R (R Z2697 u84 84) u114 114),Z4110⟩,⟨(R u15 Z518 15),Z1798,(R u63 Z3019 63),(R u15 Z518 15)⟩,⟨(R u16 (R u15 Z784 15) 16),Z2065,Z3697,(R u16 (R u15 Z784 15) 16)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2296,Z4019,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1497 u95 95) u125 125),(R u126 Z2781 126),(R Z4131 u109 109)⟩,⟨(R Z560 u79 79),Z1867,Z3112,(R Z560 u79 79)⟩,⟨Z922,(R u98 Z2157 98),Z3906,Z922⟩,⟨(R u86 Z1224 86),(R u126 Z2375 126),Z4038,(R u86 Z1224 86)⟩⟩,⟨⟨Z329,(R (R Z1628 u31 31) u160 160),(R u63 Z2823 63),Z4165⟩,⟨(R u15 Z622 15),Z1958,(R (R u126 (R Z3224 u125 125) 126) u128 128),(R u15 Z622 15)⟩,⟨(R u86 Z1051 86),(R u111 Z2209 111),Z3927,(R u86 Z1051 86)⟩,⟨Z1343,Z2512,Z4060,Z1343⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1732 98),(R Z2935 u185 185),(R u1 Z424 1)⟩,⟨Z715,Z2021,(R u63 Z3273 63),Z715⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2257,Z3949,(R u86 (R u82 Z1115 82) 86)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2630,Z4080,(R (R Z1392 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
