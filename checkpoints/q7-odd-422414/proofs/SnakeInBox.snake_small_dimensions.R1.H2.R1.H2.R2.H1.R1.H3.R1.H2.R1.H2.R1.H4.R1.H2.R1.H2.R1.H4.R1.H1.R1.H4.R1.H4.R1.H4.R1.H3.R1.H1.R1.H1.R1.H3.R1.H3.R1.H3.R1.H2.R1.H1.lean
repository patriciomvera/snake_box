import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s2574520 : Store4 := (node (node (node (node (node (lf 155659) (lf 102816619602099) (lf 136903762026649) (lf 3178821)) (node (lf 1204243) (lf 136902151184537) (lf 1612345848116068390) (lf 102264245534736)) (node (lf 8117414155484147122316) (lf 127008023044231) (lf 62129722499121) (lf 138552827412566)) (node (lf 3020251149) (lf 47834460741651) (lf 942139) (lf 3020251149))) (node (node (lf 13356032135) (lf 93091568025198314593337364) (lf 14967005339) (lf 3359063)) (node (lf 10182981059645284720658) (lf 846779546229620890) (lf 132506789404841) (lf 136349643374616)) (node (lf 160532187676712) (lf 8560262142083443769480) (lf 7852679251) (lf 160532187676712)) (node (lf 26941189349415) (lf 14832804051) (lf 139104597409980) (lf 26941189349415))) (node (node (lf 11476770955) (lf 101717107957911) (lf 16980353237) (lf 3342691)) (node (lf 118209782145171) (lf 139100906021037) (lf 15906463915) (lf 2031736)) (node (lf 127005338427527) (lf 14832771277) (lf 68727597867093) (lf 127005338427527)) (node (lf 62125695688749) (lf 119311441649815) (lf 3293453) (lf 62125695688749))) (node (node (lf 3154239495) (lf 35737953542169) (lf 193520556802136) (lf 3342709)) (node (lf 7969822186296669536392) (lf 12953559225) (lf 16175177933) (lf 126456320278586)) (node (lf 15637749897) (lf 7583965201) (lf 1693419988130267224) (lf 15637749897)) (node (lf 132503030849681) (lf 66526963769429) (lf 3522863) (lf 132503030849681)))) (node (node (node (lf 1204363) (lf 133602810945683) (lf 8265118743802991411352) (lf 3342661)) (node (lf 10134659219) (lf 9150418326558640242840) (lf 131407143526567) (lf 126453501706256)) (node (lf 12953297041) (lf 126458200121478) (lf 1657386792259289136) (lf 136354475212896)) (node (lf 11879686315) (lf 133605092925651) (lf 8389566557) (lf 11879686315))) (node (node (lf 92919001391241) (lf 16443154611) (lf 122060556353690) (lf 3539287)) (node (lf 954862087250813074) (lf 68723839311931) (lf 136905372803241) (lf 123155772080156)) (node (lf 12081004712) (lf 13758980235) (lf 7718199347) (lf 12081004712)) (node (lf 1360113478899417102) (lf 16443482325) (lf 1958111) (lf 1360113478899417102))) (node (node (lf 11476885643) (lf 101167352135830) (lf 16980353181) (lf 3457383)) (node (lf 963870386017198226) (lf 139101174472861) (lf 15235375275) (lf 123156980039726)) (node (lf 1035923583082487942) (lf 15906480269) (lf 136905641320629) (lf 1035923583082487942)) (node (lf 62126769446959) (lf 999917878962077846) (lf 3391773) (lf 62126769446959))) (node (node (lf 79174434898054) (lf 136901614297269) (lf 123710025179345) (lf 3449251)) (node (lf 12550643867) (lf 696397) (lf 15906480301) (lf 138550948364346)) (node (lf 102816082665643) (lf 132505178579089) (lf 136905641238745) (lf 102816082665643)) (node (lf 106114751733905) (lf 53332287234073) (lf 3473719) (lf 106114751733905)))) (node (node (node (lf 9597689991) (lf 133603213598867) (lf 9150593986187708924056) (lf 3359055)) (node (lf 10403111059) (lf 11584825526706189451290) (lf 1071984270166769830) (lf 138548129792016)) (node (lf 15100747921) (lf 14564270279) (lf 132507057660081) (lf 138553901154406)) (node (lf 12685025453) (lf 14430134419) (lf 8389369917) (lf 12685025453))) (node (node (lf 756688309946753158) (lf 16443154581) (lf 1810525) (lf 3440993)) (node (lf 47832447000599) (lf 68723839311901) (lf 1080992019110232232) (lf 1490998)) (node (lf 100617059377319) (lf 6241755211) (lf 133605898215603) (lf 100617059377319)) (node (lf 97318524510351) (lf 48934106488855) (lf 3326211) (lf 97318524510351))) (node (node (lf 9887797121270329483274) (lf 35737953558581) (lf 139103053652125) (lf 3285391)) (node (lf 10268893333) (lf 9298010295745849426076) (lf 129757540335786) (lf 123157516910646)) (node (lf 11879653543) (lf 183623811121166) (lf 139104933028053) (lf 11879653543)) (node (lf 106114751783085) (lf 66526426882133) (lf 3309861) (lf 106114751783085))) (node (node (lf 10035389090457605750796) (lf 101717107875993) (lf 15101305049) (lf 3244411)) (node (lf 1286173) (lf 1745101) (lf 1135039063399170220) (lf 131954281152576)) (node (lf 11611234443) (lf 132506252353681) (lf 136905574121688) (lf 11611234443)) (node (lf 7084346957107568115856) (lf 119311441764505) (lf 3350935) (lf 7084346957107568115856)))) (node (node (node (lf 11208351879) (lf 1482805) (lf 14832787659) (lf 3539279)) (node (lf 14161240211) (lf 102816351084699) (lf 62129454243913) (lf 117657945423896)) (node (lf 123155772539024) (lf 15638077641) (lf 1085498367650955440) (lf 138554706460786)) (node (lf 15906349229) (lf 6241820755) (lf 139104664527037) (lf 15906349229))) (node (node (lf 5033287691) (lf 1396146674501828630) (lf 53332555702301) (lf 3539297)) (node (lf 118207768879251) (lf 139101174472891) (lf 16040960203) (lf 1835104)) (node (lf 127005875314855) (lf 7315496973) (lf 1099011914909499570) (lf 127005875314855)) (node (lf 1071953480082833550) (lf 1540278906820018198) (lf 3514795) (lf 1071953480082833550))) (node (node (lf 918828892453707914) (lf 35737953558553) (lf 1827031) (lf 3482023)) (node (lf 12416393365) (lf 175926223011896) (lf 68727060930605) (lf 138550679928886)) (node (lf 12416589993) (lf 7583965261) (lf 1117027414004367540) (lf 12416589993)) (node (lf 97318524493969) (lf 53332287348761) (lf 3359023) (lf 97318524493969))) (node (node (lf 97316510998665) (lf 136902151184565) (lf 16309346531) (lf 85771570872336)) (node (lf 14832345243) (lf 6912925767) (lf 1958119) (lf 126458199326806)) (node (lf 12550758539) (lf 1080987069898653840) (lf 136904768684216) (lf 12550758539)) (node (lf 8855301943827363070096) (lf 136903762043081) (lf 3473729) (lf 8855301943827363070096))))) (node (node (node (node (lf 141838208024582) (lf 100617462112403) (lf 136904298930377) (lf 3227973)) (node (lf 3422724115) (lf 136901614182553) (lf 1612345298024710182) (lf 105562780467216)) (node (lf 10537345169) (lf 126458200129735) (lf 1657386792527921232) (lf 126458870415456)) (node (lf 7315234859) (lf 1522279351851835410) (lf 207816020082746) (lf 7315234859))) (node (node (lf 7305658333200028598407) (lf 12416622771) (lf 14966939803) (lf 3424599)) (node (lf 86321931657363) (lf 102816283967642) (lf 136904835915977) (lf 1277980)) (node (lf 1417385) (lf 1663051) (lf 7852679219) (lf 1417385)) (node (lf 26941189316623) (lf 16443416787) (lf 139104597278908) (lf 26941189316623))) (node (node (lf 10403045515) (lf 100617327796375) (lf 14832803997) (lf 3359079)) (node (lf 118209782145159) (lf 139100906021021) (lf 16040878283) (lf 2064508)) (node (lf 127005875298439) (lf 15906513101) (lf 13724936101522781667380) (lf 127005875298439)) (node (lf 35737416622121) (lf 122609976533143) (lf 3522833) (lf 35737416622121))) (node (node (lf 96216999387275) (lf 66524816023577) (lf 193520556802128) (lf 3252619)) (node (lf 1269787) (lf 12953559217) (lf 16175177901) (lf 131953878499386)) (node (lf 8560118009301034123400) (lf 62128917192721) (lf 1693419988130267192) (lf 8560118009301034123400)) (node (lf 106114751766673) (lf 53332287332377) (lf 3326259) (lf 106114751766673)))) (node (node (node (lf 9799024774) (lf 102816619585683) (lf 9150593986187843240088) (lf 3162443)) (node (lf 10403094675) (lf 9150449853405299277976) (lf 1071984270166999238) (lf 131951059927056)) (node (lf 15100780689) (lf 1646665) (lf 132507191877809) (lf 138553498501216)) (node (lf 12684992683) (lf 118211795902611) (lf 8389566525) (lf 12684992683))) (node (node (lf 110511187435657) (lf 12685090997) (lf 122060556288154) (lf 3318163)) (node (lf 954862087519248530) (lf 68723839311925) (lf 132506789159081) (lf 136349911810076)) (node (lf 1368103) (lf 13758980235) (lf 134706483716307) (lf 1368103)) (node (lf 1360113478899384334) (lf 14832803989) (lf 1949918) (lf 1360113478899384334))) (node (node (lf 13624369291) (lf 101167352037526) (lf 139103322218709) (lf 3506535)) (node (lf 963870385950048390) (lf 139100905971869) (lf 130857723248842) (lf 131953073193006)) (node (lf 1035927981128999046) (lf 8707854109071898132620) (lf 139104664576213) (lf 1035927981128999046)) (node (lf 62125695688721) (lf 999917328870719638) (lf 3522845) (lf 62125695688721))) (node (node (lf 95667176464522) (lf 106115288719529) (lf 15101321433) (lf 3506553)) (node (lf 12550627475) (lf 178126521466952) (lf 139104396091597) (lf 117660629778496)) (node (lf 11745468587) (lf 132506252353737) (lf 136905641238713) (lf 11745468587)) (node (lf 132504104607913) (lf 66526963769369) (lf 3506487) (lf 132504104607913)))) (node (node (node (lf 10134560903) (lf 837769598330101906) (lf 14967087315) (lf 3440975)) (node (lf 12013723795) (lf 103916399648939) (lf 1071983720075411622) (lf 1245208)) (node (lf 15101075609) (lf 15638012103) (lf 1085498367919587536) (lf 133057014022256)) (node (lf 11879686285) (lf 133605092909203) (lf 68727329366077) (lf 11879686285))) (node (node (lf 1006739467) (lf 9002857885867424759956) (lf 68725987057749) (lf 3473761)) (node (lf 47832446984211) (lf 106115557187765) (lf 1117020816129196200) (lf 1523770)) (node (lf 96218610196615) (lf 5167996941) (lf 134156727894226) (lf 96218610196615)) (node (lf 792729753094504590) (lf 1540279456911474758) (lf 3350935) (lf 792729753094504590))) (node (node (lf 9887797121271134789642) (lf 31339772813337) (lf 9298167940976408625308) (lf 3375473)) (node (lf 10268893321) (lf 9298023808193998979228) (lf 130857051963562) (lf 126456051843126)) (node (lf 12416524455) (lf 183623408467982) (lf 139104933028021) (lf 12416524455)) (node (lf 97318524526737) (lf 48934106603545) (lf 3326245) (lf 97318524526737))) (node (node (lf 10035389090457605750792) (lf 136901614297257) (lf 1013431976714764496) (lf 3391869)) (node (lf 10478164998020038606868) (lf 14228750536) (lf 1974511) (lf 136352327729216)) (node (lf 102816082649227) (lf 1080987069898653896) (lf 136905574121656) (lf 102816082649227)) (node (lf 8855234388183685070992) (lf 123709622509769) (lf 3375425) (lf 8855234388183685070992)))) (node (node (node (lf 13355835527) (lf 3557187605) (lf 14832787611) (lf 3293523)) (node (lf 14161436819) (lf 103366643826858) (lf 66528037642281) (lf 123155503644696)) (node (lf 123158188490904) (lf 15638143177) (lf 1085497268139327664) (lf 138555109113976)) (node (lf 15906218125) (lf 7852433429) (lf 139104664395965) (lf 15906218125))) (node (node (lf 5033517067) (lf 1396146674501730326) (lf 68725987057693) (lf 3162467)) (node (lf 100615582834823) (lf 103916399665309) (lf 16040960171) (lf 1884262)) (node (lf 127004935774343) (lf 14027432139) (lf 133605831098546) (lf 127004935774343)) (node (lf 1071952929991475342) (lf 122610110882003) (lf 3547567) (lf 1071952929991475342))) (node (node (lf 1171471) (lf 66524816023607) (lf 1843297) (lf 3506545)) (node (lf 12416393353) (lf 175926223011888) (lf 1639371844329504812) (lf 105565599039546)) (node (lf 11879653513) (lf 6510223433) (lf 1135041812513849524) (lf 11879653513)) (node (lf 132503030849705) (lf 66526426882121) (lf 3440943) (lf 132503030849705))) (node (node (lf 11879456909) (lf 136901614280857) (lf 16242229475) (lf 1179664)) (node (lf 103914386186381) (lf 127008023060679) (lf 1958063) (lf 131955757547606)) (node (lf 837765199746654346) (lf 1080987069898621072) (lf 1121530463204868280) (lf 837765199746654346)) (node (lf 1466419) (lf 119311441666201) (lf 3506497) (lf 1466419))))) (node (node (node (node (lf 1138823) (lf 133602945179827) (lf 136904298930329) (lf 3260741)) (node (lf 5570224147) (lf 7084382990303170461848) (lf 128108608643239) (lf 117657408552976)) (node (lf 12953297049) (lf 117661167575174) (lf 1657386792527921200) (lf 131956428636256)) (node (lf 7315267629) (lf 1522279351986053138) (lf 2072701) (lf 7315267629))) (node (node (lf 84122371432583) (lf 12685058227) (lf 14161633435) (lf 3473751)) (node (lf 99516339658901) (lf 1548349) (lf 136904835915945) (lf 105563585773596)) (node (lf 1482921) (lf 181424519471114) (lf 64329148424243) (lf 1482921)) (node (lf 11142049619144025096206) (lf 14832836821) (lf 139104060407996) (lf 11142049619144025096206))) (node (node (lf 11476787339) (lf 828762948696850582) (lf 16980353229) (lf 3408231)) (node (lf 819738705199775878) (lf 139101174472885) (lf 16040878251) (lf 105564793733166)) (node (lf 819750800968704134) (lf 15906611405) (lf 139104933028083) (lf 819750800968704134)) (node (lf 62125695688745) (lf 999917878962176198) (lf 3277077) (lf 62125695688745))) (node (node (lf 96216999387271) (lf 106115288719541) (lf 193520556769360) (lf 3375481)) (node (lf 102814874558603) (lf 12953526449) (lf 16980484301) (lf 133053390143546)) (node (lf 1400875) (lf 132506252353741) (lf 1693419988130136120) (lf 1400875)) (node (lf 132504104607917) (lf 66526426865689) (lf 3424565) (lf 132504104607917)))) (node (node (node (lf 1105927) (lf 133603213631667) (lf 9150562459341049888920) (lf 3244363)) (node (lf 12013707411) (lf 1531963) (lf 1071984270166999206) (lf 133050571571216)) (node (lf 15101075613) (lf 7047028745) (lf 132507057856721) (lf 131956831289446)) (node (lf 11611234445) (lf 16309199059) (lf 8389501021) (lf 11611234445))) (node (node (lf 110512261177481) (lf 16443187381) (lf 120960373571738) (lf 3375457)) (node (lf 1237015) (lf 35738221912093) (lf 136904835670185) (lf 138548935098396)) (node (lf 56628003282983) (lf 1663115) (lf 134706483716275) (lf 56628003282983)) (node (lf 1360112928808026126) (lf 16443416725) (lf 3162371) (lf 1360112928808026126))) (node (node (lf 13624500363) (lf 100617260679318) (lf 139103322218701) (lf 3539303)) (node (lf 1253401) (lf 139100905906333) (lf 130857723248810) (lf 105565330604086)) (node (lf 1384489) (lf 183623811153990) (lf 139104664576181) (lf 1384489)) (node (lf 62126769446953) (lf 1777753) (lf 3178789) (lf 62126769446953))) (node (node (lf 95667176464518) (lf 106115288719513) (lf 15101321425) (lf 3539321)) (node (lf 12550627467) (lf 1679561) (lf 139104396091565) (lf 123158187999296)) (node (lf 102815948431499) (lf 123709085524113) (lf 136905641107641) (lf 102815948431499)) (node (lf 132503030800529) (lf 123709622509781) (lf 3522871) (lf 132503030800529)))) (node (node (node (lf 13355786375) (lf 1089971177462849682) (lf 14967087307) (lf 3457359)) (node (lf 14161207443) (lf 103916399648923) (lf 1908841) (lf 100065759117336)) (node (lf 15101075601) (lf 13490512009) (lf 1085498367919587504) (lf 138554572243056)) (node (lf 15906250925) (lf 16309182611) (lf 14020088509751603462204) (lf 15906250925))) (node (node (lf 5033271307) (lf 1499191) (lf 53332555767837) (lf 3490145)) (node (lf 47832446984199) (lf 106115557187757) (lf 1117024664621220008) (lf 1572928)) (node (lf 127005338443943) (lf 5436448781) (lf 134156727894194) (lf 127005338443943)) (node (lf 1071953480082866342) (lf 1540279456911474710) (lf 3449251) (lf 1071953480082866342))) (node (node (lf 95118293082253) (lf 66524279136309) (lf 1843423) (lf 3441009)) (node (lf 12416393367) (lf 1581121) (lf 1941613) (lf 131953610063926)) (node (lf 11342766217) (lf 1712209) (lf 139104664330421) (lf 11342766217)) (node (lf 132503030849709) (lf 53332287348809) (lf 3162411) (lf 132503030849709))) (node (node (lf 9731956873) (lf 136901614297241) (lf 1859683) (lf 3416479)) (node (lf 10478164998020038606860) (lf 1630279) (lf 16175194343) (lf 138551351017536)) (node (lf 12550791339) (lf 1008921229187940496) (lf 136905573990584) (lf 12550791339)) (node (lf 8855301943827497320592) (lf 136904298930391) (lf 3408193) (lf 8855301943827497320592)))) (node (node (node (lf 11208417415) (lf 7852171315) (lf 14832722075) (lf 3342675)) (node (lf 29139004497941) (lf 103366643826842) (lf 136905372803303) (lf 126454038577176)) (node (lf 123158188490896) (lf 14564270217) (lf 1990771) (lf 123158188490896)) (node (lf 8707709976289488486540) (lf 102762974726248130400632852) (lf 139104127525053) (lf 8707709976289488486540))) (node (node (lf 9597722763) (lf 1396146124410372118) (lf 15101305037) (lf 3228003)) (node (lf 118207768879239) (lf 139100906021045) (lf 15906660555) (lf 1966192)) (node (lf 100617059360903) (lf 14832738507) (lf 2007157) (lf 100617059360903)) (node (lf 1450033) (lf 119311441748119) (lf 3383707) (lf 1450033))) (node (node (lf 3154255887) (lf 66524279136297) (lf 1585320401323098192) (lf 3539313)) (node (lf 14563877001) (lf 175926222979120) (lf 1639378441399271468) (lf 117660227125306)) (node (lf 15637815465) (lf 7584096337) (lf 1135043461982617780) (lf 15637815465)) (node (lf 106114751783057) (lf 48934106505241) (lf 3457327) (lf 106114751783057))) (node (node (lf 114910844559501) (lf 106115288604825) (lf 1612345848116297798) (lf 95667175669776)) (node (lf 14832345237) (lf 118210990497927) (lf 16040911023) (lf 133055269191766)) (node (lf 1417261) (lf 1728595) (lf 1024115) (lf 1417261)) (node (lf 30240126951443) (lf 136903762043033) (lf 3522881) (lf 30240126951443))))) (node (node (node (node (lf 1204359) (lf 133603213615283) (lf 136903761928345) (lf 3293509)) (node (lf 5570256915) (lf 9150449853405433594024) (lf 131407277777063) (lf 123154966773776)) (node (lf 15100780697) (lf 126457260597382) (lf 1657386792527724592) (lf 133055940280416)) (node (lf 7315234829) (lf 14430150867) (lf 8389566573) (lf 7315234829))) (node (node (lf 110510650499207) (lf 12148170901) (lf 122060556353738) (lf 3490135)) (node (lf 954848893111279762) (lf 35738222026781) (lf 136905372803273) (lf 117658213859356)) (node (lf 1482925) (lf 1679563) (lf 7718330419) (lf 1482925)) (node (lf 1360113478899417126) (lf 16443449557) (lf 1139544861982818492) (lf 1360113478899417126))) (node (node (lf 13624270987) (lf 101167352135846) (lf 14832738461) (lf 3424615)) (node (lf 963853893275631750) (lf 139101174472877) (lf 16040681643) (lf 117659421818926)) (node (lf 1035927981531660455) (lf 14832738445) (lf 136905641320661) (lf 1035927981531660455)) (node (lf 35737416622097) (lf 999917878962176150) (lf 3522841) (lf 35737416622097))) (node (node (lf 783705509597364358) (lf 101717107974297) (lf 15101321437) (lf 3424633)) (node (lf 10537361547) (lf 106115490054320) (lf 16980484269) (lf 136351925076026)) (node (lf 1342104577746755594) (lf 123709085556881) (lf 1693419987324829752) (lf 1342104577746755594)) (node (lf 132503030833297) (lf 66526963769417) (lf 3359031) (lf 132503030833297)))) (node (node (node (lf 1543626759) (lf 133602945163411) (lf 9150593986187843141784) (lf 3342667)) (node (lf 14161191059) (lf 4094124075) (lf 8781695141208057757862) (lf 136349106503696)) (node (lf 12953264273) (lf 14027399367) (lf 132507057856689) (lf 136354877866086)) (node (lf 15906218155) (lf 16309215443) (lf 8389500989) (lf 15906218155))) (node (node (lf 110512261243017) (lf 16443220149) (lf 122059885199514) (lf 3408225)) (node (lf 47830433718291) (lf 68723839311917) (lf 1117024664621465768) (lf 1425454)) (node (lf 56628540203047) (lf 1679437) (lf 134706483585203) (lf 56628540203047)) (node (lf 97318524510375) (lf 1761367) (lf 3227907) (lf 97318524510375))) (node (node (lf 7453250302387237781643) (lf 1515577) (lf 139103053717661) (lf 3244397)) (node (lf 10330573028832560988180) (lf 7084401006900703232156) (lf 130857723052202) (lf 117659958689846)) (node (lf 2751782921) (lf 183623811153934) (lf 134706483601589) (lf 2751782921)) (node (lf 62126769446929) (lf 53332287348821) (lf 3227941) (lf 62126769446929))) (node (node (lf 1187857) (lf 136902151184567) (lf 123709890961617) (lf 3187075)) (node (lf 837755303000948874) (lf 1745097) (lf 139104127393965) (lf 126456722931776)) (node (lf 12550774955) (lf 132505178546321) (lf 136904835801273) (lf 12550774955)) (node (lf 132504104607889) (lf 136903762043093) (lf 3522875) (lf 132504104607889)))) (node (node (node (lf 10134610055) (lf 1089973376486105234) (lf 14967087259) (lf 3490127)) (node (lf 12013756563) (lf 103916399583387) (lf 66528037642343) (lf 105563317338136)) (node (lf 105563586494608) (lf 14564335817) (lf 1085498367919390896) (lf 136355683172466)) (node (lf 12684992653) (lf 1089988771796639890) (lf 139104664527069) (lf 12684992653))) (node (node (lf 2885804043) (lf 1396146674501828646) (lf 68725987057741) (lf 3514795)) (node (lf 100615582834835) (lf 106115557187741) (lf 16040960227) (lf 1753174)) (node (lf 100616656707719) (lf 7315628109) (lf 134156727763122) (lf 100616656707719)) (node (lf 1071953480082866318) (lf 1540279456911376406) (lf 3482023) (lf 1071953480082866318))) (node (node (lf 918828891648401546) (lf 35737953558569) (lf 15101321431) (lf 3457393)) (node (lf 14563877015) (lf 1441187618913452080) (lf 68727060930637) (lf 136351656640566)) (node (lf 15637749927) (lf 6510223437) (lf 1135043461982863540) (lf 15637749927)) (node (lf 106114751783081) (lf 66526963769431) (lf 3244331) (lf 106114751783081))) (node (node (lf 14026940559) (lf 106115288703129) (lf 23757471843) (lf 3383707)) (node (lf 12684861595) (lf 5839069255) (lf 16175194287) (lf 123159664394326)) (node (lf 11745452171) (lf 1080978823225868432) (lf 1121530463204868280) (lf 11745452171)) (node (lf 8855301943827497287824) (lf 123709622509721) (lf 3440961) (lf 8855301943827497287824)))) (node (node (node (lf 13355901063) (lf 7852204085) (lf 14967005387) (lf 3391829)) (node (lf 46731190542357) (lf 103366643761306) (lf 132506789404873) (lf 131951596797976)) (node (lf 123158188458128) (lf 15638012041) (lf 7852679267) (lf 123158188458128)) (node (lf 1433647) (lf 14564368595) (lf 139104597410012) (lf 1433647))) (node (node (lf 10403029131) (lf 101717107957927) (lf 16980386013) (lf 3309923)) (node (lf 118209782161559) (lf 103916399599773) (lf 15906660523) (lf 1982578)) (node (lf 127005875364007) (lf 15906480331) (lf 68727597867123) (lf 127005875364007)) (node (lf 35737416622125) (lf 122610110881943) (lf 3244301) (lf 35737416622125))) (node (node (lf 3154239499) (lf 66524279136281) (lf 1585320401323098192) (lf 3309941)) (node (lf 14564139161) (lf 106115557171377) (lf 16980517101) (lf 123157785346106)) (node (lf 15637881001) (lf 6510223377) (lf 66528306077785) (lf 15637881001)) (node (lf 132504104607919) (lf 66526426882073) (lf 3506479) (lf 132504104607919))) (node (node (lf 7674638247921714299016) (lf 136902151184553) (lf 1612345848116297766) (lf 100065222246416)) (node (lf 14832607389) (lf 127007083520135) (lf 62129722695729) (lf 136353804124246)) (node (lf 4094009387) (lf 63227757764691) (lf 1024059) (lf 4094009387)) (node (lf 11289920815357093109778) (lf 136904298930389) (lf 3547567) (lf 11289920815357093109778))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b2238ec38f0789 0x1b1238fc6870396 0x1a0a362c1cb039e 0x19f6362867d0392) (w 0xbca362c35d0699 0x19dc3214721862e 0x17ca392c5f30e47 0x11403347278cee)) (q (w 0x1cae048829c8e53 0x199a396c5bb0bf9 0x1cc62fb872f8cd2 0x1cd616e87338ac6) (w 0x1cde33386690ca9 0xbca39cc4790915 0x19dc2ec473b87f6 0x1cfe33486308e7b))) (q (q (w 0x1d0623286678cce 0x125c2b047438aca 0x1d1e33b86648e8b 0x19923a4c6770c59) (w 0xd8c33d474b8e46 0x18ac2e8474d8d7a 0x1d3e17581210c0e 0x1762324c5b70c91)) (q (w 0x1d1c2f345d98e4e 0x1d1e0ab84b48e4f 0x194a3a8c33b0e41 0x198c32747538cee) (w 0x1d5617584dd0c06 0x69a3abc1750375 0x59414f4759825e 0x2ec09e824a8eb7)))) (q (q (q (w 0x1d7e39e86528ebb 0xb723b0c20d0535 0x5d435947638392 0xd8c23247658d5e) (w 0x1da605e83c88ecf 0x14123b5c2110015 0xf220e2c1c50936 0x190a24dc30f062e)) (q (w 0x133a3b6c5030ea6 0x84a3b7c1b7008e 0x63c2d047718446 0x10fc37a47738316) (w 0x137c28947758dda 0x16dc2ee81aa8eef 0x1de61fe85788bbb 0x132a3bdc5450a6d))) (q (q (w 0x9dc094477d89be 0x1e0631b86348eff 0x1e1623187838bf6 0x185a30ac6590c29) (w 0x1e1e2ef86178c6e 0xbca3c4c1130d69 0x1dfa226c44d0896 0xfc439d478b84fa)) (q (w 0x1e3609f81b48e77 0x17e23c7c78305b5 0x19dc2f345dd8bba 0x1e4639885648bcf) (w 0x17ca3c9c72d05b5 0x1e5e11d87958bce 0x188a3ccc5b90bd5 0x19dc310479b8cd2))))) (q (q (q (q (w 0x19723cec6650c43 0x17f62fe85090b76 0x184a2f0c5bb0bc1 0x1e7e1a883b70f36) (w 0x18b23d0c44505e5 0x118c1db87a38c42 0x19ce33a86728f4b 0x1c223d3c1570251)) (q (w 0x1ea636886ed04b6 0x16e62dc863508c5 0x4a23d5c2b50f15 0x180417547ad83a2) (w 0x4842d985d28f5f 0x174e30883508b67 0xa7a3d8c5450ae9 0x75c3d647b381da))) (q (q (w 0xb9c0c4829a8f5b 0x15243d347b5856a 0xa723d3c5750af2 0x1ee60fd87b78572) (w 0x1eee14e80490535 0x6d23dec73d0c59 0x16f42e947bf82ea 0x174e0ba84ce8b7b)) (q (w 0xb9a2dec5bd0c59 0x12400547c183be 0x1f1623c84cc8f87 0x18423e3c5dd05b5) (w 0x1f2631686778cee 0x12023e5c3cd076d 0x15142b846478c8e 0x16d62da86468f9b)))) (q (q (q (w 0x91a323c4eb0a2d 0x1e7c35b47cf844a 0x4fc3e787ac8f3f 0x1f4609f81ba8f9f) (w 0x15fc35f820d0d65 0x1ab23e9c6c30afa 0x1202154c2a9054e 0x89c05546ad892e)) (q (w 0xfc41c583c68fab 0x145418c84b28717 0x82c12443f18a2e 0xc6c28c47d7816e) (w 0x16dc32b47d9862e 0x62c0cc84ce8fb7 0x1f7e1a184f08fbb 0x1f8609181270511))) (q (q (w 0xa1a3afc75f0a09 0x51a143c123024e 0x145c35e414782a6 0x88c115829c8fc7) (w 0x173433785ac8fcb 0x1b022d6c1210006 0xb6a29fc6c30a7e 0x159a3f3c1a90bb2)) (q (w 0x1a82393c23b0e4e 0x17ba3f4c25904b6 0x97c2b245bb8b76 0x1fae09784828bdf) (w 0x145428b831906e9 0x11402384d28fdb 0x1fc612d82dc8fdf 0x18423f9c4df0999)))))) (q (q (q (q (q (w 0x16dc2fc46118ea6 0x1d4e16e85b78cae 0x1fd629e82a50b45 0x1ad23fbc4df0b3d) (w 0x11043d047f984b6 0x6a23fdc4270f43 0xe4421747fd8ebe 0xe9c2ac47ff81d6)) (q (w 0xb643ca82389003 0x200e11485a28f2b 0x10a2402c41b053d 0x6440db480781d6) (w 0x5440db48098316 0x167c11785589017 0xe8c1cb480d8b4a 0x204626a85a4901f))) (q (q (w 0x127c2894813854a 0x205e0978236902b 0x182a40cc3a90b49 0xae42d1460b8cde) (w 0x1b2c0e3868a9037 0x194a345c19f0392 0x97c37946cb8c42 0x207e1c7842e903b)) (q (w 0x10aa3afc75f0355 0x10f42134821887a 0x20961d282f29047 0x12ca413c33d0851) (w 0x12ce289851702ba 0x20a61f683f305e5 0x10a2415c191059d 0xbca416c2f3074a)))) (q (q (q (w 0x1d2c23f482f8806 0x15e4116855a8e97 0xf7c2b248318ae2 0x7dc09181f49067) (w 0x7de24a857883eb 0x15c42ba815f0961 0x20de0bb81ba906b 0x52241cc32d085d)) (q (w 0x20f6124883b82a6 0x8bc2ae483f849a 0xdac17948418b36 0x2116106824c9087) (w 0xa7a423c20d0545 0xe9c2cf4849856a 0x21361cf84269097 0xb4a427c4ad0ae1))) (q (q (w 0xc12428c59b045e 0x1e3c23048538622 0x215e31b865a90ab 0x10aa42cc38f078d) (w 0x1da242dc445064e 0xea429947698e76 0x217e1c6842910bb 0x168a430c3d908c1)) (q (w 0x57c2ba4863887e 0xc441e348658ae2 0xe3c38948678796 0xd1c03f48698b02) (w 0x13e43e243478682 0x209e413842e8f8b 0x922435c20d0a75 0xc3c248486d8406))))) (q (q (q (q (w 0x11e4299486f8632 0x21ce15882d890e3 0x21d6114852f0ab1 0x11923c8c79105b1) (w 0x20ba3d1c3b70f46 0xd94421482f87fe 0x8a4117829a9087 0xfac3a0856690ef)) (q (w 0x202c0dd4741892e 0x21e627284ca9017 0x134a42bc8570c69 0x1f241a6487b865a) (w 0x1e64313487d88ca 0x138c09447998472 0x188c39f846090ff 0x1cfe1ae85028c47))) (q (q (w 0x1232440c179108d 0xd6c23248838942 0x4dc138824a910b 0x118442b8502910f) (w 0x182630482ea9113 0x4a4278813b1105 0x1db63b6847c8277 0x1db2441c0b10f45)) (q (w 0x189a3b6c49706ba 0x5e43b546278c6e 0x18e439688729117 0x223e1ae887c911b) (w 0xf1a2f6c5ff0bd9 0x1182448c3c5003e 0x12dc2d5488d911a 0x1b1430885029127)))) (q (q (q (w 0xc1c1e2489586ba 0xd7423148979122 0x226e1ae85069133 0x91c124801d0291) (w 0x227e1b18462913b 0xbe428186cb0765 0x18cc23246cb86ba 0x195e28186570cb2)) (q (w 0xbac31d866f0c01 0xe34179460188ee 0x19660ac824a8c77 0x15e2450c26b048d) (w 0x228e252848d02a6 0x229617984e90251 0x229e25281390919 0x4a2301c60305d5))) (q (q (w 0x8418248a984f6 0x22b624588ab891a 0x1d1e24587470925 0x167a457c49d0ae1) (w 0xc8c26748b18a8a 0x14ea45ac1651167 0xc9c41148b7898a 0x22e63d088b09047)) (q (w 0x14da45dc1570961 0xbaa45ec549040a 0xc9c21346078c0e 0x14ec114855c917f) (w 0x98c16c48c18a66 0x6160c287549187 0x15d23aac6670ac1 0x13cc2d548c588d6))))))) (q (q (q (q (q (q (w 0x16f62de8464918f 0x118a464c0ed085d 0x13cc25948cb8862 0x233e2618426919b) (w 0x1d02468c4410b3d 0x1cc416c48d384c6 0x112c2cf48d58ace 0x1d24321444b8a96)) (q (w 0x7b40f381288c87 0x19ac2c387448e93 0x222422e86350c6e 0x18de226859e8c6b) (w 0x5ea444c2f90d89 0xbca46bc2930316 0x24c00548d9864e 0x237624e851291b7))) (q (q (w 0xb7246fc2630f21 0x7412348e184b2 0x9bc2ba48e38492 0x23604687d491cb) (w 0x21023eac459103d 0x2e41c5481f8752 0x210605d88868717 0x220a16fc2df0f9d)) (q (w 0x16c400147cf87b2 0xe2d780028b63 0x4822d7c5cd0241 0x174409045cd8b9e) (w 0x8862f282208243 0xe72175c60505d5 0x19c42c1439d8c3e 0x172633a85c88b07)))) (q (q (q (w 0x8821cec6750739 0x17fc2e142218cd2 0x171e2ff85c68b87 0x17522e5c5ff0b95) (w 0x198c31e45cf8cde 0xe33180028ba3 0x180a2e6c6630b99 0x194417545d58cc6)) (q (w 0x170631585c085d7 0x181a2f2c62b0c35 0x17c42f145ff8c56 0x16c62f885b08bc7) (w 0x84a2f8c3a310e9 0xa9c16c46038286 0x1c04a883e8c0b 0x16de2db85068c0f))) (q (q (w 0x1e741da461b85b6 0x13ac259461f8aca 0x18ae1d0885c8967 0x18f629a83a30a75) (w 0x16ca328c4f50b55 0x16c432042af855e 0xb7439885668c83 0x144c0de84950cc7)) (q (w 0xae42d246698a2e 0x19c60a882468cdf 0x4a230fc0b10c3d 0x1cc613c867584fe) (w 0x13c242ec3a30b45 0xed243ac4d3031e 0x135428148838162 0x239e00c800a910f))))) (q (q (q (q (w 0x159230fc25f0c3d 0x1cb433282d90fea 0x16aa3fac6290c42 0x24400548e989f2) (w 0x10a402583c71122 0x2f400548eb884e 0x136426b874e91db 0x23c6115812891df)) (q (w 0xb72479c5510b3d 0xbe423e45fd8bfa 0x181e04d860691eb 0x119247bc22f0b49) (w 0x64409448f98f02 0x113c22882f291f7 0xb643968618889f 0x212e1d2884a91fb))) (q (q (w 0x122a26dc64f09b5 0xc3c28948ff893e 0xc6428a49018626 0x13e439c49038a2e) (w 0x241623c88c08e73 0x13e4483c4790995 0x159c10f85429213 0x152c1c48532843f)) (q (w 0x87e10f85609217 0x92a486c54d0a69 0x3c2d8490f8272 0x24461a8834d0072) (w 0xedc04283830c3a 0xbfc00540858766 0xc9c2654383872a 0xe4192461d89c2)))) (q (q (q (w 0x1192489c351069a 0x13cc3bb491586ba 0x142419b81848eef 0x23aa0c2c4970a06) (w 0xeca19bc459071e 0x1e0c23046238c46 0x216248bc2d911d7 0x3b441c4919817e)) (q (w 0x3b4196842a9073 0x3b4196842c9237 0x244c488860e923b 0x248604680e0923f) (w 0x1232491c5210769 0xa7a492c4930626 0x137c2d249278572 0x1182495c2b91253))) (q (q (w 0xd54334492d8876 0x24c61128214925f 0xf22499c2a3053e 0x24041e2493585fa) (w 0xc5c18d8776926f 0x24ee22c85aa9273 0x24e449b493d89e6 0xb6249bc4f309be)) (q (w 0x81c29a47338e66 0x39414f493f8a9a 0xe5a4a1c1791283 0x208c4a2c42b0132) (w 0x1154178843d064e 0x252617c83b2928f 0x13c24a5c37d0765 0x253626984cb02de)))))) (q (q (q (q (q (w 0xad44a7c16f053d 0xd6426b850292a3 0x254e272880c89af 0x91a4aac4eb1019) (w 0x10ec2314957841a 0x111c22182f292b3 0x244c30587ae8887 0x141a198c3310c17)) (q (w 0x9bc17347af8c22 0x122c010814492b7 0x88c10b495d891a 0xa7a4afc24d0496) (w 0x93c2b949618b3a 0xfe41f782f292c7 0x10cc1e7845c87df 0x122c18888ac92cb))) (q (q (w 0x101c20082f292cf 0xe941a0872092d3 0x25ae27085128e43 0x109a4b6c55b0ae9) (w 0x13941794945928a 0x25c6140857892df 0x25ce2a982690ae5 0x169243cc32710f1)) (q (w 0x168a4bac4e70582 0x23a24bbc553057a 0xa5c268497988b2 0xc9c42d84e50b4a) (w 0xa7c04b821492f7 0x16644bfc29b12fb 0xb0c08d49818976 0x21e42d4897a9307)))) (q (q (q (w 0x261627c847a92f7 0x183a4c3c97b0b56 0x82c12645b18b62 0x262e13485749313) (w 0x263615d82010539 0x16924c7c22f0ab5 0x264e2738991859a 0x12944cac2730af1)) (q (w 0x14540ac8578932f 0x266626f84f30952 0x156a4cdc4950eed 0x1dda4cec4b1024a) (w 0x7c429499f9086 0x25ae421896a9343 0xa6a4d1c5491315 0x269e10689a582de))) (q (q (w 0x14ea4d4c8a312b9 0x6642d149ab872a 0xd1419f8426935b 0x26c622288b0935f) (w 0xe3c22c89af07dd 0x26ce1a082f2935f 0x14da4dac20d0539 0x244a4dbc549040e)) (q (w 0x26c2307c60f05d2 0xc924d7c3ef135e 0x3c17483810b62 0xd4404283b30072) (w 0x18b433b86210d8a 0x3e1ae845d0f4a 0x4a201cc4ed0b41 0xad417343258446))))) (q (q (q (q (w 0x16c6106889c88bb 0x11ca0fec1fd0441 0x5742584221887e 0x26c627082f28f4b) (w 0x20d24dcc18f02f5 0xbca4ddc2ef0aa2 0x139c2d049bd8aa2 0x138c0f38516937f)) (q (w 0x220e1ec88829383 0x23ce3d088f305e5 0x118c4e1c8570a0d 0x254e4a982f2938b) (w 0x8e24e3c66708c1 0xd543bb45258a4a 0x272e1c785329393 0xf1a4e6c0ed1101))) (q (q (w 0x14ca4e7c3930182 0x212c17949d1871a 0xa8a4e9c4df1272 0xa5421449d58422) (w 0x152c1c685a30a72 0x197e2ff865e8a73 0x1d1a4ebc3d708c9 0x11924ecc48b0636)) (q (w 0xbc44aa47558eaa 0x1294141857892ab 0x277642b850893b7 0x254a4efc3630ece) (w 0x14f44314953889a 0x278e2a9857493c3 0x27962cf87210ae1 0x156a4f3c09b072d)))) (q (q (q (w 0x27ae2b989e9874e 0x1d9e1b189c30ecd 0x1d1a4e1c9dd08c9 0x254005474788f2) (w 0x5e414f49ed803a 0x27c60b9829e93df 0x22324f9c1650351 0x10ec42a488d8876)) (q (w 0x98c36b49f58562 0x27e60ba82a293ef 0x245a4fdc47909a5 0x191a4fec3eb04c6) (w 0x894151464786d2 0x3a414f49ff853e 0xe9c1cf85329403 0x281603281b89407))) (q (q (w 0x280a503c175053d 0xb2c2d14a0988f2 0x283609a848c9417 0xd3a507c2070535) (w 0xbbc2074a118f92 0x197c10f440b8816 0x72424b8662843f 0x18d624b8634881f)) (q (w 0x197e483847910e9 0x259c331c31b05e5 0x21d623c84f91412 0x284e10385490a69) (w 0xa6a50ac1350369 0x1c1a50bc29f012e 0x15fc2be86df041a 0x286e3d084289433)))))))) (q (q (q (q (q (q (q (w 0x20d250ec091085d 0xfc2418c831133a 0x6a24cec12303aa 0x28860b28a1f8bc2) (w 0x20b219dc33b06e9 0x894169482d904e 0x289612182a29447 0x26ca3cbc79705b9)) (q (w 0x26ce217842b0742 0xf2c1e38311060d 0x289e1c7853a860f 0xe3c29982290a75) (w 0x16b60bf85ac9453 0xe3c51482130a75 0x28ae09f824a9453 0x5123cbc2590f2d))) (q (q (w 0x28b6245849302ae 0x132a517c34509e1 0x9224dcc4d31372 0x5240928153042e) (w 0x173c2d74a3192be 0x173e0e488e08b5f 0x11722ecc5d9034d 0xc4c1e448e183ca)) (q (w 0x179c11b4a338636 0x13cc4dc4a358be6 0x263e2cd898e946f 0xc9c215834509a1) (w 0x28ee0cc84f09473 0x28f600c801b0925 0xf2c1e382fb1059 0x290624a8504947f)))) (q (q (q (w 0x1f9a17dc2fb0791 0xf341e44a438392 0x28865108638948b 0x291e26a83550a0d) (w 0x23241cb83a10855 0x292e09787029493 0xbbc220885d1435 0x293609581a690bb)) (q (w 0x26c2527c4ef0b49 0x198c2b949b18fb2 0xa4c10946638ee2 0x168419e822509a2) (w 0x1342528c4e50b3e 0x167c2d084190526 0x20162ce880494a7 0x295626985a90855))) (q (q (w 0x295e25c841f0b55 0x20142d1829514a9 0x16ac20985a2900b 0x295c40284bb0526) (w 0xc6c2b9877114a6 0x14cc04d8a5105e6 0x201650185450a6a 0x4a427382c10b41)) (q (w 0x15d443287710446 0x14d4299809b100a 0xcfc26948058a8a 0x15fc38a433f899a) (w 0x15fc3484a518dc6 0x1ff60e487fc94a7 0x1bac37686cb0ddd 0x16c35e86cb8ffa))))) (q (q (q (q (w 0x17433d4a5580fe 0x1ac06b802294b3 0x1154204830314aa 0xeec26a83490d5e) (w 0xf341be85ab0996 0x14cc50182f3092a 0x12c40ae81611176 0xd1c21543038636)) (q (w 0x290a1a3c05b14b2 0x1c2c35486ed0562 0x295617c83509487 0x72428086eb0dde) (w 0x18b42f086770352 0x1b2c52184610c72 0x10ac218843d088e 0x12541e6837d0faa))) (q (q (w 0x12c40b0815d068e 0x14cc501831b05e6 0x10f61b08508868f 0x16a435e83470d5d) (w 0xa4c17383270606 0x5d40bc82991116 0xbcc2b7880502ca 0x494109815d1406)) (q (w 0x14cc04d831b0962 0xd7432b43038a6a 0x140652586d0868f 0x195e1ae8a1108c9) (w 0xbcc19f85a91471 0x1af2365ca030636 0x290e35c8a11868e 0x2c40e4812f0f2d)))) (q (q (q (w 0x1adc35a86bb0d26 0x1014525c6bd0d62 0x134426a86af1486 0x14cc1e68327071e) (w 0xb9c24a833f09f6 0x49410986cb052a 0x12c40ae85350136 0xc6c17983030ade)) (q (w 0x2082181c5331406 0x292a365c455064e 0x1344274812904fe 0x20bc19386cb0532) (w 0x10142d584fb0d5e 0x15cc3b8822308aa 0xe3c29a809b0606 0x5bc26846cb8a66))) (q (q (w 0x1024141812909d2 0x208611182ed064e 0x8a521c0df0811 0x18541a9805b0192) (w 0xf3417c83b30c4a 0x8dc47c85ea8193 0x1bec37b812f06ba 0x324363c6cf0d8e)) (q (w 0x220a064c24f079a 0x1b4c34e80b10f32 0x324367c6f90e06 0x16ac00584fb028e) (w 0x7ec191841f065a 0x32604d824f06fa 0x182a3ccc8170d5d 0xd740078965086e)))))) (q (q (q (q (q (w 0x1e6436a86d10db2 0x18842f686150c5a 0xbe41d986290c4a 0x13ec36786c7079a) (w 0x101c18e80c9129a 0x2084521830b0622 0x201428e838f0d96 0x280c1e6837d03f6)) (q (w 0xc0c2b98771049e 0x32629a85330136 0xc0e11189510ce9 0xc2e36f857f0e15) (w 0x4a410384951422 0x259c26a84e9094a 0x107c22a89090cbe 0x201447484f90776))) (q (q (w 0xc761e685350a66 0x107c265834306e5 0xc5c29985a908d2 0x49414c82128777) (w 0xd0c25889b309a2 0x290c1b98573064e 0x5ea234c3170136 0x12414c8213024e)) (q (w 0x1d441a1842b09a2 0xe3c234846f105e 0x280c29a85330136 0x3241dd85ab09f6) (w 0x5642b940c9863a 0x4a417984ad0fb2 0x198c2698a1302de 0x231c279861d083e)))) (q (q (q (w 0x14cc04d8a030192 0x138c26640c98a6a 0xbe444a431d89e6 0x1adc35e86bb0d72) (w 0x133452b85328777 0x4a43b8816f09a6 0x32443285750446 0x11a629a85330136)) (q (w 0x65c2688425053d 0x2222237c16f0336 0x1af435d86b511fa 0xd741a746258d6e) (w 0xa9431286b88cc7 0x1064181829f08e6 0x5bc1278323084a 0x26c3b882230252))) (q (q (w 0x1ad443986a28607 0x1cfc32e872d0d86 0x1ada312c6b90d7a 0x19dc1a8867585f2) (w 0x1af41ae873f0ca6 0x189414086cf0d72 0x1fc52c4625849e 0x11cc357862500b6)) (q (w 0x65414f841b01d2 0xc0c26884d50332 0xc7c18c89cb08de 0x16a427d84f9106a) (w 0x4a40b7831d08d2 0x15c43b88223092a 0x2014064857510ca 0x14cc04d837d03f6))))) (q (q (q (q (w 0x28ec14f40c98a6a 0x22242da86128607 0x1ebc362446f85f2 0x134c266832309aa) (w 0x13ec41b45b586ba 0x1354218866e8c4b 0x10c50b800a8d8b 0x1b1e0db81b50032)) (q (w 0x6dc0da804311cd 0x1b1e363829e8d97 0x1d4609486cf82d2 0x1e662d083a90ab1) (w 0x75436547af8b4a 0x2ec126481789ee 0x13dc0da4821827a 0x20de1af8462906b))) (q (q (w 0xc12441c9c70ac9 0x11e42494895924a 0x1bbc17c86ea91cf 0x23e623c848c8dd7) (w 0x6d247ec22b0535 0x25d24b2c15902a6 0x1e6616084e70f32 0x25fa4d9c72308fd)) (q (w 0x20642ac49c78582 0x26b64d6859e9033 0x2672508c16b0375 0x28ee276899d89ee) (w 0x5ac521c4e70999 0x202414f4a4b89f6 0x88c47e4a5782d2 0x155e40c855691fb)))) (q (q (q (w 0x145240cc4fb0b55 0xe4c1834a5b89be 0x297e1af846494bb 0xa7a530c4f90921) (w 0x15142d04a6382da 0x1d5e27d875694cb 0x2592533c17509a5 0x5d441a4a6982ea)) (q (w 0x1adc22b86b894d7 0xf1c44880c494db 0x28f40a081b894df 0x28160998a0494e3) (w 0xd9e1b3836d05e5 0xd0c18c850d06e5 0x5c00e81b886db 0x4a2539c5a90a1b))) (q (q (w 0x29cc46d4a75831e 0x4a2539c24b048e 0x29e60ed8a7783aa 0x63c53dc7a10b49) (w 0x5bc3594a7d8316 0x13ec3674a7f8afe 0xc72540c199032a 0xc6c45d4a8382d6)) (q (w 0x15e2542c5730aea 0x156c1d382ef1176 0xbb41bd4a87950a 0x12414e437986f2) (w 0xdee114822f10ee 0x2802544c4970a09 0xae41734a018586 0xb6c40985069517))))))) (q (q (q (q (q (q (w 0x18e4319872d0fb6 0x18f41794a8d88ca 0x1afc359861d040e 0x1fda547c57d0afe) (w 0x1b0c47bc4df11ee 0x13d440a4a8f951e 0x127427a8514902b 0x2a4e27989029523)) (q (w 0x18b433b88b3069d 0x142c3578a5908c6 0x10c454981d50312 0x1ae41aa84ed0b4a) (w 0x2a4a1b5c36f06d6 0xdae276836b0322 0x152c285c5810d7d 0x1acc22688430b3e))) (q (q (w 0x13b41b58a7b0582 0x29ec16382cd023a 0x3ba226c4ed06d6 0x109c50d80ef8096) (w 0x1adc34984590716 0x12543aa83d707d6 0xe8c29e86c10a2a 0x23cc27984410b3e)) (q (w 0xdc41b486b905e6 0xb041668191089a 0x13b41aa836b14f6 0x154c15e85a086d7) (w 0x1dda1c5c4df06e3 0x12a44cc844d8e42 0x2a5613f8a8a9167 0x11ca54bc2c3022d)))) (q (q (q (w 0x1f3c3494a999086 0x1e044e484649537 0x13cc28a49c98bf6 0x169415282db037a) (w 0x22cc1e684df1392 0x7ac54549c98952 0x15b44e486b5153b 0x2a5a4e4c8b30fee)) (q (w 0x146c2d2866f0e92 0x20bc202836509d6 0x22cc25489c90d72 0xe2e1c581291332) (w 0xe2c35985450a15 0x154c2b8438b90ca 0x26663d085a29167 0x272625385530456))) (q (q (w 0x15d254bc4df0b41 0x4a42a988b31392 0x15a43fb438b8716 0x15a61c584a70f42) (w 0x11362b4844d0715 0x210c35c878f08c9 0xf3453d884b054a 0x144435a831706aa)) (q (w 0x14463bb81bd03d6 0x18e4396896305b1 0x9fc2b9478f88ca 0x168c152878f0d6a) (w 0x20bc17986b90aa2 0xf34288851509d6 0x13cc3bb831706aa 0x11342b4838b0252))))) (q (q (q (q (w 0xe2c2a987f68717 0xdbc179438b889a 0x13ae0748428889b 0x1ce2288c57f0d65) (w 0x26e22b4c31b0622 0x4e409a82130012 0x14ec2a4888b0252 0x1e3e23c84f90a66)) (q (w 0x28da421c8a30251 0x4e409a82130012 0x222c09484a1091a 0x2424269865f031e) (w 0x28fa459c47909f2 0x24944b1c30508b2 0x13e4094817b026a 0x258a4e4c04d08f2))) (q (q (w 0x48c0b5895d0626 0x83c04b80931392 0x13e4003809b0412 0x1f4c10949c988f2) (w 0xe34299854f0a96 0x2c17f832705e6 0x272602684791392 0x1ae4070835d1535)) (q (w 0x217c2998455075a 0xc9c1798875071a 0x1af435b82f508f2 0x4a445684a102be) (w 0xc0417f8015003e 0x1dac14c816f0d62 0x13e44e48207041a 0x2a42fc04d08f2)))) (q (q (q (w 0x23624e4c3010726 0x217c29d863d0706 0x2a1c1c479009a 0x28de1ca885f865a) (w 0x84a51fc7870355 0x12e004804b053e 0x1ae435a81c90b69 0x25c214845505ce)) (q (w 0x4d4357804b0016 0x4a40a981510272 0x139c2cc85970d7a 0x14ec460822909be) (w 0xbfc4928a370a66 0xe0c26682f505de 0x258a025c47909f2 0x16d600380970126))) (q (q (w 0x22b4091831d0969 0x16d400583010276 0xe34299854f0a96 0xbcc31e84cd065a) (w 0x13e41c1833f0096 0x153c459404b88f2 0x18f41c4890b0a66 0x23021c1c47905e2)) (q (w 0xc044e4838312de 0xe0e025890908f2 0x14cc2a7854b0275 0x175209dc2f1071a) (w 0xecc30683d107b6 0x194c33b86211226 0x1fc33d83610a06 0x12d4460815d06fa)))))) (q (q (q (q (q (w 0xd241a184e50d7a 0x4ec179832f0c3a 0xc1424a8a3d002a 0x1b0417a86b7115a) (w 0x134c484818f09aa 0x5623c84f90096 0x543ea80490705 0x11e427c804b09a6)) (q (w 0x29640de807e802b 0x1af209dc1ad034e 0x29641a883610a32 0x1b0a197c07f0cf6) (w 0x14d42a683438afe 0x544094895d040a 0x4ec2ef8617065e 0x5e402086af0d66))) (q (q (w 0x63c17a87ef02ee 0x12c26981651212 0x4ac18a8313061e 0x11e427c8015124a) (w 0x25c2cb842c862b 0xe54299853b1182 0xf461ef861e8707 0xbfc18a83830015)) (q (w 0x12c484801505de 0x63c421401588f2 0xbfc51b890909a6 0x152423c84f90622) (w 0x129453a404b802a 0x2364456833f1212 0x13e44e4804b05e6 0x542a4854708f2)))) (q (q (q (w 0x1234010878e8097 0x24240c78129094a 0xc9c00a847909f2 0x151c27c82f3067e) (w 0xc5623c80150a92 0xc5417f876b0a21 0x1b0c23c804b0a76 0x11e450985108097)) (q (w 0x23a420f89b8862b 0x11e429984f91422 0xe0c10680c88707 0x22b425283150252) (w 0x2c17f8a3d0042 0x14cc29a89c90136 0x11e427c86c30096 0x1dcc3e2404b802a))) (q (q (w 0x814453812909ce 0x13e42a288050a6a 0x13e443d42ff88f2 0x5417f804b02e2) (w 0x814453812908f2 0xc5623c84f9002a 0x228c4d48a810251 0xcfc17983110946)) (q (w 0x1524109888b099a 0x1423c84f90a8e 0x5417f804b0012 0x13e418a8469062a) (w 0x4ea18ac01508f2 0x5440aa832f0f0e 0x10409487df0d5e 0x4ac0b2818f02ee))))) (q (q (q (q (w 0x13e451b84d28277 0x5417f804b000a 0xcbe23c83150a76 0x24243f782f50275) (w 0x4a4252848d009a 0xbfc025832f02e2 0x5418a85350a92 0x228a09dc4f908f2)) (q (w 0x4ec27082f30fb2 0x4a4252848d02a2 0xcbc02681711212 0xc5429a863d0a92) (w 0x13e400a82ff0096 0x127c179401588f2 0xbb432f404b89c2 0x4ee2a6804b096a))) (q (q (w 0x81429a863d0a92 0x5c44848a2d0252 0x55c002804d02ee 0x1ce423c84f90926) (w 0x5040054171802a 0x14cc29a817b0136 0x5ea18ac5491426 0x26c103800b0282)) (q (w 0x4ea197c5330a6a 0x4a418a832f0a9e 0x124c0ab818f0982 0x5439c847909f2) (w 0x109414e413b82e2 0x8bc09d890702f6 0x8a42a6854f1182 0x5c40938315065e)))) (q (q (q (w 0x11e427c80150926 0xe0e3c486b8862b 0xc540cf857f0ec9 0x49c197854d0d86) (w 0x5c400a84790926 0x180c005431589f2 0xc5453f8128865f 0x11e427c849302ae)) (q (w 0x28b21edc0150e72 0x124c1978007041e 0x109621885a4865f 0x5c40b5832f1355) (w 0x55c18a812902de 0x1ce423c84f90926 0xdac28b4469802a 0xd8c1c1869286d7))) (q (q (w 0x158c284825f04b6 0x176c39e872f0ca6 0x1ac433d81cb034e 0x2c51e814300fe) (w 0x12d42348319063e 0x1514360836b0d7a 0x14d429e83db0d86 0x5ac0b786af065e)) (q (w 0xc540948189031a 0x12540b281710276 0x13e424981570256 0x4ee00a873908f2) (w 0x16cc1f286610a85 0x7142b385630382 0x179c3ed86650a0a 0x1a4c12f82370bd2))))))))) (q (q (q (q (q (q (q (q (w 0x67c516801d01c2 0x50e35884930256 0x50c3578141146d 0x7ec1028223044e) (w 0x8642a685330a6a 0x12d44ec8129063e 0x137c27386c10d7a 0x125428e858505fe)) (q (w 0x5439c849302ae 0x4ec26684d509a6 0x84a0a1c4f908f2 0x5c6093813f1502) (w 0x19ec52c81cb0ebd 0x125419787ef00fe 0x54249812b0e72 0x11e409d84cd09aa))) (q (q (w 0x16ba0e0c6af09f2 0xdc0b3825504ba 0x17b40d381ab046e 0x72c282865d0bc2) (w 0x28b451e807f0cf6 0x704146820d0d62 0x14d40fd81710d5e 0xbbc18c831f0aba)) (q (w 0x4ac24a86c1096a 0x5439c849302ae 0x5f409386bd09aa 0xcfc278819b032a) (w 0x11e409d84cd0286 0x151c4e8414389f2 0x5439c84a305e6 0x11e427c813b067e)))) (q (q (q (w 0x18ac54741438286 0x127c18e804b0252 0x1ce424981570286 0x11e409d84cd002a) (w 0x82431e414389f2 0x55c18e804b0252 0x133400a87390926 0x50c27c84790276)) (q (w 0xbbc2a387468097 0x128c179417189f2 0x4a427381711182 0x55c04d82090a66) (w 0x133400a87390926 0x11e427c813b067e 0x15720a1c04b0286 0x13c20b8c12909ce))) (q (q (w 0x128c0b881270a9a 0x50c29a863d05e6 0x4ec266833f0096 0x5439c849302ae) (w 0x1aca00ac4f908f2 0xacc162804b8686 0xf5c2bc86c08277 0x9bc22e4143879a)) (q (w 0x706137857882e3 0x7161eb83df0d35 0x71435083d90e11 0x1bdc1f586988413) (w 0x9761f5869284ab 0xdda17fc09b042d 0x1bfa18ac2ef05e2 0x91a104c20904aa))))) (q (q (q (q (w 0xc4c44b432f8452 0xb1c1734383878a 0x1140da43db83a2 0x91c049821687cb) (w 0xd8c4ac44698496 0x43c082867b0d46 0x140e0bb876e893f 0x15a1f2c3e50371)) (q (w 0x22d41a743498692 0x19ec52c835f0352 0x79409445b58d5e 0x1afa301c1eb0bb7) (w 0x187e35d860d802a 0x15e42b983a71361 0x5740ab81b88c57 0x1a6617c87a28cbf))) (q (q (w 0x1a861e685790411 0x10223afc17510ed 0x263a3b5c2ed05e2 0x116438e476f8752) (w 0x1876279861c8e3b 0x23722e9c4fb0ba5 0x71412a478989ea 0x9562a588d0838b)) (q (w 0x296a3c7c4fd1429 0x49c3cc47df89e6 0x140e27d85028f33 0x14e2421c4f312d5) (w 0x1403644418882 0x1154411406b80d6 0x14e6222897a80db 0x261a3a3c4f90e8d)))) (q (q (q (w 0x1741a84823888a 0x14d2445c2f906be 0x1f4231ec63d0aba 0x11e445547d189fa) (w 0x1f8417347398e72 0x22ae1af8690914f 0xb9a33cc35f0cf1 0x20bc47248b384ca)) (q (w 0x234617c8480916b 0x4a246cc57f0e01 0x52246ec26b04ca 0x92a472c217000e) (w 0x4fc5424907802e 0x124365490b8496 0x123449284b49227 0xbe41ae8350896b))) (q (q (w 0x1ae408a867a924b 0x258e1ae836112b3 0x25ae38884970e35 0xbc41d0837708e5) (w 0x1340bd43a185de 0x5ea4b7c4cd0996 0x1f14484804d0312 0x261e117857292f7)) (q (w 0x1b024c7c3610d0d 0x26a624a84970ae6 0x26c6266833f09e1 0x1b1a44ac8950925) (w 0x14f43a149b982ea 0xdae276836a9393 0x3124e8c3a3078d 0x5ac41a49d98122)))))) (q (q (q (q (q (w 0x2856021829e9427 0xad4516c2b30251 0x296e0f28170946f 0x1452547c0bf0491) (w 0x115c2d54a9b897e 0x2a8627685a4953f 0x2a8e27685570071 0x255a552c18f0535)) (q (w 0x4a2553c5b102a2 0x74422e4aa98402 0xe8e1d1855a9557 0x158a556c1d705cd) (w 0x13ec3634aaf892e 0xe3c4484ab182ea 0x2ad6074842a9567 0x1f5c55bc75d0015))) (q (q (w 0x2aa415f829e9573 0x13dc0f081b69577 0x2aee55d82a2957b 0x134255fc0650375) (w 0x2aa24c2c4cf130a 0xa8a560c1e303d2 0x2b161248ac38122 0x8344ab801d0491)) (q (w 0x4dc5548248958f 0x29b42d54ac9803a 0x29b634983df07d6 0xf1c1e583111049) (w 0x5bc3b08798904b 0x245435c4acb856a 0x15441d28574959b 0x2b4605d80e0959f)))) (q (q (q (w 0x15e2483c019120d 0x31a569c319062e 0x2b5e1fa8ad5880a 0x156e10682010ab5) (w 0x2b1256cc13d0375 0x13ec3f74ac58416 0x6542664adb8eae 0x72c33d4add9362)) (q (w 0x2b86060824895bf 0x1d12571c13f048d 0x4e4554474b8e96 0x2252572c2490496) (w 0x13242164ae78272 0x254176853b08a6 0xefc23580c70812 0x27b445b445381ae))) (q (q (w 0x114c2d58179116f 0x7042b983a713d2 0x55c09b82b9056e 0x4a413582970492) (w 0x1afa229c2b50566 0x5e445b8ae98afa 0x1ae245bc2490d86 0x2bb621d8aeb88aa)) (q (w 0x29b424b853d0e95 0x27b405b86bd0a6e 0x12fc440800b0a2a 0x15f435f863d08ea) (w 0x1b0c22986c1116e 0x54409b812b0572 0x92409c86bb02ae 0xad4159812904d6))))) (q (q (q (q (w 0x3b40054453852e 0x92422982a30122 0xacc094813704d6 0x255c5744453856a) (w 0x9ac15c86c308a6 0x114e15a82b30252 0x114e22982b90fa5 0x12a43a5c9eb0381)) (q (w 0x1adc23a89ca916f 0x14f42af83d708fe 0x1fbe3f780688abf 0x19d2365c0eb0d95) (w 0x12f424186cb0faa 0x4cc03b87ef08ea 0x1d9453581b70256 0x1aec28a828d0d5e))) (q (q (w 0xacc09481eb002a 0xbe42414077856a 0x19d600a86bb08ea 0x157c042c2f90109) (w 0x19d406486c10a82 0x1dc097893b0d6e 0x14f435f80150d76 0x145426a85950afa)) (q (w 0x7ac22986b1054a 0x19dc15a82b30252 0x19cc31687230c42 0x10ec1aa84630c5e) (w 0x1a8c15c86c30d72 0x15040424077856e 0x24ec35b83d70ac2 0x128436086bb0afa)))) (q (q (q (w 0x1cbc03b84950952 0x18b431886770c42 0xacc094835508c6 0xae4361843b056a) (w 0x1de35c82b70d46 0x43c33d835f0109 0x159c2a0825f0d26 0x1884339872f0b2a)) (q (w 0x18b431786310cee 0x24ec35b83d708c2 0x1354360857d0d76 0x145c24a84a90942) (w 0x1ac415280770a32 0xae4361843b08a6 0x4a40f582b70d46 0x13cc35c82b50566))) (q (q (w 0xbe438e86b680ef 0x15e424a848105ea 0x23bc24c847e8a83 0x3cc513809d08ea) (w 0x1a4c41680e3052a 0x1adc1c783fd07f2 0xf3435f82a5010a 0x27c12981fc8933)) (q (w 0x175c34985cd0006 0x29640308167021e 0xa340d581a7006e 0x3cc04383848007) (w 0x18fc04f85e5073a 0x43c23b82f90d26 0x13fc33d847f0902 0x136424c80030396))))))) (q (q (q (q (q (q (w 0xd742d4814d0b0e 0x172c2f086310c5e 0xf3431086770c72 0xacc094827f0a82) (w 0x22643168723056a 0x1afc27d86af025e 0x10ec03b86bd0afa 0xa9435c82b70d46)) (q (w 0x114c35882b90d86 0x165429e89a88007 0x15041e68003068e 0xad4159812904fe) (w 0x1abc097857d0d7e 0x19cc316872309f6 0x114c35888990c5e 0x10ec03b86bd054a))) (q (q (w 0xadc35182b90d86 0xf8430040038d72 0x18d426b847f07ce 0x1f6c00186c1092e) (w 0x226431686330e46 0x13ec357812f06ba 0x1b0c35c843b0afa 0x1af415b86a30572)) (q (w 0xe22986b100ee 0x182c4b8849509ad 0xf3c1ea86c10d26 0x3c1e683d707b2) (w 0x1f6c49d86b705f2 0x18b4319857d0cee 0x1ae421d835d1132 0xadc35182b90d86)))) (q (q (q (w 0x1aec00180770d7a 0x1de2be860c8007 0xe15c86c30006 0x21e2b989e90af1) (w 0x97c1ef80b10e4d 0x23f44b28128813f 0x94e139812883fb 0x1f521c2c2bd0539)) (q (w 0xb5a026c049009a 0x16a4538439d8bba 0x9c4098824a88a7 0x8ac0a981288933) (w 0x4a226bc24d0492 0x7ac17344d984d6 0x1684287857289ff 0x158610182468abf))) (q (q (w 0x161e12580bb0231 0x4a22afc55f05cd 0x79427f855f0aa6 0xb1c09444ff85ce) (w 0x13fe27f855f858a 0x1f7a2ebc5450ae5 0x13fe27f81eb0952 0x25722f2c36905e5)) (q (w 0xae414d460b89ea 0x19d627987f28c5f 0x13fa393c2b90b41 0x15ac3ef47318e62) (w 0xb1c0f284ff0b42 0x4622b5c4df0e62 0x1ef40d447318892 0x209c41284288f7b))))) (q (q (q (q (w 0x1c723f7c459071e 0x1c72189c3130636 0x16b218bc30f062e 0x16b60d581a7006e) (w 0x11fa38ec0bb11b5 0x10f228fc5630a3e 0x5bc52147538ea6 0x257616089a68fe7)) (q (w 0x91a4e5c1c905b5 0x2e447649eb84de 0xdec395800a91db 0x91c124801d045e) (w 0x1c1a4f6c229045a 0x15f43834a438b02 0x178c3304a6b8e16 0x1a2c33e86f08bc7))) (q (q (w 0xa6c11f81b48cc3 0x1a2e10685368cfb 0x13cc26f81ef0a2d 0x29c62be86fc94db) (w 0xaba2ffc4330bfd 0x5d450042ab8556 0x6160c28462855f 0x182201bc03702cd)) (q (w 0x6aa219c4370866 0x221201bc1a7006e 0x10dc2ff488587ce 0x2bbe28e84688bff) (w 0x12d238ec32d0e39 0x1412578c48d0cbe 0x1eca2b1c5630b26 0xe54403459382f2)))) (q (q (q (w 0x2bce0bb81b68f67 0x1a9a57aca3d1129 0x12742b94af78876 0x2bee202857495f3) (w 0x10f226dc5cd09b5 0x9e42ba45cd839e 0x88c3e04afd8a92 0x12843ef4aff844a)) (q (w 0x118c26a84249603 0x17ec3ed87810a0e 0x10fc47b44258bf2 0x2c1620985369607) (w 0x10a2401c2251005 0x14f43fb4b0788aa 0x2c2e2a285a29613 0x221a3a0c35d0e81))) (q (q (w 0x14f4239859f06aa 0xd141794887879a 0x182a3ecc5170fb2 0x143e23c897b0a1e) (w 0x2052305c4791009 0x17924bdc4f510de 0x13cc28b890304aa 0x26c10945e589be)) (q (w 0x137c2798516961b 0x1f661d287d8961f 0x2252588c4e5105d 0x6542674b1388f2) (w 0xda42264b158312 0xf9428688da86d3 0x113609f8a2b048e 0x14365428229150d)))))) (q (q (q (q (q (w 0x2c5e116822b0b41 0x2c16102854d1609 0x23ca539c3e514e5 0x2dc0054b198c3a) (w 0x175c18d87a49637 0xc6c2ba47a58f62 0x2c764b985530962 0x1fda0fbc3cd03ed)) (q (w 0x8144864b1f8862 0x2262590c479121b 0x8ac1234b238862 0x12ac1794b25844a) (w 0x26ae10789aa8957 0x2c9e2a884b91289 0xb62315c62b0a29 0x16243c84b2984b6))) (q (q (w 0x2cb60ba81b69657 0x4d415d82bf0251 0x5d436981b5053e 0x26e215dc35f14aa) (w 0x26e612d82d9054a 0x1cb433b82bb0d6a 0x16c52f86390c5a 0x40215dc6c101d2)) (q (w 0xf5c36043498692 0x47459682bb165f 0x1fc60e387f08577 0x2cb62fd878114bd) (w 0x2cc659687f10d69 0x2cbc3608b338d62 0x1e4a15dc2bb0d5e 0x119414f8639054a)))) (q (q (q (w 0x3a40de835f02ea 0x2cb416e47938d9a 0x6f43c986b504b6 0x1e4c59986ae8f27) (w 0x47415d8b2f0d82 0x295403b86ba8577 0xd7c232862d0cee 0x6dc0b98ab88f27)) (q (w 0x1e4c02d8a590d5e 0x2cce09e8a728f27 0x25023c9c7930d85 0x1ad24a0cab902e6) (w 0x1cb44a082a505b6 0x25060de8a5f0c72 0x297e0f881891575 0x297c0a887d3048d))) (q (q (w 0x2cbc3c9894101d2 0x1e4e33d811d0576 0x40215dc2bb0cf5 0xafc55d818d831a) (w 0x36408e812901d2 0x1e4c15d826704e2 0x1e4e44686a28577 0x1ac24a0c0eb0015)) (q (w 0x297e1eb879304b6 0xa74151818b05a5 0x1b0452f86c29573 0x297e15d81030d6a) (w 0x2aa455dc0ed0545 0x6ec0db813103a6 0x1f5c005817300c6 0x27bc0054b2f8eba))))) (q (q (q (q (w 0x2cd6091884105a6 0x1454242871d0495 0x5bc18e898507e2 0x1c4c59a8aa909c6) (w 0x12163eb820d0402 0x2ec38ec1790015 0x1f5c24282490546 0x2cde563800a890b)) (q (w 0x121435f8b3981da 0x27d40de81c90afa 0x2cbc35787d70d46 0x63c14f448587ae) (w 0x1f7259dc199165f 0x5e414f82d3065a 0x121624286c2967b 0x2cfe56388810015))) (q (q (w 0x2cfc38bc57d0e2d 0x40c242871b0fae 0x2cfc59c8716967f 0x1f5c08184850e36) (w 0xaec52f86b5090b 0xf5c12787928e2f 0x1f9455c47938d6a 0x1b043c986c294bf)) (q (w 0x1ae415d81030e2e 0x1c5e3ab86ae8577 0x10b23c9c1c70fcd 0x173435e4b39872e) (w 0xbcc33b84a70ca6 0x10b41918327069a 0x15d424a85470a5e 0x17361af83cd0286)))) (q (q (q (w 0xc8c310894b0859 0x21f6232887d0c5a 0x1d941528a590f25 0x1734151829d02ca) (w 0x3a41af82f910fa 0x15f403b86bf0d76 0x40c15d828d0cf6 0x3a40c6829e8b9b)) (q (w 0xa0c06c8129057e 0x1b0c15d85cd04f6 0x3842a3808c81b3 0x108c3ee418d8aea) (w 0x1e4e17c87ea8b9b 0x1aba43ec02901c1 0x1f74169494b8392 0x138435e4b3f8536))) (q (q (w 0x15d41e68969001e 0xa6426984cf0a5a 0xcd426d44e18a3a 0x22642ca8251037e) (w 0x21cc16d80f508c6 0x1cb42e587810ce6 0x120c326864b0c8a 0x1d94094812f029a)) (q (w 0x11d429e8b3f02de 0xbe4270853b0a6e 0xa344db80770d76 0x1a8c1588aed01c6) (w 0x108c2108ae90d86 0xec41a9414d8d86 0xd4050821b0f2a 0x171402880010066)))))))) (q (q (q (q (q (q (q (w 0xcd42ea82eb0b7e 0x1e0407980f508c6 0x17ec0be86770b92 0xf541e785f30bea) (w 0xa0c44688730252 0xac40a6824f04f6 0x1b0c3518aed0d62 0x334071811d00de)) (q (w 0x1332000c0d90576 0x5bc14f80338332 0xa7c51182a2806b 0x5d455f405182ea) (w 0x14b44b4857480df 0x6643ee84cd064e 0x28655c829f05a6 0xbcc07ac4ad0af1))) (q (q (w 0x10b419389690437 0x1af2175c5470a5e 0x15cc1e684a9001e 0x29fc09482eb0aea) (w 0x15f435f8ab90142 0xbae03b86bb05f2 0x15d41be83cd0c45 0xbe41758549136e)) (q (w 0x15f403b86bf0d76 0xbae00080d90576 0x4bc005806f0d5d 0x1aec59e82110256) (w 0x179c03b86bf046e 0x1a8c439811d0be6 0x9ec55c81fb0afa 0x36415d82eb049e)))) (q (q (q (w 0x10ec35140018002 0x1bc00086b080df 0xd6c3d1400181b2 0x25a211bc2f707aa) (w 0x436142eb864e 0x2c0128ad08003 0x1f5c2ba855b075a 0x35c2ba42f784ea)) (q (w 0x2ae414e8249045e 0x2104452433584ea 0x2c4c284070802 0x834100829905ee) (w 0x2a1d8c2750fae 0xec412484018176 0x1f5c08e80ed0846 0xbac3ee43b184ea))) (q (q (w 0x2cf40b782f7053e 0x80459a8aa9023a 0x9d43eb83b1066a 0xaec06c800105d7) (w 0x6da000c6b90d6a 0x1a3a06cc29f05c6 0xaee41b846107ae 0xbde355867913ad)) (q (w 0x10ec38d88ab13ad 0x1d4215dc2bb05ee 0x1f040ef8aff04fa 0xa6c27080d885ef) (w 0x16c35787650646 0x19dc52a888b069a 0xd7c17c84630c5a 0x1dc2be86bb0d7e))))) (q (q (q (q (w 0x1b0c001806f0cf6 0x43c082828d0502 0x1af417b829a81b3 0x222c31a86af0eca) (w 0x1184316867706be 0x19ec03b83d70d76 0x1b0c00186c100de 0x43c082828d01b2)) (q (w 0x11740c4884880df 0xbde1bd812881b3 0xa7414d80bb0f85 0x1f5c00187d30492) (w 0x1bc000433584da 0xdee50c870a8003 0x1242000c0010d71 0x25a407a43b1894a))) (q (q (w 0x111c22182070252 0xa7c2be8a7f0d7e 0x1b0c08e80ff01f2 0x189c3e5854081eb) (w 0x8f42f485eb0c92 0x6f43f1444385f2 0x25a44fa800f068a 0x2b40c683cd0e42)) (q (w 0x1d94012812f0886 0x8440508b3d0016 0x1afc35d82f9040e 0x534351857d00ee) (w 0x10c414680f50206 0x1ad436181fb0002 0x26e435740a18d62 0xb7433d8b31037a)))) (q (q (q (w 0x18e4351872d0206 0xf5c12d8461111a 0x1ad435880a10d82 0x28600084310d86) (w 0x3d607f80f90539 0x1afc0a6c57d0d85 0x49c4288537031b 0x104c20b8ab9053a)) (q (w 0x28600080a101ea 0x110e07a841714bd 0x1abc31c872d1371 0x1b041eb8b3108c2) (w 0x29fc094828302b2 0x40c07c829f0cf6 0x1ad4361843101fe 0x1af44e0812889b7))) (q (q (w 0x118c44c828306aa 0x17ec1eb87810d82 0x4743518873111a 0x1b0c35a86b109b6) (w 0x28412784430446 0x156a050c0010862 0x1f4c05044db8752 0x474175848489c3)) (q (w 0x1ad427080f50886 0x1ae403780010142 0x1be18d84088003 0x2862ba8573074a) (w 0x3d625481ed0a31 0x1a52175c1d3036d 0x1a5a221c7e913ee 0x1a4a242c7e9103a)))))) (q (q (q (q (q (w 0x5bc18e44e18162 0x76409881b88a83 0x16fe10686be8a8f 0x17162a9827b0ae9) (w 0x28c08084e500ad 0x169410a818f0012 0x24c07040a39616 0x1ec42a88215011a)) (q (w 0x1714014828310ca 0x4a2014c5c50252 0x17a616085cb857a 0x4a2311c9b30c59) (w 0x2a9231ac27104ce 0x27b42d046458582 0x18d41244679857a 0x14f421888828c6b))) (q (q (w 0x1aae2d085a50d2b 0xa723a8c9f30535 0xb0c07489770146 0x28e08e8a010892) (w 0x1ec424a83cd068d 0x1e562a284d50ae6 0x63c4d68417053d 0x63c4be47cb8582)) (q (w 0x25a401447e3824e 0x22c416084450fd3 0xb044a7481d94ca 0x17e43ed889a906f) (w 0xa72428c1c905b6 0x1452445c5a5082e 0x7b62d484a903da 0x1af23f4c4e50fd1)))) (q (q (q (w 0xa41c580df0f2a 0x37e08185450f96 0x37c3f482c10fc5 0xd7454640df8206) (w 0x1af43d087958392 0xa41c583cd080e 0x207410a80eb106e 0x1abc08180df06e2)) (q (w 0xf3c21c874e8053 0x94412b82ad07aa 0x1d8c16d84651132 0x197432d872d0f02) (w 0x1af40e4835d0a0e 0x37e26a86450716 0x142423284950285 0x17e42fd87db0f02))) (q (q (w 0xa0c0e4835d05b6 0xb041c581290d7a 0x37c1b8888b054a 0x1ad435886a30052) (w 0x405181030d72 0x2cba014c6af0b52 0xb0455040a38582 0x1a3c12d867e81bf)) (q (w 0x1916260842c855b 0x168c14e85a50be2 0x17c622482c301d2 0x1e5435e465b9402) (w 0x1d8a3e5c3d70e9f 0x1af40e4835d084a 0x1f2a212c6b104b6 0x1f8e36084250b3a))))) (q (q (q (q (w 0x12541aa87490a31 0x1cbc3c0856708ca 0x96c16c85f70bf6 0x1f8a3f4c3d70b52) (w 0x23aa3f1c6af09be 0x96c3e582d90862 0x10c454647cb87ae 0x1b540e4835d10aa)) (q (w 0xf5c21282a50f96 0xaf43f444258d82 0xf5c12d86ab054a 0x1f8c21286c10d62) (w 0x47435c86b50d5e 0x16a400080290cb6 0x169440786448053 0xb0c07485a31616))) (q (q (w 0x226a212ca010892 0x12b44de46ab8392 0x17142bc85750252 0x9d427384e512d2) (w 0x2ec0b688da8b8b 0xac25680e11552 0x9d44b482f30af2 0x11141d4829f0156)) (q (w 0x16942d0888b082e 0xebc13a87d7084a 0xcb4267402b86e2 0x14240fb84648753) (w 0x17e42fd87db0f02 0x7de0e4835d05b6 0x4a236ac5a90751 0xb040fb86bd03da)))) (q (q (q (w 0x17141b8802b054a 0xae35a86af04ea 0x1ae20f6c5930015 0x1f5c212811d0056) (w 0x41d7802904ea 0x28c3d7402b8b52 0x28e14e8129041a 0x2c012890700fd)) (q (w 0x1d842ac82ef06e6 0x37c0cd84ef032a 0x168c3eb8127031e 0x2b2400540258b4a) (w 0x94200824b031f 0x963eb841701da 0x80405188410e39 0x1f5c012829f053a))) (q (q (w 0xa54471800a804b 0xd5434c437381da 0x54409c807f0d76 0x4a41eb8041008a) (w 0x2b406986c10016 0x255c56382490546 0x134a020c7d7041a 0x210409c847b10be)) (q (w 0x1f5c2d4824b0252 0x11614982bd0582 0x1b542ce84df0e9d 0x2ec360800b07ae) (w 0x16a40008293008a 0x1c7415140458fae 0xdcc020804511c6 0x1abc01282c1057a))))))) (q (q (q (q (q (q (w 0x1ad43eb85a90002 0x4015865b023a 0x9635c80290b52 0x28c094841712e9) (w 0x9413882670bd2 0x16a400080290056 0x1aac42b8898804b 0x226442b873e8053)) (q (w 0x1060e486b48057 0x1161ae89dd1131 0x941b9c4590d6d 0xebe1d6808c804b) (w 0x109644c87830ec5 0x1b7a2e2caa90c69 0x214435e46358afe 0x22c41c582a509aa))) (q (q (w 0x160435f89931616 0x12c359811d0892 0x1a6635c80250d5e 0x1c760978a3f14a9) (w 0x72435e836b0715 0x1e4a3a7c5a9037a 0x182c40286bb08ea 0x16042f986bf0e46)) (q (w 0x1a8c153874f05b6 0x1abc02586b30d62 0x9435b86990206 0xf5c59687f08d33) (w 0x1ac4360867b0d72 0x1f8e34c86b70d5e 0x1f2c3c08b1f08c1 0x1e4436185fb0a7a)))) (q (q (q (w 0xf5c12d888d05b2 0x1ae435886b3054e 0x1f8c08186a30d82 0x9435b86af0d32) (w 0x9435946998d6a 0xf3424a89de8f23 0x1af23e5c7b10bae 0x11242a287cb0fee)) (q (w 0x47433d874f0d7e 0x1e4413a83430b02 0xdaa3a7c6af0d32 0x7dc35e838b03ce) (w 0x1d3c08186a3054e 0x1abc2d487910686 0x7de35c869904ea 0x16d234cc13908d1))) (q (q (w 0x1af42f0867709be 0x119454686390c5a 0xd0c1eb835f0892 0x4742d486c10cf6) (w 0x9435b81f70d66 0x87c1aa899a8e9f 0x1e5444284650d7a 0x10e421a872f0f02)) (q (w 0x16042fb85fb0862 0x15fc16d88550d86 0x1a8c36082a707ae 0x7dc359874f0206) (w 0x7de01286af0d6e 0x1b0c2c085e50d7d 0x71c33d86bd0afe 0x1acc0fb81bd0392))))) (q (q (q (q (w 0x1ad435c80250d5e 0x2c3c481833a804b 0x7de2d484df099e 0xb74095824f0495) (w 0x1164012421f8356 0x10d624e8578804b 0x227221cc5911655 0x16a401a45919552)) (q (w 0x4a45548384806b 0xafe15f8a628bcb 0x145a3a7c2290251 0x6723c8c9030676) (w 0x15442ba419d854a 0x1f2e25485788f2b 0x11461668451149d 0x15e43d8815708d1))) (q (q (w 0x191e2d486468fc7 0x27023f4c271121d 0x11e457347f18b52 0x156c2ba481d8b52) (w 0x57c0a9848c90af 0x16a457a48858b52 0x1f2e14187ca911b 0x226e13d85490ae9)) (q (w 0x21633b86210109 0x159a452c12f11a1 0x1c72455c25b07ae 0x234633d8a5906be) (w 0xeca475c4490b49 0x194c31080850732 0xd7424b800f0a12 0x25ba007c2f907ae)))) (q (q (q (w 0xe662d484cd0316 0x243e2998b0d0a69 0x15ca10dc9bb0435 0xbb43a3494f8a92) (w 0xd4419182f5129a 0x198e1ae84790cc6 0x132c1cc84150b49 0x15fc36d47478b52)) (q (w 0x25360c481288db7 0x249a4beca550d75 0x10c420b84611442 0x266e1638aa29327) (w 0x1ada4d9c2c50251 0x26e6316867712fa 0x6ac4decadf0d79 0x8bc29a49c18bc2))) (q (q (w 0x24845474535844a 0x2c142d14921817e 0x49c0f949dd8a9a 0x232c2d249ed824a) (w 0x27ce08780249197 0x1c424fac0bf0d6d 0x1b6438c871d0a1e 0x294c1af857f0b02)) (q (w 0x10b2287c1bd0d5e 0x1fdc4aa80490a56 0x62c3d0837502f6 0x2c3c17389030992) (w 0x1d1c2b585a903ee 0x514437452b89be 0x11ec0bd8815000a 0x10543d0854d099e)))))) (q (q (q (q (q (w 0x7942d285a10252 0x16a429582e303d6 0x1f720a2c4df0e8e 0x5ee2d484e30f22) (w 0xb8c0bd813b05a1 0x1aca36cc10f020a 0x29640f586b70a1e 0x1164012810f0d5e)) (q (w 0x43c0a286d905ce 0x160430f4145804a 0x1ac435989bd11a2 0x514357850f8d6e) (w 0x51622c8025021e 0x1ae2287c4590a1d 0x240c53e4145828a 0x43c172812903ee))) (q (q (w 0x9dc13e85a909be 0x16042bf871883ef 0x1ba42be86e48c3f 0xcec484861f8c3e) (w 0x138c28b890307e2 0x9dc13e85a90252 0x5140fb8281021e 0x9dc13e85db004a)) (q (w 0x26e20fbc025028a 0x29643a6846308b2 0x10c42ab84790d72 0x139c3a385a50b42) (w 0x9dc13e855f0252 0x51414081f70d5e 0xc2a0a2c9f3004a 0x1abc4f981450a1e)))) (q (q (q (w 0xc173414583ee 0x25fc4fd83f083ef 0x25440b784e30846 0x9dc3d585a90252) (w 0x7de0fb828104fa 0x168409482291115 0x7ac0f282b909be 0x143e012814503ee)) (q (w 0x18e410385e10ea1 0xd7c2be84630dfa 0x1a9c34286f70876 0x4a452c84590e02) (w 0x41428780030002 0x7ac0f281bd0b52 0x1abc0a2810f03ee 0x108c58a41f7804a))) (q (q (w 0x43c0f9850f92a2 0x942d4800305ce 0x1db22edc1f7028a 0x1bfc37b86f905ea) (w 0x403580230df6 0x135408780d501b6 0x133c0a384750016 0x3b44ba89fb09a6)) (q (w 0x285c22c84170846 0x1dfc4a8816f12fe 0x176c14082770006 0x7dc0a280250b52) (w 0x119439c89b88047 0x15cc1e6840713d2 0x4942d4815d12e2 0x43c13e874d14b2))))) (w 0xd7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,76171108294829648381157463),(1,123158255870139),(7,36574212409954727564599344),(10,1990887),(17,8265145747806019190937),(18,1008928924963815577),(20,4169450602750603173935),(21,508966138500882524),(25,1071980968813109418),(26,1017936123883004058),(27,91284893901607603404111910),(28,1139544862318100653),(32,105560699969583),(34,508963939007823920),(37,2064570),(38,133605092581515),(40,76169411027715291604025498),(53,343046002946005267496200506461084680200239),(54,15101214925),(55,8597191663976556691608),(59,1892477),(66,124825797196778414036123728),(67,9298280542513306992820),(70,116560246309013),(79,4464580488031405129753),(80,75264635291046463315312792),(81,626472620216036571570293244058),(100,1121530463943147702),(108,869297544769151130),(111,1139543211641364653),(119,914332989407846546),(122,9187564047073396727953),(144,222104838832168),(157,12953559221),(161,1044936275129999447),(162,8265145750005579366553),(166,2064499),(184,9187347846252058771629),(189,72846045777533062220193936),(194,61151627521332319459810089664795770952),(198,2064626),(199,56524071293056340049674378),(206,8707655931444491026493),(224,1121523865061171383),(226,1008923974476701785),(246,103366643564678),(250,1080969475564880016),(251,8892339572452296605849),(254,8781492453932635881642),(260,1117015867252736089),(269,626472924366146531820909822121),(271,792372905794208187097280798734),(272,1139534415682797776),(283,53332153016342),(297,1121498024323219628),(298,139104530301141),(302,83571004678233),(323,1116998273120780461),(340,1134992872366907451),(341,1842040971433844776),(342,9150404794861318774800),(343,139100771704989),(349,106394770402078996147478615),(351,842268248611438731),(367,8523265060698026549423),(373,8781438404139701903502),(379,1103484724587069579),(381,8523395679932774949014),(383,1089987120784113843),(385,76171182140342293014855834),(387,8486502191235264069766),(389,138553499009120),(393,133606300901577),(394,131955691233424),(395,133605092892873),(398,132506319167658),(402,101716839465128),(407,1103483076057931942),(408,100948737410565600262553670),(410,9298167925581567942809),(411,133605428494551),(413,1008921229120831632),(415,130857051988138),(417,2064443),(419,508966138500882520),(420,4807475826508591366795195292188810),(435,123709286916241),(436,132505379938449),(437,1139543212849234093),(438,130307766091985),(440,1139547610761617589),(441,1826902),(444,131956429430928),(445,1135030263682064480),(449,8597218688323234226386),(450,1139513522210095258),(453,139104932995244),(460,8707881138914925691054),(462,19647258430254539801411598),(464,72543851211628798608564368),(465,1135041812513841332),(468,130857722790027),(471,134702188167317),(472,9187550532425552830630),(477,72544035688075628399886410),(488,4464634531228745654297),(493,1139516820946280621),(498,1071953480082833547),(503,136903762043084),(504,74962293218737005958398120),(512,824242854582960266),(517,1117015867454570648),(519,36574175471422335386845231),(530,4169401060404111015983),(537,1837537373954220104),(538,1121528813870317752),(540,4612231005115496538168),(542,1657386792259026961),(544,9335147000266197999803),(545,1116992773347090489),(549,1139544312227045589),(550,8781690611767021273263),(551,139103053611165),(552,139101979648157),(553,8523413698176957669511),(558,869297544769175725),(564,8929061902373466046630),(567,34155991790804699544371238),(578,1116998270905163831),(588,824254950418882710),(589,999917328803635350),(591,12987377106740635902049),(597,1085495617529675945),(601,626472622171621152804904214728),(602,74962256325246109491724454),(619,851280946833752214),(620,869296445190471852),(621,9298262516566905512115),(624,83568722632727),(629,999920077649698973),(639,1139547611097211064),(640,8486511180284925698087),(641,129754184671371),(645,1982523),(646,623997044361407791257462661287),(647,8781654587918073077933),(648,1523837),(655,931039112868091513011654033446),(658,93696068076206599713513494),(661,42041723982076986868729931449683525776),(666,133605830926517),(668,139103389196475),(671,138555109056627),(672,132506319282349),(675,8781474434036165386382),(683,9150688575525389566132),(685,9298262511619103187123),(687,139101174472872),(688,828762948898177171),(689,7627097172625338603273428251639856),(692,133606166700233),(693,139104932995265),(705,217711624732730),(707,67706635124488360642609287),(712,69520134538887693346373800),(713,12617998475),(726,6125438744705404038538038238920710),(727,164380478373928),(728,73450729886136926427529384),(729,224853617901608),(730,827035228923728052400287391792),(731,1445717610041311280),(732,235851754471504),(733,3547451),(734,436897547735842830),(735,102816619585650),(736,3318029),(737,3547409),(738,6899906536868456636566),(739,3547417),(740,3416349),(741,1139514622124327080),(742,1071979319545667739),(743,11806425149669825175577),(744,3252579),(745,129755929600175),(746,218258695880776),(747,1139547611231748280),(748,1445681871819456550),(750,1445681871819423758),(752,3547439),(753,3055923),(754,9334894775044209442970),(755,3383607),(756,139100906021032),(758,3547447),(759,13872496542762075086873),(760,1139547057717338269),(766,4169432579004432842800),(767,1824026575072108616),(768,513464788983578696),(769,132504104632497),(770,1441187618846343197),(771,1035943925054292115),(772,224306009833544),(773,1139547611231740086),(774,1892466),(775,1837652272113909830),(776,3023183),(778,3481935),(779,3514703),(781,4169450593402942357552),(782,16175087821),(783,16913416378),(784,3383639),(785,1589827849979445286),(786,96218408665227),(787,3514711),(789,9187564047075007463600),(791,1139516821147631786),(794,123157785583712),(795,1139544861982859464),(797,133604824416456),(798,9298276039463032750258),(800,195164521971718),(801,2941281),(802,1067474072060125338),(803,9335137991416534663313),(804,3481959),(808,16175128798),(811,508960090112999438),(812,824256049930616982),(813,139104865443997),(815,1071984816164249742),(816,8855301942176215605295),(817,454659117918880305146102772894922527481870),(819,3088737),(820,596759038729620380977033912376),(823,1139540462862344379),(824,828762948696940713),(825,3416445),(826,139104396001450),(827,3383631),(828,1139540460647669941),(830,589316285113278448538756702378),(837,1099011913835569335),(842,9039899958162292932664),(844,73148535320217816925634729),(848,8560298174177856389209),(853,13577312604388260847663),(854,13208413754460270542886),(866,1139516821147066461),(867,8781496958631842013354),(869,8781492448984833540251),(871,8781496958631842013357),(874,129757338747019),(877,105565599539264),(885,1035945574924869696),(907,102815478431790),(910,31133049948863736691679246),(911,8264925050529462878257),(912,14832836817),(913,3383655),(914,2941249),(915,1139544861982597307),(916,783720353071489158),(917,846779546229465235),(918,3547457),(919,3449209),(920,1139533865859350672),(921,4464634540573453680696),(922,4464634540573453647920),(923,3088753),(925,119311441690777),(926,3383599),(927,1657386792527921249),(928,4464621029226963206169),(929,4464634536726706651192),(930,13872496542763753201752),(931,9335115475068873293998),(932,132503232192657),(933,623997044361371742119478616244),(934,131951059804241),(935,134702188298408),(937,4169432570757491589137),(938,4464634540575601393744),(939,102816082608270),(940,11142297321521979711530),(941,103366643630123),(942,828762948495417479),(943,134702725243055),(944,1094478076094898346),(945,1441214007528063023),(946,11476090926),(947,4169450602750334599185),(948,8191322754810400415879),(949,1008925627905581208),(951,134706416558269),(952,837771247731761298),(953,139104596893867),(954,995401079087431744),(955,139104396050640),(956,1121523864993988761),(957,1139547611231568050),(958,1139543212849643722),(960,3514721),(961,2892097),(962,176478126571600),(963,2744623),(964,1121528814205984976),(965,106115288629401),(966,8781690611216795689130),(967,1040428282691272873),(969,13208332681419566800943),(970,1139547609419653304),(971,2398324453952576495638),(972,1139547061408456877),(973,3449175),(974,3088727),(975,7895602824300059607054),(976,16980353224),(977,3579064714900986707990),(978,76473745663680668939780273),(979,9187573042176412975271),(980,9150593972441799458873),(982,106114953126063),(983,9335169527061367193780),(984,1139547611231617208),(985,1094496770007195795),(986,869297544769192109),(987,1139516821147631770),(988,1139516821147435059),(989,103366643826827),(990,1589797059895312398),(991,1071959527463968934),(992,1085473625686343855),(993,94018647244934),(994,133606502359210),(995,2398346971951317434382),(996,2892111),(997,1121528812863299737),(998,1139547611231748312),(999,3579060207452397428761),(1000,1040432130981970062),(1001,16912933043),(1002,133605092835482),(1003,842274297670213779),(1004,8892402621749917253808),(1005,3481969),(1006,130855441244333),(1007,139104396050608),(1008,1116994424628682904),(1009,626472923480504640305651679401),(1010,102816753819802),(1011,2398346971951317467150),(1012,1040432130579177622),(1013,13208332681418425950255),(1014,72846562344933164576014480),(1015,133605092442262),(1016,1085490119702847633),(1017,1139541562776576173),(1018,103674724075314193145274424),(1019,139104597450972),(1020,105561236906039),(1021,1139532765609935048),(1022,34156139369243293977493518),(1023,999917328333758611),(1024,1117027414004408500),(1025,139102986346675),(1026,1139547611231699126),(1027,999920077649698963),(1028,1071960626908471438),(1029,1071952929991499918),(1030,9335169527061367455956),(1031,1103514963975757970),(1032,139102986403949),(1033,139102985756733),(1034,1085497268072218825),(1035,8892118868581959295122),(1036,1818799),(1037,1139544860908855483),(1038,73450766941771153106346118),(1039,136355885326525),(1040,824256600088977543),(1041,1139543761531543739),(1042,8191349782456284315798),(1043,122059885224090),(1044,123709622509772),(1045,7084401006900703273116),(1046,999918428382363802),(1047,136904298930380),(1048,623997044361407791259610415304),(1049,13872496542762007986201),(1050,1085464278964977830),(1051,139100771688602),(1052,122059885076619),(1053,1035929630799093894),(1054,69519986937908557633470598),(1055,8486326530506415587462),(1056,100616656593031),(1057,1085495068646342861),(1058,1094477526070509718),(1059,1094477526070542490),(1060,869297544030929050),(1061,139104060383445),(1062,999920078119674058),(1063,1121530462131003561),(1064,4169450602748791193647),(1065,119311374540934),(1066,3579082729848245289008),(1067,623997043402050974995499638963),(1068,1094496769738989718),(1069,139103120760986),(1070,1139532765811146906),(1071,13624295558),(1072,1585320401323089945),(1073,139104597319868),(1074,136905573990569),(1075,999917328870744214),(1076,1080982122229792827),(1077,1094498968359362743),(1078,828762948898046099),(1080,134156727935186),(1081,1441220604597829661),(1082,1094501717608415436),(1083,134702725243050),(1084,139104194674893),(1085,130857051701387),(1086,65288783422201560281809041),(1087,132507057422504),(1088,1094477526070411403),(1089,4464634536726975152184),(1090,1040455773703315625),(1091,7464553199813961816979552584138841),(1092,12322934004627232448586),(1093,9335115473417257050290),(1094,8523413698179507732623),(1095,508960090112999494),(1096,999917878962176135),(1097,15906660574),(1098,8781690634858845749382),(1099,8486502191785355919560),(1100,193521630584924),(1101,1121529912375025817),(1102,8486331036855090659496),(1103,1585329197751697425),(1104,869295345343209638),(1105,9187550532427432263849),(1106,13208337187767973240879),(1107,74960522106096258035064984),(1108,1121498023584923801),(1109,113643491624268673533354039),(1110,8781695141208057888968),(1111,1121530463808970968),(1112,1139547611231781084),(1113,869298094457921712),(1114,9187577550725185020087),(1115,5111783787408689352836095596200105),(1116,1139547611231781064),(1117,1080992019110232231),(1118,1121529911972389045),(1119,122060556353741),(1120,9298276039463033012434),(1121,1441218405574606873),(1122,1121530462735163576),(1123,1974494),(1124,999914579554689163),(1125,12987647368352238411856),(1126,9150670557827942711496),(1127,1076485120411271378),(1129,36574175471427284195876889),(1130,4464580488581832212536),(1131,851278747542053002),(1132,138552827101243),(1133,98416425255046),(1134,106115288719532),(1135,4464634531777360658457),(1136,1085473625619234989),(1137,101167352135815),(1138,599232499111751435999570624679),(1139,1094505566838505638),(1140,1892574),(1141,139104060145821),(1142,118207768879242),(1143,37783101318056363772248104),(1144,103916265373864),(1145,1139547610761756872),(1146,1612345848116297815),(1147,139104395952309),(1148,1094505566905884838),(1149,103915929870504),(1150,102816753819818),(1151,8892402627248079315142),(1152,1085498367919333575),(1153,1085498367919333552),(1154,9298276039463368556754),(1155,101167351849095),(1157,75264635363083714307678358),(1158,1139544311555612853),(1159,9003105606937009897652),(1160,15090940898555117887506),(1161,8781442908837834277003),(1162,193521630584920),(1163,3579082729848245289016),(1164,8966117537701804040345),(1165,122060556165259),(1166,120960373448843),(1167,12322785370994309783570),(1168,534855084556336815274632355976),(1169,12618099930801560543254),(1170,12322934004627232448526),(1171,1139516821147566234),(1172,139104395952316),(1173,1139543211641413819),(1174,1585335794821431325),(1175,596759038729228549667041058872),(1176,1089975025887764626),(1177,8929066404872709161106),(1178,8191327264457543041159),(1179,9335137990867450216649),(1180,139104395927753),(1181,1949911),(1182,1974487),(1183,1139544311555645621),(1184,102814740201606),(1185,103366643654795),(1186,8929224051753341321418),(1187,133056008208589),(1188,1540287703315832914),(1189,95665095450673),(1190,98967926169768),(1191,1121529913448792245),(1192,106115422855322),(1193,9335169527060629192904),(1194,9335169527061703000269),(1195,1094477526137757862),(1196,12952797200),(1197,1121502422705299632),(1198,1139544308938367149),(1199,8929061901822569136274),(1200,9335119975917305544858),(1201,12952936529),(1202,1071958427885191337),(1203,8781695141208057913558),(1204,136903761952921),(1205,9298276032309361516649),(1206,76171514204260216671240372),(1207,8781713152855103619244),(1208,1121523865061171353),(1209,1139547610493149365),(1210,139102986395821),(1211,1139547609687875765),(1212,1892567),(1213,1085497268072161446),(1214,1504328725218066446),(1215,8929070911221921120426),(1216,626471715514154437426950881460),(1217,9335061413179365482648),(1218,133056746307754),(1219,1121523863249158325),(1220,842273746773524627),(1221,1121530462130856117),(1222,842273747780214938),(1223,1008885488952279121),(1224,1139540462862180509),(1225,42041358891267413737541106994455633934),(1226,1121523865061089449),(1227,1121523315305275561),(1228,139104597115068),(1229,76473708765689469166059693),(1230,9150670557827942441133),(1231,1139543212446982356),(1232,119311374540951),(1233,1121529912375042229),(1234,103366643826861),(1235,1094478076094898349),(1236,1098979471732318311),(1237,133605830877331),(1238,139104597278893),(1239,1139547611231625431),(1240,9298240007917234651306),(1241,1139516821281800360),(1242,1094478076094898330),(1243,1121529911972421813),(1245,9335174029561080512725),(1246,131951059410991),(1247,139104597016749),(1248,15975961310911032246286),(1249,4169432588351825379376),(1250,4169450602750603296816),(1251,76473487157030168680571050),(1252,9039449585004812304440),(1253,1441214007528095791),(1254,133603213631627),(1255,8966117537701804040339),(1256,9039904513996642492566),(1257,139104395927756),(1258,1094477525197996179),(1259,1585333595798167632),(1260,819740354534367366),(1261,1121523315305160857),(1262,9335146998614648610997),(1263,4169432588351825117201),(1264,139103321948277),(1265,1139547609419415733),(1266,9335174031760506552529),(1267,1089988771796639923),(1268,1135041812513890484),(1269,1121502422369714342),(1270,1080963428250927248),(1271,103366643630219),(1272,846779546028163211),(1274,100615582834774),(1276,102816284008602),(1277,1094505566838538410),(1278,4464548965583463874585),(1279,102816485294234),(1280,139100771664029),(1281,133605831155925),(1282,8781442908838773792903),(1283,103366643802266),(1284,133606166700245),(1285,1139544860908757149),(1286,8781695141208057569449),(1287,1094478076094881962),(1288,1071952930192801934),(1289,1085464278965002406),(1290,846779545692528779),(1291,103366643761299),(1293,1139532765609918618),(1294,999914579554394259),(1295,1950085030084952078),(1298,6899906535768877908119),(1299,133605831139506),(1300,8966135551548611543186),(1301,1040432681274695830),(1302,869298644482097320),(1303,1135039063399309484),(1304,599232499111764944048062873734),(1305,1049460773398061206),(1306,1445686270402904102),(1307,106115557187752),(1308,1017935575335125146),(1309,9335169526511208620205),(1310,1071983720074961031),(1312,1657452763561164848),(1313,133055940132923),(1314,999917328065019993),(1315,1657454969026912304),(1316,599230082293228958457462407307),(1317,139103388950701),(1318,1360178899908419626),(1320,138554572750960),(1322,1504258906229702670),(1323,8781492448434943377550),(1324,9664061455),(1325,9187564022332975931565),(1326,73450730043779953600913542),(1328,127558852591782),(1330,1139547611231781052),(1331,1071980969685639343),(1332,1071959528067948713),(1333,138554707279968),(1334,1139543210836107409),(1335,67103352950441142543122578),(1336,133055269281878),(1337,71939314343690258917744806),(1338,130304208887976),(1339,1085466478122492072),(1340,132503232192687),(1341,139104060244156),(1343,11611234429),(1344,130304678682797),(1345,132506319184045),(1346,9187577558973266985127),(1347,623997044361407791257462669479),(1348,13577348635934797389872),(1349,1139516821147680944),(1351,968375087236792473),(1352,1121528814205984944),(1353,132506990485680),(1354,9335174003719671251113),(1355,139104597450940),(1356,8892344075504718643412),(1357,8892402627797902033067),(1358,9335137974922652352681),(1359,15973753047),(1361,76473708765689468830515373),(1363,73450729886136926427553966),(1364,842273747646120104),(1365,869297544769167533),(1366,869298094524981417),(1367,13872496542763753201720),(1368,103366643810479),(1369,1094496769738989703),(1370,999920077112828061),(1371,6789226074074460078218),(1373,102816283967627),(1374,1085463728873414798),(1376,7121285486199533084817),(1377,842270998262898835),(1378,842274297670353043),(1379,1094477526137757831),(1380,6899911046515666509959),(1381,9335169500120043937965),(1382,193529079799896),(1383,1139547609755197624),(1385,136903225057464),(1386,75263934283242612441890950),(1387,9187491977930661314694),(1388,8781474434036232470663),(1389,1017916331868340363),(1390,9298240007917234692266),(1392,968375087236792467),(1393,1040432681274720431),(1394,8523238036351483216022),(1396,1982589),(1397,1826912),(1399,6863017558368784269427),(1400,614090803816416128956676489358),(1401,1071953480082636939),(1403,7895909093815544946774),(1404,1121530463808970936),(1405,1121530462734844057),(1406,1121529912375124149),(1407,1085473625216540847),(1408,1139543212379472041),(1409,139104395993269),(1411,123709823795354),(1412,139104395952245),(1413,1139547611231649980),(1415,139104395854000),(1416,1139547610829037785),(1417,8966189603542111928454),(1418,130855441146029),(1419,139104060121269),(1420,9335174030111239061704),(1421,824242854582894726),(1422,626472924366146514227314466984),(1424,1139544311891157173),(1425,193528878473313),(1426,103916131229862),(1427,5132066197919072488653884682371286),(1428,1441218405574606903),(1433,71939314343690258917744775),(1435,8965959894120512241802),(1436,73148129617964379319517330),(1437,130304678666394)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574520,get4 s2574520 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574520 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ac06e812b02c5 0x18e424a85e112e2 0x10ec0e58463008a 0x1bec35387010d0a) (w 0x29642d4806b0002 0x43c13e81050e9a 0x19dc33186f880d7 0x35637e862d092e)) (q (w 0x36e01280030289 0xf340b287bd08c9 0x6f42eb897112fe 0x264c40840dd85ce) (w 0x19ec35b83d70ece 0x37422c86bd0d82 0x6f43578a590e9a 0x15f406a40dd85ce))) (q (q (w 0x1bfc21d8463008a 0x1ac37d86a70e02 0x16a43a680dd0002 0x6f452c8105024a) (w 0x36c173815d08b2 0x7dc011827d021e 0x1ae401286af028a 0x23ec0bd81288047)) (q (w 0x1dc3614045844a 0x157c022806b913a 0x94011826d021e 0x9b4112806a808b) (w 0xd3c3e4849e81ab 0x43c3a686c30d7a 0x9244718b1a81b7 0x92c2c388da81bb)))) (q (q (q (w 0x1f7419180da828b 0x1142d480d50252 0x157c357810f14b2 0x157c18580250046) (w 0x16e42ef4045804a 0x205409581a506aa 0x133c23d824702ca 0x1e8435c854d0452)) (q (w 0x16840948431082a 0x16a426f87470b4a 0xb9c0f281bd0d5e 0x43c52c806b01ab) (w 0x8c13680450d5e 0x296406a87d3004a 0x8c1368045021e 0xd3a035c6af004a))) (q (q (w 0x185c0878a590e9a 0x4ac0d585df0d72 0x1b5419180dd028a 0x7cc0c48195162a) (w 0x43c0de8a5900d6 0x1abc022810505ce 0x94011826d0b52 0x238c3dd800a808b)) (q (w 0x1ac2878aa880d7 0x1143eb8a3705ce 0x94011826d0b52 0x1b041eb89de808b) (w 0x26f435e867b0d6e 0x1f8c0b1849501ab 0x49412580d701a6 0x6ac3c3897c81a7))))) (q (q (q (q (w 0x4e452c89bd0d6e 0x11643a680d30256 0x1ae4092812305a2 0xb44087826d0a56) (w 0x9401186af020a 0x34e02281250246 0x1adc35d800f0d81 0x51635c80db8d7a)) (q (w 0x11a428e881d0bae 0x6f40f5815d02a2 0x116408282d101a6 0x2104091812504da) (w 0x34e0128023008a 0x147440e89710289 0x92c23480bf01ae 0x6f40f5815d02a2))) (q (q (w 0x49413680d305ce 0x9401180451082 0xcec177892081a7 0x134c19f85190e76) (w 0x2a2c17382931362 0x5440ab815508f6 0x2a3c12587e9041a 0x43c09185a9017e)) (q (w 0x29c20a2c26d020a 0x1c0400580ed1102 0x1f5c42085a90002 0x7b415c814504da) (w 0x11442080d30fae 0x6012802304da 0xb9a011c0d70495 0x2842d1402583ca)))) (q (q (q (w 0x462069c553008b 0x2c3a0a2c2e703de 0x152c3fb414783d6 0xe643d082f308f6) (w 0x51c1b78b0109be 0x1c4a0a3c1190c8e 0x1cac035417b8b02 0xb9c560806b8492)) (q (w 0x7b617c870c834b 0x994094826f1595 0x199c41941f784d6 0x1684218853d08c2) (w 0x93c35b84e70b4a 0x9ac1328129058e 0x1a4c13786c107d6 0x142c359422588b2))) (q (q (w 0x168433c854d04ef 0x18cc3ed850709aa 0x434983eb08ca 0x1164069427d88b6) (w 0x7a4094827d0d82 0x4640de896303c6 0x40a282e70d7a 0x68c24040d388b6)) (q (w 0x25f406d82f9092e 0x1c8c35f80150d76 0x119431685810cee 0x1b0435986bd06ba) (w 0x180c0a340db8d6e 0x157c162800301b6 0x1b041f5822501a6 0x116c0cf80010d26)))))) (q (q (q (q (q (w 0x135445c414788b2 0x1254256873f0347 0x16043ed86bf0bae 0xf341ae84650c66) (w 0x51c27f87e30d7a 0xc162855f0d66 0x67c000822501a6 0x7943f640d388b6)) (q (w 0x16a4228810909da 0x9f607c85a4828f 0x51c0ca874d1195 0x8920a3c2c908b6) (w 0x89622d819f0002 0x18b42f086770b69 0x4a40ca81470c72 0xb9c0de81090b52))) (q (q (w 0x125c4ef41478592 0x1b0435d83eb0617 0xefc1e185790922 0x1d9a1b7c24b0b52) (w 0xdbc35084491022 0x1af40a3815102ba 0x116c00086930c06 0x42433d82e7037a)) (q (w 0x170409041478592 0x6040a7833300a6 0x1cc038834f0076 0x170c33b81ab0352) (w 0x119431c862d0bc2 0x27b42b586c107d6 0x19ec1af81470432 0xb9c08481bd14b2)))) (q (q (q (w 0x34c16480f1044a 0x116c0cf80010d26 0x9a44f1403b8d6a 0x116c22c820880a7) (w 0x116457b870081a7 0x4864c6812881e3 0x4820a3c1e30251 0x408c80e901b2)) (q (w 0x48622d81a5033e 0x15f435f8a7f0ec1 0x99409486c3029f 0x1d6a090c04b0242) (w 0x18e42f081a901d2 0x67c00080d308ca 0x1d2c52c874d08b6 0x5440ae811912ae))) (q (q (w 0xb9c0de81e903d6 0x4090812504d6 0x486025845b033e 0x6060908a370095) (w 0x69609082b70095 0x4940d2800305a1 0x116c09081810246 0x60659284688243)) (q (w 0x1ad20d2c6db0de9 0x26ca01dc03b0242 0x4862a28b0b135a 0x1ec450184ad0811) (w 0x131443542198bae 0x181c04889d5044b 0x92409c82b7818e 0x8344ab8ac70b56))))) (q (q (q (q (w 0x1514050812085a3 0xb5401d88e88667 0x6544758118869f 0x266a1b7c2e703c6) (w 0x137c4b74399824e 0xad44d343c389e6 0x3a4132814488a3 0xe64554829d0252)) (q (w 0x22720a2c2b90ad6 0x2b040f9449f9582 0x9bc4ad836f113a 0xdbc2c8450f8572) (w 0x181c50e436f8572 0x22841248137018e 0xe54063452b84d6 0x2284124853b026e))) (q (q (w 0x21744f3458784d6 0x3a422484eb053a 0x8418345b58232 0x23022dcc24b0796) (w 0x130c29545c19406 0x15fc38d452b8b0e 0x257c0108a308b0f 0x49434c45db8c0e)) (q (w 0x9bc52d85908c8f 0xbbc18d896c8cc7 0x2274100874b0962 0x49445b466784de) (w 0x5e4269468584d6 0x9616380248d33 0x2a72350c38f0b71 0x16920a2c14504d6)))) (q (q (q (w 0x26fa353c55f096e 0x21a437146d9858e 0xf2c18884108dcb 0x15145424311878e) (w 0x22740a882e68823 0x155c36c46fd848e 0x85a2abc2c709ce 0x55c0a4889d000e)) (q (w 0x7042ba855308d2 0x20044e88558842f 0x181c1358b368dff 0x1314486886b0252) (w 0x83414e804908a2 0x127a262c2b90ec2 0x3e44a8449f83d2 0x2b04554811912ea))) (q (q (w 0x256c0e0815d113a 0x246a389c2b904de 0x54455447198862 0x1ce654582490496) (w 0xf3418d81a3068d 0x15142eb87b11352 0x1aec13784ff0d7a 0x12c359834f0a16)) (q (w 0x11fc0d082908347 0xa940fd850901c6 0x1c8c3ed842f08ea 0x14cc2d085370b76) (w 0x18e4316863310be 0x135406080c30a7a 0xd1c2dc875508ca 0x1acc06d838f06ba))))))) (q (q (q (q (q (q (w 0x231c35e849707d6 0x1aec16a803b0096 0x6860d186c1069e 0x93c46387410d79) (w 0x1b0416a803b0342 0x142c1a786bb0346 0x2443e141a18d66 0xc14e829b0492)) (q (w 0x2ba40d1c20d158e 0x7ee361845b0342 0x53a148c6850cc5 0x9941358129056a) (w 0x53e0d086c303f6 0x1c4c0f483ef0b69 0xae4545836f0a72 0x7ee22d81a308f6))) (q (q (w 0x125c4ef849f0cf5 0xb5401d81fb0d82 0x51435e8a8b037a 0x3340d0814f0346) (w 0xd3c35d819f08b6 0xfac38986c0828b 0x67c1a78145079a 0x53c0d080cd08b6)) (q (w 0x3360d0814f03ee 0x51600f83c110a5 0x21b20a7c19503e5 0x8bc4ad41a1816e) (w 0x3c38841f793da 0x3e2bf87150e36 0x7ee44e88e508d1 0x8a117c0cd0d25)))) (q (q (q (w 0x8e13687b10822 0x4821a3c0bf0d41 0x8c25284a30f42 0xd1a011c26d0bae) (w 0x13fc011412184da 0x48435b402384da 0x36a1a3c6c107ae 0x8c46383470242)) (q (w 0x8bc02582d50076 0x2a06dc277069e 0x23842c84121939a 0xd1e20e8984845f) (w 0x53c0c4866f124e 0x33419a869286df 0x8ba19ac45b01b6 0x7ae545865103d6))) (q (q (w 0x8be4f6836f0251 0x9b40e080d70e71 0x35405f873886df 0x5741b786c1092e) (w 0xd3c35d822f0246 0xcd454581eb0d7a 0x1a4c13681a3021e 0x116c0cf80cd01b6)) (q (w 0x1bea066c2d50076 0x15ca06ac69f07b2 0x1a3a06dc74b03ee 0x116455941a380ba) (w 0x7de0cf866083d7 0xafa117c4f913f5 0x7a40a340e581ca 0xafe2d48b32828f))))) (q (q (q (q (w 0x155a16ac56b0731 0x24c3954335824e 0x7f627d81fc869f 0x29ca1b7c4fd0899) (w 0x15ac34243998b52 0x11360938aa28783 0x135a1d0c39f0741 0x9bc3a5447f8316)) (q (w 0x13fe20e829e89af 0x2922285c35f14a9 0x27b44594557808e 0x12dc4584591858a) (w 0x151419980a10432 0x92417f85b88667 0x33453542ff89b2 0x16ee3088a548b6b))) (q (q (w 0x33435c46618a12 0x1a1617c86ba8cc7 0x14ac22888dd1139 0x1f4c03b85ab0d66) (w 0x44c0cf86c30afe 0x2a22295c18d0cc6 0x26f435e87af09aa 0xae4360819f0b22)) (q (w 0x1cbc4f087448df7 0x231c35e86fb0caa 0x1b0415c88e90d76 0x195606686b9022a) (w 0x195437dc5810d65 0x44c34983df0a56 0x1adc36080cd0d72 0x16ec21e46558d7e)))) (q (q (q (w 0x1af452c849712c6 0x5446386bb137a 0x1b0408a867b0caa 0x5606686b70d72) (w 0x20042ac831508e5 0x1a0218ac43f10c6 0x1c0a2acc68d0b02 0x83c07745bb91d2)) (q (w 0x3be29d8429084e 0xf342ea837f0765 0x125426e85790c9e 0x141c18681870672) (w 0x194c0398071087a 0x184c33b85c30f36 0x17417c8a550c32 0x1a1c38f85bb131e))) (q (q (w 0x1c1c37b826f033e 0x16d42b587050b0a 0x143a038c0cd002a 0x1b7c27c8a8b03d2) (w 0x1c408785810b56 0x67c38385b50ad6 0x1c6066801504de 0x1ed43d380d705a1)) (q (w 0x255c474889d0492 0x1c2c31a826f041a 0x33400a8071033e 0x8c19985aa80e7) (w 0x54137807100e6 0xddc26d84728047 0x27ac4a3882f116a 0x36c3338157095a)))))) (q (q (q (q (q (w 0x454137819f0522 0x23a430f8023002a 0x218c593866e80e3 0x1c42d582b9087e) (w 0x23ca039c0150046 0x5444ad8599128e 0x85c0fd8a850806 0x1644137807308d2)) (q (w 0x8c08a80150ad6 0x1c6474819f00e2 0x1ce2388b110b3d 0x1c429587b10a8a) (w 0x56011801504de 0x8e092815d09ad 0x1d12038c1991361 0x1efa06dca890e6e))) (q (q (w 0x2a0c3c13109f6 0xf5c36f42178416 0x206435742918dba 0x13ec26642d1802a) (w 0x1c2c1eb8700861b 0x2b1c57081208667 0x634106845111ba 0x16d435742d185a2)) (q (w 0x11a40a881fa8673 0xb44288437793da 0x20a444b42d18d86 0x191a1bfc38f00da) (w 0x54357445184d6 0x4644a1800a89af 0x30424f8591062a 0xb9439c80bf0186)))) (q (q (q (w 0xb4426b83350572 0x127e45984d8862b 0xae419a83151516 0x13142d5431585a2) (w 0x206446382d1062a 0x131652186de862b 0x3341728377022a 0x127c17343778d5e)) (q (w 0xb4418a833506ee 0x11cc32e8a4686ef 0xef44e0880d0396 0x217c21383a10dca) (w 0x45452c8559087e 0x30c060812b098a 0x33417082ff0302 0xc543578015066a))) (q (q (w 0x6061688377058a 0x2272077c43f01dd 0xe3c07742ff8ce2 0x434431852d01df) (w 0xb4417382ff0cc6 0x60418a86af002a 0x10fc35380ee85ff 0xbfc13586b9021a)) (q (w 0xc543578015019a 0x43616881810b56 0xfc18b802d00fd 0x217c3ea87fb0086) (w 0x30c06081190016 0x4a41c785b9017e 0x10fc46780ee805b 0xb8401685ab071e))))) (q (q (q (q (w 0xb2416282c705c6 0xc543578015021a 0x22ca00ac2d10302 0x206400a402d858a) (w 0xfe14886e6802b 0x5647488c70029 0x2aa412381af0535 0x4360318af281df)) (q (w 0x30429b83a70621 0x6061c989cf041e 0x69a148c1550291 0x1e0448a42c98082) (w 0x83441e884485a3 0x16ac27d82b705c3 0xc0a0c6c04b031a 0xcb40bc89851472))) (q (q (w 0x20fa15bc47b01da 0x2a17fc20b0182 0x63417f82b7856e 0x60409042ff9032) (w 0xbfe0c6845b05fe 0x1a4c35a82a913f9 0x109c07384310d66 0x604005832d0faa)) (q (w 0x187c00a845b071e 0x2622073c2ff031a 0x60605b87d71076 0x63640c80e7056e) (w 0xaa62c5858910a9 0x16ac27d81810241 0x187c090c0e7031a 0x163c2c68854831b)))) (q (q (q (w 0x15fc15486e101b6 0x2fc00786b681b7 0x1a8435b42a98dd2 0x93c154851d001e) (w 0x36c38886e9081e 0x1abc0d281c90a3a 0x484073818d002a 0x3e0908a511032)) (q (w 0xf341eb89190d6d 0x3e073818d001e 0x179206dc83d1311 0x2aea073c29f0582) (w 0xcb4524412182e6 0x696138887c831b 0x39e073816d0bc9 0x169a154c0150d69))) (q (q (w 0x1c6442a42b789aa 0xa944f742ff8392 0xbfe15486af05fe 0x2c10589830539) (w 0x3c22d801505fe 0xc4607689408607 0x632181c25d0606 0x2fc440818d8012)) (q (w 0xcd610b829c862b 0xb6c1bbc2d10bf5 0x72417f8335054a 0x3b417fc6af0552) (w 0x47217fc2ff1282 0xe1c04680e7034a 0xa8c500818d078e 0x544fa82e102f2)))))))) (q (q (q (q (q (q (q (w 0xf34181800f08b6 0x2932046c2ff07ae 0x9c42f982450e7a 0xb040b2812905b6) (w 0xcd41518385054a 0x23458d800b0416 0x1abc15481c9001e 0x27f2046c3110606)) (q (w 0x5e414f82a50e32 0x23400a86f10d3e 0x248442d873a834b 0x5e45008307070e) (w 0xb840c6824b0522 0x69418a80e704e2 0x181c214400f801e 0xb6a0c6c9fd0862))) (q (q (w 0x60434f41a58bb2 0x2c19a82a5031a 0x23400a86f1001e 0x1cb43b1400f8622) (w 0x7241ae89c2811b 0xe3c2ed4181892e 0x1ad20c6c3c70792 0x1aec00a86af0302)) (q (w 0x63405f86928303 0xf341eb83eb0d6e 0x3e35e800f0302 0x13ec0c0c17710f5) (w 0x3e40c800e831b 0x9160ba820b0545 0x1b02086c4fb0219 0x18c55e400f801e)))) (q (q (q (w 0x36e10580da8523 0xbca122c2450015 0x62c22642a98966 0x6d217fc3c30cea) (w 0x13dc0ed83038262 0xc56271899c8623 0xe8633a818b0785 0x3a19ac9f10669)) (q (w 0x10ec352449f918e 0x26429d44b38dea 0xe7c1794099812e 0x143e074810089af) (w 0x144617684e50c6d 0x194c332856305ad 0xb5e32687230e5a 0x14ae00480ed1491))) (q (q (w 0xca619480ed0855 0x15663b181c90bb9 0x1a8a2b1c391100d 0x138435b458d8216) (w 0x20a41c7806c89c3 0xf121f6c3ed12a6 0x7242fe458f861e 0x169e24286cc8b23)) (q (w 0x21fa08bc0bf022d 0x13cc28c85170952 0x16e617e87688b6b 0xaa22ddc4df1525) (w 0xd7435e42a989e6 0x175606189348b87 0xec22ecc125059d 0x4a21d8c4fd026a))))) (q (q (q (q (w 0x18b448a40e581ca 0x17760ae81b48bb7 0xb640de82a50d8d 0x6a652c81a88bcb) (w 0x193a2f2c5e505b9 0x137623b84dd0ba2 0x29ea309c4750c45 0x5643d2462389be)) (q (w 0x26d402487608c6b 0x2aa447e82488093 0x259412546378252 0x18de2d486370262) (w 0xbde17b898b0251 0x4c44ca815d07c9 0x6ea17bc5a905ee 0x82c121800b002e))) (q (q (w 0x193e00b8ad88c8f 0x52a270c4e10d61 0xfa430440198032 0x8b4142414b87c6) (w 0x9a4197857487c7 0xfa60b581b4865f 0x1f4432380470ba5 0x91c2348189032a)) (q (w 0x4fc27e8a2b06de 0x1fc02a811a8c13 0x3b451281b280ab 0x66c080465582e6) (w 0x1c30383068337 0x138e2718a908c0f 0x87e39685e1043d 0x202a333c0091225)))) (q (q (q (w 0x1d8a338c4fb02ea 0x15542cf437786ee 0x16f61ae85bc8aab 0xb6c35582a5056d) (w 0x18e4319872d0fb6 0xade1ae81c908ca 0x7fe2a185e303fd 0x92a2a1c2b11395)) (q (w 0x5d409882470c8e 0x11ec0c045e389f6 0x191e20b88368c67 0x2b0a346c6210769) (w 0x193c06346a18416 0x1a9e13982488d4b 0x922355c03b0dd9 0x128415446e584ce))) (q (q (w 0xbb417883651086 0xd96255899e8553 0x15d4255c22b0b45 0xe2c36046e98aa6) (w 0x1bde47e897e8deb 0x1b32383c31b0ae5 0x169a366c6970162 0x137c58c45a78886)) (q (w 0x1c6627689908e27 0x1bb436f86050d51 0x1aa647e85748c0b 0x1c6e13981310731) (w 0x122e456830f0915 0x12d4446865f0919 0x5ac175448d8b52 0x16a43d681b885d7)))))) (q (q (q (q (q (w 0x16a40b58032896b 0x197e1358aac8067 0x2aac32f80ef05cd 0x15e238fc2b301df) (w 0x1462395c24b1342 0x109228cc4a109ea 0xeac0554737849e 0x1d1611589868e7f)) (q (w 0x5a415a81d10d8d 0x1d1e13c894e8d8f 0x102200dc01b0609 0xf8c2bc43058002) (w 0x44c00043e38ae2 0xa74210853a8e97 0x6d23a8c2070a6a 0x1ec200cc1b70032))) (q (q (w 0x26c10a475b92d2 0x5d427d85e48137 0x139419385d28bcb 0x227c36285068ba7) (w 0x21dc2d0436386c6 0x5d433a46c5857a 0x1db658b87ae8ed3 0x6e4247830f0035)) (q (w 0x13dc25081350a32 0x6e64b4857a8037 0x144c0de84950e69 0x27a421a430f8a2e) (w 0xaac16c44f795f2 0x146626f8b168557 0xe1440d841b0a6d 0x16aa1c2c2070a9a)))) (q (q (q (w 0x1d2c2d547358002 0x1dfe1938ab48e97 0x11923c3c455118d 0xe0448f479187b2) (w 0x188404283b305d2 0xbe4232862d0cee 0xe061f983ec85d3 0xf940dd806303f1)) (q (w 0x13b41f841f982e6 0x7240d343e58246 0xfb60ed878e834f 0x19f238fc2650e3d) (w 0x2aac0e88169056a 0x112455a467d8b52 0x25404780e08f37 0x25a41418779072e))) (q (q (w 0x12b417782ed005e 0x5d44b285e2805f 0x1d4070428389f6 0x178e29e888280eb) (w 0x1a564958695152d 0xf46291852907a1 0xdc42a984e50371 0x19b428f41b984f6)) (q (w 0x180423e451f8c9a 0x19241a8835b06ae 0x1c843ec45238c2a 0xfd457d80c68a53) (w 0x21c0ae81868c03 0x13c40238984830f 0x20c414982f111b6 0x5742568a8b05ce))))) (q (q (q (q (w 0x83409183c1132e 0x7060e08241002e 0x6245608a1500cd 0x4a422e8aab056a) (w 0x5c10081c10783 0x8041e041c18482 0x249a1e0c241002e 0x2b0439480670086)) (q (w 0x3341bd4067952a 0x180430ac6af06f7 0x904100806713d2 0x82c00b81c10782) (w 0x2a2c0c34067841a 0x8341e0806703ae 0x2b6a033c2410402 0x61e121820d08f6))) (q (q (w 0x26142ad82f109e1 0xec425281450aee 0x8340918311030e 0x51602381730482) (w 0x13f427b860903f1 0xbbc18d8856830f 0x80410680870962 0x20d20fcc2410383)) (q (w 0x61c0fc83c194ee 0x904100820d028a 0x19e03381730486 0x51610083110781) (w 0xc120c3c4fb14cd 0x31a0fcc3bf15aa 0x1154182c00108b2 0xf0622a84088623)))) (q (q (q (w 0xe9c1e08403023d 0x151c0ae85790ae6 0xafc25a864f129a 0x2ec48382430402) (w 0x9042d482170186 0xb0c224850e857f 0x1ee0f4811b00f6 0x1ae43bb80cd03e9)) (q (w 0x2b4c0b1807b0d5e 0x3e408d407b8636 0x25340ca829f0b4a 0x2a2a02ac2c100aa) (w 0x15610080551582 0x2a2c0a7827d0231 0x366160856b01b2 0x1560948055023e))) (q (q (w 0x83418d808700f6 0xafc00989070486 0xbbc054824115a6 0x80410582170176) (w 0x156c256805480f7 0x241c03d85750af2 0x90456982bf0026 0x80410b80bb05de)) (q (w 0x10f433d405588aa 0xadc35e407b8d7a 0xbcc4dd8551079a 0xec36188790f42) (w 0x1b0c38985a90d72 0xafc35f86af0afa 0x83423d845500aa 0x2a63d089748077))))))) (q (q (q (q (q (q (w 0x1f4a08fc4db0141 0x298425281290152 0x90c10080550076 0x15d201dc217003e) (w 0x1561d18397073e 0x15427580cd0235 0x47c106820b0402 0x90410b80bb0186)) (q (w 0x12e42cf40558076 0x2a6214842b101e 0xe5c14f84c7085d 0x2a456780a10b36) (w 0x2842cb83468153 0x169459385a2819b 0x2a414a8299019a 0x8342d580550153))) (q (q (w 0x30c05d82410416 0x29aa02ac2170076 0x16aa02ac055041a 0x90410580550152) (w 0x30c10680bb0076 0x241c1218717042e 0x88202ac2170482 0x20bc4dd82f315a6)) (q (w 0x10435e40a9928e 0x23a405487d28083 0x15401d80c3041a 0xec46382170482) (w 0x1560b981448077 0x11ec19589d30869 0x5e433a84df130a 0x2a6120803b041a)))) (q (q (q (w 0x3361f78969018d 0x13dc23d816d0639 0x21c01d84a90252 0x804120820d0152) (w 0x35606a87048153 0x1e842cd83bd109d 0x19c21588c901ce 0x1419a8459008e)) (q (w 0xca208fc03b01da 0x15e42b980cd0ede 0x19540c8812902ba 0x3b422c8335023e) (w 0x14100820b041a 0x1406382410076 0x47e357820b0076 0xec00280ed0669))) (q (q (w 0x5740e041458d5e 0x21c03387d10366 0x90c1208201041a 0x19e01d81730152) (w 0x5cc0dd85a9104d 0x58e121803b052a 0x58c023803d0695 0x334407876f0b32)) (q (w 0x7642bc857306f2 0x14105820d02ba 0x39c08f80bf0152 0x51401d8241052a) (w 0x6ca01ec6af00ce 0x39c01e871b0aae 0x82c1068145052a 0x5cc08f80bf0486))))) (q (q (q (q (w 0xf635780670076 0x39c17b84ad1435 0x19c01d82950582 0x2fc57d880f0d5e) (w 0x10142bc820d0416 0x514120811f007a 0x19e1de88c8807b 0x1802054c5930075)) (q (w 0x19c295411f93d2 0xe9418d833d03f2 0x1dbc2ba8573019a 0xc1448d4067800a) (w 0x67c0548067000a 0x834105803b007a 0xcac4c240cd8482 0x15d41d18b06828b))) (q (q (w 0x3341008005023e 0xec01e819f00ce 0xa54106820b0482 0xffc3ca403d8152) (w 0x47e300857480cf 0x15e4256814505e5 0x19c08f859915ae 0xa54066803d01ce)) (q (w 0x82c10680a90526 0xee01d80050482 0xf63a6898f0e09 0x19e12584f70291) (w 0x21e13984a9010d 0x9bc07284550235 0x14043806704ea 0x16100820d0076)))) (q (q (q (w 0x2cec28b846d0239 0x8fc470881703aa 0xa4402a863701ca 0x834043800502e6) (w 0x16a401d82010416 0x804129824a800b 0x2b9428640558076 0x83402a823f00cf)) (q (w 0x2cec36a40558076 0x1402a816d01da 0x21c033824a800b 0x804106812904e6) (w 0x83419c40558076 0x9bc3cc40678cfa 0x3643d74087841a 0x21c22e81951582))) (q (q (w 0xad40918201041a 0x19e033867d0002 0xec043c65b0231 0x417387391582) (w 0xae4094865f04d6 0xdec054c0670402 0x33407786ae819b 0x4a40eb8302819b)) (q (w 0xa4c30a82010b52 0x2a60548067019a 0x2a2066c1750619 0x19e033820109b2) (w 0x2a638f81310251 0x1aa06cc34f0015 0x2692035c00300ce 0x1ac03388dd056a)))))) (q (q (q (q (q (w 0x6bc23d84cc80cf 0xb4114824715c6 0x16842d4854d162e 0x3961ed812880d7) (w 0x178a073c5a91275 0x39c10480e5049e 0x10c403580e504da 0x1ae32f85a10b4a)) (q (w 0x75c098826b0731 0x1ac073c55f01cb 0x3be072812880d7 0x1d344e2411d858a) (w 0x7740de84d5023f 0x1ac07387c1005a 0x99412388030862 0x99407387c10d7a))) (q (q (w 0x8cc2cb8348828b 0x92408c80910112 0x22600582030342 0x16a42d1854d0c65) (w 0x3f406881188123 0x92404885970466 0x200c218811e8123 0x22409f81bd0122)) (q (w 0x7740a2813d0f82 0x197c0948265005a 0x34603580e709aa 0x1b8c048820502f5) (w 0x4f409f808901a2 0xb43e081dd028a 0x39c32f812904ca 0x1ac273806700d6)))) (q (q (q (w 0x1b9c2c3806b8d82 0x814372408980ce 0x1c444b5846e8123 0x1f7438083230e2a) (w 0xbe42de40d18afe 0x1b8436e803f0dc6 0x20241f8805b01a2 0x3942d482e70332)) (q (w 0x11640e8806700d6 0x1afc23a863c81a3 0x1c8c17c85810906 0x49c35d84610c5a) (w 0x3f62d483e881cf 0x4ac068823f01cd 0x2240e883d701fa 0x1ac22c88d900d6))) (q (q (w 0xfa2068c0670d66 0x7442d480d1027e 0x4fc0e880fc81a3 0x13a431d842c81cf) (w 0x199c28180470642 0x16a403483790062 0x3f632b86bc8063 0xb9c12785c30e85)) (q (w 0x14f407e83230fba 0x2c10783950a6e 0x34c205803100c6 0x12bc23d805b0862) (w 0x4f418480e5062a 0x7442d4816b036a 0x22406880e708b2 0x66428180688063))))) (q (q (q (q (w 0xc413682e7021e 0x16a40b581b5027a 0x4f4034403183a2 0x16a40b58181036a) (w 0x3f2069c03103a2 0xc41eb84d30646 0x1ac04480d101e2 0x4fc18a810900b6)) (q (w 0x7442d4816b036a 0x5ac0db80d30d72 0x170a018c1d10b52 0x3462d483550a2e) (w 0x19c13783db0095 0x4a2018c6b90062 0x1314018865f13ba 0x19c36f857f0e16))) (q (q (w 0xc42bf870b023a 0x1892069c0670dbe 0x1ac30f40e5827e 0x2bfc11482051216) (w 0x99406980670492 0x1b842bf871081cf 0x1c54185869081e3 0xfc18540fd8666)) (q (w 0x3f42bf86e30d02 0x1ac044845901e2 0x77c0de80d300ce 0x35c037403f83ba) (w 0x268c3a38459071a 0x1be033861f117a 0x154c1df80d70089 0xb8c01f806f00a6)))) (q (q (q (w 0xb9a01fc0e704ca 0xfe132803f0276 0x13c417883451671 0x1ac0d88047099e) (w 0x2c19780e50086 0xc43ae80bf01ae 0x77c2b080e701a6 0x81409f85a906de)) (q (w 0x10e132803f15c6 0x124c25f85a10c3d 0x19c06386a5003e 0x814114856105be) (w 0xdbc073804315c6 0x99401f813f0b52 0xc4077403f88b2 0x18d42344031807e))) (q (q (w 0x198c357403f82a2 0xd42022c0310087 0x1f94094404786c2 0x28f4508405382a6) (w 0x19e09f84fd112a 0xf64035c0b1076d 0x22604b800a80df 0xae431784ff1005)) (q (w 0x2aac0988aa8817f 0x22d2069c24b0492 0x8c0e040d78a22 0x9bc4ad86fd154e) (w 0xec05482468047 0x2a61378aab01a6 0x52069c43f0b49 0xec12540e588aa))))))))) (q (q (q (q (q (q (q (q (w 0x8400f88448077 0x211c0c580528043 0x1a8404a822480a7 0x93402989b481cf) (w 0xb82029c20d0492 0x14c04c84fb0912 0x83400380e7049a 0x3be09389c681cf)) (q (w 0x1d8a078c44512a9 0x15444cc40fd946a 0xf5c230410985de 0xee01d8246823b) (w 0xea08fc6211245 0x36209bc13704e6 0x218430240498092 0x152c1c6853681b3))) (q (q (w 0x51605d8b1a8277 0x158a0a4c4f911f1 0x99c0d0416388b2 0x5ce27e8a0c82db) (w 0x16e206dc00701b5 0x2a04066417b85da 0x6e0ed801a8303 0x6da0d0c45706fd)) (q (w 0x2c720d7c17509f6 0xfd41c041b184d2 0x30606086068367 0x18aa0ddc3f703d5) (w 0x20c0ff41c1893a 0x33c11c821d0736 0xf7c058825f0bde 0x199431485ed0b8e)))) (q (q (q (w 0xf3434640838c42 0x1fd41da40cf8be6 0x4bc24b809e83eb 0x7fe1eb888283f3) (w 0x472100c7f90d61 0x1ad435c82d90f06 0x8362f485a28407 0x5607280450029)) (q (w 0x1af435d86850d59 0xfa072c6b70d82 0xfe092801504de 0x9bc25285d708a1) (w 0xfe01f821d802a 0x9bc234854501ad 0x23a206bc015005a 0x28b44ad422188aa))) (q (q (w 0x8a0b8c01502e2 0x88402580150152 0x2b5c07385aa8047 0x55c4ca824908d6) (w 0x5c45648055150e 0x8c17182b50566 0x9bc025803b0442 0x104413b4023802a)) (q (w 0x9bc0118a8b01ae 0xf6c0fd4055802a 0x1e9401f81b10252 0x34a054c01504de) (w 0x5442a98129032a 0x2a401d82b9150a 0x54011826f00aa 0x16ac243857880ab))))) (q (q (q (q (w 0x53c2d2846708e2 0xae40a8813f022a 0x8c00a826f0076 0x299413b40a980aa) (w 0x5408a82e3029e 0x34e0548023007e 0x4a42a988c511d1 0x2a401f80d307b6)) (q (w 0x154011801504de 0xb1c10e8128807f 0xfc4ad802d1516 0x54137802300aa) (w 0x8e0188818802b 0x5401180150085 0x1e1c02288c7002b 0x13d40e04015802a))) (q (q (w 0xb640181288047 0x1e3a018cadd036d 0x6201fc17302ba 0x84429d404382d6) (w 0x54432c40458726 0x1c004806880ab 0x2a610086c08013 0x1bcc34b87410de1)) (q (w 0x1572069c6ed0dde 0x66445840d7874e 0x74c08641719616 0x1af40e7867a8333) (w 0x7642d48a04836f 0x73e12f87408383 0x134a0e9c54d1415 0x2ada0fdc4cb14ea)))) (q (q (q (w 0x176a108c26702da 0xba43d1421d8c42 0x12c4590860a844b 0x1dea11fc1250e8a) (w 0x20644a54241864a 0xee406a86cd0a0a 0x1c8c31386530766 0x35617c847d0c96)) (q (w 0x354386802b0e05 0x9a413d880508ea 0x1adc1be812915fa 0x125418984a30482) (w 0x15143e687b110ca 0x1184302402b84ee 0x18a4310872d0c5a 0x1b4c058869c81ab))) (q (q (w 0xdf406a8949076a 0x4943a389730482 0x93c21f843104ee 0x9cc44988048163) (w 0x1adc05080b10252 0x15a420383f90636 0x10c4273802b079a 0x1e8413b8545118e)) (q (w 0x9dc532843f09aa 0x3fc167402b8892 0x167458b812904fe 0x1e0423086b88163) (w 0x35620183cd0bf6 0x3fe1ae82e9076d 0x23a431086ef0dd6 0x181406c86f10c5a)))))) (q (q (q (q (q (w 0x9dc28e80d505b2 0x1adc20183cd049e 0x245c34d40d587f2 0xb3416380d50d2e) (w 0xf3420384030162 0xa943d088c70862 0x1aba058c02b049e 0x1a5c34d8819084a)) (q (w 0xd6426e40d58d3e 0x7242c8847d0a0a 0x1c0c40c86af05f2 0x1f6c3c088610e0a) (w 0x17cc2fc85fb0e46 0x12542c2851d05b2 0x3fa06cc2770f9a 0xf6431686eb0c42))) (q (q (w 0x1bc43ba86ef10c2 0x10c428e80d501b2 0x93c1528585118e 0x4a4163817d0946) (w 0x167458b854510ca 0xc4c35b843f0056 0x9dc05887cd0f42 0x2264321847c81ab)) (q (w 0x1bbc40284750dd6 0x161421886f10eea 0x36613b87cd092a 0x1c340f6805b0a45) (w 0xf3c01e835d00fe 0x1c0a07fc46108c6 0x1c8c3c080ff11ea 0xb642f985f90bf6)))) (q (q (q (w 0x1254218851d01b2 0x11d435b843f0f9a 0x35413a8277100a 0x93c15288c70626) (w 0x1f3418f83190946 0x4a416381970322 0x2c5c2a280b110ca 0xac13b87a10b3a)) (q (w 0x2c618d87b08057 0x9dc3d0802b0bae 0x1f74532402b8096 0x219412040d589ce) (w 0x46a06cc5450f62 0x25a4050824104fe 0x11642d480d501b2 0x1114224843f0a8a))) (q (q (w 0x9dc0158413082a 0x8744a4402b8096 0x366198834c81ab 0x1d1418d84df047d) (w 0x3fe58588b10dd2 0x84c04bc0970859 0x84e39689ca82fb 0x296430d81ed0f3d)) (q (w 0x5c03f803d03ee 0x10b4188836d01f6 0x1aac12582cf015a 0x1abc0be8015041e) (w 0x12f425f877b036a 0x5842048219073e 0x15bc0ae84a502ae 0x2c2c15284d50636))))) (q (q (q (q (w 0xf3422c86b70b52 0x1394417896909be 0x3fc09488651162 0x12c2a2802b02e2) (w 0x25c3b840fb84ee 0x9cc40284bd0ef6 0x4a407d85d71162 0x12c015817101fe)) (q (w 0xb6435a409784ee 0x13841da86290e5a 0x9cc04b815786fa 0x3ec2eb824f04fe) (w 0xa9445884e512d2 0xf3422c86b71616 0x5c407f812910ca 0x9dc02585450056))) (q (q (w 0x12f40ab8426812f 0x93c13f8273100a 0xf3404b8b0b054a 0x21941f786b712d2) (w 0x9dc2a288b109ca 0xbca07dc04b0056 0x86418d84bd109a 0xfbc41780fb0bae)) (q (w 0x25c2a2886512d2 0x9dc02588b109ca 0x2c411f40978056 0x25c094822b0e8a) (w 0x5c44588b0b09be 0xae13b802b0096 0x153440184d70a6d 0x72452040978252)))) (q (q (q (w 0x11941ad84328163 0x98c36040fb88c2 0x93c54780ff8d26 0x58656382e082af) (w 0xf341eb81eb0d6d 0x6d653c85b482fb 0x19820f6c27515f5 0x1c743444219892e)) (q (w 0x72c38e421d8cfe 0x151443241cb80ba 0x137c22583648457 0x9061158128847f) (w 0x1a4a121c1c90a0d 0x12aa126c6c107be 0x116452e4253845a 0x12642e24265800e))) (q (q (w 0x179c29283b484d7 0x8ac478426d8c42 0x239a137cb0b0f62 0x5c4137427b89f2) (w 0x9f61598a0e84df 0x9f409486351529 0x1ec441780a084ff 0xbca148c5450eb6)) (q (w 0x109a149ca090ad2 0xe3c1ba833b0682 0x275c3814295862e 0x672159c6f90e1e) (w 0x67616e82d9037a 0xf7c2b3808d0cd9 0x71446f408d84c6 0xad62e08890838b))))))) (q (q (q (q (q (q (w 0xafe51e814115e1 0x225a038c0710999 0x9f423d42c38b1e 0x6bc0ef87ad0062) (w 0x10f20d7c17509f6 0x27c38442c58c22 0x2ac204fc6d10d36 0x5d427d807115ba)) (q (w 0xb1e1eb892c80e3 0x25fa166c4550001 0x540ba8187017e 0x7400b8756817f) (w 0x1ae1ef806a802f 0x169216fc459060d 0x16ec31142e3883a 0xbc613a824885db))) (q (q (w 0x6c1f684a11535 0x66a00dc1db0b52 0xae4558419b875a 0xc0e00a86b485ef) (w 0x2c4a023c2c5008d 0x212c20642c589f2 0x21d2182c4df1272 0x1afa183c4790c3a)) (q (w 0x201435f427b84f6 0xc3651386be8617 0xc46329862d06c5 0xc7620d852f1035) (w 0x744094817504f9 0x2fa0e8c2f703ae 0x3b450340bf8572 0x1d9c35c427d8572)))) (q (q (q (w 0x3841e6867b0d7a 0x1d5c008843f0232 0x9f400580170282 0x285c11380bf08f6) (w 0x281c0ba80f90536 0xae4393881b09aa 0xb940ee81bd03a2 0x1d7c0ef81d70252)) (q (w 0x1bda008c1d70252 0x44173801502ea 0x3ba008c2b903a2 0x540e8801102d2) (w 0x2fe30c83508023 0x5a600a816f01dd 0x1dcc0c48545114d 0x229a0e8c2b9002a))) (q (q (w 0x543378b0b029e 0x10fc0eec1230572 0x89e0b48011022a 0x89c2b587e111c1) (w 0x1b02113c0150226 0x1d3213ec6b903fe 0xf5c218874301be 0x89c35b86b904fa)) (q (w 0x9f6140824f021e 0x19ec172c7670d79 0x135435c83d7137a 0x9f429e87270072) (w 0x1abc11382b90d6e 0xa04360810f0022 0x13fc29684d08073 0x65413ec66f0b42))))) (q (q (q (q (w 0xe43da8a8b0312 0x46201cc1690572 0x940f181dd01f2 0x212411380111516) (w 0x960b4803903a2 0x49c14485450db1 0x5a401c80250246 0x12fc13f4025802a)) (q (w 0x54532860b100a 0xe62b580250572 0x2a540f4843f0e61 0x154c0b4c0250252) (w 0x53c08a80a083a3 0x5a409282231516 0x15ac0e887270022 0xeac04580a6829f))) (q (q (w 0x29e13c82328117 0x7a42bd84710231 0x4a454a815902ba 0xa7407c808b014e) (w 0x9415c81d1029e 0x3a422a81188117 0x19bc14e84c1128a 0x544bf881b0aa2)) (q (w 0x2a540f482b90072 0x9404589770252 0x1a1c0e58704814f 0xf436487030da2) (w 0x26c14c864481f3 0x19bc4bb897f014e 0xae400a80390116 0x260425d88768117)))) (q (q (q (w 0x29e00a881b0cde 0x1af436081f90d75 0x1adc35786930d62 0x53e00a808b0022) (w 0x125c04f41598f0e 0x1c2428087030e0a 0x5a600a84e0813f 0x17ac31382f9076d)) (q (w 0x1b4434d825f0476 0x1abc38485010e06 0x1adc0ac808b0412 0x7460b48011002a) (w 0xae4387825f0d29 0x8ec12f86f483bb 0xbe41db86290bda 0x1abc01281dd025e))) (q (q (w 0x5640458209029e 0x7440b480110d6e 0x53e00a86b10d26 0x56617c835f0f45) (w 0x1b020b4c0150d61 0x17b411c869307a2 0x123c17a83b70c52 0x1afc37b876d097e)) (q (w 0x54c0af84f90292 0xae40f482e7049e 0x9b43164149802a 0x97c2e1874308ca) (w 0x1afc34986c10d72 0x13840a48129070a 0x53c0b481150412 0x9400a86b70116)))))) (q (q (q (q (q (w 0x7bc28c82e682a7 0x13840a4812902a6 0xae435b81150412 0x53c00a808b004a) (w 0x23a40a7414982d2 0x22c043414f88aa 0x1d2a043c14f0292 0xb92045c0870022)) (q (w 0x152c1798321079a 0x296407c8533043a 0x12dc272803d06f2 0x1adc26a86af09f2) (w 0x57404581bd04fa 0xa6c18e81f302b6 0x444f6801512fe 0x1e2c089810f1516))) (q (q (w 0x52604382b9004a 0x1af435c81430b79 0x1adc0a482f514b2 0x7cc0ae81130d5e) (w 0x1e2c5458011021e 0x117a0a4c025010e 0x287c21886390286 0x19bc01e8a5901f2)) (q (w 0x5240b284f90976 0x1abc35b81f302ba 0x2a2c0de8011002a 0x943c5810f0226) (w 0x22c279808b010e 0xc4439e81a8807b 0x1abc33d86bd0d72 0x22e4938165037a)))) (q (q (q (w 0x22c3018229152d 0x44c087803d0f6e 0x94043878b1516 0x1c3a008c2b90022) (w 0x9636b81a30e3a 0x1afa01ec43f160d 0x14743d740878a76 0x3e61f7821a8117)) (q (w 0x72a0a4c3ef13c5 0x295c094414f86c2 0x5d44ff84fb0ce2 0x56e13286be82a7) (w 0x1b3c14880010509 0x8342d0819509de 0xe42d481290bd2 0x1e3201cc45508b2))) (q (q (w 0x153c438415f8b52 0x7545094169920a 0x68e3e286be832b 0xdc400884e50291) (w 0x1acc0a6814984f2 0x52401541a98b02 0x6a60d486be8293 0x9dc29f89790021)) (q (w 0xfac12f87430d76 0x1b0434985c3039e 0x5435886bf0d7a 0x97436041cb8d72) (w 0x45408781ca83a3 0x45652c81ef0352 0x1afa0d4c38f0d7d 0x81c35f41cb840a))))) (q (q (q (q (w 0x78e2a486be83bb 0x1afa0f7c54d0d7d 0x14dc35f41f38a66 0x81623c86be83f3) (w 0x852103c5310d7d 0x151435f420d8a3a 0x86e1c486be842b 0x1afa10ec3950d7d)) (q (w 0x1e9c35f420f841e 0x8ce3ea86be844f 0x1afa11cc51d08f5 0x22c435f425d90d6) (w 0x9b642286be84cb 0x1afa13bc8bd0d7d 0x95435f42798896 0x9f64d786be84ab))) (q (q (w 0x1afa13fc51d1045 0x16c435f42899346 0xa6628e89528523 0x1afa14dc4410d7d) (w 0x32435f42e59452 0xbde28e876e8193 0x1afa188c51d0f31 0x2a9c35f41eb83d6)) (q (w 0xc7e28e844c863b 0x1afa192cac70d7d 0x255c35f43298ec2 0xcbe53286be8657) (w 0x1afa198c68b0d7d 0x13435f4333936e 0xcd645c86be809b 0x1afa19cc9a70d7d)))) (q (q (q (w 0x1fbc35f4317862e 0xcf649f86be8677 0x1afa1a0c51d1309 0x2c2c35f43138626) (w 0xd1e3d886be868b 0x1afa1a4c60b0d7d 0x1ecc35f422f845e 0xd3628e897e8697)) (q (w 0x1afa1a7c90f0d7d 0x147437f43518a6a 0xd6e43886be86b3 0xb520d0c1a10d7d) (w 0xb8435f42d58a3a 0xd8e4d586be85c3 0x3c217fc51d05fd 0x26435f40f18a3a))) (q (q (w 0xd964ae86be8133 0x1afa1b6c51d1261 0x211c35f436f8c6a 0xde63a886be86eb) (w 0x1afa017c51d005d 0x12435f405380a6 0xdee28e89328093 0x1afa073c0e70d7d)) (q (w 0x8435f413b8276 0x3be28e80ee8043 0x1afa0b8c1710d7d 0xcdc35f42418482) (w 0x8fe11f86be866f 0x1afa0e9c1d30d7d 0x5f435f422b8456 0x11602286be82fb)))))))) (q (q (q (q (q (q (q (w 0x1afa04bc0970d7d 0xa4c35f416182c2 0x6ee0dd86be8527 0x1afa137c26f0d7d) (w 0x216435f437f939a 0xa5614a86be8703 0x1afa04dc51d0135 0xb1435f42b5856a)) (q (w 0xc1e18386be858b 0x1afa053c51d014d 0x24435f43859136 0xe601c86be8123) (w 0x4520b4c1690d7d 0xab434141158a3a 0x8e0ef8022855b 0x1c20d8c1250361))) (q (q (w 0xc5c28941df840a 0xd7c15643138626 0xab61eb81ff0eaa 0xab437687a9061d) (w 0x92156c513092a 0xab4384868f06be 0x13cc48181bd102a 0x961028024855b)) (q (w 0xc3e0ff87350909 0x1c743c082050565 0x1a1c0ce805d0bf6 0x9418786ed0f52) (w 0xc4c35b82ad06aa 0x64c35785a10a7a 0x7940ea894d0322 0x13cc48181bd03ce)))) (q (q (q (w 0x13b40918127046a 0x963d0843f0862 0x48c093894d0ce9 0x9601287a10b76) (w 0x16940c884f307c9 0x62c0d184ed004a 0x9627680250b4a 0x23cc25389e50a35)) (q (w 0x85419784450322 0x96276802502e2 0x9411c85410055 0x75439a83e280bb) (w 0x13d43c48a910e42 0x129c091823500ba 0xb5421f84ed0f42 0x37c015405d804a))) (q (q (w 0x28ec17f405d80ba 0x17418f82c10472 0x13d41b540df804a 0x17418f819101be) (w 0x11641e24025804a 0x49c160808a80bb 0x62e48088fe81bf 0x21a0c9c25b0e65)) (q (w 0x8c41d780ab011e 0x24c19d408f875a 0xb9404cc30d0132 0x9540c582f28157) (w 0x62e102861d09be 0x10d4457822d0251 0x59a0d1c1db03aa 0x41c35141678306))))) (q (q (q (q (w 0x7563ce8566820f 0x10c447b8a79161d 0x118436183550e9a 0x7961eb82c708ca) (w 0xea0f3c4591031 0x8b609382691592 0x7e2118c2a51651 0x12fc44242ad903e)) (q (w 0x1e3c54d81728567 0xbb20b9c4f50942 0xb7459481bd054a 0x2c240c9425b84b6) (w 0x16ec24a82a5089e 0x64e26f851505da 0xcf43f9803f0251 0x81427e81df02ea))) (q (q (w 0x10fc49c8a98807f 0x9120efc2ef08aa 0x4f609e818d1282 0x125c06a85210ea9) (w 0xda428b40d586ba 0x4de09b8128848b 0x4a207bc0f70651 0x6c17987a10aaa)) (q (w 0x3c4328897b03ce 0x6e09f819509be 0xbb454880df0b95 0x291206fc4df1602) (w 0x5bc0c740f188b2 0x1064412418f82f2 0xf2417e800a832b 0x167c1ac83ef11e6)))) (q (q (q (w 0x131c25c81630d8a 0x53422c85ab032a 0x4a20b1c3270df6 0x1fc08d81e9022a) (w 0x16602c805b14b2 0x2c0c381410471 0xe1c3fd407f8eae 0xc4402c411585e6)) (q (w 0x9c190882907de 0x126c519817b05fa 0x1abc13f811514b2 0x1e6c02d87ff00fe) (w 0x11640a686fb02c6 0x1bec0b187ff0016 0x131c151402788b2 0x2c07587ff0126))) (q (q (w 0x9c22c86fb1276 0x8f43dc82c880ff 0x17b435e86bb025e 0xd5423186390bc2) (w 0x10c421f86b900b2 0x5bc263879b0856 0x1c056837b02ca 0x1abc35880bd0026)) (q (w 0x9c03f80c3002e 0x116413f84f909e6 0x1c845374115829a 0x16621f841b00b2) (w 0x5bc25d82970b4a 0x2f400980c3000e 0x9c03f80170d5e 0x3a40a6845904fe)))))) (q (q (q (q (q (w 0x3a402c4141822a 0x11cc1c3836680b3 0x29c08d81b300ba 0x3a40a080ef00b2) (w 0x53422c827f022a 0x2f400980c3000e 0x7c00b86af14b2 0x1acc49d802700fe)) (q (w 0x25841a040138b02 0x1bec0bc80ed1236 0x53422c8013065a 0x5e09180428027) (w 0x1efa00fc5a914d1 0x92c27040278b52 0x1cac2484043815a 0x12942d482730272))) (q (q (w 0x17610288a280b3 0x5d411385dd0af1 0x1fe09185a9003e 0x6a419b806d1051) (w 0xbcc14982fa80db 0x6a41e540a788b2 0xf1a077c4590602 0x116414980a70436)) (q (w 0xcec044830c814f 0x3bc053833f009a 0x19d2026c20509f2 0x8b409b408982f2) (w 0x5a40f7835a814f 0x108c503802a822b 0x16a400b8b150322 0x4a200bc45b0002)))) (q (q (q (w 0xe1400b802b00fe 0x5e1e6845b0002 0x1d3c0b58a4b0061 0x2c10e81f3010e) (w 0x81415f818d00d2 0xba40ac40318b52 0x1bec33d860d0d76 0x1adc3608aeb07ae)) (q (w 0xd7c33d407f88b2 0x1fe0158aeb00fe 0x46e4748423045d 0x3bc00e830104f5) (w 0x3be087807e803b 0xf1a073c0e70b55 0x3dc1ba41378172 0x4e622c838081ef))) (q (q (w 0x28a0a0c4fb05d5 0x13f415f40a38bd2 0x5a622c829482c7 0x64605482030d81) (w 0x1ad436185430d45 0x2c0028120832b 0xb3413a875d0fae 0x7843e58018800b)) (q (w 0x662d4807102ea 0x922022c0450155 0x79e2df83250092 0x1f7a0f4c68506a5) (w 0x5dc1d441f383c2 0x3d62d480f48407 0x1de0a680770341 0xa8205cc0b902b5))))) (q (q (q (q (w 0x574248415b841a 0x1e043c8415182a2 0x16242f7415d86aa 0x1cb411885a28437) (w 0x11943a186390a7a 0x8b64ba802a844f 0x8be1348a750651 0xe43f2841b0665)) (q (w 0xe62f485a1045e 0x78c21087e50ae9 0xf6435b422f8666 0x8c635c84590d26) (w 0x1aba02ec5a900b9 0x1d7c354423d8762 0x1154118424b82ea 0x1684159829e8463))) (q (q (w 0x1f94152853d0146 0x10c420b89fd1106 0x235c23f40a384c6 0x7fc08f862c84d3) (w 0x24a42e1411f90c2 0x14840e28743054a 0x116408f843103ea 0x98c2be86c30462)) (q (w 0xc0c360811f8d72 0x170c4e482b6838b 0x7c06f86af0d7a 0x28c129828b00aa) (w 0x3fc360823115ca 0x15618880150d6a 0x19d433c82690115 0x1af426f80890ed2)))) (q (q (q (w 0x15411c86bb01aa 0x2b435986b90d82 0x15f42c086c3038a 0x1ad202ac23106e6) (w 0x1b0437d8011023e 0x1adc270857d0d86 0x17ea02ac45900aa 0x137c12d866902ba)) (q (w 0xbd40a840898b52 0x18e439688c28117 0x1fa051c791054a 0x137c12a866906d2) (w 0x234c35d40df8b52 0x98c06f86bd0b86 0x154360860d0462 0x7fa06fc0150d6a))) (q (q (w 0x10e44fe811f8b16 0x1b0c36d815184c6 0x1b0400a823101be 0xd5405140df86e6) (w 0x1af426f86691116 0x1b0c30686bb0e82 0x16fc2d4826302a2 0x15411880df0d6a)) (q (w 0x1ae41b986c1002a 0x1e8a06fc6b10147 0x22430686850b86 0x110c36081510d86) (w 0x138435b80550462 0x22606f80a308b2 0xd542e18a6d0cf5 0x1ad435d87a302b2))))))) (q (q (q (w 0x224025860d0d0a 0x116427086b70462 0x1182044c0a300aa 0x20c31686650436) (w 0x1834342806f0c42 0x1adc02a82310d82 0x37c044828d08b2 0x7f202ac4550d72)) (q (w 0x1a4a044c31102ea 0x217c34c405580aa 0x2b241058239042e 0x16a4021824915ca) (w 0x10e22c84e1015a 0x8b2051c02b00a9 0x1f9405040df8c8e 0x11644bb8553082e))) (q (q (w 0x25a0a8c45500aa 0x25cc3b584130636 0x1164094828904ee 0x1c1a04bc45500aa) (w 0xe7c21084090fca 0x11640f1822f0666 0x4a40aec45500aa 0x8144b3805c838b)) (w 0x17622c85a9094a 0x54605181510299 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123160269013145),(1,123158255870139),(2,9298280532064926621849),(4,9866182799),(7,74962256289212361784475745),(8,139102583791803),(9,14429347855),(10,1581239),(11,616563661026814814204241649753),(12,343046002743188601820851203906712420688017),(13,76473708761180371309420659),(14,127008022519922),(15,1004405533657391273),(16,896319142465953906),(17,9187564043224099520687),(18,139104395567159),(19,1004405533053411494),(20,4169450602750603173935),(21,2039994),(22,1139531664017686696),(23,9187428918740993122419),(24,614090803558125655089707352178),(25,1017936124017238189),(26,1017936123883004058),(27,91284893901607603404111910),(28,5132066197616139976383142858915954),(29,1121499123901980838),(30,139103322128538),(31,1080990916712718450),(32,131954280636463),(33,67404514354556043499823127),(34,1017931725500735602),(35,4169432573505733533710),(36,6936818045460558168178),(37,2064570),(38,127008022642802),(40,76169411027715291604025498),(41,842273745968218226),(42,16644825240),(44,9187519002831188582569),(46,1121523315774922866),(51,8523413693229625106605),(53,12618117929805699014681),(54,123709823836274),(55,12618009843414642122777),(56,1135039062660833455),(57,1139547611298799833),(58,65288783350142316842197135),(59,1135030815585534077),(61,1657456613932204080),(63,14966800528),(65,849264348114804446113095409689),(66,124825797196778414036123728),(67,124258908258418),(68,9335169496821374771315),(69,1071983716786839623),(70,36574175475925385258328089),(71,1103506163989913714),(72,824258247879999602),(75,76472786162735470844510322),(76,124259243548786),(77,950359589014364275),(79,5030631862445970836595770831593519),(80,75264635291046463315312792),(81,14966800536),(83,1121499123834781831),(84,136352328237113),(85,1017931725769457778),(88,13577853039093062574127),(92,1035946122064060530),(95,237499880882190),(96,8486502191233452327059),(100,1121530462801936498),(102,129757540212911),(103,1445774783236685846),(104,1062972119417888849),(105,614090803521236679886690058296),(106,36574249303442874983710807),(107,1135043461982658740),(108,12322843922188183601222),(109,8486344547653704138899),(110,828762948696744074),(111,1139547609889202349),(114,13208985781440458965030),(115,999901933895573618),(119,122608500031641),(120,118210788769881),(122,9187564038827059519633),(123,842273747042017394),(124,626472924366146531271154008233),(125,1837662170403053656),(126,34154552733074675485499430),(127,136349642924089),(131,15100747804),(132,139104932765884),(134,96768768483467),(138,1117019715275235442),(139,7932964743439346491536),(141,127005002784882),(142,1585333595798208599),(143,37783396411922746649845816),(144,102816284008587),(155,8191327264458147045523),(156,118761685434482),(157,139102516559986),(158,1017916332405285031),(160,96218878451854),(161,1044936275129999447),(162,100615582834826),(163,106114953126033),(164,139104932602037),(165,1837521980254421017),(166,2064499),(167,4169428079252425007121),(168,122607694446707),(169,102816082509966),(171,9150553435097082110009),(172,3800466176732372844561),(173,465521978768795551508016021619),(174,1004405533388767346),(175,8523400165387843002538),(176,69520134538887693346193522),(177,9150666051479267565703),(179,1342132616232787978),(180,1008924528057909362),(182,100617461899411),(184,1139547609687761010),(185,1085494515601891497),(189,999917328266371207),(190,608052477799702617),(192,124257364730029),(194,61151627521332319459810089664795770952),(195,124258371461295),(197,1139543212849684594),(198,15168037003),(199,6899911046515599401106),(200,74961665822243220898897980),(201,626470506440477099446680166455),(202,11807051219843796574255),(204,96218878451851),(205,606662256222175263997708968090),(206,96722773211589328304087096),(208,1035951623783383154),(209,9187564043225642967215),(210,2398346971951317467174),(211,11142342363015744405542),(212,14430134386),(215,9298194947179332100238),(216,9335174029561080242357),(217,139103322185943),(218,1121528812326518959),(219,131951059542065),(220,9335174025160148033689),(221,1013428123927109746),(224,1004398935513636999),(226,8228090124574053826674),(229,100617462112370),(231,4464621029226963197977),(232,136349643186265),(233,1139531664151781490),(234,1544801199621603384),(238,102816485367922),(239,139104395993289),(242,106391929135098039022313501),(243,846779546632380530),(244,1504328725218017294),(245,118761685311602),(246,1121530462734835865),(247,139104664068210),(249,1139543212446572689),(251,1080969473349263407),(252,134154512908402),(253,1071980969685581992),(256,105565331071033),(257,130857722830987),(258,15504007282),(259,124808731189362),(260,1117015867252736089),(262,819754100241612915),(263,100617327632498),(264,824258249356419210),(265,1950120765420961839),(266,139104933027954),(267,842273747645841542),(268,36574175471421786637598734),(270,14161174642),(271,130872972157190267312922638),(272,1892577),(274,34458186325193663852445766),(275,5131994359914743292633194414145591),(277,1139547609419292786),(280,14966521945),(281,118211057238130),(283,53332153016342),(284,15436898419),(286,1121523314097201198),(287,9335137992515979124850),(288,9335174016363585175666),(289,13577312604387119996975),(290,8892402629995918655633),(293,1121515067021893807),(294,136349643120727),(298,139104060350578),(301,11807055750379109621815),(302,1017928977057505394),(306,1139547610761887858),(309,6899906538517992513686),(310,842273746773524594),(311,1139547609688113266),(316,1139540463198052466),(318,1139547609486778482),(321,842273747377660042),(323,1116998273120780461),(328,69520134538887693346340978),(329,127008157302898),(332,9335169517713907843187),(333,9335070436872905252978),(340,9335169526510873321641),(341,15090877872899011051560),(342,9150580471538992431218),(343,139100771704989),(346,623996741539576004203577925746),(347,626471412470475264000929570863),(349,106394770402078996147478615),(353,8486502191785355919569),(354,1040449172807925874),(360,235852828254296),(363,888878731603387024313852297264),(367,1035946125889290374),(368,69520134534379144305754226),(369,1139540461721452699),(374,139104395690160),(376,1121496924475826326),(379,134705007009907),(386,9335169526510336524440),(387,1085494518353674354),(389,1139547610090487922),(392,1139547057717354611),(394,1117025214175502509),(398,69520134538887693547716722),(402,842274297670066290),(405,842274297670320242),(407,1139547610761625714),(408,1098993770350174322),(409,1121511768487010418),(410,1139547610761724018),(411,120960776331378),(412,846779546565189746),(413,118207835979890),(416,129755929460851),(417,2064443),(418,1139547609687883890),(419,1139547609419415666),(420,1139547610426032242),(421,999920076105867378),(422,6936818044912748806259),(423,9003029023752843591794),(424,124257498996850),(433,124257096065138),(434,1139513522344271986),(435,123709286916241),(436,132505379938449),(438,851280397144834163),(439,76473745650164368942637170),(440,1139547610761617589),(441,1826902),(442,842273747041992818),(443,4169401058205087760431),(444,1017936123883069554),(445,6899902032168378056819),(447,102816619257970),(449,8597218688323234226386),(450,1121515066619011186),(453,139104932995244),(462,19647258430254539801411598),(464,9335137993064728445102),(477,72544035688075628399886410),(481,9335137993064527020204),(498,76473708761184222754242733),(503,136903762043084),(504,74962293218737005958398120),(512,824242854582960266),(519,36574175471422335386845231),(538,1121528813870317752),(540,4612231005115496538168),(553,8523413698176957669511),(581,8781695141208057888977),(582,614090803558139192279955792038),(588,824254950418882710),(589,999917328803635350),(591,9150621010532305518689),(601,9298023790046486437952),(624,117659959230487),(625,1121528813869990061),(639,995407130697097386),(645,12322888965331752198158),(655,130568453148416927244681254),(660,1085498366912831664),(668,139103389196475),(684,4169256925423617753102),(705,217711624732730),(710,15100682268),(723,1116998272919207993),(726,6125438744705404038538038238920710),(727,164380478373928),(729,224853617901608),(730,1121528812326518960),(731,1445717610041311280),(735,102816619585650),(737,16106922065),(740,3416349),(742,1071979319545667739),(743,11806425149669825175577),(744,3252579),(745,139101979762863),(746,8191327264457543311495),(748,7084401006900166336668),(752,3547439),(754,1441254696840339512),(755,3383607),(756,139100906021032),(760,1139547057717338269),(766,4169432579004432842800),(767,1824026575072108616),(774,1892466),(775,1837652272113909830),(777,1589895470011703334),(779,3514703),(782,16175087821),(784,3383639),(785,139104395788476),(791,1139516821147631786),(800,195164521971718),(807,8781474434036232544391),(825,3416445),(826,139104396001450),(827,3383631),(834,15435751495),(851,1121496924475957398),(854,13208413754460270542886),(867,1071962826737049773),(869,8781492448984833540251),(890,139104395559032),(893,1523827),(908,1139543211641249949),(909,9187482952041386860713),(910,31133049948863736691679246),(913,3383655),(914,2941249),(915,1139544861982597307),(918,3547457),(919,3449209),(923,6825804267362915459119),(925,119311441690777),(926,3383599),(927,995394484165582994),(932,132503232192657),(937,4169432570757491589137),(939,102816082608270),(940,11142297321521979711530),(942,828762948495417479),(943,134702725243055),(945,1441214007528063023),(946,11476090926),(948,1139543212044017839),(949,1008925627905581208),(955,139104396050640),(958,1139543212849643722),(959,999920077314154653),(960,3514721),(961,2892097),(962,176478126571600),(963,1974497),(969,13208332681419566800943),(971,2398324453952576495638),(977,3579064714900986707990),(987,1139516821147631770),(995,2398346971951317434382),(999,3579060207452397428761),(1001,16912933043),(1005,3481969),(1010,102816753819802),(1011,2398346971951317467150),(1013,13208332681418425950255),(1016,1085490119702847633),(1021,1139532765609935048),(1022,34156139369243293977493518),(1027,999920077649698963),(1033,139102985756733),(1036,1818799),(1040,824256600088977543),(1043,122059885224090),(1044,123709622509772),(1045,7084401006900703273116),(1046,999918428382363802),(1052,122059885076619),(1056,100616656593031),(1064,4169450602748791193647),(1069,139103120760986),(1070,1139532765811146906),(1074,136905573990569),(1075,999917328870744214),(1081,1441220604597829661),(1084,139104194674893),(1091,7464553199813961816979552584138841),(1092,12322934004627232448586),(1095,508960090112999494),(1096,999917878962176135),(1100,193521630584924),(1102,8486331036855090659496),(1106,13208337187767973240879),(1108,1121498023584923801),(1109,113643491624268673533354039),(1117,1080992019110232231),(1119,122060556353741),(1123,1974494),(1126,9150670557827942711496),(1130,4464580488581832212536),(1133,98416425255046),(1140,1892574),(1142,118207768879242),(1143,37783101318056363772248104),(1160,15090940898555117887506),(1162,193521630584920),(1165,122060556165259),(1166,120960373448843),(1170,12322934004627232448526),(1175,596759038729228549667041058872),(1179,9335137990867450216649),(1181,1949911),(1182,1974487),(1196,12952797200),(1201,12952936529),(1202,1071958427885191337),(1204,136903761952921),(1210,139102986395821),(1211,1139547609687875765),(1226,1121523865061089449),(1248,15975961310911032246286),(1249,4169432588351825379376),(1253,1441214007528095791),(1257,139104395927756),(1259,1585333595798167632),(1260,819740354534367366),(1261,1121523315305160857),(1276,102816284008602),(1279,102816485294234),(1280,139100771664029),(1303,1135039063399309484),(1317,139103388950701),(1324,9664061455),(1335,67103352950441142543122578),(1340,132503232192687),(1343,11611234429),(1345,132506319184045),(1348,13577348635934797389872),(1349,1139516821147680944),(1355,139104597450940),(1356,8892344075504718643412),(1359,15973753047),(1364,842273747646120104),(1367,13872496542763753201720),(1378,842274297670353043),(1382,193529079799896),(1387,9187491977930661314694),(1399,6863017558368784269427),(1409,139104395993269),(1425,193528878473313),(1428,1441218405574606903)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574520 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x37e2be80df0d85 0xbd411e41e380aa 0x170c35e87cf06ee 0x9642be86c30716) (w 0x78c09480590d62 0x8c405184550d72 0x54422c86b700aa 0x9cc02140598d6a)) (q (w 0xe2c2e187a309c2 0x15f406f86c30252 0x1ae435b86850056 0x154118815108aa) (w 0x1834021c45900b2 0x28401c802a80b3 0x15422c821502e2 0x1abc05082b68073))) (q (q (w 0xdbc38d82730d7a 0x116410a80970716 0x115435c80550462 0x12fc06887a2812f) (w 0xd8c562831d015a 0x2c14182730d4e 0x5741bf80a70252 0x8c404b802b0fa6)) (q (w 0x1a1422a86b900aa 0xdd204bc4590d6e 0xac53f83390b9a 0x25c09180390d86) (w 0x1542d484550d6a 0x4a201cc0590086 0x19ec0ae80f50fe2 0x5641aa85c30056)))) (q (q (q (w 0x1aec34284e10f9e 0x1adc22a86b10d72 0x15411884590072 0xaa01cc0590086) (w 0x53422c80550022 0xd202cc0390087 0x8140e2816f0236 0x15402c802b00ba)) (q (w 0x15f400886c2806b 0x170c0a385b480b3 0x5643d1867b06aa 0xac0ae86bb0d0a) (w 0x138435b80550462 0xd4021801508b2 0x1a4c22a86b90072 0x1b041eb86b8806b))) (q (q (w 0x22c3d1403986e6 0x91c2e180ad1552 0x6c044826b02be 0x1d9401a85a9027e) (w 0x1bec1888581033e 0x1af200dc57d0d86 0x24540f2849503e6 0x17ec39787811156)) (q (w 0x2a435885e50bee 0x1bec15786a30036 0xdcc36086b50d72 0x401c857d0d86) (w 0x138c454401b806a 0xd44ed81a3086a 0x276c12581288073 0x37c36185d312d2))))) (q (q (q (q (w 0x400d802b0afa 0x17cc12d401b806a 0x2bbc13881288087 0x76c0b94055806a) (w 0x4a4098805480bb 0x193c034875680ab 0x1540ba813d04d6 0x63401a85a90422)) (q (w 0x54c004837a80ab 0x2260ba81870846 0x40c028405580aa 0x16a40ba87690d96) (w 0x14618a81e1006a 0x25a400280190111 0x8e430e80350ed2 0x2a0c37d805500a2))) (q (q (w 0x6c11c80350002 0x223c00f8142800b 0x1af4342802d092a 0x27e41dd86b90d6e) (w 0xc8c211841509aa 0x6040c380cd00e2 0x422c80050df6 0x115400d8239006a)) (q (w 0x660878034800b 0x1400dc0ef0069 0x1622c800500b2 0x7e0f782cb152d) (w 0xb62d481e10489 0x114a028c5a90d8d 0x874005816303c2 0x141028115031a)))) (q (q (q (w 0x1fc02ac0350002 0x24c03a40598056 0x23c06b800b010e 0x107c0a082871496) (w 0x2a0c1a7818d02c6 0x8140fd812900ce 0x400284590b52 0xb2038c03500fe)) (q (w 0x704162402d84aa 0x40028459026a 0x16403f8071006a 0x187402b40598056) (w 0x108420980310202 0x45402a8351031a 0x49c0008005040a 0xac02c8035014a))) (q (q (w 0x10540cd855c8063 0xcc52584cd0846 0x7ec0b58067069e 0x1422c85a9040a) (w 0xc409480350002 0x1232018c02b00b2 0x1422c820500ba 0xce01a8001026a)) (q (w 0xfc2018c02b0062 0x1562d484df03c2 0xa9419080cf05b5 0x168c179807d00f2) (w 0x104c27281bd009e 0x4340bb837d0842 0xc24196820300c6 0x2c056813b03f2)))))) (q (q (q (q (q (w 0x2440e581ef0eba 0x11642d4826702da 0x13e01a8001000a 0x6742f9867703d1) (w 0x169406e8197049e 0x2c1918415041e 0x664267805b00ca 0x4a40b584e70282)) (q (w 0x1ad402a84af009e 0x400285a900fe 0xc422c86b7006a 0x764086800a809f) (w 0x2dc03f80350002 0x402784991082 0x89a027c04b006a 0x1b0435880a907ae))) (q (q (w 0x137c01640558d6a 0xb601a8001000a 0x1ac435d84971155 0x1adc318872f0d82) (w 0x170c02a405788b2 0x1adc02b88990862 0x1fc01686bd08b2 0x1ae4018804f0d6a)) (q (w 0x139419a402d8096 0xb2018c40712d2 0x3ac029402d8056 0x484410800b016e) (w 0xd400080050b7e 0x6041bc8128809f 0x400282050066 0x1560168033806a)))) (q (q (q (w 0x116401f83070071 0x15401a8001000a 0x10840fc4039805a 0x140ee875f13fe) (w 0x15601a800102ea 0xd542e187770d85 0x275c08e84950b12 0x1cbc3c085670aca)) (q (w 0x42f285f70bf6 0x116435b83d7006a 0x13c35a86c10152 0x170a02bc6b9005a) (w 0x183a02cc355036a 0x2cc33b80851222 0x16423287a30c5a 0x1401a800100aa))) (q (q (w 0x1adc34286bb0d62 0xd400b8459009e 0xb40278039000a 0x6c00bc6b900ae) (w 0x6600c80168037 0x1fa016c0330035 0xa040878023007e 0xd40008005005a)) (q (w 0x14a40704023802e 0x81c48e873f145e 0x1a4065818d0406 0x1b2c099815513f2) (w 0x4140eb8009004e 0x5d409481af12ca 0x5400285a900aa 0x14422c80110046))))) (q (q (q (q (w 0x6401a8001002e 0x190423b40018036 0x622a8000800b 0x74c09440099032) (w 0x10dc23140178e32 0x52c07d401986ae 0x6413085b30037 0x2600486ae8047)) (q (w 0x122a013c00111d1 0xa4c17984730632 0x81427c843f10f2 0x42d5402d8002) (w 0x20ac1f282ce8067 0x77c58184f30c46 0x2abc4438566806b 0x17dc2fc872f0fb6))) (q (q (w 0xe6000849705b2 0x61201fc2a9047d 0xf841f387db0f02 0x2ca446a85f90bf6) (w 0x1762027c35d092e 0x78417683f10326 0x14627d802509be 0x426f89371199)) (q (w 0x15e21f806c80ab 0xcda02cc16900a9 0x245444c83cd0862 0x17613c8a9880b7) (w 0x68202cc1a900b1 0x18e00081a910ce 0x19612b81cd05b9 0x7243f388130ff9)))) (q (q (q (w 0xf0c0c482ec80cf 0x15c2034c3a10cea 0x6a410a827d0706 0x445f406d8002) (w 0x1ae0ea806a80e3 0x10fc26f830500b9 0xbe406c405d8002 0xf541e7835d1132)) (q (w 0x41c8813680eb 0x16c30980aa80f3 0x1a141eb822480fb 0x125c03e807f8d6e) (w 0x1af430686bb002a 0x24ec03f407d8b86 0x1f409786af09f6 0x1bec2e186c10d76))) (q (q (w 0x1f635c80270056 0x1f203fc6fb0c19 0xf2a03ec001118e 0x423940858002) (w 0x226000849a810f 0x109a045c001085d 0x4413408f8002 0x25e000885a8123)) (q (w 0x246a050c0011121 0x446340a38002 0x2ae000829a814b 0x20b2065c001100d) (w 0x43fd40cd8002 0x346000885c819f 0x20e206bc00114dd 0x41a540d98002))))))) (q (q (q (q (q (q (w 0x3e000800e81bb 0x5ea06fc0010ba9 0x424f40e18002 0x30600080c081df) (w 0xad207ac0010585 0x43bf40fb8002 0x600080e68203 0x1adc1ef868500d5)) (q (w 0x1a4c12f86fb00ae 0x1af435d84970226 0x12c015807d0d82 0x4a42c0803e80d7) (w 0x1ac35980251606 0x1fc015804b00fa 0x1ae0cf81f0804b 0x1aba03ec19f0521))) (q (q (w 0x67c44e407f94f2 0x40e0cf82e081cf 0x1a206dc19f01b5 0x67c0604069833e) (w 0x4360cf81608183 0x1aba08ac1e50d5d 0x94358405180a2 0xb443354025802a)) (q (w 0x1a8a08dc4970ace 0x13c19b82a70892 0x46c1e683d70d6e 0x1ae435986bd0df6) (w 0x2a435a86bb0d82 0x13e2c28235004a 0x13cc00f807f0325 0x2964152839c80ff)))) (q (q (q (w 0x16940de8749025e 0x112400f819300fe 0x1ada00fc4df09e6 0x1ae40288059022a) (w 0x1a8c12d85fb0f02 0x2a402786fb003e 0x1b0435d86b5046a 0x1e4c35b401f804a)) (q (w 0x7c034893b08ea 0x1ad412d85f30e46 0x1b0435d804f09e6 0x275a00fc04b004a) (w 0x152027c3d7125e 0x95402c81a906d2 0x2b4042405189be 0x1c8c11d87eb05ea))) (q (q (w 0x1d4a02ac12f0bce 0x1a8c085867b036e 0x1af424b8039054e 0x5c01a4039887e) (w 0x1bec21f8039007e 0x1ad4359801f0096 0x9435d82350152 0x1d8c396851e802f)) (q (w 0x5c360401f892e 0x13a00bc0270056 0x99201ac25b0f06 0x17ec26a87811646) (w 0xa2025c9cb10a2 0xd14197843109aa 0x1ae435e804b054a 0x44433d404b8d6a))))) (q (q (q (q (w 0x5e00b86b0809f 0x270a02cc0250d69 0x1b04007849702fa 0x3e35d86bd06ba) (w 0xd0a034c78100b5 0x18340e4800f0096 0x16435986bd0d72 0x9400486fb002e)) (q (w 0x5e10f80be801f 0x19c32e828f0425 0x3fc0888a5900f6 0x125c0e4843f0072) (w 0x1acc35a86bd0686 0x3c01286c10d76 0x3a012c02b0012 0x19ea007c0250442))) (q (q (w 0x1ae2012ca59008e 0x44435c402b9112 0x6600c801a8073 0xa34007c0a5001d) (w 0x11e2f8800e8037 0x3a02cc1dd001d 0x5bc0074067857a 0x1fe0bc800e80f7)) (q (w 0x3a05fc0ed001d 0x3a400740eb81d6 0x3b614f800e81d3 0x3a085c2a1001d) (w 0x16fc0074115853a 0x48615c800e823b 0x3a098c2c1001d 0x9740074133852e)))) (q (q (q (w 0x4de136800e826b 0x160a051c0a3001d 0x1f4007413b8036 0x4f629c800e80fb) (w 0x3a09fc975001d 0x2ac007414192ee 0x32e065800e8157 0x3a0a1ca8b001d)) (q (w 0x2804007414b86e2 0x54e3f2800e82a3 0x3a06cc0d9001d 0x6c01b41558656) (w 0x566393800e806f 0x3a0aec331001d 0xc007415f8666 0x58619c800e8007))) (q (q (w 0x3a0b1c62f001d 0x13fc00740dd81ba 0x40e081800e82d3 0x3a06dc0db001d) (w 0xd34007416b86ea 0x5be2f4800e82db 0x3a01dc03b001d 0x124007405380a6)) (q (w 0x5c60dc800e8093 0x3a041c01b0105 0x43400740218042 0x5ce3db800e821b) (w 0x3a0bac37f001d 0xd9400740118022 0x5e6192800e82ef 0x3a00dc01b02cd)))))) (q (q (q (q (q (w 0x85c00741018202 0x29e053800e82cf 0x3a07bc0f7001d 0x4007417b831e) (w 0x5f60f3800e8003 0x2a007c15b001d 0x1160d4804501f6 0x1b0405483d70235)) (q (w 0x3b207dc6bd0d76 0x1d448a411b854a 0x83411182e680eb 0x55c35b415b86da) (w 0x87415680dc82af 0x24c00382de81bb 0x5cc008820d0136 0x12b40664007829a))) (q (q (w 0x32c17b857310ca 0x26e00386b48127 0x1b04100812f003d 0x1c04d86bb0d62) (w 0x16b2003c6bd0012 0xda007c00f0102 0xaa00fc17f0b5e 0x1adc01e808b0646)) (q (w 0x93c34980f9005e 0x3443b185cf05e6 0x1cf415286170be6 0x1d640d281290bbe) (w 0x25c003816500f6 0x1aec097809b0392 0x1f1a003c0090d62 0xae00481c90236)))) (q (q (q (w 0x173c03a80390d25 0x1cf430b87810be6 0x240e487590bbe 0x149c39187ea805f) (w 0x4bc3b180fd0be6 0x60c2d7801a806f 0xa942f0800e8037 0x6c12188510cba)) (q (w 0x1a4c08886b90b86 0xdc128825704b2 0x18435b8685005e 0xac0098a5900be) (w 0x1aec358812f000e 0x1af4004809b0392 0x50a003c0a5029a 0x10c35a400f82a6))) (q (q (w 0x8a43ac81730e7a 0x19c33a8a9702ca 0x49c00486c30dea 0x13540ac402b8afa) (w 0x5cc36082291512 0x2c2017c6bd0292 0x1a4c0a5817109aa 0x1ad42ac85cf0152)) (q (w 0x1cf42f98653005e 0x1af4004812f0356 0x10fc01486b8805f 0x52c0a084d50862) (w 0x1a1435a80370152 0xbc00986b70022 0x2401586bd0d86 0x8e4003857d0d76))))) (q (q (q (q (w 0x3c17680408053 0xa40de86c300ce 0x1ac42be80070012 0x5940ad8162800f) (w 0x3e0d581ad037a 0x28425d841b0b49 0x440a483ef02da 0x4cc17140298242)) (q (w 0x13cc33a84df0efa 0x6f44b185088057 0x125c28f824f0286 0x1b04014893a805f) (w 0x1cf42f08653005e 0x4f4005800f0d7a 0x4c07580bf0056 0x53400382390022))) (q (q (w 0x3e00486bb025e 0x1940d3801f1395 0x13c35c401f8392 0xa60048925029e) (w 0xbcc01480e10d6d 0x185c0848693027a 0x177c0548259054a 0x4bc0d585590f8e)) (q (w 0xa600486b50392 0x69c00f801b0b6d 0x1e0403a401b8392 0x6c2ef801f8c2e) (w 0x1a4c08886b90b86 0xdc12b825904a2 0x296402f86b70d0a 0x2c35e80290026)))) (q (q (q (w 0x1ad407580bf0056 0x2435d812f001e 0x1ac40a680070472 0xf344148acc800f) (w 0x1e0138006801f 0x6e196807f0681 0x3b2014c04702a1 0x28c05f801b0b3a)) (q (w 0x12b445d401b80fe 0xae13989950076 0xa641b381170111 0x10fc04380f5070e) (w 0xa600a80290366 0x139c09f81690681 0x352017c07b0262 0x3c448a403787ae))) (q (q (w 0x87c00b863905ea 0x304009800b0186 0x4e00a86b50392 0x36c04a80930229) (w 0x2c0b3827301d6 0x6c401780a70252 0x1b0200bc01b0012 0x4c35b8017006e)) (q (w 0x1aec00480070036 0x5342e186bd004e 0x1a4c08880248027 0x125c35b808d0d0a) (w 0x1aec00b86c10052 0x1ad435e81c9004e 0x1ae40048007002a 0xaaa003c14d0026)))))))) (q (q (q (q (q (q (w 0x640df81c30046 0x1a009c5f30c5a 0x3bc3764007814a 0x9d401d4017802a) (w 0x6e264810a8033 0x22011c3d90f45 0x40a012c0070096 0x403680a7018e)) (q (w 0x1c004802702ee 0x12fc20d810a8053 0xa142d0805902be 0xd1c115826f02de) (w 0x274a017c30b042a 0x1b401780250ed6 0x1cc00380290692 0x1c10a8029005e))) (q (q (w 0x26406e801a804b 0xcec06c80c511b6 0x6e00381a90466 0x81402680990189) (w 0x6e012801a8053 0x6a4048800f03d5 0x1d8c2fd8781000e 0x2400d801d01a6)) (q (w 0x1c35e80250b4e 0x27640d482de801f 0x3e00780070052 0x174423b80550d75) (w 0x240d486b10276 0x34c3b185f3000e 0x1c35e800f003a 0x2401285a70b0a)))) (q (q (q (w 0x27c1bb86bc801f 0x82430685a701a6 0x1c004800f0d6e 0x1c028400f804a) (w 0x6c00e80288037 0x1c0c5401b800e 0x20c037401d89e6 0x1ae435886850d82)) (q (w 0x1adc00e85850d26 0x94003800f0036 0x2ac02b802c801f 0x15a00dc007040a) (w 0x1b0200ec00f000e 0x93435e86bb081e 0x1adc02e85a70d6a 0x24007801b003a))) (q (q (w 0x5e2007c025000e 0x5e00b80d3049e 0x2435c81d106ed 0x1c00b86bd01fe) (w 0x1c052802700ae 0x103a007c025001e 0x1adc12686c101fe 0x3c35a86bd0d76)) (q (w 0x2401280a5004e 0x1e0402d86b8801f 0x2435a87630bf6 0x1ac200bc0070d7a) (w 0x1ad400ec69304b2 0x179c0094017802e 0x5a009c7970476 0x4bc0094017814a))))) (q (q (q (q (w 0x1ae435886bb0d86 0x138400e80090d26 0x9c00786b5002e 0x17cc439858c8027) (w 0x8ec0e385e70cf6 0x5e36180090f2e 0x5c056806309c1 0x1a4c35886bb025e)) (q (w 0x1ad4004800f000e 0x1ad400e80270026 0x1d8c03485fa8027 0x1af200bc0070012) (w 0x1ae400b801d814a 0xf641bb801c802f 0x5c35b401d8012 0x5e35c8693003a))) (q (q (w 0x72407b81650349 0x4ac15286bd05a6 0x5f405281250246 0x5c127807d02aa) (w 0x9c00480070d6a 0x37a00bc00f0026 0x30403b800b07e6 0x23ba00ec6c30012)) (q (w 0x10c42ca80f3013a 0x14f4241808f025a 0x4d40ae84750986 0xee41e983dd06fa) (w 0x1c8c3108009076e 0x17d433985c90be6 0x12012c00705f2 0x1564241800580be)))) (q (q (q (w 0x2b405781370256 0xa9407186a3004a 0x1ec0b0816b01ee 0x4005800d014e) (w 0x1d8c2f987230066 0x5d400487870d7a 0x103a006c00705f2 0x1adc00686c1049a)) (q (w 0x1b0c0048175003a 0x1af401386bb0d26 0x2b5a006c0070f0e 0x4340bc802b0002) (w 0x3412780ff00fa 0x3c01380090d6a 0x1c00980170f0e 0x1ae401a86c0801b))) (q (q (w 0x262007c4df0d62 0x35c4ec82330986 0x3400a813903d6 0x462009c0070352) (w 0x32200bc2e7028e 0x93c2b6805508ea 0x1ae402d862d002e 0x1aec0af80150006)) (q (w 0x2401380a50d7a 0x4c1f78071088e 0x1c0d4800d0066 0xe00680150d62) (w 0x1aec36081cf0d71 0x29435e80270d26 0x3400a86b10006 0x1ae42e180228007)))))) (q (q (q (q (q (w 0x1adc05286930d0a 0x3400a800309c2 0xfcc0094003804e 0x9c0038a9f0342) (w 0x53c4ac40138006 0x9c00486bb0d7a 0x4c35b800308b6 0x54358800d014a)) (q (w 0x139c1974003801a 0xe14115824102de 0x1c0188003000e 0x364476400d8006) (w 0xc1fe81a90272 0x1c943f54013800e 0x10ec3c24017832a 0x1b0c35181950b86))) (q (q (w 0x3400486b90d7a 0x7e00f864a803b 0x18fc2bc85ff0e6d 0x1e4c4528477092a) (w 0x1b0c35d8237003e 0x2400386b90d6a 0x9c00680130d6e 0x1c7400287928047)) (q (w 0x1ae42e181c9003e 0x1aec05980b50d6a 0x9c00480070046 0x402002c0130d6e) (w 0x1435e4023888e 0xc00e802312d2 0x420040058d62 0xc08e82f102ea)))) (q (q (q (w 0x364005401d800e 0x740528004804b 0xc4768138800b 0x7600381a901b2) (w 0x2f404282f5002d 0x33c022800b08ea 0x1cec1fd83270046 0x2e406c86bb003a)) (q (w 0xc00381a90d7a 0x5e0138009000a 0x5c35b80fb0d71 0x5e3588005004e) (w 0x1b0c21c811f0321 0x1ae4360800f07ae 0x1adc27986b50152 0x3e0028017127a))) (q (q (w 0x1bb437884b31131 0x5e2f9862d05b2 0x1c8c07281a90109 0x5dc0b082a5002e) (w 0x14c094812b01d2 0x21041278267026e 0x2c01081790176 0x3c0ba8001014a)) (q (w 0xc0038027000a 0x1cec22280708003 0xc00381a9003a 0x48c07b82d2800b) (w 0x124073817b024a 0x9d400c80b70176 0x474001800905e2 0xfc2007c027000e))))) (q (q (q (q (w 0x13cc26f803f00d6 0xc08880070012 0x1e401240178036 0x1c0dd83f70352) (w 0xac408340198006 0x4bc0018a590f8e 0x76004867b038e 0x4fc0a780170d79)) (q (w 0x10fc33d800d0d6e 0xc004811100ae 0x1c30686bb0d62 0x1b0c088801c801b) (w 0x1ad40008003001a 0x1ac4003860d0d76 0x1c10a81ec801b 0x55c2fe40178006))) (q (q (w 0x5c36084970432 0x1aec35e867b06c2 0x6c52c81f70d6a 0x1e1c08e80030222) (w 0x24003800d0002 0x93c16b86ac802f 0x4dc12486850256 0x5d400c81450d6e)) (q (w 0x724361811d0006 0x1af436084970012 0x9c35d80070f0e 0x3400b800f0d6a) (w 0x1400840018002 0x43c00140058002 0x7c240400d8002 0x1af4342812f092e)))) (q (q (q (w 0x1ac435c86bb0d82 0x400a80270012 0x1aec0a786bc801f 0x4c35b86b10cf6) (w 0x9c0008015014a 0x1faa008c009001a 0x21417a89c10c9a 0x2c0978475017a)) (q (w 0x2e406c86bb008a 0xc00386b10352 0x240068a59000a 0x400a80270022) (w 0x1adc008800e800f 0x142c35d4007800e 0x2e31686770cf6 0x3e00081050005))) (q (w 0x1435c800b0575 0x1adc004800d14b2 0x3c0088027127a 0xc0008113000e) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2090 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h39 h55 h59 h61 h79 h80 h95 h109 h117 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2574520 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1262,Z2265,Z3632⟩,⟨Z406,Z1439,(R (R Z2619 u55 55) u59 59),Z3902⟩,⟨Z722,Z1792,Z2875,Z4123⟩,⟨(R u18 Z1082 18),Z2068,(R u63 (R u61 Z3137 61) 63),(R u18 Z1082 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1311,(R u109 Z2315 109),Z3716⟩,⟨(R Z483 u2 2),(R Z1498 u125 125),Z2680,Z3938⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1850,(R u61 Z2918 61),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1130,(R u98 Z2148 98),(R (R Z3225 u125 125) u128 128),Z1130⟩⟩,⟨⟨(R u65 Z226 65),Z1370,(R u109 Z2361 109),Z3774⟩,⟨Z554,Z1535,(R u117 Z2736 117),(R (R Z3979 u15 15) u79 79)⟩,⟨Z962,(R u98 Z1942 98),Z2977,Z962⟩,⟨Z1186,Z2205,Z3378,Z1186⟩⟩,⟨⟨(R u39 Z319 39),Z1406,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3849⟩,⟨Z615,(R u80 Z1644 80),(R u117 Z2782 117),Z4059⟩,⟨(R u82 Z1012 82),(R u39 Z2021 39),(R (R Z3092 u59 59) u64 64),(R u82 Z1012 82)⟩,⟨Z1218,Z2235,Z3543,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1271,Z2271,Z3641⟩,⟨(R u65 Z434 65),Z1444,Z2633,Z3912⟩,⟨(R u80 Z817 80),(R (R Z1798 u97 97) u103 103),(R (R Z2884 u55 55) u64 64),Z4139⟩,⟨(R u82 Z1103 82),Z2093,(R u61 Z3183 61),(R u82 Z1103 82)⟩⟩,⟨⟨Z184,(R u82 Z1323 82),(R (R u109 Z2325 109) u125 125),Z3724⟩,⟨(R Z509 u66 66),Z1504,Z2691,Z3952⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u109 Z1887 109),(R u61 Z2931 61),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2160 98),(R u127 Z3260 127),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1390 u95 95) u123 123),(R u109 Z2365 109),Z3789⟩,⟨(R Z561 u79 79),Z1542,(R u117 Z2745 117),Z4025⟩,⟨(R Z966 u81 81),(R u98 Z1950 98),Z2995,(R Z966 u81 81)⟩,⟨Z1191,(R Z2221 u123 123),Z3452,Z1191⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1424,Z2466,Z3861⟩,⟨(R u109 Z654 109),(R u34 Z1723 34),(R u117 Z2789 117),Z4064⟩,⟨Z1051,Z2053,Z3111,Z1051⟩,⟨Z1225,Z2241,Z3577,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1280,Z2275,Z3680⟩,⟨(R u65 Z443 65),(R Z1468 u31 31),(R Z2645 u123 123),Z3917⟩,⟨(R u80 Z821 80),(R u98 Z1827 98),Z2901,Z4157⟩,⟨(R u82 Z1113 82),(R u109 Z2103 109),(R u61 Z3187 61),(R u82 Z1113 82)⟩⟩,⟨⟨(R Z188 u66 66),(R u82 Z1334 82),Z2329,Z3760⟩,⟨Z522,Z1516,(R Z2696 u114 114),(R (R Z3964 u15 15) u79 79)⟩,⟨Z948,(R u34 Z1910 34),Z2958,Z948⟩,⟨Z1158,Z2179,Z3327,Z1158⟩⟩,⟨⟨(R Z270 u2 2),Z1395,Z2375,Z3823⟩,⟨(R u80 Z592 80),Z1551,(R (R u117 Z2751 117) u125 125),Z4041⟩,⟨(R u82 Z997 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3003,(R u82 Z997 82)⟩,⟨Z1210,Z2226,Z3495,Z1210⟩⟩,⟨⟨(R Z377 u16 16),Z1428,(R u80 Z2474 80),Z3869⟩,⟨Z671,(R u98 Z1739 98),(R Z2805 u114 114),Z4075⟩,⟨(R u117 Z1059 117),Z2057,(R (R Z3118 u123 123) u128 128),(R u117 Z1059 117)⟩,⟨Z1229,Z2253,Z3613,Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1288,(R u109 Z2307 109),Z3688⟩,⟨(R u65 Z450 65),Z1490,Z2653,Z3929⟩,⟨(R u80 (R Z825 u79 79) 80),(R u98 Z1837 98),(R Z2910 u128 128),Z4166⟩,⟨(R u82 Z1120 82),(R u34 Z2122 34),Z3221,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1364 u31 31) u59 59),Z2344,Z3764⟩,⟨Z542,Z1530,(R u117 Z2729 117),(R (R Z3972 u15 15) u79 79)⟩,⟨Z952,(R u34 Z1924 34),(R Z2963 u125 125),Z952⟩,⟨(R Z1180 u95 95),(R (R Z2196 u47 47) u59 59),Z3337,(R Z1180 u95 95)⟩⟩,⟨⟨(R Z298 u66 66),Z1400,(R u127 (R u109 Z2420 109) 127),Z3830⟩,⟨(R u80 Z603 80),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2768,Z4049⟩,⟨(R u82 Z1007 82),(R u39 Z2014 39),(R Z3015 u114 114),(R u82 Z1007 82)⟩,⟨Z1214,Z2230,Z3536,Z1214⟩⟩,⟨⟨Z391,Z1433,(R u117 Z2525 117),Z3896⟩,⟨(R u80 Z701 80),(R u39 Z1763 39),(R u127 (R u117 Z2843 117) 127),Z4118⟩,⟨(R u117 Z1069 117),(R Z2061 u103 103),(R (R Z3122 u123 123) u128 128),(R u117 Z1069 117)⟩,⟨Z1234,Z2257,Z3617,Z1234⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1264,Z2266,Z3635⟩,⟨(R u1 Z414 1),Z1440,(R (R Z2620 u55 55) u59 59),Z3903⟩,⟨(R u80 Z814 80),(R (R Z1793 u97 97) u103 103),(R (R Z2880 u55 55) u64 64),Z4135⟩,⟨(R u18 Z1083 18),(R (R Z2089 u33 33) u45 45),(R u61 (R (R Z3149 u45 45) u53 53) 61),(R u18 Z1083 18)⟩⟩,⟨⟨Z139,(R u82 Z1316 82),(R u109 Z2317 109),Z3719⟩,⟨Z486,(R (R Z1499 u95 95) u125 125),Z2681,(R (R Z3940 u15 15) u79 79)⟩,⟨(R u82 Z906 82),Z1852,(R u61 Z2919 61),(R u82 Z906 82)⟩,⟨Z1135,(R u98 Z2151 98),(R (R Z3226 u125 125) u128 128),Z1135⟩⟩,⟨⟨(R u65 Z231 65),Z1381,(R u109 Z2362 109),Z3784⟩,⟨Z558,Z1536,(R u117 Z2738 117),(R (R Z3980 u15 15) u79 79)⟩,⟨Z963,(R u98 Z1943 98),(R Z2990 u50 50),Z963⟩,⟨Z1187,Z2214,Z3399,Z1187⟩⟩,⟨⟨Z329,Z1413,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3854⟩,⟨Z618,(R u80 Z1646 80),(R u117 Z2783 117),Z4061⟩,⟨Z1021,Z2031,(R (R Z3093 u59 59) u64 64),Z1021⟩,⟨Z1222,Z2236,Z3561,Z1222⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1273,Z2272,Z3661⟩,⟨(R u65 Z437 65),Z1446,(R Z2641 u123 123),Z3914⟩,⟨(R u80 Z818 80),Z1799,Z2895,Z4140⟩,⟨(R u82 Z1107 82),Z2094,(R u61 Z3184 61),(R u82 Z1107 82)⟩⟩,⟨⟨Z185,(R u82 Z1325 82),(R (R u109 Z2326 109) u125 125),Z3756⟩,⟨(R Z510 u66 66),Z1513,Z2692,Z3959⟩,⟨Z917,(R u117 Z1888 117),Z2946,Z917⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2161 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1392 u95 95) u123 123),Z2367,Z3791⟩,⟨(R Z564 u79 79),Z1545,(R (R u117 Z2747 117) u125 125),Z4030⟩,⟨(R Z967 u81 81),Z1955,Z2997,(R Z967 u81 81)⟩,⟨Z1192,(R Z2222 u123 123),Z3458,Z1192⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1425,(R u80 Z2468 80),Z3863⟩,⟨(R u109 Z663 109),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2793,Z4068⟩,⟨(R u117 Z1053 117),Z2054,Z3112,(R u117 Z1053 117)⟩,⟨Z1226,Z2242,Z3578,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1282 u81 81),(R u109 Z2303 109),Z3683⟩,⟨(R u65 Z446 65),Z1478,(R Z2646 u123 123),(R (R Z3919 u15 15) u79 79)⟩,⟨(R u80 Z822 80),(R u98 Z1828 98),(R Z2906 u128 128),Z4162⟩,⟨(R u82 Z1114 82),Z2106,Z3195,(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z195 1),Z1337,Z2341,Z3761⟩,⟨Z528,Z1527,(R Z2697 u114 114),(R (R Z3965 u15 15) u79 79)⟩,⟨Z949,(R u34 Z1912 34),(R (R Z2959 u123 123) u125 125),Z949⟩,⟨(R Z1176 u95 95),(R (R Z2191 u47 47) u59 59),Z3328,(R Z1176 u95 95)⟩⟩,⟨⟨(R Z272 u2 2),Z1397,Z2381,Z3826⟩,⟨(R u80 Z596 80),Z1552,(R (R u117 Z2752 117) u125 125),Z4044⟩,⟨(R u82 Z998 82),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3004,(R u82 Z998 82)⟩,⟨Z1211,Z2227,Z3496,Z1211⟩⟩,⟨⟨(R Z378 u16 16),Z1429,(R Z2482 u128 128),Z3874⟩,⟨(R Z694 u16 16),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u127 (R u117 Z2834 117) 127),Z4077⟩,⟨Z1063,(R Z2058 u103 103),(R (R Z3119 u123 123) u128 128),Z1063⟩,⟨Z1231,Z2254,Z3614,Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u18 Z1296 18),(R u109 Z2309 109),Z3704⟩,⟨(R u65 Z452 65),(R (R Z1495 u95 95) u125 125),Z2665,Z3931⟩,⟨(R u80 (R Z826 u79 79) 80),(R u98 Z1839 98),(R Z2911 u128 128),Z4167⟩,⟨(R u82 Z1121 82),(R u34 Z2137 34),Z3222,(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1366 u31 31) u59 59),Z2345,Z3765⟩,⟨Z546,Z1532,(R u117 Z2730 117),(R (R Z3975 u15 15) u79 79)⟩,⟨Z953,(R u98 Z1932 98),(R (R Z2964 u123 123) u125 125),Z953⟩,⟨(R Z1181 u95 95),Z2197,Z3339,(R Z1181 u95 95)⟩⟩,⟨⟨Z300,Z1401,Z2435,Z3831⟩,⟨(R u80 Z608 80),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z2776 u50 50) u53 53),Z4050⟩,⟨(R u82 Z1008 82),(R u39 Z2016 39),(R Z3016 u114 114),(R u82 Z1008 82)⟩,⟨Z1215,Z2231,Z3539,Z1215⟩⟩,⟨⟨(R u80 Z393 80),Z1436,(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z3897 u15 15) u79 79)⟩,⟨Z705,Z1780,(R u127 (R u117 Z2847 117) 127),Z4120⟩,⟨(R Z1070 u81 81),(R Z2062 u103 103),(R Z3123 u128 128),(R Z1070 u81 81)⟩,⟨Z1235,Z2258,Z3618,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1265,Z2268,Z3637⟩,⟨(R u1 Z421 1),Z1441,Z2624,Z3907⟩,⟨(R u80 Z815 80),(R (R Z1794 u97 97) u103 103),(R (R Z2881 u55 55) u64 64),Z4137⟩,⟨(R u18 Z1089 18),(R (R Z2090 u33 33) u45 45),Z3177,(R u18 Z1089 18)⟩⟩,⟨⟨Z172,(R u82 Z1319 82),(R u109 Z2320 109),Z3721⟩,⟨Z497,Z1500,Z2682,Z3946⟩,⟨(R u82 Z907 82),(R (R (R Z1877 u33 33) u45 45) u53 53),Z2922,(R u82 Z907 82)⟩,⟨(R Z1150 u31 31),(R u98 Z2154 98),(R (R Z3227 u125 125) u128 128),(R Z1150 u31 31)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1388 u95 95),(R u109 Z2363 109),Z3786⟩,⟨(R Z559 u79 79),Z1539,(R u117 Z2739 117),Z4019⟩,⟨(R Z964 u81 81),(R u98 Z1948 98),Z2992,(R Z964 u81 81)⟩,⟨Z1189,(R Z2217 u123 123),Z3417,Z1189⟩⟩,⟨⟨Z332,Z1421,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3858⟩,⟨Z652,(R u80 Z1649 80),(R u117 Z2787 117),Z4062⟩,⟨Z1023,Z2051,(R (R Z3094 u59 59) u64 64),Z1023⟩,⟨Z1223,Z2239,Z3566,Z1223⟩⟩⟩,⟨⟨⟨Z88,Z1274,Z2273,Z3665⟩,⟨(R u65 Z440 65),Z1447,(R Z2642 u123 123),Z3915⟩,⟨(R u80 Z819 80),(R u34 Z1815 34),Z2897,Z4154⟩,⟨(R u82 Z1108 82),(R u109 Z2096 109),(R u61 Z3185 61),(R u82 Z1108 82)⟩⟩,⟨⟨Z186,(R u82 Z1329 82),(R (R u109 Z2327 109) u125 125),Z3758⟩,⟨Z512,Z1514,Z2693,Z3960⟩,⟨Z924,(R u117 (R u109 Z1898 109) 117),Z2947,Z924⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2163 98),Z3317,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1393 u95 95) u123 123),Z2369,Z3792⟩,⟨Z565,Z1546,(R (R u117 Z2748 117) u125 125),Z4035⟩,⟨Z970,(R (R (R u39 Z1979 39) u47 47) u55 55),Z2998,Z970⟩,⟨Z1200,Z2223,Z3488,Z1200⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1426,(R u80 Z2470 80),Z3864⟩,⟨(R u109 Z664 109),(R u98 Z1735 98),Z2794,Z4070⟩,⟨Z1057,Z2055,Z3113,Z1057⟩,⟨Z1227,Z2250,Z3579,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1285 u81 81),(R u109 Z2304 109),Z3684⟩,⟨(R u65 Z447 65),Z1479,Z2647,Z3923⟩,⟨(R u80 Z823 80),(R u98 Z1829 98),(R Z2907 u128 128),Z4164⟩,⟨(R u82 Z1115 82),(R u109 Z2109 109),(R Z3203 u64 64),(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z201 1),Z1341,Z2342,Z3762⟩,⟨Z532,Z1528,(R Z2699 u114 114),(R (R Z3966 u15 15) u79 79)⟩,⟨Z950,(R u34 Z1918 34),(R (R Z2960 u123 123) u125 125),Z950⟩,⟨(R Z1177 u95 95),(R (R Z2193 u47 47) u59 59),Z3333,(R Z1177 u95 95)⟩⟩,⟨⟨Z287,Z1398,(R u127 (R u109 Z2411 109) 127),Z3828⟩,⟨(R u80 Z597 80),Z1606,Z2753,Z4046⟩,⟨(R u82 Z999 82),Z2011,Z3010,(R u82 Z999 82)⟩,⟨Z1212,Z2228,Z3517,Z1212⟩⟩,⟨⟨(R u80 Z384 80),Z1430,Z2488,Z3875⟩,⟨(R Z695 u16 16),Z1746,(R u127 Z2837 127),Z4078⟩,⟨(R u117 Z1064 117),(R Z2059 u103 103),(R (R Z3120 u123 123) u128 128),(R u117 Z1064 117)⟩,⟨Z1232,Z2255,Z3615,Z1232⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u18 Z1297 18),(R u109 Z2311 109),Z3706⟩,⟨Z471,(R (R Z1496 u95 95) u125 125),Z2678,Z3934⟩,⟨(R u80 (R Z827 u79 79) 80),(R u98 Z1840 98),Z2912,(R u80 (R Z827 u79 79) 80)⟩,⟨Z1126,Z2140,Z3223,Z1126⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1367 u31 31) u59 59),(R u109 Z2357 109),Z3769⟩,⟨Z547,Z1533,(R u117 Z2732 117),(R (R Z3977 u15 15) u79 79)⟩,⟨Z960,(R u98 Z1936 98),Z2965,Z960⟩,⟨Z1182,Z2200,Z3341,Z1182⟩⟩,⟨⟨(R u39 Z310 39),Z1403,(R (R Z2456 u47 47) u64 64),Z3832⟩,⟨(R u80 Z609 80),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z2778 u50 50) u53 53),Z4054⟩,⟨(R u82 Z1009 82),(R u39 Z2019 39),(R Z3017 u114 114),(R u82 Z1009 82)⟩,⟨Z1216,Z2232,Z3540,Z1216⟩⟩,⟨⟨Z395,Z1437,(R (R Z2615 u55 55) u59 59),Z3900⟩,⟨(R u80 Z710 80),Z1781,(R u127 Z2850 127),Z4121⟩,⟨Z1076,Z2064,(R u63 (R u61 Z3125 61) 63),Z1076⟩,⟨Z1238,Z2259,Z3619,Z1238⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1268,Z2269,Z3639⟩,⟨(R u1 Z424 1),Z1442,Z2627,Z3909⟩,⟨(R u80 Z816 80),(R (R Z1795 u97 97) u103 103),(R (R Z2883 u55 55) u64 64),Z4138⟩,⟨(R u18 Z1095 18),(R u109 Z2091 109),(R u61 Z3182 61),(R u18 Z1095 18)⟩⟩,⟨⟨Z174,(R u82 Z1322 82),(R (R u109 Z2323 109) u125 125),Z3722⟩,⟨(R Z507 u66 66),Z1503,Z2690,Z3950⟩,⟨(R u82 Z910 82),(R u117 (R u109 Z1886 109) 117),(R u61 Z2930 61),(R u82 Z910 82)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2157 98),(R Z3228 u125 125),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1389 u95 95) u123 123),(R u109 Z2364 109),Z3787⟩,⟨(R Z560 u79 79),Z1541,(R u117 Z2742 117),Z4023⟩,⟨(R Z965 u81 81),(R u98 Z1949 98),Z2994,(R Z965 u81 81)⟩,⟨Z1190,(R Z2219 u123 123),Z3439,Z1190⟩⟩,⟨⟨(R Z347 u79 79),Z1423,(R u80 Z2465 80),Z3860⟩,⟨(R u109 Z653 109),(R (R Z1654 u95 95) u128 128),(R u117 Z2788 117),Z4063⟩,⟨(R (R Z1048 u17 17) u53 53),Z2052,(R (R Z3096 u59 59) u64 64),(R (R Z1048 u17 17) u53 53)⟩,⟨Z1224,Z2240,Z3572,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1277,Z2274,Z3670⟩,⟨(R u65 Z441 65),(R u61 Z1456 61),Z2643,Z3916⟩,⟨(R u80 Z820 80),(R u98 Z1826 98),Z2898,Z4156⟩,⟨(R u82 Z1109 82),(R u109 Z2102 109),(R u61 Z3186 61),(R u82 Z1109 82)⟩⟩,⟨⟨Z187,(R u82 Z1332 82),(R (R u109 Z2328 109) u125 125),Z3759⟩,⟨Z516,Z1515,(R Z2695 u114 114),(R (R Z3963 u15 15) u79 79)⟩,⟨Z935,Z1905,Z2948,Z935⟩,⟨Z1156,Z2170,Z3321,Z1156⟩⟩,⟨⟨Z244,Z1394,Z2374,Z3813⟩,⟨(R Z588 u16 16),Z1547,(R (R u117 Z2750 117) u125 125),Z4039⟩,⟨(R u18 Z973 18),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3001,(R u18 Z973 18)⟩,⟨Z1202,Z2224,Z3491,Z1202⟩⟩,⟨⟨Z353,Z1427,Z2472,Z3866⟩,⟨(R Z665 u79 79),(R u98 Z1736 98),Z2799,Z4073⟩,⟨(R u117 Z1058 117),Z2056,Z3117,(R u117 Z1058 117)⟩,⟨Z1228,Z2252,Z3596,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1286 u81 81),(R u109 Z2306 109),Z3686⟩,⟨(R u65 Z449 65),Z1481,Z2652,Z3925⟩,⟨(R u80 (R Z824 u79 79) 80),(R u98 Z1836 98),(R Z2909 u128 128),Z4165⟩,⟨(R u82 Z1119 82),(R Z2114 u97 97),Z3220,(R u82 Z1119 82)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1363 u31 31) u59 59),Z2343,Z3763⟩,⟨Z541,Z1529,(R u117 Z2727 117),(R (R Z3970 u15 15) u79 79)⟩,⟨Z951,(R u34 Z1922 34),(R (R Z2961 u123 123) u125 125),Z951⟩,⟨(R Z1179 u95 95),(R (R Z2195 u47 47) u59 59),Z3335,(R Z1179 u95 95)⟩⟩,⟨⟨(R Z296 u66 66),Z1399,(R u127 Z2414 127),Z3829⟩,⟨(R u80 Z598 80),(R (R Z1628 u31 31) u64 64),Z2767,Z4048⟩,⟨(R u82 Z1000 82),(R u39 Z2013 39),(R Z3013 u114 114),(R u82 Z1000 82)⟩,⟨Z1213,Z2229,Z3521,Z1213⟩⟩,⟨⟨(R u80 Z388 80),Z1432,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3881⟩,⟨(R u80 Z700 80),(R u39 Z1751 39),(R u127 Z2841 127),Z4115⟩,⟨(R u117 Z1065 117),(R Z2060 u103 103),(R Z3121 u123 123),(R u117 Z1065 117)⟩,⟨Z1233,Z2256,Z3616,Z1233⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u18 Z1303 18),(R u109 Z2313 109),Z3708⟩,⟨Z472,(R (R Z1497 u95 95) u125 125),Z2679,Z3936⟩,⟨(R u80 (R Z828 u79 79) 80),(R u98 Z1841 98),(R u61 Z2917 61),(R u80 (R Z828 u79 79) 80)⟩,⟨Z1129,(R u98 Z2145 98),(R (R Z3224 u125 125) u128 128),Z1129⟩⟩,⟨⟨(R u65 Z225 65),Z1369,(R u109 Z2358 109),Z3773⟩,⟨Z548,Z1534,(R u117 Z2733 117),(R (R Z3978 u15 15) u79 79)⟩,⟨Z961,(R u98 Z1937 98),Z2966,Z961⟩,⟨Z1184,Z2203,Z3375,Z1184⟩⟩,⟨⟨(R u39 Z316 39),Z1404,(R (R Z2457 u16 16) u47 47),Z3848⟩,⟨(R u80 Z610 80),Z1643,(R u117 Z2781 117),Z4056⟩,⟨(R u82 Z1011 82),(R u39 Z2020 39),Z3085,(R u82 Z1011 82)⟩,⟨Z1217,Z2233,Z3542,Z1217⟩⟩,⟨⟨Z402,Z1438,(R (R Z2616 u55 55) u59 59),Z3901⟩,⟨(R u80 Z713 80),Z1782,Z2872,Z4122⟩,⟨(R u18 Z1081 18),Z2067,(R u63 (R u61 Z3128 61) 63),(R u18 Z1081 18)⟩,⟨(R Z1260 u17 17),Z2261,Z3620,(R Z1260 u17 17)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
