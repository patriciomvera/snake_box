import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2577855 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 10604134430) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831894059) (lf 13758980237) (lf 16443580633)) (node (node (lf 43433863536651) (lf 12483182650) (lf 43433863536651) (lf 43433863536651)) (lf 7583703057) (lf 5973385237) (lf 3162407)) (node (lf 30238650327047) (lf 33539064422427) (lf 105181121517887267174711324) (lf 3359067)) (node (lf 1288081172555022350) (lf 1026937276964864194) (lf 129758144512202) (lf 86871082516496))) (node (node (node (lf 4764917767) (lf 1876003) (lf 4764917767) (lf 4764917767)) (lf 8633913991695816810658) (lf 113813078204559) (lf 139104597410012)) (node (node (lf 113811198697611) (lf 1597554) (lf 113811198697611) (lf 113811198697611)) (lf 63225878470707) (lf 6376022039) (lf 3359031)) (node (lf 1269787) (lf 4094124077) (lf 6376087583) (lf 3309923)) (node (lf 811043) (lf 5973286983) (lf 132507057873069) (lf 85772107743256))) (node (node (node (lf 756688309946753158) (lf 113261375242286) (lf 756688309946753158) (lf 756688309946753158)) (lf 12685025453) (lf 62128917192721) (lf 3227907)) (node (node (lf 3422740499) (lf 131956025983066) (lf 3422740499) (lf 3422740499)) (lf 7852236853) (lf 119311240331416) (lf 3408193)) (node (lf 85232590831888008332066826) (lf 139100906021037) (lf 827491) (lf 3178861)) (node (lf 1368103) (lf 1663051) (lf 13577380161132188991536) (lf 138548666662936))) (node (node (node (lf 13624369291) (lf 827446) (lf 13624369291) (lf 13624369291)) (lf 792729753094504590) (lf 7718264915) (lf 3162395)) (node (node (lf 10182981059645284720658) (lf 933989) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1396146674501828646) (lf 120960977551514) (lf 3408207)) (node (lf 120409073868947) (lf 680003) (lf 62129454243913) (lf 3252619)) (node (lf 3825606697) (lf 129206509461643) (lf 1666395641519685682) (lf 138548935098396)))) (node (node (node (node (lf 1597575) (lf 442403) (lf 1597575) (lf 1597575)) (lf 90068884478223274941366282) (lf 14832738445) (lf 70926889558077)) (node (node (lf 43433863667727) (lf 14631329882) (lf 43433863667727) (lf 43433863667727)) (lf 132503030849705) (lf 16443416787) (lf 3309867)) (node (lf 84022336846697872777953286) (lf 1414163272302936090) (lf 121510733389981) (lf 3490139)) (node (lf 87421510402190) (lf 6912811079) (lf 1941613) (lf 9664118800))) (node (node (node (lf 13355786375) (lf 15704342563) (lf 13355786375) (lf 13355786375)) (lf 1417261) (lf 114363102445710) (lf 1139544861982818492)) (node (node (lf 113811198828687) (lf 13825253454) (lf 113811198828687) (lf 113811198828687)) (lf 92487031301390908245950482) (lf 1540282755513466902) (lf 3506487)) (node (lf 50029859676187) (lf 68723570860085) (lf 53332555800657) (lf 3506535)) (node (lf 1859747) (lf 7047159881) (lf 139104396091565) (lf 95667712540696))) (node (node (node (lf 1812062219) (lf 15369355310) (lf 1812062219) (lf 1812062219)) (lf 8707709976289488486540) (lf 132505178595529) (lf 3350935)) (node (node (lf 5570453523) (lf 1876064) (lf 5570453523) (lf 5570453523)) (lf 16443154611) (lf 51133398212635) (lf 3547567)) (node (lf 102815008792731) (lf 851282596235411612) (lf 1876195) (lf 3285391)) (node (lf 30239724199943) (lf 58829979639883) (lf 132507057856689) (lf 95667980976156))) (node (node (node (lf 918828891648401546) (lf 16107044918) (lf 918828891648401546) (lf 918828891648401546)) (lf 96768768655502) (lf 102158438020455122562727954) (lf 3359007)) (node (node (lf 117108525703317) (lf 15704342630) (lf 117108525703317) (lf 117108525703317)) (lf 1515577) (lf 53332555817045) (lf 3178833)) (node (lf 1286173) (lf 1728707) (lf 16175145161) (lf 3375485)) (node (lf 12416524455) (lf 8634058123378647646346) (lf 68727329415221) (lf 10603642910)))) (node (node (node (node (lf 1335443) (lf 1597475) (lf 1335443) (lf 1335443)) (lf 129204361732267) (lf 44535523139599) (lf 14020102025498824900700)) (node (node (lf 87420906365063) (lf 1597541) (lf 87420906365063) (lf 87420906365063)) (lf 797232803100295312) (lf 16443482325) (lf 3457327)) (node (lf 83573018345606) (lf 846779546229620890) (lf 995415378645057692) (lf 3318163)) (node (lf 10537345169) (lf 6912794631) (lf 68726792478797) (lf 119856431841296))) (node (node (node (lf 11208417415) (lf 933923) (lf 11208417415) (lf 11208417415)) (lf 4094042157) (lf 53331750412361) (lf 8658067569)) (node (node (lf 1187857) (lf 131955220676686) (lf 1187857) (lf 1187857)) (lf 98968060313746) (lf 6510288981) (lf 3359035)) (node (lf 50031738724379) (lf 4094074909) (lf 12987084341976450695248) (lf 3309929)) (node (lf 1482915) (lf 13490512009) (lf 9298226494919463764140) (lf 113259898847256))) (node (node (node (lf 5033385995) (lf 11677876270) (lf 5033385995) (lf 5033385995)) (lf 26941189316623) (lf 132505178546321) (lf 3514795)) (node (node (lf 10403111059) (lf 933984) (lf 10403111059) (lf 10403111059)) (lf 12685058197) (lf 12765570287955624935450) (lf 3260741)) (node (lf 102814874558603) (lf 1441222253529727024) (lf 57731273482311) (lf 3391859)) (node (lf 88859811084653856798556166) (lf 99739700883462732043010058) (lf 132506990739632) (lf 113260167282716))) (node (node (node (lf 17043571204107) (lf 113262180548666) (lf 17043571204107) (lf 17043571204107)) (lf 3288719401) (lf 116562394103954) (lf 3490079)) (node (node (lf 1237015) (lf 131957099724906) (lf 1237015) (lf 1237015)) (lf 3825639449) (lf 68725718605909) (lf 3342675)) (node (lf 12684861595) (lf 1646787) (lf 1925227) (lf 3383707)) (node (lf 15637815465) (lf 7315497035) (lf 16980549813) (lf 113260301500446)))) (node (node (node (node (lf 1543626759) (lf 14630469667) (lf 1543626759) (lf 1543626759)) (lf 129205167055019) (lf 12322848423588720623630) (lf 139104664527069)) (node (node (lf 113810124972175) (lf 15705071722) (lf 113810124972175) (lf 113810124972175)) (lf 63225610018867) (lf 5973368903) (lf 3211569)) (node (lf 12416393367) (lf 846779546229620890) (lf 6510338127) (lf 3490145)) (node (lf 1335331) (lf 109964519030918) (lf 110016824868412175078228012) (lf 128652524994576))) (node (node (node (lf 84122371432583) (lf 11677384750) (lf 84122371432583) (lf 84122371432583)) (lf 11879686315) (lf 62128917192781) (lf 1056881)) (node (node (lf 14027202705) (lf 14630559834) (lf 14027202705) (lf 14027202705)) (lf 7852171315) (lf 53332287234073) (lf 3522875)) (node (lf 50029859659787) (lf 8389107741) (lf 106993846205060452603936802) (lf 3441003)) (node (lf 1482925) (lf 15638143177) (lf 62129722695729) (lf 10201382936))) (node (node (node (lf 10403045515) (lf 1597494) (lf 10403045515) (lf 10403045515)) (lf 1360113478899384334) (lf 6107603027) (lf 3244303)) (node (node (lf 14161240211) (lf 15704342629) (lf 14161240211) (lf 14161240211)) (lf 31339772796967) (lf 121510733373595) (lf 3162443)) (node (lf 120407194820755) (lf 1441222253529727024) (lf 1612345848116297766) (lf 3178869)) (node (lf 1384489) (lf 129206509478091) (lf 64329148424243) (lf 10469818396))) (node (node (node (lf 43432789811215) (lf 15369453626) (lf 43432789811215) (lf 43432789811215)) (lf 3288702993) (lf 6241820755) (lf 3227941)) (node (node (lf 3691192343) (lf 138554572243056) (lf 3691192343) (lf 3691192343)) (lf 12416524441) (lf 53332555767837) (lf 3473751)) (node (lf 1302559) (lf 1745097) (lf 1630362445917470762) (lf 3506559)) (node (lf 32438747504683) (lf 7315628109) (lf 2007257) (lf 15369224222))))) (node (node (node (node (node (lf 1138823) (lf 138549069316126) (lf 1138823) (lf 1138823)) (lf 58827026554891) (lf 14832771277) (lf 16443580601)) (node (node (lf 25840603750407) (lf 138550948364346) (lf 25840603750407) (lf 25840603750407)) (lf 91882494582086001678942224) (lf 7852499029) (lf 3309863)) (node (lf 2080563207) (lf 32439015923739) (lf 139103053766869) (lf 3391835)) (node (lf 10551960965571011592206) (lf 1630279) (lf 129758144512170) (lf 9663963152))) (node (node (node (lf 9597689991) (lf 1335397) (lf 9597689991) (lf 9597689991)) (lf 8633859947400709554314) (lf 114363102478534) (lf 139104597409980)) (node (node (lf 96217938911367) (lf 16913031292) (lf 96217938911367) (lf 96217938911367)) (lf 63225610002451) (lf 5570617367) (lf 3408183)) (node (lf 17044376608787) (lf 4094124061) (lf 778319) (lf 3408231)) (node (lf 1368227) (lf 7047028807) (lf 139104127639757) (lf 86871619387416))) (node (node (node (lf 900812294115631238) (lf 119858445107246) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906250925) (lf 101553901283135817486237712) (lf 3260675)) (node (node (lf 5570224147) (lf 14630666330) (lf 5570224147) (lf 5570224147)) (lf 12416622771) (lf 1794139) (lf 3473729)) (node (lf 85232590957988797898440714) (lf 139100906021021) (lf 860261) (lf 3244397)) (node (lf 30239724216359) (lf 50033081294923) (lf 13577380161132188794928) (lf 86871887822876))) (node (node (node (lf 13624500363) (lf 1876022) (lf 13624500363) (lf 13624500363)) (lf 96768768688294) (lf 6107586579) (lf 3244315)) (node (node (lf 86321931657363) (lf 1876082) (lf 86321931657363) (lf 86321931657363)) (lf 1396146674501828630) (lf 990912328639266970) (lf 3440975)) (node (lf 120409073868939) (lf 811075) (lf 62129454243881) (lf 3449251)) (node (lf 7046832169) (lf 129207314768011) (lf 1666395090623021106) (lf 10603487262)))) (node (node (node (node (lf 1204363) (lf 1335350) (lf 1204363) (lf 1204363)) (lf 90068884532266470469812234) (lf 15906480269) (lf 68727329366109)) (node (node (lf 81605370723237347941498886) (lf 786499) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 132503030849681) (lf 14295916693) (lf 3359023)) (node (lf 87421443301523) (lf 1414162721943142426) (lf 139103053766813) (lf 3539291)) (node (lf 10671595673) (lf 6912860231) (lf 68727060930667) (lf 102264245534736))) (node (node (node (lf 10134610055) (lf 15704809578) (lf 10134610055) (lf 10134610055)) (lf 3288703019) (lf 113813011087502) (lf 1139544861982818492)) (node (node (lf 6420178585566483398790) (lf 15369617486) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 92487031319405306755432466) (lf 1540282755513368598) (lf 3522871)) (node (lf 32437539397651) (lf 33539064438813) (lf 70925010280529) (lf 3178857)) (node (lf 368681) (lf 14027399367) (lf 132507057627309) (lf 10200989720))) (node (node (node (lf 2885804043) (lf 11677777966) (lf 2885804043) (lf 2885804043)) (lf 1433647) (lf 114912858284177) (lf 3416479)) (node (node (lf 10403094675) (lf 835680) (lf 10403094675) (lf 10403094675)) (lf 12685090997) (lf 50033349713947) (lf 3178821)) (node (lf 120407194837147) (lf 1135011022027194524) (lf 1908965) (lf 3375473)) (node (lf 56628540203047) (lf 50033081278475) (lf 132507057660081) (lf 10469425180))) (node (node (node (lf 918828892453707914) (lf 933942) (lf 918828892453707914) (lf 918828892453707914)) (lf 96218677297294) (lf 120410819158163) (lf 3408159)) (node (node (lf 117110136316053) (lf 16107044966) (lf 117110136316053) (lf 117110136316053)) (lf 3825655861) (lf 53332555817037) (lf 3244369)) (node (lf 10478164998020038606868) (lf 1859779) (lf 16175145129) (lf 3391869)) (node (lf 15637749927) (lf 1679437) (lf 13724904574675183108148) (lf 102265185058846)))) (node (node (node (node (lf 1597587) (lf 1597603) (lf 1597587) (lf 1597587)) (lf 102815948431499) (lf 44535523106831) (lf 14020102025498824900668)) (node (node (lf 96216999387271) (lf 1876163) (lf 96216999387271) (lf 96216999387271)) (lf 1080961228892078224) (lf 14832803989) (lf 3506479)) (node (lf 86871620378758) (lf 103366643826858) (lf 1135028616360984732) (lf 3375457)) (node (lf 10604478608) (lf 98531217785703672605851654) (lf 68726792478765) (lf 9664462864))) (node (node (node (lf 13355901063) (lf 1335410) (lf 13355901063) (lf 13355901063)) (lf 3288702989) (lf 62128917192783) (lf 8658067553)) (node (node (lf 9731956873) (lf 13825359950) (lf 9731956873) (lf 9731956873)) (lf 1482805) (lf 6510288969) (lf 3391803)) (node (lf 32437673615379) (lf 8389107765) (lf 12987084341976450662480) (lf 3342697)) (node (lf 1417385) (lf 14564335817) (lf 9298240007367613317292) (lf 119856968712216))) (node (node (node (lf 5033517067) (lf 138550143057966) (lf 5033517067) (lf 5033517067)) (lf 25841409253391) (lf 941365585509941392) (lf 3547567)) (node (node (lf 12013723795) (lf 16912449632) (lf 12013723795) (lf 12013723795)) (lf 16443220149) (lf 12765570287405265141786) (lf 3293509)) (node (lf 120407060603019) (lf 175930450870328) (lf 57731273482279) (lf 3424627)) (node (lf 96218610196615) (lf 99740291179273090748661770) (lf 132506990543024) (lf 119857237147676))) (node (node (node (lf 25839664226311) (lf 119859250413626) (lf 25839664226311) (lf 25839664226311)) (lf 3288719377) (lf 119860928987282) (lf 3522847)) (node (node (lf 1677910035) (lf 15704408170) (lf 1677910035) (lf 1677910035)) (lf 3825541145) (lf 68725718605901) (lf 3359063)) (node (lf 14832345243) (lf 1679555) (lf 59930564976683) (lf 3408255)) (node (lf 15637749897) (lf 6241787981) (lf 16443416757) (lf 119857371365406)))) (node (node (node (node (lf 2617368583) (lf 14631067738) (lf 2617368583) (lf 2617368583)) (lf 129204361715851) (lf 12322848423588720590862) (lf 139104664527037)) (node (node (lf 113811198713999) (lf 16107044931) (lf 113811198713999) (lf 113811198713999)) (lf 63225878454323) (lf 5973368855) (lf 3162419)) (node (lf 14563877015) (lf 102816283967642) (lf 6510338079) (lf 3514795)) (node (lf 319523) (lf 113263053914246) (lf 110016824881924623227781164) (lf 131951059927056))) (node (node (node (lf 92919001325703) (lf 102266258800686) (lf 92919001325703) (lf 92919001325703)) (lf 12684992683) (lf 53331750395921) (lf 1056865)) (node (node (lf 7674638247921714299016) (lf 15369715802) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094107701) (lf 12691792317210304249880) (lf 3277117)) (node (lf 50031738740763) (lf 95509714816837451367415836) (lf 106994141370980030466244642) (lf 3457387)) (node (lf 1876141) (lf 14564270217) (lf 62129722499121) (lf 128653061865496))) (node (node (node (lf 11476787339) (lf 13825065014) (lf 11476787339) (lf 11476787339)) (lf 1360112928808026126) (lf 7718215763) (lf 3277077)) (node (node (lf 14161436819) (lf 15705350250) (lf 14161436819) (lf 14161436819)) (lf 31339772796951) (lf 120410684874907) (lf 3244363)) (node (lf 102815008776331) (lf 1597507) (lf 1612345848116068390) (lf 3277173)) (node (lf 3288670247) (lf 129207314784459) (lf 63228563054643) (lf 128653330300956))) (node (node (node (lf 43433863553039) (lf 12483084346) (lf 43433863553039) (lf 43433863553039)) (lf 7583703085) (lf 7852433491) (lf 3260709)) (node (node (lf 30238650327059) (lf 16912449650) (lf 30238650327059) (lf 30238650327059)) (lf 1531963) (lf 68725987057741) (lf 3490135)) (node (lf 17044242358287) (lf 1876169) (lf 1630362445917274154) (lf 3539327)) (node (lf 58827026571307) (lf 14027432139) (lf 2007225) (lf 10604036126))))) (node (node (node (node (node (lf 1204359) (lf 11677319203) (lf 1204359) (lf 1204359)) (lf 58827831861259) (lf 15906513101) (lf 134155989614776)) (node (node (lf 43432789794823) (lf 13826023502) (lf 43432789794823) (lf 43432789794823)) (lf 132503030849709) (lf 14564368595) (lf 3162411)) (node (lf 3691241495) (lf 1414163272303001642) (lf 121510733455517) (lf 3440987)) (node (lf 10671579279) (lf 5302198343) (lf 129758144315562) (lf 10939924496))) (node (node (node (lf 10134560903) (lf 835619) (lf 10134560903) (lf 10134560903)) (lf 8633913990596238000266) (lf 936862535504150670) (lf 139104597278908)) (node (node (lf 113810124955783) (lf 119860592590926) (lf 113810124955783) (lf 113810124955783)) (lf 63225878437907) (lf 6375923735) (lf 3424567)) (node (lf 17044376608779) (lf 8389107771) (lf 778271) (lf 3424615)) (node (lf 1400995) (lf 5973352521) (lf 139104127639725) (lf 10200834072))) (node (node (node (lf 900812294652502150) (lf 11677728814) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906349229) (lf 132505178595533) (lf 3293443)) (node (node (lf 3422773267) (lf 138553095848026) (lf 3422773267) (lf 3422773267)) (lf 12685058227) (lf 51133398278219) (lf 3506497)) (node (lf 87421711769747) (lf 139100905971869) (lf 893029) (lf 3309933)) (node (lf 56628003282983) (lf 58829174317131) (lf 13577380161131920359472) (lf 10469269532))) (node (node (node (lf 7453250302387237781643) (lf 835638) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 792729753094504590) (lf 7718199315) (lf 3375389)) (node (node (lf 99516071190675) (lf 16912449637) (lf 99516071190675) (lf 99516071190675)) (lf 1396146674501730326) (lf 120410617757850) (lf 3457359)) (node (lf 6862900449933387776138) (lf 1630403) (lf 13282128667113555558440) (lf 3187075)) (node (lf 7046897705) (lf 8043708269824413548682) (lf 2007157) (lf 10940039198)))) (node (node (node (node (lf 1335435) (lf 12482723875) (lf 1335435) (lf 1335435)) (lf 102816082665643) (lf 1695823) (lf 68727329366077)) (node (node (lf 87420906365067) (lf 1597536) (lf 87420906365067) (lf 87420906365067)) (lf 132503030833297) (lf 14832836821) (lf 3408175)) (node (lf 87421443301511) (lf 103916399648939) (lf 139103053717661) (lf 3244381)) (node (lf 10671595665) (lf 5302181895) (lf 62129722712141) (lf 13087408144))) (node (node (node (lf 11208351879) (lf 16107044899) (lf 11208351879) (lf 11208351879)) (lf 4094009387) (lf 1712209) (lf 1056863)) (node (node (lf 7600770206283894702214) (lf 13825261646) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 102816485367955) (lf 1540282755110715414) (lf 3211577)) (node (lf 50029725442067) (lf 68723570860077) (lf 106390194929471084095537232) (lf 3211625)) (node (lf 10773348927599370633250) (lf 14564270279) (lf 9298240007368016167116) (lf 102264782405656))) (node (node (node (lf 5033287691) (lf 128654538260526) (lf 5033287691) (lf 5033287691)) (lf 26941189349415) (lf 132505178595473) (lf 3449251)) (node (node (lf 12013707411) (lf 15704342624) (lf 12013707411) (lf 12013707411)) (lf 12416622741) (lf 12765570287955625001034) (lf 3195205)) (node (lf 102814874558611) (lf 4094107697) (lf 1941733) (lf 3457393)) (node (lf 56628003266567) (lf 58829174300683) (lf 132506789224625) (lf 102265050841116))) (node (node (node (lf 918828892453732493) (lf 16912449590) (lf 918828892453732493) (lf 918828892453732493)) (lf 1450033) (lf 119860996235458) (lf 3440927)) (node (node (lf 810733705035423890) (lf 933990) (lf 810733705035423890) (lf 810733705035423890)) (lf 3825655849) (lf 68725987057755) (lf 3162451)) (node (lf 10478164998020038606860) (lf 696397) (lf 15638012073) (lf 3416479)) (node (lf 12416589993) (lf 5436448843) (lf 13724936101521842143284) (lf 10603749406)))) (node (node (node (node (lf 873787397950750854) (lf 13825064995) (lf 873787397950750854) (lf 873787397950750854)) (lf 129205167038635) (lf 43435743043599) (lf 14020102025498824769596)) (node (node (lf 113809185431687) (lf 835651) (lf 113809185431687) (lf 113809185431687)) (lf 1466419) (lf 16443416725) (lf 3522863)) (node (lf 86871553228934) (lf 103366643826842) (lf 6510338139) (lf 3408225)) (node (lf 10604445840) (lf 113812943986823) (lf 62129722466349) (lf 9664503824))) (node (node (node (lf 13356032135) (lf 16912449571) (lf 13356032135) (lf 13356032135)) (lf 7315267629) (lf 53331750412305) (lf 1056893)) (node (node (lf 11879456911) (lf 138552290541646) (lf 11879456911) (lf 11879456911)) (lf 3825639475) (lf 6510288921) (lf 3473723)) (node (lf 50029859659795) (lf 4094009373) (lf 1859683) (lf 3359083)) (node (lf 1482921) (lf 15638077641) (lf 1974385) (lf 10201333784))) (node (node (node (lf 11476770955) (lf 12482723894) (lf 11476770955) (lf 11476770955)) (lf 1360113478899417126) (lf 1080978823225868432) (lf 3383707)) (node (node (lf 14161207443) (lf 835685) (lf 14161207443) (lf 14161207443)) (lf 16443154581) (lf 121510733439179) (lf 3342661)) (node (lf 120409073885339) (lf 175930450870320) (lf 57731273252903) (lf 3473779)) (node (lf 92370185240710) (lf 99740291233316286277107722) (lf 132506722107568) (lf 10469769244))) (node (node (node (lf 43431850270727) (lf 12483035194) (lf 43431850270727) (lf 43431850270727)) (lf 7583703087) (lf 1744981) (lf 3178789)) (node (node (lf 30238650343447) (lf 138554169589866) (lf 30238650343447) (lf 30238650343447)) (lf 11511025036863824265240) (lf 68725718605853) (lf 3408215)) (node (lf 14832607389) (lf 1745091) (lf 58830516477995) (lf 3441023)) (node (lf 8560118009301034123400) (lf 7315529805) (lf 1135041811574325428) (lf 10603986974)))) (node (node (node (node (lf 4764852231) (lf 786467) (lf 4764852231) (lf 4764852231)) (lf 129205167022219) (lf 12322848423038629232654) (lf 139104664395965)) (node (node (lf 96217938911371) (lf 16107724912) (lf 96217938911371) (lf 96217938911371)) (lf 63225475784723) (lf 5973270551) (lf 3277107)) (node (lf 10268876937) (lf 1548349) (lf 778331) (lf 3539297)) (node (lf 352291) (lf 1646665) (lf 139104396091627) (lf 9664610320))) (node (node (node (lf 110511187435657) (lf 11677491246) (lf 110511187435657) (lf 110511187435657)) (lf 11611234445) (lf 62128917192777) (lf 3162371)) (node (node (lf 1204243) (lf 14630568026) (lf 1204243) (lf 1204243)) (lf 3825639445) (lf 14564368537) (lf 3350935)) (node (lf 50031738707987) (lf 103916399665309) (lf 125359560868002) (lf 3506539)) (node (lf 1876149) (lf 15638012041) (lf 62129454063665) (lf 131951596797976))) (node (node (node (lf 13624270987) (lf 14630469686) (lf 13624270987) (lf 13624270987)) (lf 97318524510351) (lf 63228026200147) (lf 3162391)) (node (node (lf 7748434236364146507923) (lf 16107044965) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 31339772698647) (lf 120960977617098) (lf 3342667)) (node (lf 120407194820747) (lf 581699) (lf 1612345298024710182) (lf 3309941)) (node (lf 3825541159) (lf 129207314800843) (lf 1666395641519816786) (lf 131951865233436))) (node (node (node (lf 25840603750411) (lf 128655343566906) (lf 25840603750411) (lf 25840603750411)) (lf 3288670225) (lf 6241853525) (lf 3309861)) (node (lf 2080563219) (lf 33539064487979) (lf 53332555702301) (lf 3539287)) (node (lf 1288081172555055126) (lf 1745101) (lf 1630361895557480490) (lf 83572547584016)) (node (lf 58827831877675) (lf 14832738507) (lf 1908953) (lf 128653464518686))))) (node (node (node (node (node (lf 1335431) (lf 11678277678) (lf 1335431) (lf 1335431)) (lf 90067113590792198824411146) (lf 15906611405) (lf 2072701)) (node (node (lf 43433863536647) (lf 14630469699) (lf 43433863536647) (lf 43433863536647)) (lf 97318524493969) (lf 14832804051) (lf 3244331)) (node (lf 3691175943) (lf 1414163272303001626) (lf 139103053766861) (lf 3473755)) (node (lf 10671546511) (lf 56630151028807) (lf 129207784521898) (lf 95667175669776))) (node (node (node (lf 11208302727) (lf 1335398) (lf 11208302727) (lf 11208302727)) (lf 8633913991695749628042) (lf 114363102478478) (lf 139104060407996)) (node (node (lf 113811198697607) (lf 13825212494) (lf 113811198697607) (lf 113811198697607)) (lf 92484965266054652776169490) (lf 1540282755513466950) (lf 3473719)) (node (lf 32437673631771) (lf 33539064504349) (lf 6375989279) (lf 3457383)) (node (lf 1466531) (lf 7047094345) (lf 139104396091597) (lf 10939990040))) (node (node (node (lf 1138699) (lf 11677769774) (lf 1138699) (lf 1138699)) (lf 15906218125) (lf 114912858316945) (lf 3326211)) (node (node (lf 5570256915) (lf 827488) (lf 5570256915) (lf 5570256915)) (lf 12148170901) (lf 51133398278171) (lf 3522881)) (node (lf 87421711769739) (lf 139100905906333) (lf 958565) (lf 3342701)) (node (lf 56628540153895) (lf 58829979623499) (lf 132507057856721) (lf 10940022812))) (node (node (node (lf 9887797121270329483274) (lf 15704342582) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 96768768688270) (lf 63228026183699) (lf 3490077)) (node (node (lf 99516339658901) (lf 16913309820) (lf 99516339658901) (lf 99516339658901)) (lf 1396146124410372118) (lf 1810525) (lf 3490127)) (node (lf 8043618171440365453450) (lf 1663171) (lf 13282160193960214593576) (lf 3219847)) (node (lf 11879653543) (lf 8634004080183119200394) (lf 68727329415253) (lf 95668115193886)))) (node (node (node (node (lf 1597579) (lf 12483584058) (lf 1597579) (lf 1597579)) (lf 96218878664843) (lf 44535523139655) (lf 68726792364093)) (node (node (lf 113809185431691) (lf 1876035) (lf 113809185431691) (lf 113809185431691)) (lf 132503030800529) (lf 16443449557) (lf 3440943)) (node (lf 86871620378770) (lf 103916399583387) (lf 139103053652125) (lf 3342685)) (node (lf 10671562897) (lf 56630151012359) (lf 62129722712109) (lf 113259361976336))) (node (node (node (lf 13355835527) (lf 16107462768) (lf 13355835527) (lf 13355835527)) (lf 7315234859) (lf 53331750412365) (lf 25636634718)) (node (node (lf 7600842263877932630150) (lf 128656685744206) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 102266662445218) (lf 1777753) (lf 3309881)) (node (lf 32437539397643) (lf 68723570860061) (lf 12987084341976450695256) (lf 3260777)) (node (lf 1384611) (lf 15638012103) (lf 8855504637150434525356) (lf 13087473688))) (node (node (node (lf 2885902347) (lf 131953073193006) (lf 2885902347) (lf 2885902347)) (lf 26941189349391) (lf 132505178579089) (lf 3482023)) (node (node (lf 14161191059) (lf 16107044960) (lf 14161191059) (lf 14161191059)) (lf 16443187381) (lf 12765570287955625000986) (lf 3227973)) (node (lf 120407060603027) (lf 175925887434800) (lf 2007269) (lf 3482023)) (node (lf 56628540137479) (lf 58829979607051) (lf 132506990739664) (lf 13087506460))) (node (node (node (lf 1171471) (lf 13087752250) (lf 1171471) (lf 1171471)) (lf 3288719405) (lf 981901281160872082) (lf 3473695)) (node (node (lf 954862087519248530) (lf 16912449638) (lf 954862087519248530) (lf 954862087519248530)) (lf 3825655833) (lf 53332555816989) (lf 3277139)) (node (lf 10478164998020038557708) (lf 11953940565911115726914) (lf 1080992018976014504) (lf 3359103)) (node (lf 11879653513) (lf 6241755211) (lf 16980549845) (lf 13087522846)))) (node (node (node (node (lf 1105927) (lf 13825761358) (lf 1105927) (lf 1105927)) (lf 102816082649227) (lf 12322848423588720623686) (lf 14020102025498287898684)) (node (node (lf 96217938927759) (lf 1597542) (lf 96217938927759) (lf 96217938927759)) (lf 32439284441139) (lf 9003002018649834406036) (lf 3178801)) (node (lf 1253401) (lf 103366643761306) (lf 794719) (lf 3440993)) (node (lf 10470228112) (lf 927851487757353094) (lf 110016382146554406048989228) (lf 9664512016))) (node (node (node (lf 7305658333200028598407) (lf 16912769148) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315365933) (lf 62127843434513) (lf 8657969249)) (node (node (lf 14026940559) (lf 14630518874) (lf 14026940559) (lf 14026940559)) (lf 4094074931) (lf 53332287332377) (lf 3506491)) (node (lf 32437673615371) (lf 8389107757) (lf 63229100089443) (lf 3391851)) (node (lf 1876137) (lf 14027399305) (lf 62129722695761) (lf 10201374744))) (node (node (node (lf 13624254603) (lf 548918) (lf 13624254603) (lf 13624254603)) (lf 1360113478899417102) (lf 1728595) (lf 3178765)) (node (node (lf 12013756563) (lf 1876070) (lf 12013756563) (lf 12013756563)) (lf 9002857885867424759956) (lf 121510733439131) (lf 3342663)) (node (lf 102815008776339) (lf 175930450837552) (lf 1612345848116297798) (lf 3539315)) (node (lf 95668720124038) (lf 120410416455883) (lf 1085497268139327664) (lf 10469810204))) (node (node (node (lf 25840603766799) (lf 12483076154) (lf 25840603766799) (lf 25840603766799)) (lf 62125695688721) (lf 5973385299) (lf 3195173)) (node (node (lf 2080579607) (lf 16107061360) (lf 2080579607) (lf 2080579607)) (lf 12416622745) (lf 68725987057749) (lf 3424599)) (node (lf 8117414155484147122316) (lf 1679561) (lf 1630362445917470794) (lf 3473791)) (node (lf 1400875) (lf 5436448781) (lf 2007273) (lf 10604027934)))) (node (node (node (node (lf 2617434119) (lf 1335392) (lf 2617434119) (lf 2617434119)) (lf 6862972516324592599178) (lf 114912858300559) (lf 139104127525053)) (node (node (lf 113810124955787) (lf 933955) (lf 113810124955787) (lf 113810124955787)) (lf 32439284424723) (lf 6376022087) (lf 3309875)) (node (lf 7969822186296669536392) (lf 4094124085) (lf 6376087631) (lf 3162467)) (node (lf 417827) (lf 5436416071) (lf 132507057873101) (lf 138548129792016))) (node (node (node (lf 110512261243017) (lf 13087653934) (lf 110512261243017) (lf 110512261243017)) (lf 15906218155) (lf 53331750363153) (lf 3187075)) (node (node (lf 1812127763) (lf 128657491050586) (lf 1812127763) (lf 1812127763)) (lf 7852204085) (lf 14564270233) (lf 3375425)) (node (lf 50031738707979) (lf 139100906021045) (lf 1876069) (lf 3539307)) (node (lf 1026919682631073954) (lf 8560262142083443769480) (lf 13577380161132188991568) (lf 10201481240))) (node (node (node (lf 11476885643) (lf 786486) (lf 11476885643) (lf 11476885643)) (lf 96218744414351) (lf 63227623530515) (lf 3326231)) (node (node (lf 46732801187861) (lf 16108003440) (lf 46732801187861) (lf 46732801187861)) (lf 30239992635415) (lf 120960977617050) (lf 3359055)) (node (lf 120409073901723) (lf 614467) (lf 1908841) (lf 3342709)) (node (lf 7046766631) (lf 120410416439435) (lf 1666395641519816754) (lf 10469916700))) (node (node (node (lf 43432789794827) (lf 131953878499386) (lf 43432789794827) (lf 43432789794827)) (lf 7583703081) (lf 7852466261) (lf 3326245)) (node (lf 3691175955) (lf 33539064487963) (lf 68725987057693) (lf 3178841)) (node (lf 1288081172555055118) (lf 1876181) (lf 130307900137643) (lf 85771570872336)) (node (lf 32438747488267) (lf 15906480331) (lf 1908921) (lf 131951999451166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e1a47ec5450b31 0x105a47fc28104ea 0xe02480c4330a32 0xeac21349038766) (w 0xe0c2ab49058856 0x24263b88668920f 0x1dc435f490b8d7e 0x243e09d817c921b)) (q (w 0x109a068c0d10629 0x244e04d8911888e 0x21d2363c6530d8d 0x1d8c38b49158276) (w 0x245e28d85328e2f 0x18ba48cc9090e25 0x19c4328891b8ef2 0x18ba48fc181123b))) (q (q (w 0x1dba490c6550ede 0x1dbe31787130ee2 0x1dc435849238a66 0x1ffc2208780924b) (w 0x1b4c388867c924f 0x24ae1b78929835a 0x1574496c64f0e4d 0x1a2e486868a925f)) (q (w 0x1602498c3dd09b9 0x240a499c36706d6 0x24de214893587f6 0x111e223844b0701) (w 0x24e620f83b7006d 0x1d0a339c6530ce5 0xdbc2cc86cf0ec2 0x24ee10c826a8b33)))) (q (q (q (w 0xd5a49ec1cb04a9 0x13bc3ee493f84ea 0xe0c21549419182 0x251619187dc9287) (w 0x9a24a3c4410a65 0x147445b49498152 0x4ec0bf494b8a2e 0x24de49b842a929b)) (q (w 0x1a6a4a7c20104ad 0xaa433a869b8eca 0xc941a842a9835a 0xe5c222838086a3) (w 0x3d40c043978756 0x8ec11f862292a3 0x255649286be92a7 0x1f6a4abc59d0b9d))) (q (q (w 0x25663e987d107ba 0x256e327869104b1 0xc524aec59d0b01 0x27400a495f8686) (w 0x258641c88591016 0x1b1438cc71b0e31 0x1b963a786e492c7 0x1ed24b2c63b0fe9)) (q (w 0x1c6c37349678c76 0x1a92349c6930dcf 0x2464298464d8c9a 0x53c0a980148d4b) (w 0x25a63b887009233 0x194435b496b8e26 0x25b63b686b28d6f 0x1adc384496f8cd6))))) (q (q (q (q (w 0x21d41a188d28d6f 0x25ce31d887492e3 0x25d631d863511a5 0x21ca4bbc63b116d) (w 0x2466437880f1232 0x206e444881b0029 0x24640aa814d02a2 0x20dc45180149233)) (q (w 0x207c446801492f3 0x21bc407801492f7 0x1dd63ba862e901f 0x25f628383d709c1) (w 0x1a424bfc96306a9 0x256c36149818c9e 0x25ec04f88a68d87 0x21124adc5230a2e))) (q (q (w 0x260e28b88a70152 0x229c4bd83df00c9 0x261e29287f0930b 0x596007801302c9) (w 0x13724c3c523130d 0x1a824c4c36706d2 0xb944c5c6bf0ee2 0x15342a78620931b)) (q (w 0x26463b186f6931f 0x265625589938cda 0x19b24cbc7710de5 0x248435f49998c9a) (w 0x524cec3551337 0x1dda405c8591016 0x1a4631786910e9e 0x194c34a499f84b2)))) (q (q (q (w 0x1b8a4d0c2590d2b 0x141c1c049a39322 0x269e4cb8712934b 0x19c24d4c76d0ed5) (w 0x243437946518ca2 0x1bce05481888ce3 0xdba486c0a904cd 0x153c31149ab8d96)) (q (w 0x20dc0df49ad8a9a 0x192433f483791ce 0xaf44944649835a 0x35426f42bd86de) (w 0x149428b87f48cff 0x24a63b7853091cf 0x21d24d7c15f0311 0x55c40d49b18a2e))) (q (q (w 0x16124d9c15f02b6 0x26341ac49b58432 0x1b0c1aa435990be 0x26de28b85308d87) (w 0x1c4c36fc7710dbd 0x26ee3b687029373 0x1b9433749bd8dea 0x27061b28398937f)) (q (w 0x23b44e1c4611179 0xc9419187e0938b 0x272619c899c938f 0x272e43d83230fb1) (w 0x27363ef83231101 0x273e3e4833910a5 0x27463ed833911e9 0x201e403883f0029)))))) (q (q (q (q (q (w 0x205e44288170029 0x20044e9c5370ff9 0x275e29b88cc93ab 0x27663ea8129116d) (w 0x276e050821704cd 0x1de21cbc3970ba9 0xee42ea47798e36 0xfec22a49dd8766)) (q (w 0x277e214842b0766 0x22da4f0c64f0e99 0x278e3ea88d309ea 0x279611d82450b09) (w 0x279e2a684050b65 0x27a61bc837d08a9 0xcbc4f5c2010611 0x57c0a588750faa))) (q (q (w 0xc5443a49ed8242 0xd5a4f7c2950542 0x1d8c3a949f184e6 0x27d6316835693e7) (w 0xa424fbc5890ba1 0x5d41a549f983da 0x21740e588bc93f7 0x1d443b686a293fb)) (q (w 0x16c62a685b093ff 0x280616182cb0629 0x72c501c2691089 0x1afc1a94a058382) (w 0x178c24f855c940f 0x192c32787510e4e 0x88a24fc6a30d4e 0x1c9e18a831b0476)))) (q (q (q (w 0x252c453815f013e 0x282640f852311ce 0x19d4505c7650c79 0x80c506c1ad0002) (w 0x1db43a84a0f83f6 0xa8450488749423 0x80412d4a09852a 0x285635f89f09427)) (q (w 0x27fe2ef89ff05cd 0x148c4c1824b1411 0x2826468885f11ce 0x129432587230ab9) (w 0x192e2ef89ff0ea2 0x1c8e3a8876d0e45 0x128425285e30aba 0x127e24f82e68943))) (q (q (w 0x217c0e584a18942 0x260c46685371412 0x232c46888e70a46 0x95c3458354894b) (w 0x129628b84a493ff 0x18f631f863d0001 0x44231fc3ab1381 0x62450bc0030016)) (q (w 0x286e01984289433 0x19fe0ac867f0311 0x280a50ec15d1431 0x25ec3c9803104e6) (w 0xc543ea80d3031a 0x27d41a9831d0672 0xb9435086550d7e 0x18b408b82ef143a))))) (q (q (q (q (w 0x252c0af818901e2 0x18fc2134a0391ce 0x25ec1ef863f8856 0x1ed450fc10b021a) (w 0x252c0af81891406 0x280e29188a711ce 0x9cc4f6895506a9 0x14dc46849ed8c5a)) (q (w 0x1ad4327873b0afa 0x7dc21583090782 0x21141348267006a 0x5740ac897b13da) (w 0x1e4c50f81890242 0x229c473894b031e 0x280c43a83250a46 0x281a4f6c85f140a))) (q (q (w 0x3e417286a10caa 0xc944f687b505de 0x18b45028a0310ea 0x8e411249ed90be) (w 0xc1c15088d09407 0xd5435f86550d62 0x1ac6090885f0c5a 0x1ac2502c76d0d19)) (q (w 0x2112358c32504da 0xd640e081cb04d6 0x1ed450e82ef1406 0x1ac40c480f1143e) (w 0x252c31682fb064a 0x148c453881f11ce 0x6fa1acc26d10be 0x162c19e88cf0512)))) (q (q (q (w 0xf0405c857b032e 0x232440f842b0852 0x19fc0ba85128c5b 0x27044bd837706f2) (w 0x8340fb862d0066 0xa54422831b062a 0x1cd417282e30396 0x27d435f86550d42)) (q (w 0x287c3da8a1d05de 0x21d40af818901e2 0x12944f6826d06b2 0x233446988e71296) (w 0x232c42f8523114e 0x9ac501826886b3 0x18b62438512894b 0x9aa1acc51706b1))) (q (q (w 0x1294350c1a3034a 0x1ac64aa8308894b 0xe0239ac15f09bd 0x194c35c49558892) (w 0x1ae607881888ca7 0x15724f6c53d0b0d 0x152429e49f58396 0xc1a510c1a9140f)) (q (w 0x1842c34a23864a 0x172c1344a2580be 0x279e11f821f13ce 0x1602513c3dd0855) (w 0xd429e858713ce 0x229c1ee842b084e 0x207c44683590a46 0x29428b894b1192))))))) (q (q (q (q (q (q (w 0x5744bd8523114e 0x252c28b815f02b2 0xed422949e791ce 0x161a514c5d10ba6) (w 0x27b2515c05b00ba 0xf74464881f111a 0x252c29188a706b2 0x5d418a49ed8a2e)) (q (w 0x8fc203821f0a26 0x11ac4f68a210b02 0x256c27284e101b6 0x2a405283dd013e) (w 0xd6429188e7114e 0x252c28b881f111a 0x35423849ed93ce 0x223427284e1090e))) (q (q (w 0x239c0c4894b0a2e 0x229a4f3c9e713da 0x252c4f383dd0a46 0x229a1acc3590a2e) (w 0x252c1ee89e78a2e 0x16742c149ed8a46 0x28be2f285de945b 0x9a2518c5e50c41)) (q (w 0x12442884a33806a 0x8641334a358c4e 0x28d651a8622946f 0x28e62f2831d0c49) (w 0x188251dc6bf06ad 0x145c42f4a3d8b3a 0x29060378256947f 0x13941b48a210b0d)))) (q (q (q (w 0x281a521c94b13da 0x252c4f684e506d2 0x187c18a821e940f 0x290c50385810b4a) (w 0x13844ad801101b6 0x27c05280a909ca 0x252c4f68359030a 0x54519821e92b7)) (q (w 0x138433f8a1d02be 0x1154281818f0172 0x16942ce85a30702 0x161c2c081a50a9a) (w 0x10ac21383ab06ca 0x269628189a4940f 0x28845034a1d89ba 0xd644ad842b06ca))) (q (q (w 0x279a4adc94b13da 0x239c4ad89e78a46 0xcc28b897a92b7 0x281e164862493db) (w 0x28c23a8ca050ea1 0x137a518c5dd0b12 0xf7c2724a4382c2 0x291e3a7873a948b)) (q (w 0x292e2be8a498d6a 0x293631382d30c41 0x293e11f824304cd 0x294611d824104cd) (w 0x99a529ca4f0c4e 0xc40ea4a5583ce 0x295e133826b03ce 0x2966252805f04d5))))) (q (q (q (q (w 0x296e0e081cb108a 0x201a52ec2a1060d 0xc2252fc0150d42 0x2986100857b1492) (w 0x1a8c531c76d0e6d 0xc24524857894cb 0x232c42285370402 0xd418e858914b2)) (q (w 0x544d886250c42 0x4840ae815f0912 0x137433f84e108e2 0x232446689a511a2) (w 0xd941d58517103e 0x256c1ac842b084e 0x29264f3894b11ce 0x193c35a83230611))) (q (q (w 0xf0429b857d0e76 0x1f5409088cb1492 0x296442282010296 0x57c4d8895b119a) (w 0x23444a588e70312 0x19fc00a89ed006a 0x279c1ef881f11ce 0x296652483671296)) (q (w 0xd042d7844d032d 0x1224312862112e2 0x62426f810d08e2 0x232430382fb02be) (w 0xa8442f49718cfe 0x1cec32786b5060a 0x99c42282010af6 0x91411285af0b96)))) (q (q (q (w 0x1894310831d0b12 0xf7c1eb83c106b2 0x232440f894b1492 0x2964214895b119a) (w 0x11c2327c9b113ce 0x14dc32546b58912 0x217c46582a114b6 0x193c2f286b509be)) (q (w 0x10a446889711362 0xd6433f801514b2 0xf7c1eb836711ce 0x207c4a589e71492) (w 0x192e4ad8517119a 0x7040e584a51089 0x23441508537093e 0x256c46683df1196))) (q (q (w 0x13640c4885f01e2 0x252c4738a490c96 0x127e4d8851713ce 0x16bc327c4490851) (w 0xc5c069823f13da 0xf5c4ad861f062a 0x23244d289e707be 0x6241ac83670a2e)) (q (w 0x252c524864b09b2 0x65a39dc49f11ce 0x27b408684290896 0x148c18680d3130a) (w 0xd9c28b88c9134a 0x1ac47384d90312 0xf7c1eb849f0682 0x192c28589e71492)))))) (q (q (q (q (q (w 0x65a4b8c94b06b2 0x2ea4c2c44b143e 0xec40858197050e 0x1c9c4c2842913da) (w 0xcfc03581bf12e2 0xf5c4ad86230682 0x142c40f89e707be 0xd9c28b88c9134a)) (q (w 0x192c26c818906b2 0x127c473894b1492 0xb2415843b18e76 0xec430e831501a6) (w 0x192c26c8189093e 0x239c1ac8517103e 0x16ba1acca491296 0x14dc2be43b18b96))) (q (q (w 0x192e2c48626893f 0x15dc3a987630e71 0x194c182473b8bba 0x1cde50287368ea7) (w 0x15da40fc15f0635 0x9b42ea494b8b12 0xd9c1b484e492e3 0x1bb63b286ec930b)) (q (w 0x282446885370941 0x148c1ac89830396 0x256c28b88cd11ce 0x12863b286d886b3) (w 0x1b661b783d10d96 0x145c4658359147d 0x294054880686b3 0x256e1ee84e491cf)))) (q (q (q (w 0x1c9e18d81a50e4d 0x1e6a4c1c5ef0c49 0x9d44d8c84f04e6 0x23fc4d849e78496) (w 0x26c62c5861691ff 0x27b605280310311 0x170a502c4db0311 0x1d8c3924a098b16)) (q (w 0x1d8e02c84268e4b 0x157250fc48d0701 0x2a42134a3f8a6e 0x29661fe84de9493) (w 0x15da52dc3ad0701 0x291c2bd4a319462 0x29a6054842a94cf 0x1e9e3d787a70029))) (q (q (w 0x195632a87690c2d 0xdbc0008a0b0d95 0xa5c14f8a0c8d97 0x6be0d780149417) (w 0xd2a535c48f0c41 0x14ba536c61d05a6 0x1382537c63b12fe 0x108a538c50707b6)) (q (w 0x1dc3c44a7387ba 0x139253bc83914eb 0x3dc0be4a5994b2 0x1db43354a798a4a) (w 0x1dbe3b7852e94f7 0x133453ec9bb0ee5 0x18cc2768a7f8c5e 0xf2c3654a818a2a))))) (q (q (q (q (w 0x1841f343cb8786 0x602541c4df09ba 0xd4a542c2e31332 0xc52543c6350672) (w 0xc0c2f14a8982be 0x19543804a8b8afa 0x162c2bb4655899a 0x12ac4d385328e03)) (q (w 0x1c0e53d8702951b 0x116623184590d95 0x29ee16482d30625 0x24aa547c12702f9) (w 0x1342548c45b0532 0x29541354a9389da 0x1d8e030876294ab 0x1b7254ac96b0a5d))) (q (q (w 0x41e986470d7a 0x2a662d18580952f 0x10f42df4a9b87b2 0x63c3c34a9d8ac2) (w 0x24740be4a9f886a 0x26664cc82e2923b 0x1bde37b87170a5d 0x1c5e25489930301)) (q (w 0x5f2550c4330b7d 0x4ec48e4995932a 0x18bc3bc86fa9547 0x18ba552c4ab0ef3) (w 0x13fc3b74aa78ee6 0x214c1a187c89553 0x1dba555c4ed09de 0x1db43b94aad89da)))) (q (q (q (w 0x18443b5c62f0ed6 0x1b5636a836e8ee7 0x18ba557c09f0311 0x1d3e3a787778eee) (w 0x20ea558c42d0a61 0x2ace18e8313064a 0x1bea55ac1050301 0x41455246fb8e36)) (q (w 0xc2c329877a954b 0x1b243554ab78c5e 0x18bc171877b0d57 0x109c01784228d93) (w 0x624019842a9573 0x1d363a7874c9577 0x1db4553474f8b7e 0x2af621985308edb))) (q (q (w 0xe662118ab90731 0xdba55fc10502f9 0x2a5426646cf8d9e 0x1ace3b686b2952b) (w 0x1454556476d8612 0x1dc438989b6955b 0xf641cc46698cd2 0x1b4e369836e8ee3)) (q (w 0x159a560c2350b31 0x2b0e2ab855d03be 0x1392384c71b0e11 0x4141714ac582c6) (w 0x1ace3598306958f 0x133a564c76f1089 0x174253ec62f14fa 0xe2c20b4acb8abe)))))))) (q (q (q (q (q (q (q (w 0x24061c58900959b 0x2b3e186823b043d 0xd5a568c07902fd 0xdac5104ad385de) (w 0x75e0d181d69443 0x17d2237c36908dd 0xd941cd45f58a9e 0xac60d382b08737)) (q (w 0x88210fc1a5043d 0x6941124221834a 0x88e0d28222844b 0x11b21f2c36707c9) (w 0xda4238446d86d2 0x11ce1b4847288e3 0xaba0eac1a303a9 0x69411342af834e))) (q (q (w 0xfa61b383e8844f 0xf9a2d7c54d0b5d 0xd9c49a43e786ce 0x15be2a5856e926b) (w 0x16b22d9c54d0b65 0x27c47345ad8a9a 0x1ad61b486b491cf 0x280a29ec1a90a79)) (q (w 0x69c5674a03834a 0x8260ce8208959f 0xf5248bc63b122d 0xd7c1e943d586be) (w 0xf461af83d087a7 0x1592105c19d0415 0x150c2b345658a86 0x17b62a385ec8acf)))) (q (q (q (w 0xaaa2f5c5470bd5 0x67c15342ab833e 0x166e2a2859a854f 0x11a22cbc5450b2d) (w 0x674103446986c2 0x7460cd81d0840f 0x14e21c9c35d0725 0x68429d45398342)) (q (w 0x254628d89508a77 0x243a1d8c54d0761 0x1454549490f8a42 0x24e61ca89389527) (w 0x295a4a3c637128d 0x67c15446a18d42 0x295e1af8a968553 0x2a32507c19d141d))) (q (q (w 0xd7c1e54a8d8a2e 0x11661b084588797 0x27221cbc365072d 0xd8454849c98c6a) (w 0x191632280009523 0x2323c6470001 0x190c00046418c82 0x190e33a81ac8003)) (q (w 0x6b233ac6770359 0x19ec0d646778cf2 0x6b633e81ac8cf3 0xdba33dc6cd06dd) (w 0x1dec317436f8da2 0x199e38d86668c5f 0x197233ec7650e3d 0x1d94330465d8eca))))) (q (q (q (q (w 0x1a063b286808cc3 0x19d2342c7650d09 0x1d9c33d46758ece 0x19063b086408cf7) (w 0x1b3a33bc7610ced 0x1d2439746cd8ec2 0x63a480008d9f 0xdba33cc7490cf1)) (q (w 0x1c44322436f8e92 0x1b4638886d28c8b 0x191a32fc6bd0cbd 0x68c00a46478d7a) (w 0x6c60d880148347 0x520d4c1a90029 0x69400a41998332 0x69e0d38014834b))) (q (q (w 0x5235ec8230029 0x209c00a46d38fca 0x1c6e41980148e23 0x5238fc82f0029) (w 0x20ac00a472f8f8e 0x563c280148e93 0x6fa003c007037d 0x440df400d801a)) (q (w 0x6fe40981be8023 0x14ea29cc3630a71 0x150429c453b86c6 0x14ee2a0853a8a73) (w 0x6a229ec36b0a79 0x20440cc41a986d6 0x1af644886bc8333 0xec20dfc893037d)))) (q (q (q (w 0x1fbc36943b1880a 0x1c4644b87108da7 0x1c7a38dc8a10e35 0x1f3c397471f913a) (w 0x1d2644c87488e5f 0xd4200ac78d0029 0x149455f43518c6a 0x1d963198aac8ec3)) (q (w 0x2a423b3c5251549 0xe0c211477b833e 0x12b40bd841c8f0b 0x26ec4c886e509a6) (w 0x1f1e55387750eee 0x1b823f2c3c91599 0x1c0d348139376 0xc8c1a94823801a))) (q (q (w 0x20ae1e48a7e904f 0x88a417c4070ba5 0x364393483380be 0x1d342e14a7f8016) (w 0x2a46322869e8e9b 0x1f9a54bc3d70731 0x1741f44aa582fe 0x16c2556c4290846)) (q (w 0x2afe2e785d50486 0x213c3808a470eed 0x9142d74acd909a 0x52418a4ad58c4a) (w 0x40c07e864695af 0xcdc3244ad98302 0x2b764cd835695b7 0x201a56fc05b0445)))))) (q (q (q (q (q (w 0x2b860068011000e 0x1d32571c00502cd 0x14c1e8474d8b16 0x2b9e4f986e295cb) (w 0xe3c20d4ae98bba 0x119c1e5407580ea 0x147c26784d115d7 0x2bbe40984cc95db)) (q (w 0x1ca23b5c76b0c29 0x155c26687298e12 0xd4a578c3c90716 0x16242e94af39336) (w 0x27244d4826d0c2e 0x2bde4e78af5954e 0x17400189c10851 0xe6457dc3e915f3))) (q (q (w 0x2bfe2ec861495fb 0x1892580c4890c49 0x8fc2d94b038686 0x2c1e2c08587160b) (w 0x68a584c0f90951 0x17942ee4b0b805a 0x2c3e3688730961b 0x1d12588c6470e65)) (q (w 0x1be2589c5970da2 0x14dc2538577148e 0x2c5623083c90716 0x138258bc3dd09c1) (w 0x1bc2154b1982be 0x1d8c55c88069637 0x5644034b1d89b6 0x162c2df4b1f82ba)))) (q (q (q (w 0x191c36b83929643 0x1b5e56a86208727 0x48426f4ad58bde 0x2c9609084e09647) (w 0x1372593c5ef0c41 0x2c1a594c4570782 0x4843b04b2b87ba 0x2cbe192899c965b)) (q (w 0x173a169c2d30c4d 0xff42c04b318abe 0x2cd613683549667 0x189a570c84915c1) (w 0x14b2555c4e71556 0x1c6425384cd081e 0x2a9c48d89911376 0x214365452d8eea))) (q (q (w 0x14b6230852c966f 0x2ce6286850f0701 0x29aa59dc6490e8d 0x2a2c2694a6b891a) (w 0x185411b85969517 0x645764b3d8c22 0x1f9c094891d02fe 0x1e1c0c8818f0f92)) (q (w 0x20144238531086a 0x2cfe0c589ce95db 0x2d061d783ab0b9d 0x2d0e2e983b50ba1) (w 0xe3425580190839 0x2d160c587e6871b 0x105a5a3c1910f51 0x191a5a4c3f307de))))) (q (q (q (q (w 0x106c20b804d0032 0x12ac06184689697 0xffc1f34b4d894e 0x2d460a584de969f) (w 0x14025a9c2db054d 0x248a386c6cd0e1a 0xf6c2c04b558866 0x1341ea4b578b3e)) (q (w 0x14ca1eac41b082e 0xfe45604b598866 0x15da560c5bf0b8a 0x1cca5adc3f907de) (w 0x1d1459e4b5d8c92 0xd041114b3d8da2 0x2cc42ab4b5f8636 0x2d8627f852e9663))) (q (q (w 0x1b2a5b1c42d0b9d 0xb141584b6580fe 0xc6c5b4c31716cf 0x2db6352817c96d7) (w 0x2dbe1d983b912ad 0x11c20a8c151062d 0x2d0a5b8c4e101b2 0xe2c2534b35966a)) (q (w 0x29fe06d8a7e96e7 0x8542d94b7588e2 0x13825bbc5870b02 0x2c06c8b7987ce) (w 0x2d425bdca8308e2 0x13fc25387c908ae 0xe2c3ba876f1322 0x1f2427f8af496a3)))) (q (q (q (w 0x12d43d48b3f0316 0x214c3f3884b16a2 0x62c27f87c895eb 0x12d438c87a90a62) (w 0x10b44258b511236 0x214c3f3884515ea 0x1ea40c587c895eb 0x14cc29884b509fe)) (q (w 0x213c219891b0e32 0x214c3f3884515ea 0x2cfe174835295eb 0x12d42988a9f0f51) (w 0x1f9c48d876f0e32 0x14242828380953f 0x161c2038b0496fb 0x139c54f4b058b02))) (q (q (w 0x82254fc84515ea 0xe0257ac6770d0e 0x17bc18e83db166a 0x167451e86270b02) (w 0x26aa59ac849107e 0xfbc5bfc3d50942 0x10cc48084b30716 0x10cc298853308fa)) (q (w 0x1c643638b35109e 0x1ddc48d862f0dca 0x20f4423884b1442 0x255a59ac5711086) (w 0x10b4219884f0ad2 0x269448d87190a62 0x20fc54f8b3509ce 0x2a7e42188451092))))))) (q (q (q (q (q (q (w 0x2d4259ac60b0aed 0x214a5a8c8430a52 0x2bde0c687c915ee 0x10b421a878716a2) (w 0x2cd42ee4b5190a6 0x137c27084570782 0x2cd627f87c90296 0x14c42198b51109d)) (q (w 0x27cc5318719166a 0x14dc3ba8aa71236 0x21343f388431096 0x6343e44b5190a6) (w 0x2bdc21a878709fe 0x10cc427842d10a6 0x214257bc4350f0e 0x2d4654f884516a2))) (q (q (w 0x28c25c0c5a70c41 0x137c27084570782 0x2e0e15088389463 0x2e0c1838a390bbd) (w 0x28c4090815f1076 0x2a9c4f9896d14c6 0x214442585370eea 0x1f9c5a88843109a)) (q (w 0x2bdc2984a9f953e 0x139c3f3891b0e32 0x1814174835695ef 0x17545a8c61904da) (w 0x12bc42785690b9e 0x14c43b7842d0866 0x1b1c48d871909ce 0x2a7c57b89a50c5e)))) (q (q (q (w 0x210c4228849107e 0x119407e84ac953f 0x2e0e2cf858095ef 0x2d925c2c5690701) (w 0x107422d8431085e 0xe3457b84a7082e 0x12f41c0438d8716 0x2c8c3b04b65897e)) (q (w 0x20e408284ad08ae 0x1dd44c888430716 0x212c54f891b0ca2 0x12c403f8b369647) (w 0xe2c57b838d083a 0x240a1c6c42f0862 0x247a481c48d0806 0x20e4082838d0822))) (q (q (w 0x2144402883d108e 0x1ddc37287751322 0x1c6427385311096 0x2a7c59188451236) (w 0x2a7e0f68ae0871b 0x189a591cb7109b9 0xd4a4f2c5a513ca 0xc941aa4b37864a)) (q (w 0x2e1e1c58ac296e3 0x189254cc3db1531 0xac25c4c5f1067e 0x2e2e189831701ae) (w 0x1b725c6c3c11645 0xf5403f80850c8e 0xf561c58af70836 0x1b763218685040d))))) (q (q (q (q (w 0x2e3e3ba89f30bb9 0x1c4c328870915d9 0x12c425989211236 0x13b429684b50f52) (w 0x21144298851071a 0x2e462af855a95db 0x16945c9c3470c4d 0x2d2c07f8838972b)) (q (w 0x12b429484b30daa 0x211c230838b094e 0x13a42758805107a 0x246c37d86e7108a) (w 0x2e5e4258851071a 0x156c427855f12ad 0x2d2c00f842d0866 0x2fc1e186d50796))) (q (q (w 0x133425684b30962 0x11841c5852d099e 0x1b9c402883d108e 0x1c9448d87090df6) (w 0x2e5c428838d0eea 0xf0e4228aed1096 0x191a296c4611055 0x20ec545820508ce)) (q (w 0x13ac2748aab0daa 0x15f4402883d108e 0x14b2545c5770b12 0xf0c4268851172e) (w 0x1174575438d871a 0x14b61928a6e8787 0x139c2778b950f91 0x2bae2308b7294df)))) (q (q (q (w 0x2baa564c4af1591 0x27cc3ba47798ef2 0x2dce122862495db 0x2e5620383ff09b9) (w 0x2c925cbc4030701 0x10cc5904b2589ce 0x2e660af83169643 0x2a7a5cdc3fb0b9d)) (q (w 0x2a7e2e785d50b42 0x1e125cec5a90c45 0x25a425384cd0782 0xdf45914785932e) (w 0x1b625cfcb2b160a 0xeb41cc46d980a6 0x12144984ba18846 0x1bc4738aa49747))) (q (q (w 0x2e961eb8b2291cf 0x13940908b1f1549 0xe0c03784a708ae 0x2a9621184271572) (w 0x1a625d3c23f043d 0x24a234cc2830cea 0x23c4034ba9885a 0x12841e94bab812a)) (q (w 0xae42f643d39356 0x24c25d6c5dd0bc6 0x2c225d7c4910912 0x1bc4a14b09896a) (w 0x2b5656a83809763 0xe025d2c37d1749 0x1dba593c9a5164e 0x16f41ab4bb3896a)))))) (q (q (q (q (q (w 0x248438986bf0a62 0x10e41e94bb585d2 0x2ede26780510a62 0x12cc258805107a5) (w 0x25a43c284cd099e 0x5fc0928ad88f0b 0x60458f87e69773 0x2eee22b849b09ca)) (q (w 0x13325cfc3dd173d 0x12cc2588713176e 0x2a9c3b789211376 0xe3441e8847109e) (w 0x17943024bb788c2 0xd5c30882e9177b 0x1c5436389a9177f 0xfb42664bc18e3a))) (q (q (w 0x2efa3c2c9690f0a 0x14c43c286bf0ed2 0x16241cb826d1782 0x108c55c83790ad2) (w 0x212441f83990b02 0xe34420883d108e 0x18341aa47858ae2 0xfd42e98b3d04da)) (q (w 0x47a306c5b50b12 0x2cf64e080330052 0x2b84156812111cd 0x15fc2d08ab3062e) (w 0x2ace192883b063a 0xa4416b82ad1755 0x160c2e9821515c2 0x3a459e84291566)))) (q (q (q (w 0x17dc2b4856b0702 0x212429e883f0bfe 0xc9441d831d07b2 0x181417b8a9e9077) (w 0x18444e7883b0bca 0x12cc258860d0caa 0x2c2429785310f52 0x19cc4c887150ed2)) (q (w 0x1c144dd89690d8e 0x1e141e084cd0e16 0xe34420883d108e 0x118441c88490a7a) (w 0x18364298571176e 0x188c10f833f15c1 0x17dc2b583e112a6 0x16744ab85810b06))) (q (q (w 0xe344208bb70c1a 0x2ea42b888490a7a 0xe4408384ac8c1b 0xf1c1e789ab0c7a) (w 0x12c42f184cd0546 0x26444f989bb0966 0x14dc3ba8aa70ede 0x211c230860d109a)) (q (w 0x20e44258805107a 0x2a7c2fa86048c1b 0x187c5958513067a 0x58427280db062a) (w 0x16c4038b23043e 0x2ae41bb8379075e 0x20fc1cc8423084e 0xf742c38581047e))))) (q (q (q (q (w 0x1c565be84e08beb 0xe344208ba90be9 0x183442188490a7a 0x17d642288511592) (w 0x2ed45dd8b0d0c09 0x1dd44f98991154a 0x1bc55c862f0ce6 0x155c1c68841084e)) (q (w 0xe6421183af0706 0x21441c68841107e 0x1e163ba87251096 0xdbc24c875b1759) (w 0x14bc2db84b10aae 0x1634593839d0a62 0x2b342bb88530b12 0x20fc3c283c107ae))) (q (q (w 0x210441e88471092 0x27cc3928537071a 0x1c4c5538a630eea 0x2144426884b1242) (w 0x2d4455f4785909e 0x15a45a08b23072e 0x108c55c837706f2 0xe5e424883f0732)) (q (w 0x201e2f482990bbd 0x214c2c886d1035a 0x2c9c0e3838908ea 0x15a42ac85570702) (w 0x162411785cf0abe 0xf041eb85770afa 0x212441f8785072e 0x2104402883d108e)))) (q (q (q (w 0x27cc3928537071a 0x1b1c5538a630eea 0x2144426884b0c5e 0x17d449087131562) (w 0x2b2441c860d1086 0x2e8a1cbc851108a 0xf645c145f5891a 0x1e1606c8b1c8c1b)) (q (w 0x20ee1ee893109c2 0x36425388e71285 0x24c427084570242 0x9fc324494387ba) (w 0xad415449cf84f6 0x2a7e1e084268553 0x2ac6368875d0bd5 0x2ac250fc3fd143d))) (q (q (w 0x185c30882c108fe 0x24461ec89108c23 0x2552559c3ff0b9d 0x15a455f4955888a) (w 0x1dc2564c3810892 0x31431e477186ee 0x2dbc535838095c3 0x4144874b0d8b3a)) (q (w 0x2ace5598abe963b 0x15f2595c69d054d 0xa542f14b5183ee 0x15e454e86d89707) (w 0x1ddc5668a6313c2 0x20f44238537154e 0x2134427858b071a 0x155c2af8abe8db3))))))))) (q (q (q (q (q (q (q (q (w 0x10a4213838307ae 0x2e8e1d38556959b 0x212a5d4ca21173d 0xe344208ba90db2) (w 0x13b442184fb09ee 0x214c4288845072e 0x19cc4cb89428db3 0x2114299871d0e26)) (q (w 0xe5c273883b085a 0x87a41dc38d1082 0x28842c085870b42 0xf74270815502a6) (w 0x210c27f87c909ce 0x2104422839709da 0x11ac26f4943871a 0x18f41d389aa9753))) (q (q (w 0x40c251804b0aae 0x137c090891d02fe 0x177c2ee80c908ae 0xf042be85770c16) (w 0x1c94299842d154a 0x194437d8a631422 0x246c55387750e26 0x211c42585371242)) (q (w 0x13dc2738805107a 0xe5c276884309f6 0x21341c68841108a 0x214436c88531286) (w 0x24740248ae0954b 0x12741c885e3123e 0x28443928ac30932 0x212c29b8aa70eea)))) (q (q (q (w 0x12cc4d586d10e62 0x16d44a1884d154a 0x201441e88470db2 0x21141cb84fb09ee) (w 0x15f236cc85310a2 0x284459a4943840a 0x213429b8aa714c6 0x1f240a584e107ba)) (q (w 0x13b442184e709fe 0xe344208845072e 0x214436c87e71096 0x254441c46d990a6) (w 0x1bc04c87e7168e 0x160c1f0821e90a7 0x16745378aab0b02 0xe0c429842892a3))) (q (q (w 0x251c253842d0f0e 0x1c4c32886fb0a66 0x254442789211236 0x1b641c688411442) (w 0x21141cb84ef0f92 0x1e1e421885108c2 0x1b5454583cf0c8d 0x178c01083890182)) (q (w 0x298c50884a9094e 0x246c55386fb0e12 0x1e1c426884b0a6e 0x1b64402883d108e) (w 0x21141cb84e909d6 0x1e1e421885108c2 0x20e425681051689 0x28445608bad0aa2))))) (q (q (q (q (w 0x246c553874b0df6 0x15c44a8884f1242 0x1f24303838d1082 0x1d7436c846109de) (w 0x13a441e88470da2 0x212c1cb884509d6 0x2a9c5088bac8f93 0x28843e4884d0a6e)) (q (w 0x1b443d4875d1096 0x1e1c29484b3096a 0x210c27584e908c2 0xe5c422883d108e) (w 0x1e1e42886d90c0e 0x239c0bf81590fcd 0x213a3e4c06f0242 0x155c2af85b70b9e))) (q (q (w 0x10b421485890706 0x1c9429987c90aee 0x1dd4389865114c6 0x14dc490891b154e) (w 0x137c49883c1109a 0xe5c273884509ba 0x212c3c3838d1082 0x10b43c2480590a2)) (q (w 0x298c50885331462 0x14dc4908aa70e26 0x20ec3c34785909a 0x139c42288050f0a) (w 0x21043c386d9072e 0x1e16428884b071a 0x87c18786b50c49 0x13842c38a2501b2)))) (q (q (q (w 0x139c49883dd13ca 0x1b643c3838d1082 0xe02402c3971442 0x1dec41c483b880a) (w 0x18842f285dd0bbe 0x8bc2c483a903be 0x15f42bb85570aba 0x109c21483c10706)) (q (w 0x14dc1c68841108e 0x1c945538a1114c6 0x2b523bdc84b0eea 0x7042da810d1272) (w 0x15745618b1f07ae 0x115c24c87e709ba 0x1d7441c8bad0ec2 0x12d436887a90e62))) (q (q (w 0x4843e4877b0966 0x28443928b5b1462 0x2a9c3ba865114c6 0x201442685371236) (w 0x20f44238849107e 0x210430384e7108a 0x212c36c8787071a 0xe5c3c2847d10a2)) (q (w 0xe5e23084a8871b 0x1c5a36cc461094d 0x12b238bc0f708c2 0xc223bdc4cd137a) (w 0xddc1cc47858d6e 0x2dbc556478787fa 0x18923d4c377075a 0x2bbc3f247c98be2)))))) (q (q (q (q (q (w 0x171c31048058792 0xe0420385ce907b 0xe3631d838c9083 0x173c421c6010c41) (w 0xe3442248478b4e 0xe042428a82871b 0x212e06d84709093 0x188a426c6450eb9)) (q (w 0x7dc2bc484f8486 0x239e200806890a7 0x82a498c131099d 0x1f2a49cc6430d0a) (w 0x13b4277886d0686 0x14b6276852c92a3 0x8cc1fb84810579 0x5ae0b6816b03c2))) (q (q (w 0x26720b6c1451015 0x86418d42bd8646 0x1206191835487ef 0x5b24dec32f0c2d) (w 0x87418d4147828e 0x13bc0c687ca82db 0x12d43d549e58f12 0x4dc3234a6f8216)) (q (w 0xafc30a4a8b8266 0x190a552c33306a6 0x1912555c26f04e2 0xd4a560c1350272) (w 0x6b2570c31f05e2 0x1392577c26f04e2 0x18ec2994b1f82be 0xb1418d4b3586b2)))) (q (q (q (w 0x344054b45862e 0x2d1e00388630022 0xc5a5b7c3430c4d 0x42c0c44bab8432) (w 0x7541354bb582b2 0x13452b4bb794aa 0x2efe01a826a9777 0x2f0627080d909b9)) (q (w 0x137a5e1c22504c5 0x10a25e2c48d090a 0xfec1f44bc78152 0x2f2e5e3842b1793) (w 0x2f360ad81571015 0x161c2c183ff07c9 0x2f4614589dc979f 0x296a5a3c863168d))) (q (q (w 0x296e213842907fa 0xe625e9c63b1235 0x90c3134bd5875e 0x7ac0ea4bd78482) (w 0xc5c06b831297b3 0x2f6e12085d281af 0x2f76094852102fd 0x2cc25efc58914d5)) (q (w 0x269426f4b31925a 0x2f8e39185dc97c3 0xac25f2c1fb0c91 0x19dc36d42c98592) (w 0x1b6e34a82568cef 0x114a5f3c70111a5 0xb141a54be987f6 0x26341ab4beb8482))))) (q (q (q (q (w 0x2fbe06981a697db 0x13942708487172d 0x10a21d5c3ab172f 0x8b45064bc99792) (w 0x2fce10b8b6a97e3 0x2fd60d281a304d5 0x2fde1b2836714d1 0x1e4a5f6c2ef17d9)) (q (w 0x9d413988cf089a 0x161c5d3858097f3 0x2fee39b857a974f 0x109a5fec3830ab9) (w 0x161a1d5c42b0756 0x7145064bff87ba 0xa842f04c01839a 0x301634286429807))) (q (q (w 0x952603ca110bc1 0xa841704c098d2a 0x2b4e13a8ad29817 0x2832345c68b04a9) (w 0x16ca606c3630a82 0x7bc08f4c0f848a 0x304e50885e29823 0x62260ac9dd0701)) (q (w 0x138260bc15901aa 0xc5260cc14b0a16 0x121c2704b5f96be 0x2a7a562cac508e2) (w 0x7dc5204c1b885a 0x307624384709483 0x193a60fc1cb1195 0xebc214464f872a)))) (q (q (q (w 0x2f82610c449157e 0x26141bc85031602 0x308e03781889603 0xc12612c4491381) (w 0x15e214bc2970652 0x309e10083298a6e 0x2702614c537117d 0xeb44e043af875e)) (q (w 0x30b629b85de9857 0x161a617c5690b9d 0x1e02618c58307fe 0x1e3a619c07b0112) (w 0x30ce61987f100ee 0x96a61ac38b0835 0x22448f46918d22 0x267e0e5899e986f))) (q (q (w 0x12a260fcc1f10bd 0xce43ea4c39820a 0x18dc5ac4c3b91a6 0x1fc409387d096b3) (w 0x49c3ee4c3d90e2 0x160a61fc87f0ffe 0x4145424c418b42 0x310e2198418950b)) (q (w 0xc5a550c6371541 0x303e6188583181e 0xc943a9c7530c5d 0x81c3228688988b) (w 0x34003871a988f 0x1c4074c4991c6 0x98a625c879001a 0x3400381a50346))))))) (q (q (q (q (q (q (w 0x1645854c4d837e 0x312a585c26704c6 0x189c4364c4b8022 0x2c2a627c4e709ea) (w 0x446264c5181ae 0x31466288316989b 0x135c237c48708dd 0x1c00686d289af)) (q (w 0x314e3fc80110ff2 0x17442ea84050b61 0x42c0ab818898ab 0x27405181b098af) (w 0x83c05181a498b3 0x316e142826304d2 0xc4a62ec0db09c9 0x7a41314c5f8596))) (q (q (w 0xd045c54c6183da 0x2dce5b9862098c7 0x8442d2c5a50b05 0x319605181888423) (w 0x29461068a51062d 0x22c262fc2c318bd 0x1f82633c4350882 0x1f32634c4ed09de)) (q (w 0x1742635c87509de 0xf2420b4c6d8b3a 0x139452c83e698df 0x2fbc057818898e3) (w 0x1f4c27f88c498e7 0xac418d4c6998d2 0x31de1c5885a98eb 0x219237bc6f7072d)))) (q (q (q (w 0x101c2d74c798a6e 0xc46156831098f7 0x2f3a63ec1e904d1 0x8642c34c7f8432) (w 0x278e63489e29903 0x1892641c58b0ff9 0x98263dc62318f6 0x98614381d30126)) (q (w 0x3216015803104d1 0x321e144828518a5 0x2ce420189a50a21 0xdf42294c898922) (w 0x32360f685d09917 0x3184134805b0449 0x323e0f681e90366 0x3246146828f18a5))) (q (q (w 0x2d4e15a80c116a5 0xb4e2ce82d31479 0x32263118c890c4d 0x324e2f8833f0c45) (w 0x18ec3ba89f30bc5 0x275416b8461052a 0x1fec2ea85ff1002 0xd6426185110926)) (q (w 0x1fcc3e187f502d2 0x17542b489a51672 0xcfc2f887f90fde 0x324c2ce8b89080e) (w 0x18ec25a89228a23 0xd643fa82f70f46 0x10b42e389030c0a 0x2eca64ac7f90fde))))) (q (q (q (q (w 0xd6417b87a30c76 0xd6431d876e9767 0x181464cc4af192f 0x1fd427385f11766) (w 0x325428885c91767 0x14462f88b891926 0x175430c81ed0c09 0x326264ac56b0b9e)) (q (w 0x268264dc7f509ce 0x14c44aa871d1866 0x18140e5863b0bde 0x324464381ed0fce) (w 0x15ac3fc87ef04da 0x325a4d0c42d0fd2 0x181417c87a3096a 0x32544d085d10c32))) (q (q (w 0xd643fa87fb1936 0x2b0a4d0c56b09ce 0x1cc45d68c958932 0x12cc1b786d10eb6) (w 0x14c449183ef08fa 0x291c50887130aee 0x1ddc5538921125a 0x181c3fb87ed0c76)) (q (w 0x17442c4842d0b6a 0x1ff440089d50baa 0x145c3fd856b18da 0x24b45fe47ed8fea) (w 0x169c1c08777077e 0x1fbc4ab85cf13aa 0x2dbc0c94bfd8ff2 0x1fd431d8bfd0b96)))) (q (q (q (w 0x18140e585ef06b2 0x321c0f681ef0fce 0x26842b587ed1922 0x2bca3f6c7fb0fd2) (w 0xd643fa82ef0c76 0x169c18e8b650f46 0x1fb42fc86210c4a 0x26843fc87ef0fd2)) (q (w 0x275457685de8fdb 0x14443f68c5295db 0x1fb657688008a23 0x31b40318c87043d) (w 0x1fb42ce85830b02 0x14f43f487fb0542 0x17942b581b50ff2 0x18ec28887eb1002))) (q (q (w 0x3e4364453d86b2 0x20043d182a10c76 0x14f430282e905f2 0x14442b587e90fd6) (w 0x189229ec7f506b2 0x17c430282cb1766 0x2bb62ce86228fdb 0xc1c2f1831d13aa)) (q (w 0x1c2c382865313e6 0x1f0c23081311262 0x139c4d28b390fe6 0x1c2e40087f90fde) (w 0x125c55384571825 0xb442d383810c76 0x28f4312862113aa 0x1fe43f785170e16)))))) (q (q (q (q (q (w 0x200415087f51002 0x1fec3f685690fd2 0x1fac29e8c530be2 0x1c2e2fe853d8a22) (w 0x1c2c5d989a118a5 0x72c31d8bec8fdb 0x9b464380f90fce 0x1fd43fd85d50fd2)) (q (w 0x18842d38b650f46 0x1f9e2fc87f90fde 0x1fd431d897f0a65 0x29ac18e8955130e) (w 0x12bc3fc87ef1912 0x9b42e583b3085a 0xbbc3f449878fce 0x14cc38e86c706a6))) (q (q (w 0x17bc312831d0c76 0xe043d183590fea 0x261c2e885a716ca 0x10b425787f90fde) (w 0x1c2c29e87e70766 0xbbc364470b8fda 0x1fa440080f90542 0x1e8c3fa83590c76)) (q (w 0x1c2c52685a716ca 0x14443f5853d0fda 0x1fca288c7f90fde 0xf24268453d8792) (w 0x1f9e22883808e17 0x155a3f6c15509bd 0x162c3a747f997c6 0xd64296474f8c62)))) (q (q (q (w 0x261e10085788a5b 0x9624d0c4ed0fe5 0xf742134b6f8d26 0x18ec1778adc9767) (w 0x14dc497877695bb 0x2f8e230877a925f 0x1c8e2ab87230bc5 0x1ec25f6c3c911e9)) (q (w 0x12d43dd4bfd896a 0x12d44684c13919a 0x16c1314c878f7e 0x7ac1344c9b84d2) (w 0xddc61041eb83e2 0xddc1f489049843 0x327e2b58c54993b 0x32860d18bf7102d))) (q (q (w 0xc5418b821717dd 0x329610c8a7a9947 0x216a653c64b0b85 0x1aa654c8690866) (w 0x22442d4cab80ae 0x42c086880a995b 0xec612183b0995f 0x239a06cc0d909ad)) (q (w 0xd40ea44d780ae 0x287e1b38a1e91cf 0x28225b8c63516e1 0x444114a098c62) (w 0x32c62248c2e9047 0x30e24d8c6311361 0x14741cb4c398a4a 0x1f9628f87e4872f))))) (q (q (q (q (w 0x2532568c52715a1 0x147c575494d8a42 0x2bde2928af695d7 0x2ad23d4c3b30f51) (w 0x146c5e94ab58a4a 0x30360d08c0c97a7 0x2af25eac36517a9 0x26245414abd8c6e)) (q (w 0x2ac62a38ab09507 0xf4a590c6371641 0x147c3bc43d386be 0x296e2468a5a8ef3) (w 0x311a5cbc985172d 0xdfc5804c47833a 0x327e0d98c9e9603 0x1dea54bc377152d))) (q (q (w 0x18d4552477b8a3a 0x1c5e2908716954b 0x2b62600c19b1801 0x26245bd4ad98a4a) (w 0x2bc62918af096f7 0x2d623e3c5270f8d 0x149c1ea4b598a32 0x43c002811287ab)) (q (w 0x160c03183e4821f 0x6fc41141138b02 0x2a7631b8a9c9047 0x1b6228bc5171611) (w 0x146462146d98a3a 0x146628c8abc9613 0x2fca52dc90314b5 0x18e45694abd8016)))) (q (q (q (w 0x20ae28f882a95a7 0x2f2a402c5231009 0x18d45974bcb8152 0x2fce31a8c44965f) (w 0x2c525f1c51d17c5 0x8fc2d74b158a46 0x190432c808a9887 0x18426c83e88117)) (q (w 0x311643c8c4a8cb3 0x137a625c06f0d71 0x14dc2ac4cb389ce 0x2b8e0018ae2996b) (w 0x2f6265bc3dd0755 0x10d43cf4cb9806a 0x10d43e84cbb916a 0x8fc1124cbd8efe))) (q (q (w 0x156a65fc2631936 0x7041344cc18716 0x30945344cc380de 0x157c62a4c259492) (w 0x152c2a685d0998b 0x22d41c588ee998f 0x332e64e89c09993 0x2c2a666c0630c7d)) (q (w 0x26c2144ccf80be 0x1604031821e99a3 0x2d742b24cd38b06 0x335e052864e99ab) (w 0x33663c98437114d 0x241266dc0a71435 0x16ca66ec45507ba 0x2fd22d9c5831862)))))))) (q (q (q (q (q (q (q (w 0xf8431f4cdf8022 0xe5c45b43e18006 0x15f2671c8d119c3 0x102c0354ce58792) (w 0x102e04d80ba80d7 0x189a419c8330629 0x11842ee4ce78b52 0x33ae10c858299d3)) (q (w 0x1c00680110351 0x440d14ced8a92 0x33c611686dc99df 0x181235dc6790d75) (w 0x28cc2154cf38abe 0xd942114a33814e 0x317418a4ba19742 0xdcc5bb4c5d82c2))) (q (q (w 0x191a5bbc36b06ce 0x138267ac1250246 0xa2c1334cf782aa 0x19e033816e99f3) (w 0x160a67dc9cf0da9 0x2bc267ec5b30486 0xf042724af188c2 0x340622b8cb299ff)) (q (w 0x16e02d8063084d 0x1fc2681c1611615 0xd941cc4d058716 0xb8a683c3dd14e6) (w 0xcfc18a4d098542 0x7dc18e8b989a17 0x3400387489a1b 0x35a687c8db0022)))) (q (q (q (w 0x1c0d24d11841a 0x1c40b4d138022 0x34564558011001a 0x345e45681cb10b5) (w 0x2bc268cc1270fa5 0x2fec4a74af18a6e 0x1d4412a4bfb8402 0x128c2f147518bbe)) (q (w 0x159a68dc55d05ce 0x14dc45e4d1d961e 0x229c1e488b69a3f 0x346609d8d189a43) (w 0xb82301c6030c45 0x14dc0e5898714ca 0x11ec5874a658542 0xe8c0f1856707e2))) (q (q (w 0x15742be85e30bbe 0x80453282550ab2 0x291c49689810a6e 0xb843518a110d4e) (w 0x1c5a351c1cb0542 0x217442f87ab096a 0x22ca38bc359150a 0x8044334a6580f6)) (q (w 0x13bc40d4a8590aa 0x25ea587c72f12f6 0x348e0068011000e 0xc016822504cd) (w 0x4c409d87c29a4b 0x34a609487cc9a4f 0x34ae08280f70f55 0x1c42691c8c91a45))))) (q (q (q (q (w 0x235c0068011000e 0x31260088c4891af 0x1a4e12b86930831 0x1752604cc090c5d) (w 0x18c43bb4d2d889a 0x34c608282e49a5f 0x96412a804b17e1 0x169610a85a49a67)) (q (w 0xb9a69ac27506a9 0xafc0d6429f853e 0x25d269bc54703ba 0x2244534d398be2) (w 0x34f637d8ce29a77 0x23a2601c4611805 0x106c20c838b0792 0x219c0e588e89a7f))) (q (q (w 0x33e26a0c259129e 0x1e142684d43812e 0x35160e982688f0b 0x1b426a3c6350c2d) (w 0xccc56d4d4989ee 0x352e1228c5095b7 0x82a6a6c1f70af5 0x13dc36a4d4f8096)) (q (w 0xf8c2c34d5189f6 0x9546a782589aa7 0x352627d8d489a9f 0x2c5a6aac01f03a1) (w 0x115c2ee4b1782aa 0x16661fc85989aaf 0x14c26acca470af1 0xf745e0453189da)))) (q (q (q (w 0x357605384a49ab7 0x109a6afc3dd1571 0x358e0478d6187be 0x34ba6b2c1370c79) (w 0x2bca697c58b1ab2 0x157c4fb4d678a36 0x167c1ec858493ef 0x167c1ed85849ad3)) (q (w 0x185c2b984d09ad7 0x35b66a481ac8ae7 0x14c631884410a61 0x9926b7c1010c79) (w 0xedc2ea4d7183ee 0x10e467d43b7877a 0x35d65a189a49ae7 0x24c26bbc02d17b1))) (q (q (w 0x11ec2f64d7989de 0x1a0634086429af7 0x35f617c856b0c09 0x1aca162c2c5140d) (w 0xcac3214a078542 0x35fe27789288657 0x2e426c0c275165d 0xe8c2b34d838706)) (q (w 0xe026c2c5590aba 0x361e2e989dd080e 0x362612d817b05cd 0x190c6b2c1331ac9) (w 0xcb40e481c31b17 0x2adc18282971b12 0x18bc32986ab0d2a 0xcb607d8d6e852f)))))) (q (q (q (q (q (w 0x1d4a6b7c4ed0c29 0x17bc4aa47538402 0x177c6bd85e29b1b 0x19f43af85391af7) (w 0x191229cc6430c92 0x95233ec08300fa 0xe9c2b241f983f2 0x8c411b85c30b82)) (q (w 0x363e2ce85d28acb 0x359a6c3c48d1b0d 0x17c1d54d678c76 0x174a02fc5871456) (w 0x90c2c24d918516 0x16ac5c24d938472 0x1f9a2d5c5d30baa 0x16ae2d587e7889e))) (q (q (w 0xaa25c2c2010609 0xaa61848305018a 0xb3e16782cb0c45 0x2f0a6cac5370bc5) (w 0x266c49f4bc39936 0x365e01e811e9337 0x166a154c2a906a5 0xfc42cd4b3b9676)) (q (w 0x366e1e084249b33 0x35ea4c1cb391305 0x17c463d4d9d8ebe 0x2a9c531857c9b3f) (w 0x1ccc6c24da18a6e 0x2bea6d2c6491b47 0x1ec12b4da78f52 0xaae54882aa9b53)))) (q (q (q (w 0x3152548c0791569 0x85c0a84dab841a 0x36b602883d282a3 0xc5418d823b0695) (w 0x190433181429b5f 0x1b441fa86168287 0x9a2331c2eb15de 0x2b2c4674db1814e)) (q (w 0x2d1c2b588689597 0xd741b084ac9b67 0x944134838c9b6b 0x36de136806f0382) (w 0xaae0cf80c50555 0x1b526dcc3830849 0x36ee25984b10876 0x36f6176827d06ad))) (q (q (w 0x4144ccc9990ec1 0xcee35d833a9b7f 0x1f4235dc4af023d 0xe2c4fa4dc18672) (w 0x371617586429b87 0x371e03f80850285 0xe1425984311519 0x3726053826a870b)) (q (w 0x10a6e5c06f1569 0x10cc3cd43bd877a 0x2b026e6cc670f1e 0x6443c94dcf8106) (w 0x28564908a149ba3 0x22926e9c631119d 0xbbc3be4dd5886a 0x13b43b54dd78f12))))) (q (q (q (q (w 0x15ac14785d48ed7 0x32b43f44dd9889a 0x376e40c8142995b 0x377669580f90f45) (w 0x2672620c2151881 0x346894ddf84ea 0x126c2674d13837e 0xcfc6914de18e12)) (q (w 0x378448e4de38682 0x12a26f0c76f1236 0x1dbc48e86fb098e 0xe2c4974de59236) (w 0x20cc1894de78396 0x31264718c489067 0x12cc25884fd1255 0x18c2bf8b4e9bd3))) (q (q (w 0x32c24a80ee969f 0x1e7c27687908197 0x26864d0880281df 0x37ae3ee833911f1) (w 0x258e28c8963127d 0x37b627e84f90da9 0x30d26f0c13b1bc1 0x1b525b7c1cb16de)) (q (w 0x1ab417a4def95b2 0x1944127894c8d5b 0xc9448d8b2f0eda 0x169c4214df18276) (w 0x37ce5a18be89087 0x36ea6fac10510b9 0xfb42684dbb8c92 0x13ac55389291376)))) (q (q (q (w 0xd4c49f8dea9bef 0x37ee56d8d509bf3 0x36b26fec13b10a9 0x18d46f84dad87da) (w 0x377e31c8dde9be3 0xf0e26883c3099d 0x1572660c1cb1981 0x12c3224dff8716)) (q (w 0x22bc2c588b09c03 0x381617586489c07 0x381e1a383451889 0x1c7a704c50b0c4d) (w 0x382e00680070022 0x383615084610bc5 0x24aa15ec63b0579 0x226e41688dd1136))) (q (q (w 0x383e09e813f0c89 0x138a708c06f0849 0x116c3654e1388ae 0x4e41e784d29c2b) (w 0x386611c8d129c2f 0x72c65a4e1b83e2 0x18dc31988f89c3b 0x21fc10088f09c3f)) (q (w 0x220c4a688029c43 0x38961e084e29c47 0x379625a80f71bc9 0x4400680071035) (w 0x382e46f8e0a9c4f 0x389a714c38b11d5 0x13fc3ee48bb9176 0x12d43e04e2791f2))))))) (q (q (q (q (q (q (w 0x38b625a87b89c57 0x2e9a701ce031169 0x16746694e2f87ba 0x28ae51583e099a7) (w 0x1fb418a8b011095 0x2312425c1550a16 0x4ec4624e239c46 0x4ec3c54e319106)) (q (w 0x6040be80770f22 0x22cc21a879c9c67 0x6fc0038cee9c6b 0x213c63d4cef801a) (w 0x31ae6358872909f 0x282271bc12910e5 0x243c3e94e398882 0x6942c34e3b951e))) (q (q (w 0x138431684e49c7b 0xf6c5828b228c5b 0x13fc65e4b0586fa 0x12d43de4cbb9976) (w 0x10b42148dcc9c7f 0x390e25a87ac9c83 0x1e72722c4b50f41 0xff432c4a6594ca)) (q (w 0x1ae123806a8cb3 0x34da065c2d50195 0xd0c70342478336 0x30d62918c3485ab) (w 0x35e2637c51f18dd 0x148470b4d378a2a 0x2a5e1b98a968a43 0x3421b9c3730ee1)))) (q (q (q (w 0x18e449f40d181a6 0x14c628a85308ee3 0x1b7249fc54319a9 0x67467846dd833a) (w 0x2c4e2a28b1299ab 0x376a2ccc5450b31 0x151459d4887910e 0x1c564c287149677)) (q (w 0x34fa28dc51b16d9 0x6ac2b2451d8a3a 0x15960cf8a0a8357 0x1daa2d5c1bb0b55) (w 0x18ec4b1476b8c66 0x149e2938c3692c7 0x379a37bc5150ded 0xd0c42545238a46))) (q (q (w 0x14962928bb89097 0x35ba505cbb31599 0x147c3854acd8c66 0x18c6318874c8e17) (w 0x16aa3a6ccc71b0d 0x14543b545ab851a 0x1dae5ab8b048a2b 0x198a1e1c51f0785)) (q (w 0x10d420c451f8c6a 0x2c1621a8c348cc7 0x2de25b6c3791915 0x31c4238848706fa) (w 0x1e44277877e890f 0x2de611f8d128eff 0x23325dcc2390445 0x157c2eb4c378b16))))) (q (q (q (q (w 0x33c668287fa9917 0x22f2682c6e51869 0x12ac1cb8d3f8716 0x10de21b8c349adf) (w 0x22f26bcc2450b65 0x31426c3c7d90262 0x2caa5bbc21916ee 0xedc0214b2b8002)) (q (w 0x376e5e0871a876f 0x109a6f3c44101dd 0x385e2c28e0784ba 0x391e1978127060d) (w 0x1fca724c1c10949 0x1f62693cd271a32 0x344a725c7fb151e 0x10cc61a4e4d841a))) (q (q (w 0x394613a82549c9f 0x394e1ef815d09c1 0x1cba72ac42d1b71 0x39408f4e578316) (w 0x39660a9871481cb 0x65a72dcbf717e9 0x1a2c1aa4e5d812e 0x397e0c887b88d17)) (q (w 0x1462730c18f0f79 0x86c6a94e6389de 0x399628584de9aa7 0x3802733c1910f35) (w 0x33ea700c1ad0032 0x1acc21e8477056a 0x34dc1a9876f1bee 0x13bc15e81311afe)))) (q (q (q (w 0x1c2449086bf0646 0x12540bb4cfb9236 0x6842f1405580aa 0x16242bd4495833e) (w 0x36562308d949a6f 0x39a6516823b19a5 0x35d2735c1a716bd 0x39b66638d758c3e)) (q (w 0x359a737c9550845 0x262471e4e7185d2 0x37566ea87909c7b 0x39ce03080590c7d) (w 0xf9273ac2cb0691 0x14dc6724e77883e 0x39ee22684289cf3 0x39ea70ac4651c29))) (q (q (w 0x11346b14e7b8706 0x1ac635884809ac7 0x39f61ee8a21174d 0x9a413581ed1c99) (w 0x396e0548e5a9c9b 0x2b1600581631589 0x108a73fc041077d 0x2ea2740c36506ce)) (q (w 0xffc5914ba982b2 0x8641484e8386fa 0x152c2a685ce9d0b 0xf7c3b184e09d0f) (w 0x3a2e0e58e509d13 0x24aa746c3df1589 0xce44d8492b8b1e 0x3a4600183e89d1f)))))) (q (q (q (q (q (w 0xfa421087631431 0x7bc0204e93955a 0x622020c5d5077e 0x8e47424e9597de) (w 0x174c2c185cf03e2 0x3a5e7438ac89d0b 0x129411281b311cd 0x3a3e74788689d33)) (q (w 0x3a6e0ab815b0e3d 0x1e2a74ec217176d 0xba43024e9f8502 0x3a8e05281889d43) (w 0x2312752c59d0225 0x3a9e47a88b50e16 0x1ff2754ccbf0ba5 0x3aae3f987f11056))) (q (q (w 0x3ab61ac813b099d 0x1e12381c90f0e06 0x3abe1ac8131065e 0x2cba74fc18d1d3d) (w 0x72c3484b2f86b2 0x1684629469186b2 0x3ac62ea85d30ad6 0xd6421a86a515a1)) (q (w 0x364c201882e8d4b 0x1c6428c482f87fa 0x320e64187fe9d67 0x233a494c3591251) (w 0x1ec00a4c37986e 0x229421988c09d6b 0x1dbe1ac876e9d6f 0x9a2490c3591241)))) (q (q (q (w 0x16745a14eb98516 0x3af60c587b49d77 0x3afe3f884330ffd 0x14ba760ccbf0ba1) (w 0xd644ce452f86b2 0x2bce1ac8af2933b 0x377a6e0cdc11169 0x72c3c44ddf86b2)) (q (w 0xa246a24ec38f2e 0x3b160fb83189a8b 0x69261bcc3711a5 0xc746284ec7842e) (w 0x217a628c35304da 0x266a764c86d0eca 0x72c434499b86b2 0x374c4694ecb91d6))) (q (q (w 0xd643ba4dd39c3e 0x314662883568eeb 0x29f270fc9210e25 0x14f43fe4a7d86b2) (w 0x397672e81888a7b 0x5f2766c56b0b9d 0xd640c0417d86b2 0x129e1ac84a68303)) (q (w 0x5fa299c3590a65 0xd640c1417f86b2 0x251e1ac89468307 0x133a268c35909a1) (w 0xd6426644cf86b2 0x12ae1ac84aa899b 0x12a2256c3590959 0xd6426944a986b2))))) (q (q (q (q (w 0x10661ac841889a7 0x105a20dc3590835 0xd6420e441786b2 0x247e1ac891e883b) (w 0x19524e4c3591391 0xd64547465586b2 0x1b261ac86c8951f 0x2a9a317c3590c5d)) (q (w 0xd6448d4aa786b2 0x1dde1ac87769237 0x2ada5a5c3591695 0xd645a64ab786b2) (w 0x24761ac891c969b 0x2d2203ac35900e9 0xd645bf4b4986b2 0xe361ac838c96ff))) (q (q (w 0x2fca491c3591245 0xd644984bf386b2 0x1d3e1ac874e9263 0x2e3a497c359125d) (w 0xd6456e4b8f86b2 0x1a4e1ac869295bb 0x1aca3b9c3590ee5 0xd643c246b386b2)) (q (w 0x34be1ac8d2e8f0b 0x1d4a2b9c3590ae5 0xd64318475386b2 0x36061ac8d808c63) (w 0x35fa14bc359052d 0xd646d04d7f86b2 0x30261ac8c089b43 0x267a6f0c3591bc1)))) (q (q (q (w 0xd645b7499f86b2 0x36de1ac8db696df 0x1db26fbc3591bed 0xd6415e476d86b2) (w 0x37c61ac8df0857b 0x281a6f2c3591bc9 0xd646b74a0786b2 0x198e1ac86629adf)) (q (w 0x38ca71dc3591c75 0xd645b04e3386b2 0x2aa61ac8aa896c3 0x28526dac3591b69) (w 0xd645aa4a1586b2 0x26561ac899496ab 0x33ea551c3591545 0xd647254cfb86b2))) (q (q (w 0xd661ac8a949c97 0x265254ac63b11a1 0x2ad4400499581ee 0x3b4637d84aa9d9f) (w 0x34ae6958ddd0fd1 0x1e12757c4f51d5d 0x264c2564ed38262 0xe6e1cd8e7e9dab)) (q (w 0x8e0178023077d 0x752017c1651309 0x9a2016c267005a 0x2b60ea8c9b015a) (w 0x59618486b71261 0x1ade1318d7704cd 0x243e0be890f1a51 0x602498c0790301)))))))))) (q (q (q (q (q (q (w 0x8341244d2980ee 0x25fe4bf89b68493 0x12de25b84b90da9 0x1f7a25cc08f0851) (w 0x23442778d778322 0x3b5e0948d769cff 0x1d2c4db83f90b85 0x106a1fcc4390e26)) (q (w 0x13ac4db4ed98112 0x2e41494edb885e 0x26fe4df841a9dbb 0x5fa76fc0cf02ed) (w 0x1443234ee1824e 0x3b8e4db84191aa2 0x1b2e23c80c70d95 0x2fc2772c1dd04a9))) (q (q (w 0x2fc027801f03ba 0x6040bf825904ae 0x2fc615d86730d2a 0x26da5edc5a917b5) (w 0x79449f49b99372 0xd5c5f88354927f 0x42c38d4bf18d8e 0x108c4594ee7821a)) (q (w 0x3bae339862e9dd3 0x2a9a0b6c15b02d9 0x2c6674eed9352 0x3bbe363862e999f) (w 0x2672022c3bb0089 0x80455b43bb84da 0x189418e899c9de3 0x23dc13a848f0c72)))) (q (q (q (w 0x2284471837d161a 0xdf42da86d7091a 0x15ea779c48f091a 0x2d342ad84c5049a) (w 0x1b441cf83a7094e 0x23b45558aef0dda 0x1bec1f9835305e2 0x267435f892d148e)) (q (w 0x1ddc48d89230ede 0x18ec25e87bf1242 0x18942c4831d11a2 0x23dc51e88f30c42) (w 0x20c444f88e11de6 0x12342478475095e 0x2d3619c8d348ddb 0x33ea73bc3fb1ced))) (q (q (w 0xeb45394cfb8c6e 0x25ac2684ef38766 0x3bd6118864892d7 0x31c25e4cbc90855) (w 0x2baa77bc16101aa 0x303a4d1cc351346 0x29f22d0c5830b42 0x113c5934c0f88c2)) (q (w 0xa846df4ef988a2 0x3bee21684169b7f 0xe3277ec46109a5 0x305c2384eff8512) (w 0x3e417782e49e03 0xff41f24f038396 0x9c47383be87cb 0x2ca42564f0583aa))))) (q (q (q (q (w 0x1aa437286fb082e 0x1c66f46a78d4e 0x26fc4984cdf801a 0x15c03549bf80f2) (w 0x102a02bc4270176 0x18ec691440b8516 0x3c2619187d49e0f 0x233a785c2411e0d)) (q (w 0x2fe2786c63b0c72 0x1a8c42f4f0f8c76 0x222c46588cd11a2 0xe34351c63b118e) (w 0x6dc0dd8f069e23 0x18ec4464f13837a 0x188c1a08f069e2b 0x88a78bc9751926))) (q (q (w 0x8e402d83e91c0e 0x7b41678d129c0f 0x172c4aa85ef0c0a 0x381a78cc2390b9a) (w 0x3c4c78a8f190f0e 0x2e023c3c9751e1a 0x169c2e78f1b8bee 0x3c764ba8e071e1a)) (q (w 0x25d47898f151e31 0x1e1c78e8f0d1e3f 0xc8c09881649e3b 0x18ec46887d508c2) (w 0x25d42f7895282cb 0xc0508ccc9e43 0x3c5a791c221044a 0x3c9e2e88f258ad6)))) (q (q (q (w 0xc544dd8121099d 0x1c5c0c082950cd6 0x1bc05485111a56 0x25dc230897504d2) (w 0x2b7c0018ccc8e2f 0xbe47834ccd8446 0x18fc12f871705ee 0x33344ed83e91466)) (q (w 0x171c54a860505d2 0x3c847918f270c3e 0x25542f7844509ce 0x25d478e8cc71e2a) (w 0x18ec46547179e1a 0x16a411d862a9e43 0xe5c1948c128c57 0x19b45318991152a))) (q (q (w 0x34ac03781810cd6 0x309417c863f0a22 0x171c1f486051466 0x3c9c4ed8c4d0b12) (w 0x18ac7918ccd1712 0x25542f787171e42 0x11146638f1512ee 0x3c740fb89751e1a)) (q (w 0x15a41f483988653 0x1754740805b0b4e 0x3c741948f0d0ba6 0xbdc689432992ea) (w 0xdcc1c0462b85f2 0x3c9a1b9ccb112aa 0x3b4c4b98e851e3e 0x25dc51085810782)))))) (q (q (q (q (w 0x139c59c831d0faa 0xdcc2f78a3d0c46 0x24cc31d8cb103ee 0xca44ba8f0d0b3a) (w 0x331c78f8e868653 0x3222194cf0d0652 0x18140f682cf1e16 0x3c544ba83b10b9a)) (q (w 0x276e31d88cc8e2f 0x1adc1c6820102c9 0x2ce427389db12ee 0x59678a8f1312ea) (w 0x18ec4688dbf10bd 0x17440b286209b7f 0x25d42f78f2712e6 0xe042f787170652))) (q (q (w 0x11244ba8f15088a 0x3e44c641659e26 0x217c3da834f0396 0xbe41c6863b17f2) (w 0xba41658f0718c2 0x5942d485c70c0a 0x3c842f78329063a 0x3c4c22484450702)) (q (w 0x2e2a0b2c9751e2a 0x1a8c4b9898d98be 0x171c6444e8585d2 0xb41314f0b8c0a) (w 0x3a141c68c61005b 0x5947858c618b6a 0xe042f783290e2e 0x3c547898449088a)))) (q (q (w 0x2884516416592ea 0x596194897502ca 0x1c5e2b581ed0ba9 0x17542d3856915f9) (w 0x2bf67408d8f0ba6 0x25d45ed82cb1e0d 0x2bf42e486029e3b 0x259409d8dbe8c07)) (q (w 0xc4c13589730152 0x3c1c55682c311ce 0x173c2d485a70522 0x25dc78e860312ae) (w 0xba44ba8afd0652 0x301c1650e2e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(17,8560262142083443318919),(22,96768768688296),(23,986395533261389980),(32,4888635183947949998675866315522182),(34,977373488317800582),(42,606657118029074885454175879307),(43,586846450401634976841080094856),(45,114363102224523),(47,581900735574761486513669161099),(51,47193029763942231168648880212066566154),(53,130302598029450),(58,12322888955985366491143),(69,1582191371073917348503010435743750),(86,62266173752289652630487174),(101,134700644655253),(104,103366643605651),(107,103366643761299),(108,14832787611),(114,65288783476244755810246792),(119,9298140877039728304144),(135,10604445847),(137,8707921672962785788108),(161,1825580289944514897476308764278790),(163,716158662817660982),(168,846779546028187787),(178,72845824385089977510396033),(181,25942769225122153660684405521167855167062856146970),(182,1058448728715944075),(190,157232243359766),(191,157232243359758),(192,157232243326990),(193,1288046537603203086),(204,80273610948643),(209,873790146729820294),(210,873792345753075846),(211,873796743799586950),(212,124804368777350),(213,111234457636801836506128429),(214,14905419600110310195234),(215,873791246241448070),(216,873797843311214726),(223,107214464712872),(232,10847144907794660253702),(234,11275657350),(235,11678310534),(245,128104850071694),(252,11142099159290017587238),(259,10994520702001000833034),(260,10994736874783114616842),(261,10994736881380184383498),(264,1139539913509036205),(271,837765199746654346),(272,1053944579064430763),(273,1053937981860438154),(274,1053944578930204810),(275,1053944579064422538),(291,1819518574713471015),(292,71333560175304735186067596),(304,788223404620783751),(331,174245343079359018887799839951105105870879),(335,11437247068317056942099),(339,11289668611578937106450),(340,435613604454066501002861218304346774913064),(341,282270278373146871828672757766),(343,12483723443),(344,12081062034),(350,53330273763357),(354,139102986346675),(356,16443138194),(359,139104060121269),(361,1139543212648267957),(362,1139514620849135674),(392,6936818044362321772691),(404,8043753307467806802049),(405,960671695881713977011655163933),(406,117570471175457090184601610),(413,2515266397298923014271456770277404),(424,1441220604195176496),(428,38689205310399632647012426),(439,14794739153262386675778),(441,72846488553455469670817986),(450,576514083919568918),(454,1425454),(457,2068998919981883390543564107759622),(459,1540294300586934294),(460,936862535504167106),(461,4706053881015902406469498419937414),(469,68916852324294334302339214),(471,15637995654),(472,130307833077937),(475,8892123369431062618246),(477,11879317564),(478,1049431081818857606),(481,57491443542417847953778846112267059206),(485,2028466290842674116885172300431366),(488,12175256455500821782538),(489,262473514573395310948597170186),(490,3813882065300745560858799518720107295631753247),(496,129206508961931),(498,995415378242396298),(499,1053955576194228362),(500,1053962173263995018),(507,1058448728716075162),(508,15200693639617891115056),(517,72845455409657410814574728),(523,1504246261309063238),(524,1504246261309063182),(525,1504246261309030414),(526,1504245711217672206),(539,12322934004626023915534),(547,8412670175645416308881),(556,247615513981974117185715519494),(564,12470512453668838203410),(566,14631469267),(567,121510666330258),(568,14228807826),(569,14631461010),(576,1441222253462552605),(579,8634062628074497917066),(586,203417369329699),(591,13355960682153647882282),(592,3187019),(594,8633913992245169733770),(595,188022394601542),(596,188022394601494),(597,188022394503190),(598,188021991850006),(603,123314123386405014953541657),(604,936862535235281035),(614,1558296054712647754),(615,1558296054712647706),(616,1558296054712582170),(617,1558295504352788506),(619,111611974123661),(648,1139543208419901470),(650,563013731606028348),(651,1540284404378034201),(652,1585329197751697487),(653,38689205310393581507395606),(654,12323478933583933595662),(655,284361177655804617240852458975203653532041354454360098),(656,12765628834200420605963),(657,38689869460746877066993711),(658,123623216890462264161968142),(659,576504186167091222),(662,4612122917624927969328),(663,1585337444088905816),(664,12987070839973862924305),(665,1585337444088873040),(668,503638508409663170661393010583121042931746),(669,194621209395299),(670,8634058098081557733406),(690,2028404386284037923462673126735878),(691,1621357445551554600),(695,131957033337000),(697,63145347830456800377835441619514777626),(715,13429734148749316948012),(716,307042076882487431396084695084),(717,13429788193594314162220),(720,76170997623352613229904026),(722,1139539913509134509),(725,1085484071449370769),(726,1135039063399416012),(727,1080994218401956012),(728,1135037413930401964),(729,9298240006267967209642),(757,1675403390463148084),(758,1675407238955171892),(762,1058466323519676623),(769,72845824385088876522373249),(774,1085496717980852429),(776,517250467903342506548398626695164291776578),(789,1026922431410167961),(790,9298145413631751454874),(791,3539072),(792,563012083009585200),(798,14351864145614343323654),(799,113813010628742),(800,14647012050793696149510),(801,14315123789751604543522),(802,14942159955973048975366),(803,15089733908562725388294),(804,15089887040847405711394),(805,139102986403949),(806,3449143),(807,1085481323139809415),(808,3514655),(809,3547451),(810,316950432973831408656149200956),(812,128657693171867),(814,3186967),(815,3350807),(816,3186971),(817,12322861933837510909966),(819,3514653),(820,1292603468309823568),(824,2810177),(825,3547423),(826,14499591230488700059682),(827,12212194965348715659298),(828,14794739135668052885538),(829,14499591248083033849922),(830,122406174417886809864421391),(831,990912325216264334),(832,10884029392041627942946),(834,3186987),(837,4722636725238720970790),(840,4722830383870988599310),(841,24181431311148993462222862),(842,3547439),(844,2271877479334687806636249575604240),(845,3186995),(848,96218677174414),(849,8633657252424611987503),(850,38689205310393031751581713),(851,94002100028762154697539606),(853,3547447),(854,14462504088657352523800),(856,38687840102695747849527322),(857,576493741612089370),(858,16443400338),(859,128104917229738),(860,87421510336535),(861,6789090952341407989849),(862,80273610948709),(865,4722636725238720937998),(867,3547457),(868,576491542320398358),(869,16617236416925606785221221818539524102),(870,14647165200672710262850),(871,3285353),(872,14942313105852063088706),(873,711649014735487006),(874,15052993570294320398402),(875,9335151511563212128460),(876,1540294300586934342),(877,1950085030084952078),(878,247605539200129040543652315146),(879,3383631),(882,3481935),(883,3514703),(886,1139530017031471151),(889,932341340804694166),(891,38689869415704834284912662),(893,3514711),(896,13356005721448725102666),(897,3394610782212584628246),(900,3514715),(901,12765628834750780792858),(902,2515266406971510306941989988876316),(904,80273610948710),(906,8412701696994047139994),(907,132505111306409),(908,3514721),(909,80273610948722),(911,1080944184179867760),(913,34760454700612563551961138),(914,3449191),(915,8633918497494601515146),(916,2941275),(919,702641815480746012),(922,990912328639144095),(923,2973999),(925,35063092006408789468790858),(932,1053922586415644778),(934,8892326058356624605360),(935,563012083009781840),(936,287236849347309189185243791398),(937,4722848401019082522671),(944,157233854013466),(945,114363102093451),(946,68725987041368),(947,576509135513116703),(949,1135036313882026189),(950,576493741612023834),(951,70375254491224),(952,175929444204591),(953,576529479565672540),(954,3440768),(955,3473536),(956,4722884453457749278799),(957,3394610782213591580694),(959,8043483056850581823504),(962,27808651491857247890653210),(963,579422739580844984382902329473),(979,684627416971264024),(980,9335137988668561154249),(995,38688983904428153849298975),(996,139102986404021),(1010,12322906983029065515087),(1011,8892357580805304238225),(1014,990912328639144093),(1020,35063091988392191936053318),(1026,32342566118351713591754831),(1027,13651153627726985224245),(1029,80273610948662),(1031,837749804301860922),(1033,2842959),(1035,927821796849270862),(1037,981864992377716826),(1039,986391134678106271),(1041,1026919683100868776),(1043,1441222253462618141),(1045,4722848418613416312911),(1047,1085496717645291693),(1049,8633923006042299809964),(1051,1135006073687965820),(1053,8744783628215627874498),(1054,9335151512112900833489),(1056,596757225045801650684908077250),(1057,9335137996915099771085),(1059,9335137989768072790221),(1060,4746648414411405742712282722926786),(1061,139102919286941),(1062,13761568335255637671942),(1063,9335151511563211866289),(1065,1630397080600928354),(1091,539769060099315557196938428422),(1101,594245071879327059109264850984),(1117,981883686357368922),(1131,98967590600806),(1139,13356040359),(1150,13429788191944845393964),(1151,131953073455153),(1152,12322934004627232383050),(1153,1026942225639678146),(1154,113813011112078),(1155,1612398074985767010),(1156,3383583),(1157,2629919),(1158,932341891634380959),(1159,10552375365460568563734),(1160,1058459725644046478),(1161,932357836364963985),(1162,837722313356206107),(1163,1585320401054597151),(1164,707150362641645626),(1165,3506304),(1166,70370824765462),(1167,70370824732686),(1168,3383424),(1169,70375254458448),(1170,3383611),(1171,8855148803293056737310),(1172,70375254491216),(1173,153825742750172195953045889649568328777762),(1174,3481959),(1175,4722884455657577693222),(1176,1288072926217814033),(1177,15839617219),(1178,1026940026280878283),(1179,68916778559838786648817806),(1180,2150183023526277184971203076702218),(1181,1058448728514674830),(1182,11142297321521979711530),(1183,31738066224965565326655522),(1184,8855419025868775497821),(1185,13355924648406880313355),(1186,1080949679992578107),(1187,1585329197751664657),(1188,932341891634348191),(1189,1630433364417462346),(1190,1288079525166702606),(1191,11142315338119512449038),(1192,6973711486325084610614),(1193,139104596893867),(1194,8892357580805304344770),(1195,1139543212648366288),(1196,7490080713748104462364),(1197,1058466323049865370),(1198,1139543212648317130),(1199,1139513522008596634),(1200,5866722219609307922478),(1201,4169401060405050540079),(1202,10604257310),(1203,10201604120),(1204,3383643),(1205,1589821252104175642),(1206,3416379),(1207,2580767),(1208,132506722107441),(1209,12483305530),(1210,2064513),(1211,14630789210),(1212,1134987379708313724),(1213,80273610948704),(1214,1139531116141191322),(1215,4722803382616404230192),(1216,3481903),(1217,76472970765299591669055645),(1218,14698438810),(1219,13355929156955920621615),(1220,14765744323),(1221,2629943),(1222,103366643884202),(1223,16980418780),(1224,3449175),(1225,2810143),(1226,396355252196163609),(1227,3383639),(1228,2066283061724846440470),(1229,70376327938095),(1230,8590426160),(1231,4722830383871055749134),(1232,9298140884736309698590),(1233,34760417753075722912129038),(1234,9335079443522806939842),(1235,2892119),(1236,3416445),(1237,14315123807345938333762),(1238,16980418748),(1239,986391133402873998),(1240,14020088508102268911676),(1241,842260551895662682),(1242,1062978718233223343),(1243,1585337444088905808),(1244,1508776250423607376),(1245,3416411),(1246,114852675792881974466011165),(1247,2951834874649078054929),(1248,13423403142),(1249,119854485782611),(1250,14630568019),(1251,138548934582331),(1252,8389001245),(1253,102265051201597),(1254,102265051299901),(1255,15089945614031377539106),(1256,1135035759427665981),(1257,8633787858466026315806),(1258,1053929181136314398),(1259,1053905541636317280),(1260,981870487116439579),(1261,15704531050),(1262,132505715417264),(1263,8855414550312466382990),(1264,3481969),(1265,138553096110173),(1266,5866501515736890392592),(1267,131951059410991),(1268,131955691233424),(1269,11585037196439035699226),(1270,932336942758183047),(1271,6936669389285767962675),(1272,1441222253261217809),(1273,3449203),(1274,13208332681418425950255),(1275,132502963200105),(1276,833263249520951440),(1277,1135028614817284268),(1278,119852807610407),(1279,4722636725238720970766),(1280,102816753819802),(1281,1053944579265749130),(1282,8080624275417260540046),(1283,4722884429816101527578),(1284,13577366650333239574576),(1285,7261726632732959085979889155498082),(1286,2028404384168011861222355525255174),(1287,2170465435547780508135207559380998),(1288,3416435),(1289,11142315338119445266446),(1290,70372502659089),(1291,10201784459),(1292,716157013348958347),(1293,936862532081139847),(1294,76472970792326687528386754),(1295,1026942225639629000),(1296,227),(1297,1414199006430904346),(1298,129207784136843),(1299,1058466322848465038),(1300,8892393606303452627088),(1301,129207784562827),(1302,1139543212648317098),(1303,1666466560019808306),(1304,7505387898412236316570225952514146),(1305,932356185352691847),(1306,9335115470669551730844),(1307,1058448728581857422),(1308,139102985822269),(1309,226507985715248),(1310,1139544862318485724),(1311,13208386729563971436582),(1312,1360181105307025455),(1313,990912328639144083),(1314,986403781007851659),(1315,3481963),(1316,936862535503962271),(1317,1418692713071067178),(1318,139104060407989),(1319,130303873360014),(1320,842269349196808334),(1321,1139531663749259406),(1322,96218677321870),(1323,262466865186225991416331452422),(1324,120410617782426),(1325,8412710712440109154446),(1326,11585073225236054728730),(1327,7157994304219489812526),(1328,32644945066126123295170586),(1329,3416427),(1330,927820695726317583),(1331,1914089222441615402),(1332,932356186829086879),(1333,139104060383445),(1334,1103503417425625244),(1335,5866744739803985289270),(1336,1139539913039519898),(1337,1058466322915647686),(1338,648548036309671951),(1339,783705503623798799),(1340,157232243359769),(1341,134702725243050),(1342,576511335945879578),(1343,1053958323832209555),(1344,563003285842837578),(1345,8634067138824709456076),(1346,1053944571010342955),(1347,175930249510941),(1348,986391685037965471),(1349,123615100291544634567647238),(1350,4722803380417381056534),(1351,1288061931101593622),(1352,1288072927828500497),(1353,12765709902292852490266),(1354,1056882),(1355,120410483581133),(1356,1139539913509396685),(1357,1139539913509298381),(1358,13577312604388663763017),(1359,114363101986891),(1360,13577312604388730871887),(1361,576510784042164246),(1362,1711543788650594357),(1363,3408000),(1364,576529478290440221),(1365,14315123789751940145186),(1366,8634058125577939419334),(1367,932332544376094859),(1368,35365286459720864111280180),(1369,9298244509318241714379),(1370,157233854013454),(1371,576493191252230170),(1372,114363102478471),(1373,7637861861061993545863),(1374,102816082509963),(1375,9298244509318241714380),(1376,122407096840658888262115334),(1377,891425031278863905493223014470),(1378,120410080764043),(1379,1396146674501828639),(1380,623994626214566603730171035842),(1381,1062946276599734368),(1382,14020088509750865256508),(1383,851278747542053002),(1384,1288072926217846801),(1385,1441214006856900633),(1386,626470204061682465020520759490),(1387,846779546229530781),(1388,123623216890462264161845258),(1389,15089999657227509891106),(1390,53330005327897),(1391,1053937981860438159),(1392,1441222253462593561),(1393,981886983818403975),(1394,12175256455500821782571),(1395,3039567),(1396,1508769654561849426),(1397,12618090917005437370447),(1398,1139544862318485692),(1399,14905419600110645796898),(1400,34760565385583354886971471),(1401,8590426168),(1402,2150183021712667094620374800023562),(1403,1540294299177181203),(1404,936862535571275915),(1405,70730204164734479723225288),(1406,9335137988667957174448),(1407,940873120095320660024565923891),(1408,1139531116543705242),(1409,1139544860908806301),(1410,12322888965331215327246),(1411,9298240006267967471818),(1412,12322934001327489499150),(1413,7158129430352400441490),(1414,76473450479740094625972418),(1415,8043483057952845250653),(1416,13318846477486608433158),(1417,277331515939597768003812868140),(1418,34760602292582301121052751),(1419,8670960626971927077021),(1420,990912328102273183),(1421,113813011087375),(1422,1288079525166899231),(1423,986403780672577695),(1424,111225787599529900205940815),(1425,120960977633482),(1426,120410079993883),(1427,76473265980769211464089794),(1428,120960976576587),(1429,1338782651207984607975840436797446),(1430,157240565096479),(1431,8389091376),(1432,128457260727661745998151750),(1433,1062978719844114637),(1434,193520556769360),(1435,1441222257891827768),(1436,9335079443521531822237),(1437,307042983687456028022492430370),(1438,7969894269181756645524),(1439,175934276632636),(1440,132506990485703),(1441,132506990485680),(1442,102816485294234),(1443,98967590600758),(1444,1504253408134668358),(1445,8296332496021207130562548075782162),(1446,11806492736653476880413),(1447,130305953980587),(1448,1630397080533745738),(1449,1378133375638200343),(1450,576522881220673615),(1451,1085496717980950733),(1452,1585329197751664719),(1453,1630361895557636173),(1454,13318999609771288756258),(1455,76473192009122789901680778),(1456,12987084357369814777885),(1457,132506990739537),(1458,1026940025743884441),(1459,12685041810),(1460,842271548018737298),(1461,102815746965650),(1462,117112015798416),(1463,31132791689943105130586126),(1464,175930249535536),(1465,139104597278893),(1466,1053958875198742702),(1467,76171182131326297667141807),(1468,1067478468093370536),(1469,8634067138824843673804),(1470,8412710713539151020189),(1471,454634856505781752285016908601761049657410),(1472,1139544862318362829),(1473,1666430276136091730),(1474,11585037196439035723823),(1475,891425031278863905493223071816),(1476,139102986395829),(1477,103366643843242),(1478,120960977633355),(1479,576524531696156754),(1480,1612416766616059942),(1481,1139540462862180509),(1482,130306826453197),(1483,8412701700842472407194),(1484,986391685037899935),(1485,1085497268139303115),(1486,1139544862318100653),(1487,9298240006267967594703),(1488,119310971953354),(1489,13208332681419164295238),(1490,120960977592525),(1491,8670987639222433071242),(1492,990912328840241299),(1493,1058449279075868826),(1494,112443752373284640605765714),(1495,1103511116020621519),(1496,113813010046991),(1497,1058466322915647630),(1498,986375739837407374),(1499,96218677100678),(1500,1053939631262097546),(1501,262466865186225991416331493382),(1502,127557845844085),(1503,896312544523829383),(1504,120960977551507),(1505,8633913992795529773222),(1506,120411087610010),(1507,936862535235526815),(1508,8634058125027579117706),(1509,70730204160225930347012234),(1510,842260551895662646),(1511,8670987648019868237962),(1512,1085486820698218641),(1513,28723388447),(1514,1049453076279804103),(1515,139102986313901),(1516,15637733510),(1517,1139543210836074669),(1518,1288079523287638030),(1519,139102785282157),(1520,76472970792326687394119834),(1521,4243165518151660650518),(1522,1012667294590698783961849856034),(1523,109417084343102678267330634),(1524,941365585442832528),(1525,1135011021960126620),(1526,9298212923638247186507),(1527,873796744135131270),(1528,8782600301256811027701615930105870),(1529,68723436568618),(1530,7158124910807975280774),(1531,113812541137055),(1532,941366128016760879),(1533,32644945066125572801159182),(1534,927825092632322126),(1535,1058470171944542378),(1536,2089335797133173826439968242941962),(1537,13651113095329869160503),(1538,11031603344631304355874),(1539,1878064824006098994),(1540,576487143736950822),(1541,11437499272096421175334),(1542,29922832695026112912244742),(1543,576523980396781594),(1544,65288783458239153595138196),(1545,128653061865561),(1546,72846193324476700395323568),(1547,986404327542382734),(1548,1139531115805270173),(1549,113808983597131),(1550,14832787602),(1551,6442836007),(1552,9298244509316563935374),(1553,87421510402063),(1554,8892262999713289330822),(1555,109412029912708484048576559),(1556,8634058074443668545626),(1557,14564253830),(1558,13651113095330943262770),(1559,132506990543049),(1560,129207784546474),(1561,927828394320977935),(1562,1504258905759932430),(1563,1135039063197065312),(1564,1540279456575709215),(1565,138548934869053),(1566,7600896314770914394139),(1567,8855274911783164182555),(1568,1085496717980688557),(1569,1080994218401956011),(1570,837768498281513018),(1571,163425616307353245215308726278),(1572,98967590600818),(1573,87421509361679),(1574,8412526042313250930856),(1575,8707709930654252056605),(1576,96721223748140282277789752),(1577,810742502202261534),(1578,9298244509318241452204),(1579,842260551761551502),(1580,7158151948349799022735),(1581,72844938756707060769087634),(1582,986399381686542483),(1583,102816753819818),(1584,72846414554786350429978753),(1585,1139513522142945450),(1586,788217356300238983),(1587,1080977166776803345),(1588,1135026963334570077),(1589,981886983817895994),(1590,1139543212648366256),(1591,12322906976431257542726),(1592,8634062630277010899082),(1593,4178656753193337445729113929236614),(1594,842272097774551186),(1595,113256610455606),(1596,63229100056630),(1597,9335151511563211866284),(1598,833262699832221838),(1599,71032730812578761746538634),(1600,1058470170803527855),(1601,8855491084563197567006),(1602,96768768532615),(1603,10201481305),(1604,76473265980763713637466300),(1605,1085497266528452713),(1606,1085497268139139241),(1607,1053944579802652841),(1608,8892141388778314014750),(1609,139104060137653),(1610,7302553856236453113800484075495496),(1611,6510313560),(1612,14563418204),(1613,96768768655499),(1614,8634058125027780444298),(1615,1135039612953428137),(1616,52896666536813259746492494),(1617,58639839069350577686372486),(1618,1103511113872875695),(1619,911200341589544647159532093488),(1620,1080977166776803382),(1621,918845935957803149),(1622,927828388281180175),(1623,716156463526002742),(1624,132506990534857),(1625,120410617364573),(1626,13208386729564038815782),(1627,71032804604059206437519502),(1628,15637995687),(1629,76169927396920719559073873),(1630,7600761199081552486428),(1631,8744810635517526139046),(1632,13208337187767436369967),(1633,96768767614991),(1634,9298244509314483322985),(1635,16175112368),(1636,138552290541639),(1637,70730204160226477888061574),(1638,1053956123936522411),(1639,873795096478441611),(1640,936862535235526801),(1641,76473450479738993033724076),(1642,247606446115881703097323814922),(1643,1085481323139948679),(1644,927820695659610193),(1645,936862533691826311),(1646,594282251329500161835642519694),(1647,68915929865478614002499726),(1648,12618554794364461842454),(1649,1540350925771309078),(1650,13355924648408021327914),(1651,1139543211641372845),(1652,1666395641519816795),(1653,1062978719843836079),(1654,124806650757288),(1655,1026919682631073959),(1656,113260301443102),(1657,134154915610729),(1658,123615100178952994481725446),(1659,990912328102273181),(1660,1085463728873414798),(1661,279804675603064522010156875805),(1662,9298240006267967250602),(1663,120410617364555),(1664,120406858768467),(1665,66195846802871445708161179),(1666,1914086471850647566),(1667,1058466322915647688),(1668,11437499272096421175318),(1669,1139513522210095258),(1670,986391133402144811),(1671,1053941280395296874),(1672,846779546028318867),(1673,1026919682631098536),(1674,927840490828922958),(1675,113254932537383),(1676,981870484633411611),(1677,7505378012115240624332666365689894),(1678,277330306792417224490123542568),(1679,981847947866824794),(1680,981897975645864011),(1681,98967590600800),(1682,70729023428980979902242951),(1683,981871590654828571),(1684,1288055334031769617),(1685,10604445719),(1686,1085495067438088337),(1687,563012083009732650),(1688,1396146674501730335),(1689,3367548648892260790728930442054176270729756678),(1690,1441222257086529583),(1691,1630433364417265706),(1692,16443154561),(1693,927794302950825999),(1694,1932164093352542230),(1695,119852807872583),(1696,11142887295272188502030),(1697,1085463728873529489),(1698,1085463728806281351),(1699,1711436585126035516),(1700,122408351372412926619615298),(1701,71636012991137276994363562),(1702,1630397080600928330),(1703,747805852612901954708832616486),(1704,123315045737123898500644930),(1705,1058470171944280203),(1706,10847144907794660253719),(1707,1666447868389384290),(1708,1914089222441812010),(1709,1058466873409659027),(1710,70729798237268071574225031),(1711,1058466322915647623),(1712,986402681496125579),(1713,1085487920612253835),(1714,117570471193471488694116358),(1715,53330340937759),(1716,1085496716705767594),(1717,1085496717511073962),(1718,20771215915288153484462606280588328994),(1719,12618554794363924897814),(1720,792729752825872427),(1721,18777373921608059924081185396179214370),(1722,626470506071744914045481230512),(1723,84122371244060),(1724,76171182140359338062487722),(1725,112443752373284640605503538),(1726,1099010814726447257),(1727,576514084724932637),(1728,68727060521007),(1729,1612416773058781222),(1730,108816532138533191453835302),(1731,981870487519322139),(1732,6288294709540321106910483858055195),(1733,16616688732437931716369072554770653190),(1734,76473598080714281529761986),(1735,1139543212648169648),(1736,1085497266528444561),(1737,129206173704365),(1738,13651108587333000847410),(1739,65289410679054060817121425),(1740,13429788193594314154028),(1741,936862535235256395),(1742,123324084749816303177859122),(1743,9335133493863080435884),(1744,4722884455657577725994),(1745,123323641973908741550309414),(1746,59485224696296469153607600217912557602),(1747,5132046387553012375818582279946443),(1748,11142189231282564972561),(1749,623994626214584604382704558251),(1750,262473514573408822846990909467),(1751,9298001285247925452954),(1752,932341891634348167),(1753,1049437680767467574),(1754,22951780374),(1755,3288653839),(1756,936862535503691847),(1757,16617317561420812799178025411935485969),(1758,1441222253194059793),(1759,580996791282163738),(1760,1135020366264647741),(1761,13208332681419029930031),(1762,117269494108169190139822114),(1763,14955417426364607916704153666395979791),(1764,932341341542989959),(1765,157239759790111),(1766,1080977169931051089),(1767,1002758937318736161087940681743),(1768,86321931223056),(1769,16913399937),(1770,8043708236831950323793),(1771,83572547854352),(1772,132505044066449),(1773,8117553791810533376114),(1774,86871619592215),(1775,7583793199),(1776,4722803382617142419487),(1777,1139514622124294240),(1778,576514084724531225),(1779,76170370064718250629636177),(1780,16617317571326750965100296869477892125),(1781,1135039057962598461),(1782,123314123386407213708361757),(1783,47521929298268006470498464150883254282),(1784,562999985160183839),(1785,72846488436349784127045776),(1786,119852807479319),(1787,576514084724908058),(1788,96723363809133164656787503),(1789,2535548817784198423396314847182882),(1790,837719562094108699),(1791,1612345298024783910),(1792,16616688715104353277841031299877453839),(1793,9298240005716868702286),(1794,123616354661145993307029538),(1795,70730204164734479723012267),(1796,1139540462795194525),(1797,1080962878159519856),(1798,13651108582384392953911),(1799,122407096840672632358789126),(1800,936862535504150543),(1801,990912328102002771),(1802,2332724717515814161207132285911046),(1803,71335294263840300300902575),(1804,1026919682966642856),(1805,1049464069583937707),(1806,108203104088588605979025455),(1807,2891904),(1808,8855491099955487432747),(1809,86447494243346119557873678),(1810,990912328638873675),(1811,9298239962829606887517),(1812,131948912173127),(1813,1134990677303369817),(1814,83569729609817),(1815,71032730817082911062605962),(1816,9298140900131283918875),(1817,86446239720610822038478870),(1818,927820695726727249),(1819,8043618117555973234715),(1820,111225787599529899735777297),(1821,10552519480646496935958),(1822,581900130890490747562029564038),(1823,1080947480969617497),(1824,8855328947281171587153),(1825,837753100084912186),(1826,702645111263797276),(1827,11585118260681968443421),(1828,8633913992243559088167),(1829,10552249264671740616726),(1830,68915671633582329186009230),(1831,12322934004627232382990),(1832,1360149213027319846),(1833,990912328437588107),(1834,932356183070220359),(1835,5866753746456236048412),(1836,8412701696994047139979),(1837,7637740263871517638790),(1838,6457076583911337951382),(1839,86321394401304),(1840,1080951331475030040),(1841,12987016787981838704669),(1842,1139531116342124698),(1843,1080950232500273168),(1844,76473450479738993235148974),(1845,5132029044302060292531397067882630),(1846,76473450416684750496833712),(1847,72846193301955953345216706),(1848,101711335620639),(1849,113809856487558),(1850,851282596570955932),(1851,981899631356141706),(1852,109412029908202684592807978),(1853,1085481319381712967),(1854,8670956116773820547210),(1855,689130465231872091),(1856,13960339651),(1857,130306893635789),(1858,70729097256486919721582639),(1859,16175112400),(1860,990912328505090187),(1861,11142342383907002245162),(1862,120410416308363),(1863,114856807863553935649718301),(1864,1053962173263995015),(1865,579421832517504857892661223576),(1866,58639506901844915670564998),(1867,623994626214494543937109852354),(1868,70729503089362892556976266),(1869,8855279415932480438384),(1870,842269347116310662),(1871,6862904954079951667249),(1872,134155989614649),(1873,932332544376094855),(1874,76473450479738995181469900),(1875,856730678146176996341057290266),(1876,72846414644858892733243558),(1877,579421832443497163427190292510),(1878,12765561280206010277919),(1879,4612095886679368613917),(1880,72846451538343741617324062),(1881,1932106369059225679),(1882,44131105699797614385815567),(1883,8855419053355559501905),(1884,1085463728604979342),(1885,1139543212648112304),(1886,87421711286296),(1887,8855364983771751915550),(1888,72846414752945283790135462),(1889,79167991635984),(1890,846779546229489707),(1891,7158178969948368552070),(1892,138544572727350),(1893,131948911910951),(1894,132506990543017),(1895,1288116362497417230),(1896,235851150311446),(1897,27808651491857247890653213),(1898,157785422086166),(1899,5645356771179361460251),(1900,12322785372643577421855),(1901,12987084341976249262157),(1902,1080978821413699752),(1903,66498705451566761984024716),(1904,1288061931101593614),(1905,2158003661704575226965985580151995192533516736402504663046),(1906,11142090152090762821673),(1907,716156463526002802),(1908,936859786455957582),(1909,2351232),(1910,3121280),(1911,2629760),(1912,4722848400468722704410),(1913,1058466323519627465),(1914,123616354679158742884614178),(1915,70730241049204429214081162),(1916,626470506366924344423232323729),(1917,1504317179809054790),(1918,1558308699096301594),(1919,132503030800430),(1920,986404880787955854),(1921,1396172513025056793),(1922,8560262142083443523751),(1923,98967590600833),(1924,85768349917243),(1925,42041784871397271165372469903845982392),(1926,1966209),(1927,941366130231353391),(1928,8633859923757249290296),(1929,1876097),(1930,1597569),(1931,1099008064001212545),(1932,5132046385739549823390996032266411),(1933,1139543212514050253),(1934,8892267496166762283137),(1936,1056870),(1937,1053956124741828779),(1938,9003096605238467453057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577855,get4 s2577855 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577855 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15e478fc5371529 0x25cc4ed82011e42 0x3ca631d885e9e4f 0x1cfc34a82550396) (w 0xa241c682011e4e 0x25cc78389db1e42 0x18142f8861b1716 0x16242d4859d0b92)) (q (w 0x3c1a795c97504da 0x25d43138a4d17b6 0x28b41f483fd1e5b 0xe64510856b15f2) (w 0x180c7958cb10b9e 0x25d40b28e8115fa 0x28842c141658652 0x180e150887e8653))) (q (q (w 0x2f920b2c1651e19 0x151c15c875f033e 0x17745d685e30af2 0x26442548c870a6e) (w 0x19ac3368a631422 0x2594695838d02fa 0x181c1878b191a06 0x2f960908f1512ea)) (q (w 0xba44b98c8f1e21 0x2e5c22b8be4991f 0x2f9678a8975143a 0x58426d80ed092d) (w 0x1c9c2358b6681db 0x107c13480ed17c2 0x323c4258e8d17ca 0x3c1c0ec82f903d2)))) (q (q (q (w 0x171c2e586050596 0x189423a8f210b6a 0xde4593858916e6 0x276c7898f1506fa) (w 0x59478685ef147a 0x1c5c30240ed92ea 0x34ac2564b678ad6 0x2594695818097cb)) (q (w 0x10a405281929d1b 0x11ac0d88197167a 0x3c1c1688345092e 0x3b47448b671e3a) (w 0xde42f7862516e6 0x25d40b28f0d1e2a 0x3c4617b860481db 0x1c5c6084f2f9a72))) (q (q (w 0x30462ea8f2f1e0e 0x1042108f010329 0x33c00280d51822 0x15a44aa84df08e2) (w 0xf5c1c08cb10b52 0x3c540768f131646 0x3046786897502ca 0x259479582e91b7d)) (q (w 0x290c0ac89731406 0x8c3274a038242 0x6c40d78f069e57 0x304426d8a031e56) (w 0x32c42b485a90baa 0xf5c1ef83dd0702 0x3c4c0768b2312aa 0x25d40b28f0d1e2a))))) (q (q (q (q (w 0x16c050806481db 0x1f2a501c3df0ec6 0x19b4093864d1a12 0x1bc4b981811b7e) (w 0x241462e89651a56 0xba430f8a951492 0x280c0d8860505ee 0x141c03685d50522)) (q (w 0x18645b38f070a16 0x15a47958cb10b52 0x3c5407689a50892 0x3c34789897502ca) (w 0x108450084a49823 0x1045018c1109b2 0x3c1c782829105ee 0x3cac0368b670c0a))) (q (q (w 0x16a430c859d0baa 0x142c65884490ad2 0x3c5407689a50a0e 0x25d40b28f0d1e26) (w 0x53c76f84de8083 0x3c1c5fd8efe80db 0x25d41a2834312e6 0x17e431240ed84da)) (q (w 0x16244ee850b01da 0x173c2d483c100de 0x3c344ba83b30772 0x24dc53989db032e) (w 0xeb41b8837b06f2 0x3b602083b3097e 0x1ea20b2c7171e39 0xeb47868e6f01da)))) (q (q (q (w 0x25d41b8837906f6 0x6bc14840ed8082 0x3a345d480a50152 0xf7c21485d500de) (w 0x25d453585a9134a 0xd9c5b280ed0702 0xdee0208f1307ae 0x29841dccb0b0719)) (q (w 0x2ea439a89731e46 0x276c09083670782 0x34ac0be471787ba 0xdec2e5871712ca) (w 0xc7453585a90b12 0x2d945f081210c4a 0x123c4ba89a5090a 0x3b41eb8f130702))) (q (q (w 0x25921bdc04106ce 0x17f41bd471782fe 0x3c7c2bb437b8082 0x3c841bd866b14c6) (w 0x16241ee83c113b6 0xf5c789838114d6 0x25d4020836701da 0x280e135838c86f7)) (q (w 0x1cd44b9822514c2 0x26544b34b0b93b6 0x30ac01a8b0b12ca 0xdec1c1842116ca) (w 0x16a45f0831d0242 0x29ac24286250b12 0x3c4c4d28381091e 0x25d40768041095e)))))) (q (q (q (q (q (w 0xf7c1eb83670782 0x11c21bdcf0d07ba 0x269450e8bc1090a 0x25d407680411e2a) (w 0xe621bdcf1306f6 0x3c541cc44219d02 0xbbc42f496781da 0x2136010884c932b)) (q (w 0xbbc2548671069d 0x3c3c42f87b501f2 0x118402084af0c76 0xc741bd8977152a) (w 0x3a344c984a8869f 0x18fc612806f1a56 0x172c1a7838d1466 0x240c257862514d6))) (q (q (w 0x2554247844516ca 0x2a5423089671e2a 0x25d40208f1312ee 0x3c321a7cf0d06f6) (w 0x1044ba83d9161a 0xfa2247c34f06ce 0x2132338caf9108e 0xe5c36c8bad01e6)) (q (w 0x3ce230899113e6 0x3cc39c8bdf0aed 0x1ed40238a950a6e 0x111423a84bd07d2) (w 0x12bc4ba8607126a 0xdec4bb8f0d0782 0xd3c40e888b1e42 0x3c4c24788cd0082)))) (q (q (q (w 0x287c24786710c76 0x1044ba8f0d1e26 0x1061a7837b01da 0xf04530840b0719) (w 0x16246b184dd00d6 0x26c1458264808f 0x11c1c68045004e 0x162426f812114c2)) (q (w 0x24dc04c8d2a808b 0x121425384a90706 0x369a023c4af08ae 0x1ce44c88047008a) (w 0x2e8479183c10aee 0x162478a898f16ca 0xc745c489730b4e 0x276c54a8537068a))) (q (q (w 0x34e43128f210b3a 0x25d479685a91e0e 0x1160208f0d1bb2 0x25402b80290851) (w 0x125c57c846b0362 0x17241c0839915fa 0xb4402286050ad2 0x34e43128165068a)) (q (w 0x3cb42d485a71e0e 0x1047868f151bb2 0x3c32022c975131e 0x3a12023c041089a) (w 0xa2c302838d199a 0x17544ab861f0c32 0x140c2b48cb10b56 0x11c0208975134a))))) (q (q (q (q (w 0x3c342da8f151e26 0x1e1c742860480af 0x16d42ce861f0b92 0x3c1c69c828b071a) (w 0x11c02b8afd051a 0x3c340208dd912ea 0xfa410f8a2c80d7 0xe6457c83fd1442)) (q (w 0x3c1c0358cb11926 0x15c57e828d0516 0x3c54023804512ea 0x15e0208f0d1bb2) (w 0x6c45fd831112e5 0x1364037809515be 0x39bc49b84b90782 0xe044ed83ad0f52))) (q (q (w 0x16242d3859d0c3e 0x3c1c1368f1312ea 0xe346ec848d0b56 0x3c5402b874d0516) (w 0x3c340208047008a 0x1042fe85ce8083 0x1060238f0d00ae 0x2ab46158e911741)) (q (w 0x10431d88a6808b 0x162459886f8808f 0x14dc1c58b1515d6 0x1ae3a0859a80af) (w 0x131c5d684830e75 0x3b62bb873913e6 0x15a079c63b118d 0x2a540238f0d095e)))) (q (q (q (w 0x211c424405792ee 0x11945884165934a 0x20400d819b06c2 0x253c12a84a71586) (w 0x1ce434a89910e4a 0x16d41008f270e7e 0x14dc17d80f31e1a 0x3c841c589db152a)) (q (w 0x2f440cb421f808e 0x142c25f8f0d04ab 0xde41bb804116f6 0x9b410f838d12ea) (w 0x30bc2c484af073a 0x276c02b816513ba 0x3c4c786804112ea 0x255a02bcf211e2a))) (q (q (w 0x3c344ba80570bfa 0x3b343008f1680af 0x3c344ba859d12ae 0x173c3008f24843f) (w 0x2c5454a42659e1a 0xc4602384af12ee 0x77c39681fb0ce9 0x157456185790336)) (q (w 0x77e4968a470aae 0x34ac5cc8adf135d 0x77c37c84ab01e2 0x12bc1598255071a) (w 0xe2c0798f0d0b6a 0x25d4425839d008e 0x77e4ed8a950a6e 0x95611180631589))))))) (q (q (q (q (q (q (w 0x77c7838b8b0512 0x16240208b7b0c3e 0x3c342d38b650b52 0xde47898f1512ea) (w 0xd3e30c8b7a83bf 0xc440b281df13b9 0x87c4ed82650b12 0x25d4790805712e6)) (q (w 0x3c547898f0d0082 0x72c150875080af 0x77e31d879282cb 0x25da10fc04700f6) (w 0x3c8454a82659346 0x3c4c78689751df2 0xdee21680471e2a 0x2c344ed83111e41))) (q (q (w 0xdec2c48975089e 0x3c342578f131e2a 0x12145868a8300ae 0x1044ba87e7089e) (w 0x3c5402b89031e1a 0x27ac4b943119e26 0x19cc32987171632 0x179429b85dd0eae)) (q (w 0x276c22b8121063a 0x13745cb8c890c42 0x2fa478a8f1316ae 0x10454a8453080a) (w 0x288413289751e1a 0x12bc1888a951e42 0x3c54481842d008e 0x99602b83b31e26)))) (q (q (q (w 0x12bc2c48b151e41 0x2a0c4bb89db008e 0x104481844f161a 0x3c543f38485152a) (w 0x25d47898f0d00ae 0x3c4c02b87e714d6 0xc4678689751e2a 0x3c1a132c265043e)) (q (w 0x25d41428289149a 0x210c2e8437b9e1a 0xc44229840506f6 0x240c1d98265071a) (w 0x3c347898f1500ae 0x2ba202bc04112ea 0x99623087e50a6e 0x118420b88130999))) (q (q (w 0x4144df43118716 0x10162308a948767 0x2f6c12085ab1be5 0x293431385ef0692) (w 0x3c5402089750c42 0x169c2ce8a828817 0x1cd40a5840b089f 0x25d402084dd09be)) (q (w 0x114e10f8b6e8817 0x25d469c82cf0c09 0x114c79042cf80ae 0x3c341448453871a) (w 0x14dc0b2447584da 0x2a544ed82011e42 0x2b9c20c4165871a 0x14d41e0848f8bbe))))) (q (q (q (q (w 0x17940b28a2d0b0a 0x8e41c68623043e 0x11d478382850482 0x10b4228826d0542) (w 0x25cc6178b431e52 0x26942b482cf152a 0x25dc78a8f130816 0x3c3422b840512ea)) (q (w 0x18c10a8c708973 0x57c27283411732 0x2c0318c74897b 0x10b422884748b0b) (w 0x161463889571d76 0x139425e8f071e52 0x10416784b902be 0x3c4c20589a50ad2))) (q (q (w 0x115c20289771e2a 0xe3225cc9751e1a 0x17474281890d42 0x10426c83e700c6) (w 0x9aa31dc9750a0e 0xe3462c85cb1e0a 0x8943518f0718c2 0x57c0ae8973191e)) (q (w 0xba431d84e502b2 0x167430f86190c0a 0x26942b484b90b52 0x3c4c78a89770816) (w 0x15c4ba8457080a 0x129225ccf0d0b6a 0x172c7838f0518b2 0x3a146308c8f071a)))) (q (q (q (w 0x187c30c82250c0a 0x15a478a85b50b52 0x592338c97500ae 0x90414286230bca) (w 0x114413684751e0e 0x30bc5a18f29085a 0x26942b48671059e 0x3c3478a8f130816)) (q (w 0x25cc0ae815912ea 0x28842c0467182be 0x1394338859d0d43 0x123a338c9751e1a) (w 0x1794150821f0a6a 0x188c4b9838d145a 0x90425e82850472 0x114479484751e0e))) (q (q (w 0x255c75d82cf085a 0x15a454a80410b3a 0x3c54789840b134a 0x19c41e089751e1a) (w 0x9b410f869288eb 0x30bc5a1842d08a2 0x102c4d289730402 0x25d478a8f131e1a)) (q (w 0x11d44ed86710782 0x102c26c8584891f 0xa141448cde897b 0x12f42478b43071a) (w 0x3c4c4d28569059e 0x11d41f3805d1e2a 0x25d4786840b0a0e 0x1812247c6710082)))))) (q (q (q (q (q (w 0x123c30f86190c76 0x26942b4867108ea 0x16d402b89750816 0x102e78a8f131e1a) (w 0xf9c005837908e1 0x1044ba859d0b4e 0x3c1c2c28c8e88eb 0x17bc58086050596)) (q (w 0x136c1f384750702 0x3c5478985b50082 0x15c2ce85a70b52 0x39d4302447592ea) (w 0x26942f78b190c4a 0x3c5478980570702 0x3972247c9751832 0x3a14783838d1e5e))) (q (q (w 0x35462e8225191e 0x11c406c861f0016 0x16d4020860516f6 0xde460c80570b3a) (w 0x25d42d485a7091e 0x11d42478379069e 0x16742d385a90082 0xa8439140d992ea)) (q (w 0x14dc79489730716 0x3c1c7908a951712 0x157c2b4856b134a 0x16a42ce89db01b2) (w 0x3c5478984b91e1a 0x3c6a06cc40b12ea 0x3c4c2b48b27134a 0x174223ac9751e2a)))) (q (q (q (w 0x12f6313848f8482 0x25d22c2c9750a0e 0x364c0b244bd897a 0x2d0c794826d050a) (w 0x135424786230bca 0x3c4c2c28b27097a 0x123e4b989751e2a 0x9b414486a102c9)) (q (w 0xd243118b430bca 0x3c4c4d284d50a16 0x3c1c79489731e2a 0x5964ba82cf091e) (w 0xdec20c821f0719 0x173c2e8842d0fce 0x30643aa83c10dca 0x17942f783490bc2))) (q (q (w 0xa840b286210c4e 0x3c4c4b9848f1e52 0x11d454a82cf1e2a 0x3c3425c840b01b2) (w 0xdec229416592ea 0x174421687e704da 0x3c547898f0d0b9e 0x3ca44ba86210bde)) (q (w 0x87e06c8f0d08ea 0x2dd406d825d0635 0x28842c084711e02 0x87c26a85030ba2) (w 0x36423a816502be 0x36678689750816 0x1f9436783a51585 0x3b43ad8b150716))))) (q (q (q (q (w 0x1b9c38484d3099a 0x15dc39c873d0e4a 0x3c342da86070a6e 0x25d454a83c901e6) (w 0xff47668f2c81db 0x25d42c08ea507f6 0x322c3fc40f38082 0x1794783838b0482)) (q (w 0x25d43138621149a 0x3cc4ed85370972 0x36454a8f211442 0x179413241659e1a) (w 0x594216821f8c42 0x276c790897712ea 0x36454a8a2101e6 0x87c4ba41659e1a))) (q (q (w 0x3cc4ed8f2112ee 0x3c3406c8a951442 0x3c340b2856b16c6 0x14ac16f885e82cb) (w 0x27cc36c855d0bc6 0x20143bd892d1322 0x133438387050716 0xf2429b816509ce)) (q (w 0x25dc25c80f313b6 0x36454a8a211e42 0x3b44ed40f39e1a 0x3c8407985890b3a) (w 0x3c344ba80d912ee 0x12431e40d98972 0x3ce499889881db 0x5962ab872909a5)))) (q (q (q (w 0x30ba10fc2790c91 0x5ec25642658b52 0x1b8c4dd899109a6 0xf241c587e50dc2) (w 0x3c00980148693 0x102e5108ea486f7 0x276c1e483111529 0x10b42018f210816)) (q (w 0x3c344bb804112ea 0x2bc454a431189ce 0x363c790855f13b6 0x25d427383110baa) (w 0xc46786828b12ee 0x2a54230853702c9 0xf245c489730276 0x16a44ed838b1e0e))) (q (q (w 0x363c790855f0ad6 0x3c344ba85d50ba6 0xd220b2c0d912ca 0x28f479089db080a) (w 0x59421687e70bde 0xe340ef828b0622 0x25944bb808900f2 0x3c344ba8f131e2a)) (q (w 0x31f4626416581b2 0x17bc7508d308623 0x3be43f386a70b8e 0x34921a4c105085a) (w 0x15ac5ec8c4d1712 0xe2c1a485d51b1e 0x9a47948f210382 0x3c54789806f14a6)))))))) (q (q (q (q (q (q (q (w 0xe3403c81df0516 0x15c0b289650112 0xd2678680d912ea 0x1f9c201c5690ba9) (w 0xa2c1a48503134a 0x22403c838d03be 0x5947898f1512ca 0x59606c8f0d12ea)) (q (w 0x187c74282550441 0x3c1c69c82cf0c0a 0xa2c146828f071a 0x15a42ea89570b6a) (w 0x3c4c28385030702 0x25d402b8f0d1e2a 0xefc1a78b408443 0xa444fc81ef0c0a))) (q (q (w 0x15a42ea89570082 0x3c4c28385030702 0x25d402b8f0d1e2a 0x140c1c082650442) (w 0x3c3478a8f130a0e 0x298c42941ef92ea 0x3a34011866b04d6 0x3c1479085370736)) (q (w 0x30bc78385891e5e 0x8840f78289050a 0x1044ab89db0baa 0x15a454a816501b2) (w 0x3c4c28385030702 0x25d402b8f0d1e2a 0x3c841c583b28047 0x77c06c89651e52)))) (q (q (q (w 0xe04011842d08a2 0x141c2818f131e2a 0x1072011c9751e1a 0x264437284ad1652) (w 0x2ad4082866d0cde 0x594790838b1e52 0x8e06c89650046 0x3b52020c5a91725)) (q (w 0x2ad408284610716 0x25940b28a951e52 0x3c84011897701b2 0x15e23084ce8047) (w 0x11a06cc83d0c09 0x248451d40238046 0x59603b817e808f 0x350443d899f10a9))) (q (q (w 0x7be29b886a83bf 0x8862ad85570396 0x189212ac06f123d 0x2f8c439428f934a) (w 0x25bc18442cf9102 0x34ac1678d191c76 0x2cf457186f30a22 0x10a41c183af0066)) (q (w 0x344c6498e6904ba 0xe04516849303ee 0x2ce418e8bdb07d2 0xf0457c83fd09ce) (w 0x17241cc86210c46 0x15a42b585f70bfe 0xb3e57e8a211d0e 0x9b41a4c023008d))))) (q (q (q (q (w 0xe6e011891e869f 0x181457e82e9069d 0x77a1d9c5f1059e 0x1ddc30d80d71302) (w 0x27e41488605035e 0x27c0528099071a 0x9b4011806f0152 0x6bc7498426835f)) (q (w 0x3bac71943bf9c0e 0xac46ec831b071a 0x2c0068763176e 0x101621383e90006) (w 0x1012205c4610959 0xefc2888d2b04aa 0x381c2d48e870046 0x255c2e785a715fa))) (q (q (w 0x102a1dfc3b3059e 0x31245a388bb020a 0xe345c581de88a7 0x114c5b382890c36) (w 0x1dd43bb89911302 0x381c2d4826d00de 0x169c556838315fa 0x41453b81de88a7)) (q (w 0xe343bb84051302 0x2edc1588dd90636 0xc005800d0ec6 0x1444229842707d2) (w 0x16a41368e870046 0x3657e85a71c0e 0x22dc43982bd0fa5 0x12b44ce89cd08c2)))) (q (q (q (w 0x3c40c587751322 0x1d8c158831b0312 0x6bc21383e90016 0xe0c1d983bf001a) (w 0x16a42d38e07155a 0x9b416789570b9e 0x203a006c02315fa 0x1c6c3888749184e)) (q (w 0x19fc30c8b66859f 0x24ba1d9ce870022 0x1c443a4880b0396 0x17bc5b343bf8e36) (w 0x3a1c32780070702 0x2fd41df838c880b 0xe0c1ef83b3080a 0x2a5c0118429084e))) (q (q (w 0x9cc4cf43b38b3a 0x8c388880b002a 0x15ac0d785d4877f 0xe3466683bf0022) (w 0x2a404f80a50132 0x3474383b300de 0x26945d441af8b3a 0xba402343b38702)) (q (w 0x1754302826d080b 0x8c0d883b30ad2 0x17c40068a971d0e 0x27c6b04453835e) (w 0xcc502849688eb 0x2694147842905a2 0x335c55c80a50702 0x3a1c0d785f108a6)))))) (q (q (q (q (q (w 0x6be0068475152e 0x2f92229ccb1164d 0x1e22247c383167a 0x10a40378095156a) (w 0x19444ce8273091e 0xe343ba891b1322 0x125c2e484570d6e 0xb2c16882250c0a)) (q (w 0x3a1c01180071712 0x189418e85110b3a 0x123e2d485ef16ce 0xb440d8846b092d) (w 0x2d1c082891e85a3 0x2704214806f05a2 0x17bc3128b67091e 0xe641c089a507be))) (q (q (w 0x114c2d485110046 0x348a168ce87152e 0x186c5b386051ce2 0x2472247c5a9063a) (w 0x11c408284df0242 0x64a249c0231016 0x446ec806900da 0x3a1c744848f0926)) (q (w 0x1a62d48511152e 0x1a430c84050c09 0x1a62ea826d0046 0x1b626a865901b9) (w 0x1b4213806f0735 0x11c43b18a4480db 0x34ac087806d0362 0xb3416582f70c4a)))) (q (q (q (w 0x1a42f886050586 0xb441bc85691e56 0x16a42ce81af0a22 0x3a1c0068a9708a6) (w 0x148456c400d9d02 0x12cc4dd86510daa 0x247c27484eb0936 0x24a44918aa71236)) (q (w 0x139c334817e80d3 0x22245cb89890242 0x3cc215806f00d2 0x224c1b28449085a) (w 0x2244408836706b6 0x1bc6f74069911a 0xd6c1b2842b0966 0x14c448881106ce))) (q (q (w 0x19445ad85770af2 0x2a9c48d847d14c6 0x228429b89291246 0x1a42c4859d1132) (w 0x8c44b888d0fde 0x24a46914069885a 0x6be21685a900db 0x8c166c42d1251)) (q (w 0x3464503885e85a3 0x21d44688347164e 0x348c6f187f51192 0x8c18e81af05a2) (w 0x3403484450892 0x21d441387d4835f 0x16a464444058046 0x1b403484490376))))) (q (q (q (q (w 0x2552229c42d0046 0x114a247c4491306 0x10120d7c00d035e 0xba40118eef1252) (w 0x333412a826888a7 0x8c24784531716 0x7a40d98511085a 0xbe469581ed18da)) (q (w 0x25542f7856b0c0a 0x2bca0f6c069036e 0x114e18e82558046 0x17bc30282e903da) (w 0x6bc0db856b12aa 0x2fe20d7c00d00d2 0x1adc1c681ed9252 0x10b47778f2306aa))) (q (q (w 0x276448e44938b9a 0x12e64878872892f 0x12f622683450325 0x4845008e3b0971) (w 0x26dc38e86730a36 0xbdc6958497085a 0x12f4247828f1e16 0x6e40de85f10a22)) (q (w 0x1a42248023035e 0x153c6c641af801a 0x3641748452891f 0x1a4247862508a7) (w 0x1a600681af09ce 0x139c18e826d12fd 0x263c46489ad198e 0x323430241af8046)))) (q (q (q (w 0x8c03644978ad6 0x12e6011892880db 0x4c40fb83c10f09 0x124c45b8a2d0b02) (w 0x22343ea8875134a 0xcfc3028a2105a2 0x8c03682cb068a 0xc7421681af0892)) (q (w 0x1b630f861d092e 0x22dc0988a0711a1 0x217c3ea8875134a 0xd044948023111a) (w 0x8c18e806d068e 0x1b621681af0892 0x4c1b38b1b077d 0xd160048365001e))) (q (q (w 0xefc06b81ed03bd 0x10b4037809f014a 0x77e011862f0d2a 0xfa416781671575) (w 0x2abc08c8a1683db 0x18fa167c0031ce6 0xb3c1f481ed000a 0x2a9c53181df131a)) (q (w 0x2ce46448f0b0b12 0xe341a2848f134a 0x6bc22284490046 0x2884516842d089a) (w 0x172c64441df80da 0x77c2248bf7121a 0x77e036842d035e 0x7b62ce89331911))))))) (q (q (q (q (q (q (w 0xb3c0f488e71791 0x269478c8f0b04d2 0x7b40548bf7091e 0x2e7466641e98892) (w 0x7a41c68345091e 0x112403681df03da 0x1b6216844d035e 0x123c5fb8345107d)) (q (w 0x114c0efc44d0c4a 0x1b42268345091e 0x16a42e5831083d3 0x36416585fb0c42) (w 0x3665fb80a9091e 0x77c06c81e90719 0x1b621681af00da 0x114c2268345091d))) (q (q (w 0x139c0ef80d9071a 0x1a421681af00da 0xfec089406d801a 0x8ec31340d98b02) (w 0x44e2d48a2d105e 0x2cfa0d7c44f0c41 0x15a43e886050646 0x22940d789a50a16)) (q (w 0x178c2f2845708c2 0x22ac44282a10bbe 0x248435f877513e6 0x77e011806d10b6) (w 0x1dbc174849b0d91 0x26942b488a70c0a 0x118445281af09ce 0x22ac44284570bb2)))) (q (q (q (w 0x1b4459802310b6 0x25c402341af8bca 0x181449482e9085a 0x139c4d28569114e) (w 0x1b445588850046 0x57c3b087f083d3 0x27cc0f48a310242 0x19445538a630eea)) (q (w 0x21c442d80231236 0xb2e03688b303be 0x34542b58b3f0c09 0x18945c4831d0682) (w 0xd0424b8d14859f 0x48418a8d0b0c3e 0x229416784e7181e 0x6bc2f182950596))) (q (q (w 0x1afc3ba89f30bca 0x77c43880231242 0x24a20d7c06d1166 0x77e273861916c6) (w 0x113c26e8b9b1505 0xb2c2fb88a703be 0x2e3c22b8461114a 0x22cc2b88023035e)) (q (w 0xb3445341af80da 0x14dc0d741df985e 0x6be03688ad1166 0x18c51e81e907c9) (w 0x22bc516859d0b02 0xe020f4c06d035e 0x8c27383fd03be 0x31b20efc8ab110a))))) (q (q (q (q (w 0x8ec68a856b0776 0x17bc0ef8627063a 0x28b42c081e90be2 0x6bc457859d0046) (w 0x5f2036ca2100da 0x31420d7c07d065a 0x27843bb41df8432 0xb2e1c4855683d3)) (q (w 0x246a166c6fb0959 0x19440bf42cf8046 0x2a9a188c0891236 0x6842be4345980e) (w 0x105425643bb833a 0x26721dfc4d30306 0x1b943bb444f8046 0x123e22685d288a7))) (q (q (w 0x1dda249c3c109a1 0x13b4297449794ce 0x146e11a8616897b 0xcb2295ca470eed) (w 0x13b428c4585824a 0x186e17780468c33 0x26da31dc0db0561 0x18e44cd46718882)) (q (w 0x1a8e01189208d43 0x1342353c2410059 0x63469546e189de 0x1c160dc8d9e8df3) (w 0x113a38bc2811c71 0x29ec311471d863a 0x8645164723867e 0x1cee5b286048e53)))) (q (q (q (w 0x1d462e88d4b18a9 0x26723aac2d91b09 0x2df458b475784e6 0x101c2e4873a8ef7) (w 0x1e165c485f11926 0x125a3c3c0990851 0x48427244978792 0x2016011862e8ff3)) (q (w 0x134a3a8cdab0ea1 0x216c43384610792 0x3bb430b481390ba 0xe641fe8afa905f) (w 0x640fe8a0c8733 0x24740bf83090096 0x2a9c4b6891b0ca2 0x12c425986d4907b))) (q (q (w 0x210e22987e4907f 0x21260118da110c9 0x21360fb83c110d6 0x219a429c1b303a9) (w 0xc45f7484d909a 0x18fa445c93b07ee 0x222c5f7831b109a 0x2f3437980a9157a)) (q (w 0x12d4299484d90b2 0x15f439e871910be 0x10b43d5886b0a6e 0x222c43388650046) (w 0x10ac1e086f310b2 0x269c1cb473d8152 0x21ac42f84b50a66 0x217421687ab0046)))))) (q (q (q (q (q (w 0x7dc39e84a5144e 0x4340198cdb1b92 0x2a437989ed01e2 0x1154524473d8006) (w 0x168c2bf859d120a 0x12d4296886d0c4e 0x5c40c5885f0f56 0x21740b38173031a)) (q (w 0x372439e80050006 0x24ec42a826904da 0xc8c35841718152 0x5c40a587cb0046) (w 0x24ec0fb826d10aa 0x1cf40908dc904d2 0x25ac4db41718152 0xf04090885f09de))) (q (q (w 0x10ac011885d085a 0x1cf40a487cb144e 0x2a40b88035178e 0x1eac25a892282e7) (w 0x5cc0b3818b10be 0x2f1c513842d0046 0x140018171006a 0x24a20b3c0a90e7a)) (q (w 0x29320b8c63309fe 0x294c5a38d250762 0x5ce00184a503a6 0x74e436817110bd) (w 0x10b40a587cb02e6 0x10ac5e38bc909b2 0x1cf400184a5006a 0x74a0b9c1670152)))) (q (q (q (w 0x218c21683b11912 0x5243e58c9d10b2 0x372418780a904d2 0xc0af8bcb006a) (w 0x74e39e817302ce 0x1c1c52381ef0af9 0xffc1e08c4f09a2 0xc3c0e98e07084e)) (q (w 0x21946e4826903ee 0x21745e587cb006a 0x219c0b9815f0292 0xc39e812102ce) (w 0x2a45db41678152 0x3a641078f2282e7 0x59c42680a902e6 0x89442984a483a7))) (q (q (w 0x2a40e9842b00c6 0x2a45db8167109a 0x59c0b941d382ce 0x7be01189b682e7) (w 0x13bc4b4820f8e26 0x1184435452d90ba 0x2174277852d099e 0x51c3e581590242)) (q (w 0x74c0b9821b1016 0x51e216885f02ce 0x29bc267c0231245 0x10b40a386f310be) (w 0x74c0b9821b1016 0x4c4370414782ce 0x21b41d789568a5b 0x8c22084bd10d2))))) (q (q (q (q (w 0x14b43e5818d0f12 0x1bd44cb89bb0e26 0x3c453784ab099e 0x21741c1880b10aa) (w 0x21b418e8a34897b 0x1f2c2778eaf1da6 0x1bca296c85f10ba 0x217c2968145097a)) (q (w 0x202c0fb884d10aa 0x2ecc21481670436 0x109c2bf83d90782 0x74c0b980a9028e) (w 0x4c4191876c828f 0x8c140899c82cf 0x74e191844e82e7 0x12f61c58ed11235))) (q (q (w 0x2792296c0231c3d 0x14b4299852f086a 0x10d46bf46b18046 0x62c0c787cb0f12) (w 0x216c35884b50f56 0x1ac642f8023028e 0xfdc00f8a3f10cd 0x2f406d84ad0212)) (q (w 0x28c4b089910e4a 0x32bc20b89af0dc6 0x2c6455e84570782 0x5e4125815f0e6a) (w 0x51c42d838b0f56 0x2b0c29b8b7e8dc3 0x246c14087250dce 0x1b8442a84810eea)))) (q (q (q (w 0x37b433d865f0e5a 0x1c4c4db84e709fa 0x1e2421a89210d7e 0xe2c0c5818f0f96) (w 0x12c425988650f56 0x216c42b8861096a 0x217442f8023028e 0x10d449184818d62)) (q (w 0x51c42d885f0046 0x222c77b84868cbf 0x1b860af89af157a 0x350c6c7815d0449) (w 0x9b4216818914a6 0x3c443684e710d2 0x1dbc5aa82bd1246 0x215443284bd1552))) (q (q (w 0x25c0c687cb0dc2 0x2174240865f0f12 0x51c42d88590d62 0x51e435885f0046) (w 0x26d2240c325105d 0xeb450f465f8b3a 0x23aa1d6c4270852 0x8c55346b18a6e)) (q (w 0x23d427a87da8dc3 0x14ae295857c8dc7 0x1b642558df50fe5 0x1c1e767886a8deb) (w 0x1cf6460813b10fd 0x2da2417c4e70901 0x2b2a0b6c16d043a 0x1c945238e1d0e02))))))))) (q (q (q (q (q (q (q (q (w 0xb442287750eee 0x234c465853710be 0xf040d983410046 0x91412088cd11a2) (w 0x292c5c2484d8476 0xb415088450402 0x21d4465853710be 0xc74120823b109a)) (q (w 0x23441e088cd0366 0x157c2e88dd2909b 0x1c944228e1d0a56 0x214e29b857d0e72) (w 0x14ac18286090bbd 0x214c12488750542 0x27cc39f865311a6 0x92629b857d0e72))) (q (q (w 0x179432c89ef0bbd 0x217c12489530c4e 0x8f42be873913e6 0x21341e081f7047e) (w 0x233446888cb0a6e 0x1826011852a8493 0x2e2c42288750402 0x14dc0d981b9005a)) (q (w 0x23441e082491196 0xe32124c84d119a 0x15dc1008c37050a 0x2a9c53188cd0a56) (w 0x213c5088a2e8e73 0xa140118739154e 0x233446585370782 0x6e45c588750542)))) (q (q (q (w 0x92442f884d0472 0x1cdc49e473991a2 0x1ce442282010afa 0x2e2c46588750a6e) (w 0x924136823910be 0x6e41e088d1109a 0x6e45c54249919a 0x19343928d1a8e6f)) (q (w 0x72c346868f1422 0x217c46582a1127a 0x233439b88750402 0x234411c824104da) (w 0x1a3e29b88ca8d1b 0x2334422868d11a2 0x90411c87368d1b 0x234c61b882e8e6f))) (q (q (w 0x179422b862309ba 0x38342ef85e3116e 0x1a3c508885f0542 0x234439b8875154e) (w 0x90c34682850046 0x90e12488cd0482 0x1a3610082a117e5 0x1a3e2ef8a110dc1)) (q (w 0x7dc5f947378bca 0x234c346838d005a 0x1a3642f82a10c46 0x21144c38a630dc1) (w 0x1a342c4823f005a 0x232c15085370e6e 0x233412181b310be 0x157c0e08ec08d1b))))) (q (q (q (q (w 0x1ce601187528e6f 0x217c01682a1108a 0x6cc346831d0476 0x229a346c243119a) (w 0x148c348892f1762 0x7dc10688450396 0x2fe4037899e8e7f 0x229c1c184230856)) (q (w 0x21140e58523125e 0x232c011873f005a 0x1a3443a81b310be 0x90e46682490486) (w 0x2342124c04d0c79 0xa8455b42438486 0x1cfe4b78e468d1b 0x2cda3a9cb0d00d9))) (q (q (w 0xdca417cd091316 0x3bbc59b43738b3e 0x213e196886a909b 0x2532429c191190d) (w 0xc7c154488b9dd6 0x9c400f8d651556 0x247c12d817f04de 0x248435f8201129e)) (q (w 0x18bc32986730d2a 0x362c0bf42a98046 0x40417582ed0642 0x247c023899d0ce6) (w 0x190a449c0230c5e 0x5ec1968307063e 0x1b246b28dc49157 0x194c2b288ab123a)))) (q (q (q (w 0x2142b2c0230c5e 0x224c19082ed00fe 0x248435f835506ae 0x2ebc51e48ab8046) (w 0x11262248955134a 0x31c202fc3dd00bd 0x22ee005816114fe 0x33da473c0f51545)) (q (w 0x269c254490f8a16 0x363c0f889569267 0x354067811e83e3 0xfc5b282f908e2) (w 0x24ea01fc37906ee 0x79e10c826703ce 0xbe61a18149062d 0x23da49ac4af0c09))) (q (q (w 0x2cc08f49378512 0x17602e8e76929f 0x10724a9c34315ad 0x168c39d49618112) (w 0x1cee17b8c930be2 0x25960828ed51569 0x208a3a6c9030e99 0x27cc2ef4967850a)) (q (w 0x18c6219863092d7 0x22b24b7c6db0c5d 0x229445988af1b2a 0x25ce4eb88ca92e3) (w 0x12a24bac4b50ef9 0x1dd44c8876f1a02 0x25fe13a8a0892ef 0x32aa205c38b0815)))))) (q (q (q (q (q (w 0x8f411144018802 0x7a42e240bb8176 0x8f661688be83d3 0x30b43ed49839186) (w 0x264e71f88ce9317 0x2b524d1ced1059d 0x11844c149a786fa 0x35bc45249838bc2)) (q (w 0x8c47f899c936b 0x275e6f58354937f 0x1fea4edc9a10fe9 0x336446749dd8112) (w 0x276c49449e59b9a 0x27be48e87f493d7 0x20043fd89d50d1d 0x27564f380468d1f))) (q (q (w 0x1c0e23084ed0e05 0x27e601182750b89 0x12aa502c3a7127d 0x2f22506c4b501f2) (w 0x172c1494a1f806a 0xd941b3842a8527 0x10ac1fd8428945f 0x1cfe39f8a8e9463)) (q (w 0x176675685d91599 0x25b44dd89a9060e 0x13b44a6813b0cd6 0x28ee2838ba4946b) (w 0x318a51fc30f1a05 0x310c2d78a458372 0x29361a08c489497 0xa3e1bc85ef051d)))) (q (q (q (w 0x193a530c56b0ba9 0x3440c44a67812a 0x2a0e2a68b7894ef 0x2d82547c2751c41) (w 0x18d459b4a958c66 0x2aee31c8d34955b 0x19c2562c00f199d 0xdfc14746718c6e)) (q (w 0xdfe2038e82851f 0xfe2203c6391699 0x2c77b43f98c6e 0x1d36663874c9597) (w 0x1daa4d6c9ad1911 0x6fc66f476b9532 0x2a660ce8af4837f 0xfa417c635105d))) (q (q (w 0x6f439d403f836e 0x16b652585ac8e77 0x1b2a525c6331551 0xd8470a46cb86c2) (w 0x5b6005816c9553 0x147a4ebc02313ad 0x18cc771451f869a 0x2b7e011835495af)) (q (w 0x2b9e0c089090d7e 0x1202147c375051d 0x3c02f43758c6a 0xfe1b8803e80bf) (w 0x1682240c63716a9 0xbdc3c245a18432 0x6be0d7817e8c6f 0x1e160a180491569))))) (q (q (q (q (w 0x3192574c0890719 0xffc1f44af1821a 0x2be62a1855895eb 0x20ee482883b084d) (w 0x106a57dc1210611 0x38da28ec51d1a7e 0x1ec3cd4b019a32 0x38ac0b88e449617)) (q (w 0x114c21b4b119246 0x2c564918874886f 0x2c5e4918cbb0edd 0x27120cac11f0329) (w 0x260e1a28a111306 0x12d471584ed0f65 0xb3a4e2c533136e 0x386c2e74b1b8ca2))) (q (q (w 0x30c42cf80d90ba6 0x1ed4473887481b3 0x239e3fa88b710be 0x24a2594cbed1189) (w 0x3647524b31886a 0x1ffc1408780966f 0x27ae4f587f4967f 0x22d25a6cd3b0fe9)) (q (w 0x2244584b5589da 0xce44414b618ffe 0x22924e3c9c70f9a 0xa244b34b5596aa) (w 0x2d8e1c584a692cf 0x2d9e2708c1d09c9 0x39621e9c3ed07a5 0x8c3464b6987be)))) (q (q (q (w 0x55c01a8ca08d1b 0x38a44584b759276 0x219408287fa96f3 0x7040e58a0296fb) (w 0x123448188409727 0x219407c87b8891b 0x21fa420cb630952 0xa245304b998866)) (q (w 0xfbc1af8b7e94c3 0x2df25cdc41706bf 0x12a42538c3918ee 0x35425d4c4a719e2) (w 0x14ce29785330862 0x10cc6a8851b0505 0x8d432142838862 0xd4c0f08617154a))) (q (q (w 0x8ac54c435586aa 0x146e1838305009e 0x5ba0b5c3a502d5 0x196c32480e10466) (w 0x2672070c36f0daa 0x9dc5b7416f967e 0xc5e4423380f6 0xdbe1e4841884ef)) (q (w 0x1e2230bc3230fa1 0x414328885b15a2 0x74a32dc91d1236 0x28e46014a9984e6) (w 0x28e6508896d14ba 0x2172568c2ef0f65 0x8c0b74bb19bfa 0x2f3613a85c282df))))))) (q (q (q (q (q (q (w 0x26dc48b84b31bd9 0x32f42778dd497a3 0x161a5ecc76f1246 0x2f7e10c836b06ce) (w 0x7e432141df83be 0x7e617582ed1556 0x2f960ff80810d21 0x15da14fc0ff053d)) (q (w 0x15621f6c3ed07ea 0xdca5f4c1e503ba 0x2554201437386fa 0x2d5c06c44038702) (w 0x18ce319877281b3 0x2fb643e853710f5 0x19ba5facc7910cd 0x24c421a80791a0a))) (q (q (w 0x2edc01a82768cdf 0x24f213bc0a904d6 0x3bcc1c04bfb8402 0x1ccc2b345f58bea) (w 0x301e373841c9807 0xa42608c02308a5 0x82a60ecd8f03e2 0x1bc4b24c258d12)) (q (w 0x16745998ea492cb 0x309e21889289667 0xef2616c26d1391 0x157c48341f383e6) (w 0x118409d84d2877b 0x9cc03b8bf0920f 0x23344b98be69863 0x29e43df4be7919e)))) (q (q (q (w 0x2ee405d4c4d9002 0x23bc19c87d88177 0x22e467488e0989f 0x2752628c5470a82) (w 0x260c55349d58046 0x1e5c6ca87989307 0x1fcc6ca87fc98b3 0x248c69e4c618ff6)) (q (w 0x31643c84c639236 0x3196618862e98b3 0x21d44678d8111a5 0x29e66b28a7898eb) (w 0x22f250dc02b1435 0x1d5a63bc7fb1be2 0x12d4715877d064a 0x28474e4c799c86))) (q (q (w 0x16ec1ba4c7d8006 0x2592644cb2f1252 0xaec77a49658706 0x160a645c6130b86) (w 0x215c41e4c8d9af2 0x67406082db10c2 0x1acc48e827d056a 0xc945978af30eda)) (q (w 0xa043cc46358c6a 0x328671688ca991f 0x20a20f9c1f30c09 0x32ae0ce81a119ca) (w 0x2dda4b7ca6512dd 0x2dde10c8c8d19fa 0x23440118c870edd 0x17e02f8e2e991b))))) (q (q (q (q (w 0x32be1ee8d5f1bb5 0x23b265dc34119cd 0x18bc355886b1e06 0x333e3df802310a2) (w 0x248c27484310da9 0x1c6476d84b70ede 0xbcc0234cd99236 0x8c50a42f384e2)) (q (w 0x339e0c88cce99bf 0x190c0d781230c79 0xcd443581af85da 0x194466781910fbe) (w 0x266c6ef82bb1236 0x18bc5f8808300fa 0x23844188275113e 0x134a4cdc8510046))) (q (q (w 0x1c2409a891d0186 0x2e2c4e64ce99236 0xe0459e80e901d6 0x1c6c01c8a670176) (w 0x230c6b18bb307ae 0x228447180bd19d2 0x113421383c10852 0xba4667899b11ee)) (q (w 0x8c4ce831d008e 0x37b46bb4039895e 0x234466788e1113e 0x248c01c86470966) (w 0x246c38c88d1136e 0x227c5f8808300fa 0x8c47088310c5e 0x18cc47d40e990a2)))) (q (q (q (w 0xdb41fa85eb00d2 0x12bc1d285290886 0x3ae20688f711a2 0x3ac011876710d5) (w 0x19f431e875d0dd2 0x10a41c180b102f2 0xaec4cd88f7089a 0x20c03e8047133a)) (q (w 0x20c4317889f17e2 0x3a4428802311c2 0xe407e84aa81d3 0x8c48d86fb01d2) (w 0x23dc22684290706 0x1fb444040399336 0x1f429282a90fbe 0x1bbc37888f30002))) (q (q (w 0x20c446184691766 0x115c42888e1113e 0x93c69b88f281d3 0x23ec0bf8d8f0ba6) (w 0x11e407484ed098e 0x12ac25380fd0206 0x1bec32888510ece 0x109c1e08777148e)) (q (w 0x139c13684290706 0x246c38c88d10a5e 0x39fc66740e98046 0x23dc22680e881d7) (w 0x88201cc0391336 0x1a455988ed0abe 0x109c4288bb311e6 0x12bc22684290706)))))) (q (q (q (q (q (w 0x3ac76b84d081d3 0xf0401c80e91186 0x1c240bc8ccf084e 0x8c3ba87251236) (w 0xe64cd88f7089a 0x19446678bdd1aed 0x8c01c806f1236 0xcc44278aaa81d3)) (q (w 0x2144470889f1062 0x33c4ad872681d7 0x359c174894f019a 0x494770888101d6) (w 0x3a446181910fbe 0x25438d8ccf11a2 0x214444f8bf1011e 0x3c447088310c5e))) (q (q (w 0x1bc0bf8121123e 0x8c48d86510072 0x25f43768c14811f 0x13bc54a88c311f6) (w 0x14bc42888a111c6 0x35dc01188d1095e 0x5fc1368121011e 0x20c401c806f17e2)) (q (w 0x333c42888e1113e 0x1944317899b11ee 0xe6011891b0e32 0x195c06f833100cd) (w 0x18f436a8ded15de 0x842178cf50c8a 0x2244b08419073e 0x19e09280bf04de)))) (q (q (q (w 0xce430a847f01c1 0x15d42ae408f954a 0x72c435409584b6 0x3aec47988ed012a) (w 0x103c04788fb134a 0x1dbc4948c27085e 0x19c1e084e109ce 0x339c3ef81291186)) (q (w 0x9b41388121017e 0x2242938bf102fe 0x26a435f80391166 0x194437387251302) (w 0x2a9c490862f0cce 0x20c448d87750eee 0x228447188e1113e 0x234408b802310a2))) (q (q (w 0x266c47b80b1199e 0x139c4dc84188073 0x19e27284df0782 0x238444f883118c9) (w 0x214401c879d0046 0x307412086268073 0x2a4a047c59d1b1e 0x79449540958782)) (q (w 0x27840f48bcd0752 0x62c3ef40b18eee 0x8c49484ef01bf 0xe44008ccf11a2) (w 0x63c66740e1885a 0x25ba074c0391002 0x2a64440844f1a1a 0x3a43ce82730046))))) (q (q (q (q (w 0x1f7c42880e11186 0x333c01c88010316 0x107c773818881d7 0x139c0af84e11ca6) (w 0x8c2278929139a 0x1e74139842d11a2 0x214407088c301d2 0x333c01c88010316)) (q (w 0xce406f40e181d6 0x37e01c8801199e 0x214407487570f39 0x37e06f80eb8046) (w 0x5c4579866702d5 0x88627f891b1496 0x23c4ab85691349 0xf7411988b2811f))) (q (q (w 0xa3c59188ed10d6 0x23c47b8441063a 0x238c45080e111f6 0x214446880df01d6) (w 0x24a427380e90f3a 0x23ec04788f70882 0x37c47188a101c2 0x3a43ce802311a2)) (q (w 0x37c32588fa811f 0xaa627380eb063a 0x19c44a3847d0161 0x2854139844107f2) (w 0x3472058c9210e26 0x2dea1b6c1e50752 0x189c2d3800d051e 0x24a449184e7095e)))) (q (q (q (w 0x2c447b831d01c2 0x23cc0758a150576 0x2344074879d011e 0x227c47088510046) (w 0x3606f88fb1062 0x26bc0af8a41062d 0x11d40c58ee7139a 0x18bc34a800d1c6a)) (q (w 0x2144074879d04e6 0x200466788d10046 0x3ac18e80e10072 0x95c7738c22801b) (w 0x333c18b81f700b6 0xc7407080391002 0x8c317869501d6 0x13bc249405b90a2))) (q (q (w 0x52438d87df1572 0x16c090876302ae 0x38401c880111a2 0x3448d87091186) (w 0x62c4e6405b8046 0xe44008ccf00b6 0x29941b7403981d6 0x230c46888b31c6a)) (q (w 0x214448d86e701d2 0xe2006c023001a 0x2144074879d04e6 0x2bb2006c8f3001a) (w 0x2f3201cc9570bee 0x2484494874b0552 0x3401c88f70882 0x3ac18e80e90f3a)))))))) (q (q (q (q (q (w 0x234407080df11f6 0x329a006c8510046 0x24a449084e70e96 0xe614084410046) (w 0x16e3ce88d1063a 0x16a047c18f11ee 0x21aa02dc9cd031a 0x34133826d0c36)) (q (w 0x23dc31c808f0f7e 0x16c10c8bab030a 0x16e47b831d001a 0x230c285828f1645) (w 0x8c3178673163a 0x320444089cd10d6 0x16c400831d001a 0x2d3c313408f9442))) (q (q (w 0x142c1ee8b930163 0x2c7417f88c305ce 0x1bc5d58881139a 0x4143b087070242) (w 0x19cc355808f10d6 0xc7400680230c5e 0x16e476805b1002 0x2672047ceb9032d)) (q (w 0x8c48e40df8c1e 0x3a62c48d9081c3 0x1c6a075c43302e1 0xb5a0a7c14f02a6) (w 0xcfc526415385ee 0x2a40bf8800830b 0x1db2154c00d00de 0x7b216bc023064a)))) (q (q (q (w 0x39c0a942f79d76 0x21ac17787bf0be2 0x3414482851892 0x9b44e68047052a) (w 0x174a073c31d05f6 0x22840a9cb43135a 0x1894562805488d3 0x20ec133850d044a)) (q (w 0x3445088e30552 0x138202ac5a90b3a 0x125c461850b029e 0x23cc2c480551166) (w 0x16742d48cbf1a4a 0xf0448d8651001a 0x16242ce88f30af6 0x39c17d89cd08d2))) (q (q (w 0x23ec55b876d063a 0x8c3bb8a4705ae 0x1e740c68c4c80ab 0x248438988d1128e) (w 0x2734643891b0ca2 0x21aa073c11711ee 0x1efc0c588010ec2 0x246c4e6865101ce)) (q (w 0x8c02a82fb0eda 0x39e011876c80ab 0xefa0a7c023156d 0x106a112c46301fa) (w 0xaa62408433093a 0x2f2216bc4971165 0x32721dfc42b00c6 0x106e4e0863f00c6))))) (q (q (q (q (w 0x24a427788530fbd 0x321a231c0231246 0x222c234c8010316 0x8c006826700de) (w 0x4ec0fb805488eb 0x13bc3ef892308ea 0xe202ac0231252 0x23ec02a88810686)) (q (w 0x24a427787df09da 0x11a4231879d0046 0x248c49484ef0fbe 0x6cc01640398046) (w 0x118e2d78c4300ab 0x2434234c06f0e0d 0x137a23ac00d04ce 0x3c8c6248a3f007e))) (q (q (w 0x118c31384750476 0x2e9436b8ad50be2 0x3445088e3190e 0x139c491891b0ca2) (w 0x230c2da80231252 0xde44d344638072 0x22cc48083c11646 0x228447188ed08c6)) (q (w 0x24a427387770dca 0xe446185b50046 0xba45de8c8a88c7 0x1c1c0828db705ca) (w 0x321c435818b1002 0x1dd432688e11062 0x194449087690e96 0x8c49184af1236)))) (q (q (q (w 0x162c23ac1710fbe 0x248c1d48d510abe 0x1d3c0f1889f1252 0x23ec490874b1412) (w 0x238401188f308c6 0x1d2c06f85c288c7 0x11d206fc8fb1242 0x157c06f81e30b72)) (q (w 0x8c494889f1aa2 0x21aa06fc8fb11c2 0x23b223acaf305d6 0x11d432481db0ab2) (w 0x16fc2e2860f046a 0x3544390853b01be 0x238444f88311a92 0x24843a587750e4a))) (w 0x118c2b880231252 0x8c49184b311f6 0x1bf 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1425522),(8,1026919682631073939),(10,657604719695413264),(17,129),(22,96768768688296),(23,986395533261389980),(28,6493767386432199680080),(31,116011966996633),(32,1139543211641249949),(34,8634058130525808877772),(35,8590393392),(42,96768768712874),(43,1558308699163549722),(45,1139542662891585597),(46,119860794843279),(47,71032804635591001771557038),(51,542281211494700017224017109006),(52,1139543211373093022),(53,14315231909132372639788),(54,139104395919438),(58,12322888955985366491143),(69,1582191371073917348503010435743750),(71,8892118864732729049230),(74,12766061198457352970266),(86,62266173752289652630487174),(88,9335043406478376927403),(93,579418808948415062281202778248),(101,134700644655253),(104,103366643605651),(107,103366643761299),(108,72846451628441024945823924),(111,9297951709363778101328),(112,2080587798),(114,65288783476244755810246792),(115,32989308600346),(116,1085481871150817389),(117,563012082338488349),(118,117570471080877648846643206),(119,9298140877039728304144),(121,15839289450),(135,10604445847),(137,9335137998015013953709),(161,1825580289944514897476308764278790),(163,11745353782),(167,32438948806682),(168,846779546028187787),(169,9335137998562622144688),(178,1288055334031802385),(179,576510784042254365),(181,3166841946426044148030950735741819418986127386),(182,1058448727440834699),(183,1080950781651681310),(184,68725986951197),(185,7583793169),(190,157232243359766),(191,157232243359758),(192,157232243326990),(193,1288046537603203086),(194,1139514622124294258),(202,65288783372660314979041416),(204,80273610948643),(209,873790146729820294),(210,873792345753075846),(211,873796743799586950),(212,124804368777350),(213,111234457636801836506128429),(214,14905419600110310195234),(215,26125456894393832926306953222071927337215678562310),(216,873797843311214726),(223,8412526041763293757582),(232,10847144907794660253702),(233,3959816221),(234,11275657350),(235,11678310534),(239,11806974655902627397688),(243,1058448728514699406),(244,576522881690370096),(245,128104850071694),(246,76473450479740094089068732),(247,193520556802128),(248,1139543212648169641),(249,9002983986654507769990),(252,7870322672225898957079418149060642),(259,10994520702001000833034),(260,10994736874783114616842),(261,10994736881380184383498),(263,226505905635408),(264,1139539913509036205),(271,123616354638624696366809105),(272,21270183481376437168706076755827597338),(273,1053937981860438154),(274,856757880895007682185375465491),(275,1053944579064422538),(281,34155954793723862943391761),(286,916146359274931756155043266610),(289,15704891488),(291,1819518574713471015),(292,117570803266390011985125382),(298,491576),(304,788223404620783751),(306,1139543210836172973),(315,8634058125026035843231),(321,2501317100221648244450250240992272874663955255367569834000),(327,139102919499964),(329,8744698040578771058832),(331,174245343079359018887799839951105105870879),(335,1396148323769171987),(339,11289668611578937106450),(340,12322934001327489081358),(341,282270278373146871828672757766),(343,12483723443),(344,12081062034),(350,53330273763357),(354,139102986346675),(356,16443138194),(357,1612345848116297801),(358,235850747658262),(359,428),(360,14026547292),(361,1139543212648267957),(362,1139514620849135674),(363,62264402590106010472112170),(377,70371898630169),(379,76473450479740094088970416),(380,1139513521471742109),(392,576504186167091226),(404,15839617194),(405,960671695881713977011655163933),(406,117570471175457090184601610),(413,2515266397298923014271456770277404),(418,576524531696025650),(420,458800),(423,1450040),(424,1441220604195176496),(426,7870515857365493512158595632300066),(428,38689205310399632647012426),(431,454634856505789181738788928763192979030086),(438,277330306792439746886575341625),(439,12322906976431257542670),(441,8892389114798654726338),(442,68726725247035),(445,107212048482320),(447,15906595021),(450,576514083919568918),(454,1425454),(457,2068998919981883390543564107759622),(459,1540294300586934294),(460,70730314890235468211355842),(461,2080555022),(469,68916852324294334302339214),(470,8412710712440176369806),(471,15637995654),(472,130307833077937),(473,626466576730713201534865498259),(475,8892123369431062618246),(476,7158129427602614665262),(477,199018785882147),(478,1612416773058781282),(479,8634058125027579355278),(481,57491443542417847953778846112267059206),(485,2028466290842674116885172300431366),(488,12175256455500821782538),(489,262473514573408822846990909450),(490,3813882065300745560858799518720107295631753247),(496,129206508961931),(498,995415378242396298),(499,1053955576194228362),(500,1053962173263995018),(502,1630361895557537869),(507,1058448728716075162),(508,1855545175393804336),(512,111611974221965),(513,72846193301955953479401648),(514,1441254145809711160),(515,1441220607818981405),(517,12618090917005437296662),(523,1504246261309063238),(524,1504246261309063182),(525,70730204160226479834251398),(526,1504245711217672206),(528,114363102478536),(539,4722875446257688649742),(547,8412670175645416308881),(548,626470506330030856275813327042),(551,491568),(553,2744448),(556,247615513981974117185715519494),(561,8633868922710234243152),(564,157240767144050),(566,14631469267),(567,121510666330258),(568,14228807826),(569,14631461010),(576,62128917250127),(579,8634062628074497917066),(582,72846340947973834647601346),(583,1085497266461343889),(586,203417369329699),(587,4722852930459380867114),(591,13355960682153647882282),(592,3187019),(594,8633913992245169733770),(596,188022394601494),(597,188022394503190),(598,188021991850006),(603,123314123386405014953541657),(604,6510313552),(606,576517383058481174),(614,1558296054712647754),(615,6510280784),(616,1558296054712582170),(617,1558295504352788506),(619,111611974123661),(648,1139543208419901470),(650,563013731606028348),(651,1540284404378034201),(652,1585329197751697487),(653,52174349017582079009859655311515041832),(654,12323479003402921959438),(655,34712057819312087065533747433496526225899220492322),(656,12765628834200420605963),(657,38689869460746877066993711),(659,576504186167091222),(661,576519582752784426),(662,353),(663,1585337444088905816),(664,12987070839973862924305),(665,8276094666767776804783863443873858),(668,503638508409663170661393010583121042931746),(669,194621209395299),(670,8634058098081557733406),(690,136123914096138964260731154650329780404230),(691,1621357445551554600),(695,131957033337000),(697,63145347830456800377835441619514777626),(706,963137299869344482792659181591),(715,13429734148749316948012),(716,307042076882487431396084695084),(717,13429788193594314162220),(720,76170997623352613364146330),(722,1139539913509134509),(725,1085484071449370769),(726,1080994218401956027),(727,1080994218401956012),(728,1135037413930401964),(729,9298240006267967209642),(748,517286689366230118061172669833153459150879),(758,1675407238955171892),(762,71032804604064704868483266),(769,8855274888140710928435),(772,58830449360938),(774,1085496717980852429),(776,517250467903342506548398626695164291776578),(779,927827290380279867),(780,12987070839973862924367),(789,1026922431410167961),(790,9298145413631751454874),(791,3539072),(792,4612194984015663063088),(793,563013732344275036),(794,4612167936025190154257),(795,626470506071623299262483669145),(797,14161445043),(798,14351864145614343323654),(799,113813010628742),(800,14647012050793696149510),(801,14315123789751604543522),(802,14942159955973048975366),(803,15089733908562725388294),(804,15089887040847405711394),(806,3449143),(807,1085481323139809415),(808,3514655),(809,3547451),(810,316950432973831408656149200956),(812,128657693171867),(813,927820696665710618),(814,3186967),(815,9335137998013403193519),(816,3186971),(817,12322861933837510909966),(820,1292603468309823568),(823,3800466171780812423185),(824,1585329197751697425),(825,3547423),(826,14499591230488700059682),(827,12212194965348715659298),(828,14794739135668052885538),(829,14499591248083033849922),(830,122406174417886809864421391),(831,990912325216264334),(832,10884029392041627942946),(834,3186987),(837,4722636725238720970790),(838,517946396431958042),(839,1053929182008328222),(840,4722830383870988599310),(841,24181431311148993462222862),(842,3547439),(844,2271877479334687806636249575604240),(845,3186995),(848,7583760431),(849,413),(850,38689205310393031751581713),(851,851276548451680424),(853,3547447),(854,14462504088657352523800),(856,1080927140004585571),(857,576493741612089370),(858,16443400338),(859,128104917229738),(860,87421510336535),(861,6789090952341407989849),(862,80273610948709),(865,4722636725238720937998),(867,3547457),(868,576491542320398358),(869,2028471242300489109506482273075206),(870,14647165200672710262850),(871,3285353),(872,14942313105852063088706),(873,711649014735487006),(874,15052993570294320398402),(875,9335151511563212128460),(876,1540294300586934342),(877,1950085030084952078),(878,247605539200129040543652315146),(879,3383631),(880,416),(881,9298212941231439978587),(882,3481935),(883,3514703),(889,932341340804694166),(890,12618554818005236908102),(891,38689869415704834284912662),(892,86321864515607),(893,3514711),(896,13356005721448725102666),(897,37783175050993310500118550),(898,1139542662825083061),(899,157240766906382),(900,3514715),(901,12765628834750780792858),(902,2515266406971510306941989988876316),(904,80273610948710),(906,8412701696994047139994),(907,13577366650333239713809),(908,3514721),(909,80273610948722),(910,1548336),(911,1080944184179867760),(913,1139540460647653546),(914,3449191),(915,8633918497494601515146),(916,9335137998015013806255),(919,702641815480746012),(922,990912328639144095),(923,72846414545774203305271335),(924,481918149437308975),(925,76473229105281717518114969),(926,8855419042361449373723),(927,4611951758295274070038),(932,1053922586415644778),(934,1085489020795371696),(936,623994626214584608231733461167),(937,76473450479740093753475150),(938,7302553856236453104770742550421544),(944,157233854013466),(946,68725987041368),(947,576509135513116703),(949,129207784661197),(951,70375254491224),(952,175929444204591),(953,576529479565672540),(954,3440768),(955,3473536),(956,4722884453457749278799),(957,581900735316453022437379367069),(959,8043483056850581823504),(962,389297982911288834015222608748924696150022),(963,936862535235395729),(979,684627416971264024),(980,9335137988668561154249),(995,38688983904428153849298975),(996,139102986404021),(1010,12322906983029065515087),(1011,8892357580805304238225),(1014,990912328639144093),(1020,120410617757723),(1026,432),(1027,13651153627726985224245),(1029,80273610948662),(1031,837749804301860922),(1033,104580717454789895864631322),(1035,927821796849270862),(1037,981864992377716826),(1039,986391134678106271),(1041,1026919683100868776),(1043,1441222253462618141),(1045,4722848418613416312911),(1047,4612203964823887077398),(1049,8633923006042299809964),(1051,1135006073687965820),(1054,1427393350175690777636576004053539818154704914),(1055,15052993577442018426946),(1056,1540314641350672463),(1057,4722848424660730249295),(1059,9335137989768072790221),(1060,517972785986191402),(1061,139102919286941),(1062,70377133269048),(1091,539769060099315557196938428422),(1093,576510784042164238),(1097,247607957310063221429000986638),(1101,594245071879327059109264850984),(1109,247611886577249404253492232223),(1117,8634062628076712738963),(1131,98967590600806),(1139,8043618172539675607136),(1150,13429788191944845393964),(1151,131953073455153),(1152,12322934004627232383050),(1153,1026942225639678146),(1154,113813011112078),(1155,12765664862996902928415),(1156,3383583),(1157,2629919),(1159,1139531115805499549),(1160,1058459725644046478),(1161,932357836364963985),(1162,837722313356206107),(1163,1585320401054597151),(1164,707150362641645626),(1165,3506304),(1166,70370824765462),(1167,70370824732686),(1168,3383424),(1169,70375254458448),(1170,3383611),(1171,8855148803293056737310),(1172,70375254491216),(1174,3481959),(1175,4722884455657577693222),(1176,1288072926217814033),(1177,194069708554262),(1178,134155989352537),(1179,797233352654340208),(1180,2150183023526277184971203076702218),(1181,1058448728514674830),(1182,11142297321521979711530),(1183,31738066224965565326655522),(1184,8855419025868775497821),(1185,13355924648406880313355),(1186,1080949679992578107),(1187,1585329197751664657),(1188,932341891634348191),(1189,1630433364417462346),(1190,1288079525166702606),(1192,6973711486325084610614),(1193,1139513522008613021),(1194,8892357580805304344770),(1196,7490080713748104462364),(1197,1058466323049865370),(1198,1139543212648317130),(1199,1139513522008596634),(1201,4169401060405050540079),(1202,896294946431492127),(1203,8892357563211104788655),(1204,3383643),(1205,1896079222515712050),(1206,3416379),(1208,13651644576718465384498),(1209,128650578780256),(1210,684626314707804176),(1211,8080367529002653122582),(1212,1134987379708313724),(1213,80273610948704),(1214,1139531116141191322),(1215,13577366650333239574575),(1216,3481903),(1217,8634058081591366672434),(1218,14698438810),(1219,13355929156955920621615),(1220,14765744323),(1221,916146356987535491015058538524),(1222,103366643884202),(1223,16980418780),(1224,3449175),(1225,131951596798041),(1226,6442917913),(1227,3383639),(1228,2066283061724846440470),(1230,8590426160),(1231,4722830383871055749134),(1232,9298140884736309698590),(1233,5906153494),(1234,9335079443522806939842),(1236,3416445),(1237,14315123807345938333762),(1238,9335115465721481019580),(1239,986391133402873998),(1240,14020088508102268911676),(1241,842260551895662682),(1242,103371201285271682999320598),(1245,3416411),(1246,114852675792881974466011165),(1247,131953073455164),(1248,13423403142),(1249,119854485782611),(1250,106394770266968807229366352),(1251,138550948626493),(1252,8389001245),(1253,102265051201597),(1254,102265051299901),(1255,15089945614031377539106),(1256,1135035759427665981),(1257,8633787858466026315806),(1258,131951059468335),(1259,11807051246232075632688),(1260,981870487116439579),(1261,1135026963468754974),(1262,711624821519540239),(1263,8855414550312466382990),(1265,138553096110173),(1266,131955220938833),(1267,131951059410991),(1268,131955691233424),(1269,9298140884738389966878),(1270,932336942758183047),(1271,711639116311379990),(1272,1441222253261217809),(1273,3449203),(1274,13208332681418425950255),(1275,132502963200105),(1276,1657386792259289135),(1277,1135028614817284268),(1278,119852807610407),(1279,4722636725238720970766),(1280,102816753819802),(1281,93469629595694),(1282,31738066265497961972989986),(1283,4722884429816101527578),(1285,7261726632732959085979889155498082),(1286,1540284403572727833),(1287,2170465435547780508135207559380998),(1288,3416435),(1289,11142315338119445266446),(1291,10201784459),(1292,716157013348958347),(1293,114363102060679),(1294,76472970792326687528386754),(1295,70730204160208885702017159),(1296,227),(1297,1414199006430904346),(1298,129207784136843),(1299,1058466322848465038),(1300,8892393606303452627088),(1301,129207784562827),(1302,1139543212648317098),(1303,13893132430),(1304,113813212414094),(1305,932356185352691847),(1306,309519770017737200168606097422),(1307,1058448728581857422),(1308,1032518465439183130982259023898),(1309,139102919450829),(1310,1139544862318485724),(1311,66195846811884692344004763),(1313,990912328639144083),(1314,139100771688618),(1315,3481963),(1316,936862535503962271),(1317,68725987016733),(1319,130303873360014),(1320,842269349196808334),(1321,1139531663749259406),(1322,96218677321870),(1323,262466865186225991416331452422),(1324,120410617782426),(1325,8412710712440109154446),(1326,11585073225236054728730),(1327,7157994304219489812526),(1328,132505111224489),(1329,3416427),(1332,932356186829086879),(1333,139104060383445),(1334,1103503417425625244),(1335,5866744739803985289270),(1336,1139539913039519898),(1337,1058466322915647686),(1338,648548036309671951),(1339,6936818032266620067982),(1340,963203791195364248658964062214),(1341,134702725243050),(1342,576511335945879578),(1343,1053958323832209555),(1344,563003285842837578),(1345,130304208887976),(1346,1053944571010342955),(1347,175930249510941),(1348,986391685037965471),(1349,123615100291544634567647238),(1350,4722803380417381056534),(1351,8855491099951259574315),(1352,1288072927828500497),(1353,12765709902292852490266),(1355,120410483581133),(1356,32438747373585),(1357,1139539913509298381),(1358,13577312604388663763017),(1359,114363101986891),(1360,13577312604388730871887),(1361,576510784042164246),(1362,1711543788650594357),(1363,3408000),(1364,284756435243629658348332335110),(1365,14315123789751940145186),(1366,175930249535544),(1367,932332544376094859),(1368,35365286459720864111280180),(1369,9298244509318241714379),(1370,157233854013454),(1372,114363102478471),(1373,175929444237359),(1374,102816082509963),(1375,9298244509318241714380),(1376,122407096840658888262115334),(1377,891425031278863905493223014470),(1379,1396146674501828639),(1380,623994626214566603730171035842),(1381,8634062628076712550547),(1382,14020088509750865256508),(1383,851278747542053002),(1384,981868287690743863),(1385,1441214006856900633),(1386,626470204061682465020520759490),(1387,263428181326936634102202956220396484785079512440356870),(1388,123623216890462264161845258),(1389,15089999657227509891106),(1390,53330005327897),(1391,21475328048),(1392,1441222253462593561),(1393,981886983818403975),(1394,12175256455500821782571),(1395,270242368001851406),(1396,95662813470735),(1397,12618090917005437370447),(1398,1139544862318485692),(1399,14905419600110645796898),(1400,788217356300263559),(1401,8590426168),(1402,1067481769178652810),(1403,1540294299177181203),(1404,1612345298226266150),(1405,1414215499172503594),(1406,9335137988667957174448),(1407,940873120095320660024565923891),(1408,8043618171432042995739),(1409,1139544860908806301),(1410,12322888965331215327246),(1411,9298240006267967471818),(1412,12322934001327489499150),(1413,8855085735304879267855),(1414,76473450479740094625972418),(1415,8043483057952845250653),(1416,9297861658262958252112),(1417,277331515939597768003812868140),(1418,837739905341325370),(1419,76169927396920721639481432),(1420,990912328102273183),(1421,287),(1422,1288079525166899231),(1423,986403780672577695),(1424,111225787599529900205940815),(1425,120960977633482),(1426,120410079993883),(1427,76473265980769211464089794),(1428,9298212975317508284491),(1429,1338782651207984607975840436797446),(1430,157240565096479),(1431,8389091376),(1432,576514084792033297),(1433,76473450479738995382894798),(1434,193520556769360),(1435,626470506330030860124707995828),(1436,9335079443521531822237),(1437,307042983687456028022492430370),(1439,1080950781651591198),(1440,132506990485703),(1442,102816485294234),(1443,98967590600758),(1444,1504253408134668358),(1445,8296332496021207130562548075782162),(1446,927828391099752463),(1447,130305953980587),(1448,1630397080533745738),(1449,1378133375638200343),(1450,9298140911124588765262),(1451,1085496717980950733),(1452,1585329197751664719),(1453,1630361895557636173),(1454,13318999609771288756258),(1455,76473192009122789901680778),(1456,8855364983772758269967),(1457,1540287703315791951),(1458,1026940025743884441),(1459,120410080493714),(1460,8412701699742826209419),(1461,102815746965650),(1462,117112015798416),(1463,31132791689943105130586126),(1464,175930249535536),(1465,139104597278893),(1466,4766859013517517274544288597885006),(1467,9298240006267967332527),(1468,131955220676679),(1469,8634067138824843673804),(1470,10604036119),(1471,454634856505781752285016908601761049657410),(1472,1139544862318362829),(1473,1666430276136091730),(1474,11585037196439035723823),(1475,891425031278863905493223071816),(1476,139102986395829),(1477,103366643843242),(1478,120960977633355),(1479,576524531696156754),(1480,1612416766616059942),(1481,765690008891220007),(1482,130306826453197),(1483,8412701700842472407194),(1484,8855274878243026100282),(1485,55497419007054343473973257905663180870),(1486,1139544862318100653),(1487,9298240006267967594703),(1488,119310971953354),(1489,13208332681419164295238),(1490,120960977592525),(1491,8670987639222433071242),(1492,1540344332862292050),(1493,1058449279075868826),(1494,112443752373284640605765714),(1495,1103511116020621519),(1496,981886976972283931),(1497,1058466322915647630),(1498,986375739837407374),(1499,96218677100678),(1500,1053939631262097546),(1501,262466865186225991416331493382),(1502,127557845844085),(1503,896312544523829383),(1504,120960977551507),(1505,8633913992795529773222),(1506,120411087610010),(1507,936862535235526815),(1508,8634058125027579117706),(1509,70730204160225930347012234),(1510,13577380161132188794927),(1511,8670987648019868237962),(1512,8276094666766854454060031758557213),(1513,28723388447),(1514,1049453076279804103),(1515,139102986313901),(1516,65894057930196373654478936),(1517,1139543210836074669),(1519,129205704024239),(1520,76472970792326687394119834),(1521,4243165518151660650518),(1522,38689426612764127604891659),(1523,109417084915129651072598090),(1524,1612345298024603689),(1525,1135011021960126620),(1526,1053944575104409658),(1527,873796744135131270),(1528,8782600301256811027701615930105870),(1529,68723436568618),(1530,128650578780214),(1531,113812541137055),(1532,941366128016760879),(1533,91277847448039477437923375),(1534,927825092632322126),(1535,1058470171944542378),(1536,2089335797133173826439968242941962),(1537,1837530227665338408),(1538,11031603344631304355874),(1539,1932087675817869326),(1540,576487143736950822),(1541,11437499272096421175334),(1542,29922832695026112912244742),(1543,576523980396781594),(1544,335),(1545,128653061865561),(1547,986404327542382734),(1548,1139531115805270173),(1549,113808983597131),(1551,6442836007),(1552,9298244509316563935374),(1554,14905446625006609326090),(1556,8634058074443668545626),(1557,14564253830),(1558,11879292957),(1559,132506990543049),(1560,1072094763337013064354354159633),(1561,927828394320977935),(1562,1504258905759932430),(1563,1135039063197065312),(1564,1540279456575709215),(1565,138548934869053),(1566,7600896314770914394139),(1567,8855274911783164182555),(1568,1085496717980688557),(1570,837768498281513018),(1571,163425616307353245215308726278),(1572,98967590600818),(1573,87421509361679),(1575,138548934918205),(1576,24832065637),(1577,810742502202261534),(1578,9298244509318241452204),(1579,842260551761551502),(1580,111834272372443586052374544),(1581,72844938756707060769087634),(1582,986399381686542483),(1583,102816753819818),(1584,111834272372451282633768990),(1585,981855093417181206),(1586,38689315873746291712581649),(1587,1080977166776803345),(1588,1135026963334570077),(1589,981886983817895994),(1590,1139543212648366256),(1591,12322906976431257542726),(1592,8634062630277010899082),(1593,4178656753193337445729113929236614),(1594,1135039059975733295),(1595,8043492053604811366447),(1596,623978000458902525935081955375),(1597,9335151511563211866284),(1598,113812004266123),(1599,71032730812578761746538634),(1600,1058470170803527855),(1601,8855491084563197567006),(1602,96768768532615),(1603,10201481305),(1604,4722929494951983808571),(1606,10201481308),(1607,1053921485226065969),(1608,8892141388778314014750),(1609,139104060137653),(1610,7302553856236453113800484075495496),(1611,6510313560),(1612,14563418204),(1613,96768768655499),(1614,8634058125027780444298),(1615,1135039612953428137),(1616,10201383001),(1617,58639839069350577686372486),(1618,1103511113872875695),(1620,1080977166776803382),(1621,1630431714076123171),(1622,927828388281180175),(1623,71032509456154577712791666),(1624,132506990534857),(1625,120410617364573),(1626,13208386729564038815782),(1627,71032804604059206437519502),(1628,15637995687),(1629,1139543211641364653),(1630,7600761199081552486428),(1632,13208337187767436369967),(1633,96768767614991),(1634,9298244509314483322985),(1635,16175112368),(1636,138552290541639),(1637,70730204160226477888061574),(1638,1053956123936522411),(1640,936862535235526801),(1641,76473450479738993033724076),(1642,247606446115881703097323814922),(1643,1085481323139948679),(1644,1010197761372883686390122430489),(1645,936862533691826311),(1646,594282251329500161835642519694),(1647,3758481425),(1648,12618554794364461842454),(1649,1540350925771309078),(1650,13355924648408021327914),(1652,576510785048797203),(1653,1062978719843836079),(1654,124806650757288),(1655,1026919682631073959),(1656,113260301443102),(1657,134154915610729),(1658,123615100178952994481725446),(1659,990912328102273181),(1660,1085463728873414798),(1661,279804675603064522010156875805),(1663,120410617364555),(1664,120406858768467),(1665,66195846802871445708161179),(1667,1058466322915647688),(1668,11437499272096421175318),(1669,1139513522210095258),(1671,1053941280395296874),(1672,846779546028318867),(1673,1026919682631098536),(1675,113254932537383),(1679,981847947866824794),(1680,981897975645864011),(1682,70729023428980979902242951),(1683,981871590654828571),(1684,1288055334031769617),(1685,10604445719),(1686,1085495067438088337),(1687,563012083009732650),(1688,1396146674501730335),(1689,3367548648892260790728930442054176270729756678),(1697,1085463728873529489),(1698,1085463728806281351),(1699,1711436585126035516),(1700,122408351372412926619615298),(1702,1630397080600928330),(1703,747805852612901954708832616486),(1705,1058470171944280203),(1706,10847144907794660253719),(1707,1666447868389384290),(1708,1914089222441812010),(1709,1058466873409659027),(1710,70729798237268071574225031),(1711,1058466322915647623),(1714,117570471193471488694116358),(1715,53330340937759),(1716,1085496716705767594),(1717,1085496717511073962),(1718,20771215915288153484462606280588328994),(1720,792729752825872427),(1721,18777373921608059924081185396179214370),(1722,626470506071744914045481230512),(1725,112443752373284640605503538),(1726,1099010814726447257),(1727,576514084724932637),(1728,68727060521007),(1729,1612416773058781222),(1730,108816532138533191453835302),(1731,981870487519322139),(1732,6288294709540321106910483858055195),(1733,16616688732437931716369072554770653190),(1735,1139543212648169648),(1738,13651108587333000847410),(1739,65289410679054060817121425),(1740,13429788193594314154028),(1741,936862535235256395),(1742,123324084749816303177859122),(1744,4722884455657577725994),(1745,123323641973908741550309414),(1746,59485224696296469153607600217912557602),(1748,11142189231282564972561),(1750,262473514573408822846990909467),(1751,9298001285247925452954),(1752,932341891634348167),(1753,1049437680767467574),(1754,22951780374),(1755,3288653839),(1756,936862535503691847),(1757,16617317561420812799178025411935485969),(1758,1441222253194059793),(1760,1135020366264647741),(1761,13208332681419029930031),(1763,14955417426364607916704153666395979791),(1765,157239759790111),(1767,1002758937318736161087940681743),(1768,86321931223056),(1771,83572547854352),(1772,132505044066449),(1774,86871619592215),(1775,7583793199),(1776,4722803382617142419487),(1778,576514084724531225),(1779,76170370064718250629636177),(1780,16617317571326750965100296869477892125),(1781,1135039057962598461),(1782,123314123386407213708361757),(1786,119852807479319),(1787,576514084724908058),(1788,96723363809133164656787503),(1789,2535548817784198423396314847182882),(1791,1612345298024783910),(1792,16616688715104353277841031299877453839),(1793,9298240005716868702286),(1794,123616354661145993307029538),(1796,1139540462795194525),(1797,1080962878159519856),(1799,122407096840672632358789126),(1800,936862535504150543),(1801,990912328102002771),(1803,71335294263840300300902575),(1804,1026919682966642856),(1806,108203104088588605979025455),(1808,8855491099955487432747),(1809,86447494243346119557873678),(1810,990912328638873675),(1811,9298239962829606887517),(1813,1134990677303369817),(1816,9298140900131283918875),(1818,927820695726727249),(1822,581900130890490747562029564038),(1823,1080947480969617497),(1824,8855328947281171587153),(1828,8633913992243559088167),(1829,10552249264671740616726),(1830,68915671633582329186009230),(1831,12322934004627232382990),(1832,1360149213027319846),(1834,932356183070220359),(1835,5866753746456236048412),(1837,7637740263871517638790),(1839,86321394401304),(1840,1080951331475030040),(1841,12987016787981838704669),(1842,1139531116342124698),(1843,1080950232500273168),(1844,76473450479738993235148974),(1845,5132029044302060292531397067882630),(1846,76473450416684750496833712),(1852,109412029908202684592807978),(1853,1085481319381712967),(1854,8670956116773820547210),(1856,13960339651),(1861,11142342383907002245162),(1863,114856807863553935649718301),(1866,58639506901844915670564998),(1867,623994626214494543937109852354),(1869,8855279415932480438384),(1871,6862904954079951667249),(1873,932332544376094855),(1874,76473450479738995181469900),(1875,856730678146176996341057290266),(1876,72846414644858892733243558),(1877,579421832443497163427190292510),(1878,12765561280206010277919),(1880,72846451538343741617324062),(1881,1932106369059225679),(1882,44131105699797614385815567),(1883,8855419053355559501905),(1884,1085463728604979342),(1885,1139543212648112304),(1886,87421711286296),(1887,8855364983771751915550),(1889,79167991635984),(1890,846779546229489707),(1891,7158178969948368552070),(1892,138544572727350),(1893,131948911910951),(1894,132506990543017),(1900,12322785372643577421855),(1901,12987084341976249262157),(1902,1080978821413699752),(1904,1288061931101593614),(1906,11142090152090762821673),(1908,936859786455957582),(1912,4722848400468722704410),(1916,626470506366924344423232323729),(1917,1504317179809054790),(1918,1558308699096301594),(1919,132503030800430),(1924,85768349917243),(1928,1099005866924220569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577855 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17bc4598447195d 0x157c1f786051202 0x1e7432485bf107e 0xa0417482eb0b32) (w 0x2674579827b04fe 0x238c470889f1062 0x1b94490874b1142 0x15c427384af0eee)) (q (w 0x28846a988ed0c0e 0x11f4259800d10d6 0x16c01189231252 0xe4461846301be) (w 0x17dc51e40398b6a 0x289c45940df98da 0x2b0c03783830716 0x62c29d88ed0e0e))) (q (q (w 0x1f7c46187210e62 0x23ec0b884ed1a92 0x227c64384b301be 0x19443ba872511c2) (w 0x24a427389231236 0x15c401c88f70046 0x156c2f78cf281bf 0xf0431581c11646)) (q (w 0x105c133826914a6 0x210c1c5806f1186 0x1b44768c87186a 0x1b943ba872511c6) (w 0x139c49184af0eee 0xe447b80231252 0x99e06f88f3001a 0x5c15a8d650555)))) (q (q (q (w 0x7040ea8d3105ce 0x1d84037804904d2 0x26ac4008707020a 0x321c259886b0316) (w 0x34470889f1062 0x5c43ef80df193e 0x1944491847d09f6 0x23dc3ba864d1236)) (q (w 0x24a413388fb0072 0x24dc62440398046 0x18942c485f10b86 0x37ec47d862717ae) (w 0x20c4259886b05da 0x8c00688e1113e 0x11c18e826d09ce 0x24a401c826d133a))) (q (q (w 0x8c490874b1246 0x64421d879c8073 0x21ac1768adb107e 0x238444f8831191a) (w 0x267419c87df008e 0xe4294802311f6 0xc5c6a688f281bf 0x33dc0aa83c11756)) (q (w 0x1dbc46184e70c1e 0x1f7c44080df0eca 0x3447d833916e2 0x1ddc52389210d7e) (w 0x37e011899d063a 0x1e72133c2ed10d5 0x11041ff88b31226 0x23dc02d85af0866))))) (q (q (q (q (w 0x2e243138c4914c2 0x16e18e842d001a 0x5a4133833b0452 0xaec01c88e11062) (w 0x181c0118047133a 0x2e2a133c0df05f6 0x2e2402d8627047e 0x139c06f899d063a)) (q (w 0x16e01c80230ede 0x22cc21483830ecd 0x200444988ab00de 0x21ac56e87bf0316) (w 0x10b4470889f1062 0x16c4e688810072 0x20fa02dc023133a 0x22ac03688f707f2))) (q (q (w 0x1efc324818b1002 0xc844358add05da 0x227c4188881139a 0x267415d892111c2) (w 0x12bc06f8023008e 0x327416b42ab80b6 0x1bc0908bab11e6 0x8dc46187070ec2)) (q (w 0x142c59c8801045a 0x99c0a8818b0676 0x238c470883102d2 0x246c328800d1142) (w 0x181c4ce82bb063a 0xbb406f82ab05f6 0x2b743df8023008e 0x1b447b415190d6)))) (q (q (q (w 0x192441f842f0872 0xbb40a887df066a 0x238444f883110d6 0x11c4ce82bb0072) (w 0x37c02d84af0046 0xe0c2078ee8808f 0x1e7202dc3c1085a 0x10cc22088b319a2)) (q (w 0x38d206fc42d001a 0xa3c3838afd012e 0x36dc7548269030a 0x15ec02d855b0382) (w 0x23b4016838103ee 0x15a42c485a711e6 0x29842e98d8f0baa 0x1c9400688a111c6))) (q (q (w 0x19443bb8a470eea 0xe421680231236 0x156c476405b84da 0xe0c04d82690382) (w 0x37e06f88b30f3a 0x16c47b84330882 0x8c3ba8725001a 0x23da02dc26d0072)) (q (w 0x16c2af85bd0baa 0x11c1368039085a 0x3524308876e80b7 0x9e421f843b035a) (w 0x2a0c04d82b30f3a 0x7040ed826304d2 0x1da4470889f1062 0x16c47d80231242)))))) (q (q (q (q (q (w 0x342e9858914c2 0xe4216804704da 0x2f1c234842882a3 0x1c940a8855b0706) (w 0x8c48d86510eea 0x342ea855f11da 0x11c1368039085a 0x22cc1c588ec82a3)) (q (w 0x1a5c141418582a2 0x303431e86470462 0x5fc48f8051003e 0xacc38d8801017a) (w 0x10745418093012e 0x36dc1318c9b04d2 0x156c2ab81c103b6 0x22cc71a8435030a))) (q (q (w 0x1754476855f02a2 0x227c4188a610ba6 0x1dd4392824b11c2 0x1ddc37289210ed2) (w 0x10b4011891b0ca2 0x23ec023826d0072 0x37a00fc00d00b6 0x23dc21984410b7a)) (q (w 0x34023826d003e 0xe401187750e4a 0x9a465c8428801b 0xe617b8d8e803f) (w 0x1b2200fc01f0ba9 0x8c48e8af305fe 0x3600688d0808f 0x178a02dc5c90d6d)))) (q (q (q (w 0x18f4366829d08be 0x166c59d87410e86 0x7411a81e30b72 0x96c60483a3009a) (w 0x24b43178695196a 0xfc45538a110eee 0x5f206fc5370a56 0x114c63741518f0a)) (q (w 0x98e011882a830b 0x2eb2133c9bb0dc1 0x7e460542838eba 0x13a427589aa853b) (w 0x302c12683048557 0x80414b42d78542 0x1e2403c885a852f 0x114e4ad8c7285ef))) (q (q (w 0x1e4c4678233114d 0x279442288cb10be 0x1ef407c88688467 0xe2c21a8a8c88bf) (w 0x251c3bf852e88c7 0x1ed407c8ce288d3 0x11e662582e688eb 0x32249c3831b35)) (q (w 0x139c51c44a78bb6 0x13ae5ea8422898f 0x2012286c06f176d 0x14ee17385258d56) (w 0xe3c3668ba30309 0x14ac1038c470d0e 0x8c3ba87250792 0x15d604b81888a57))))) (q (q (q (q (w 0x26722d3c1050735 0x16be011887f128a 0x1acc53e876915fd 0xc422dfc0231242) (w 0x8c0f443118046 0x172609d8a2283d3 0x146a112c1350449 0x146e0f082a105d6)) (q (w 0x8c21a86691261 0x17de75a88168bd7 0x1846761807b1a2d 0x221230acb0b1161) (w 0xd5a30dc7ef0112 0x8c29743578046 0x170e01185c28a5f 0x184a2e0c0230b81))) (q (q (w 0x8c1a946138046 0x171601185c486a7 0x1b22317c0230ca9 0x8c3e346398046) (w 0x195601187748c97 0x1de232bc0230eed 0x8c57046678046 0x1a5e01189fe8cd3)) (q (w 0x2e3a364c023125d 0x8c3b946e98046 0x1ace01186b28ddb 0x35fa2b9c0230ae5) (w 0x8c0d546ef8046 0x1bc60118da08357 0x3782383c0231811 0x8c4f8471b8046)))) (q (q (q (w 0x1d0e011899e8e43 0x37da293c0230a4d 0x8c6de474f8046 0x1bde01186f68eaf) (w 0x148a1c2c0230709 0x8c36145238046 0x1d8e0118de48d87 0x26f23b3c023140d)) (q (w 0x8c345476d8046 0x1dbe0118aa28d17 0x1a921acc02306b1 0x8c34846a58046) (w 0x1dce0118a7c8d23 0x3b6a3bac0231d55 0x8c5f847778046 0x1e160118c0e8ef3))) (q (q (w 0x20f23cec023104d 0x8c25e47bf8046 0x125e0118496897b 0x25da3e3c0231085) (w 0x8c4f747df8046 0x209e01189c49003 0x2c5a415c0231621 0x8c58a48318046)) (q (w 0xd1601183449077 0x37e221bc023086d 0x8c0ef483d8046 0x210e0118bd883bf) (w 0x59a32dc0230cb5 0x8c77841678046 0x213e011888a908b 0x2f42299c0230a65))))))) (q (q (q (q (q (q (w 0x8c4f548518046 0x21ae01188e690a7 0x2f921aac02306a9 0x8c17948818046) (w 0x222e0118c6485e7 0x3222449c02318f1 0x8c598489f8046 0x22ce01189829143)) (q (w 0x30c2461c02319b1 0x8c5e648d18046 0x19e011806691c3 0x318a110c0230441) (w 0x8c67448e38046 0x37e01180de91cf 0x612426c0231099 0x8c14b41858046))) (q (q (w 0x118e0118462852f 0x21fa011c02308d1 0x12fc6cb4469928a 0x23ce140834891db) (w 0x234a47bcd2117cd 0xbbc12a48fb8972 0x1e7c33188d2921b 0xc22331c8b51652)) (q (w 0x4c427a832f0ae6 0x27410d8bb6865f 0x10b40f7409d8006 0x13d629282e48437) (w 0x3562292c2a10c71 0x22bc2b9c6570a6e 0x347c2bc491b915a 0x247632b8a47092e)))) (q (q (q (w 0x247e43e86c910f5 0x1ffc3fa89270b85 0x2e1416083449243 0x248e40286530536) (w 0x24a62e18a050b81 0x2152495c9cf1b39 0x24be43e887b1c3a 0x325a498c43d1ae5)) (q (w 0x35ea49bc87518d6 0x120443849458eb6 0x216a4a7c87f10ea 0xbbc29249578902) (w 0x2112292c7bd10d2 0x292c43649618542 0x25be42f84af0f96 0x18224bbc1f716d5))) (q (q (w 0x1204434498383ee 0x30bc5fa894a9337 0x218c59183810782 0x252e4338ba510b2) (w 0x16241e08bf50aed 0xde42428a6b143a 0x219c32b8a471296 0x21644318ba50bea)) (q (w 0x21945fa8b869297 0x216c43086550e4a 0x211e4238b0c933b 0x10c436887311339) (w 0x215c430894b10b6 0x21a442384f909fa 0x21742578b35085a 0x216427387cb09de))))) (q (q (q (q (w 0x1c7431344fd90c6 0xf042bb85890b76 0x2b541bc8b2317ea 0x2e942da885910c6) (w 0x17d432b8a4710ce 0x13f45ac885b174a 0x12bc42c8863166a 0x1f2c277885d09ce)) (q (w 0x2c8a27ecc990a5a 0xf6e1be83db0a0e 0x13f64b784fd10bd 0x14b61cb89910ca9) (w 0x189c29085a310cd 0x139c15589510c7a 0x1d9464b839f10da 0x20244308b65122e))) (q (q (w 0x12bc42c886310ae 0x1c24351871310be 0x3f437d86f5059e 0x118429682cf0206) (w 0x168e42e87e9095e 0x211e42a884d10d9 0x213641c81470fd1 0x12e24a5c4ed0971)) (q (w 0x9cc5b749518c16 0x2676496865692df 0x2e7412081bb1ae9 0x21bc3fc8766933f) (w 0xd044cf836906ce 0x1fe60068b9d063a 0x11dc33d872d1929 0x1c9452386e907da)))) (q (q (q (w 0x195c29b8c97074a 0x223444b84b90caa 0x16d41ad889101e6 0x12e42168c2e86b7) (w 0xe3403d874288ef 0x54c33dc26d050a 0x232c13287e70f26 0x1874281806d08ee)) (q (w 0x1fe42f2835b134a 0x342d481bb09ce 0x1ed4177834e88ef 0x2d9429785d70c3b) (w 0x141c23b84af1206 0x17941ad89a50ad2 0x6ec2d484e70ff2 0xd6e00686a30e26))) (q (q (w 0x21bc27181210ecd 0x177a23bc36906ce 0x2fb465a825505b2 0x27cc392887b10fa) (w 0x48470944e38caa 0x138c15087670bc2 0x27cc2f28bdb07f6 0x15a4593855f0caa)) (q (w 0x8ec5108a2d08ee 0x32ec2d48627063a 0xd6c5b981bb001a 0xd6c31382410ba2) (w 0x7bc44642418b52 0x25aa1adc4e7134a 0x21bc29b86550542 0xfee2d480f3112e)))))) (q (q (q (q (q (w 0x14dc0908ec50c11 0xfec15883c90e16 0x4c44480f3112e 0x188c2f282651672) (w 0x6ec0dc86e11376 0x9041a385a9001a 0x996036804109ce 0x22dc46687e51195)) (q (w 0x2ccc32b84b90dca 0x1b420684e71442 0x1041208265085a 0xd1e64b888c84cb) (w 0x195464b899108e9 0x994257834716ca 0x6ec02084e70a1e 0xbac19d40418482))) (q (q (w 0x34c460587ea84cb 0x1ccc3aa8d7a868f 0xbb433c86490eb6 0xc740a943fb85d6) (w 0x20341fd834f04aa 0x181c2da886f10ee 0x27cc39285a90452 0x9c46d244778caa)) (q (w 0xb2283c1cb09c7 0x141a2ebc1b3041a 0x175c1c681cb15f2 0x8a42da8349069e) (w 0x2be21a7c6550e4a 0xa641a783fb05b2 0x188c2f285df033e 0x181c2da84770682)))) (q (q (q (w 0x27cc39285a90452 0x10343a9434f8caa 0x15c40898ea501e6 0x1232079c5a90376) (w 0x22bc089c6011962 0x22642d481bb00da 0x16ac33d879888ef 0x11dc44c85a902a6)) (q (w 0xd0431386230bde 0x16a41a7853717da 0x54e1208a2101e6 0xd3e45e89c304c5) (w 0xd3c03681131159 0xd04313862309ce 0x54c43d88e9112e 0x9042d481bb01e6))) (q (q (w 0xc8c3b341139442 0xfea0a9cd870fb2 0x7dc45c8a2d1852 0x29741828131033a) (w 0x181c2da83230f3a 0x1b1c1508a210452 0x27cc39288050ca6 0x10408981530caa)) (q (w 0x14dc3ed434f8482 0x1794079898a88ef 0xfea079c5a90c46 0x8ec12a8a2d08ee) (w 0x1f143eb80f3063a 0x1c944f98153069e 0x288408982a10caa 0x10411486070b6a))))) (q (q (q (q (w 0x113a020c00d0482 0x355417040f384da 0x213c3f4411385c6 0x283a0a9c85510ba) (w 0x187c521423b8392 0x2da45e0880a8483 0xddc1a7cab910c6 0x11de1eb84fd0a12)) (q (w 0x14241eb8445069d 0x1fb21a7c4fd06ee 0x15dc542860b1aae 0x298c5d083c10de2) (w 0x195437084e713e6 0x12bc4328bf5192e 0x17d4433885f09fa 0xd3e4318859069e))) (q (q (w 0xd3c283c42d099d 0xd3e42f84af10d2 0x141e42f84af0a0d 0x15cc2bb820507a1) (w 0x1fb442a886517ea 0x130c27e8381090a 0x21642fa88670b16 0x1b8453184e710c6)) (q (w 0x13dc21e89ab0942 0x12bc2678c9707e6 0x215c430885f081a 0x15cc5728576840b) (w 0x162c433886517ea 0x3a5c4d588690942 0x215c4308379073a 0x219c42d860710b2)))) (q (q (q (w 0x1fa453c89aa8943 0x155c05483890722 0x157c4328bf51416 0x1fb441c8855157e) (w 0x8142428869069e 0x216c2fa84a10702 0x13f442b880910c2 0x133c1f984e70a0e)) (q (w 0x1b8453186550e4a 0x2d943d582cf0ca2 0x13dc303885910c6 0x217c3b2885d192e) (w 0x1be425e4205895e 0x10d43c484fd10ca 0x2d9442f84af099e 0x816102885910c6))) (q (q (w 0x2104575845b0e19 0x10c442b886110ca 0x217c27e8169095e 0x218c42c8b6507e6) (w 0x1fa41c187868713 0x17d442e87630db2 0x218c5b287ab0a0e 0x8141c4885b10b2)) (q (w 0x325c26786551322 0x112250c4af10be 0x120c37440458986 0x1184141445b88b6) (w 0x2fd422d870d0da2 0x10f422087890942 0x13f40b4885710c2 0x12bc2678c9707e6)))))))) (q (q (q (q (q (q (q (w 0x81432a89f310be 0x1c341d382ca8507 0x2c340228bf508b6 0x216c432828310d2) (w 0x2184102886d0712 0x5a4431885910ae 0x325c1f9850709fa 0x264442f84af099e)) (q (w 0x168a022c6550e4a 0xd0c313837f0316 0xddc26084fd0a1e 0x17b2102c04506fa) (w 0x4f42f086b30582 0x1f44a64283854a 0x197414181090c7a 0xe7c36889ab0eba))) (q (q (w 0x118436c84e90042 0x26442678c970a5a 0xb3c328865513e6 0x2a141e088488213) (w 0x21741ed8b2310ce 0x45c10288550212 0x202443084af0982 0xdf41bb885f10ae)) (q (w 0x21b4287883907d6 0x255a084c04509fa 0x1d9442e804508ee 0x12bc267842d0212) (w 0x2d5c5fa411790be 0x1d9442e80450a6a 0x21a4257810910be 0x2e1c4324205822e)))) (q (q (q (w 0x1cc410286550e4a 0xd3c42d84311a92 0x1d9442e8839022e 0x12bc64b8861099e) (w 0x42642b810910be 0x1141be83770981 0x11454b85a2822f 0x217c25784cf085a)) (q (w 0x12bc267843510b6 0x45c0c8878910be 0x6443c4411789fa 0x81625784cf086a) (w 0x5fc36a81031515 0x1bc27b843f0956 0x109c43687890706 0xf5c51d89130846))) (q (q (w 0x2024430820510b6 0x4241f584fd10ae 0x130408b88550fd2 0x325c022837d06ee) (w 0xb3c32886551322 0x217c25784cf085a 0x26ac1248efc840b 0x4ec1cf802101fa)) (q (w 0x1bd4296884f09d2 0x26444dd820510ba 0x325c32a86e1099e 0x215c4048861095e) (w 0x1fa402283eb10be 0x51c022c11710aa 0x4fc34641098212 0x216c4cd885e822f))))) (q (q (q (q (w 0x21d407c8d08840b 0x12cc1e5424990be 0xb060ad8abc8507 0x1e4a165cbfd114d) (w 0xb34167434f92ea 0xe261748934859b 0xc742a58255192e 0x153c311898f09ce)) (q (w 0x24c21d3c8c90a9a 0x237c29784cf09ee 0x9b43028cc7095e 0x113c38982e905d6) (w 0x14fc2a786a304aa 0x232444788210a96 0x6dc0de83a7106e 0xd221edc8630376))) (q (q (w 0x10b413684cf0712 0x152c2a785cf198e 0x15ca1c4c8c90a9a 0x3a2c1c643eb8b16) (w 0x237c1f588db19d6 0x21e45c581f70712 0xf6c34a831d064a 0x20dc2a68549100a)) (q (w 0x6ec46b83a7001a 0x6de43181bd036e 0x170a0ddc4571c49 0x21fa0dec4410502) (w 0x23fc56f43898d42 0x1e5c70e8798874f 0x38743fd43db8f12 0xf6c69487e90ffa)))) (q (q (q (w 0x46608c860487b7 0x43c07883db0abe 0x195439282cf0ca2 0x3c4472684a487b7) (w 0x36c223bc1b70c0a 0xf6c1c684770b9a 0xac0188003021e 0xda40878b65022a)) (q (w 0xde422a8a270d6a 0xac5188a1b08e2 0x6dc06a81150066 0x11dc0f5856e87b7) (w 0x6e415841eb8006 0x11de5b587270446 0x392c4788ecb1969 0x157c497819113f2))) (q (q (w 0x7ac1c684770232 0x1954328874b0e4a 0xf6c22682cf0d46 0x3c423886b506f2) (w 0x10b451380310006 0x2d9421584db1436 0xac5188369021e 0x6dc06a81150066)) (q (w 0x354239402b801a 0x7ba015c02b021f 0x2f2208ac79301de 0x255450d411980de) (w 0x63426b41eb836e 0x24cc59a43db8802 0x115c216844d069e 0x278c0c680ee8803)))))) (q (q (q (q (q (w 0x115c07882cc81df 0x121403686d68907 0x11c451d84d507ba 0x1b2250c40d08e6) (w 0xda420681eb090a 0x11be26a846e8983 0x234c250c6b50941 0x25dc37844d781aa)) (q (w 0x3441788cb10ea 0x3c426d83dd119a 0x135c42f83c101aa 0x217c17780d508e6) (w 0xcf40bb44738f6a 0x351468983db011e 0xe346ae826b18b6 0x10041f484db19be))) (q (q (w 0x7ac50d8a310916 0x11bc01880a50066 0xda40788111142e 0x6dc239802b01aa) (w 0xe3444987de811f 0x136c2e68db108ee 0x122422683e90c0a 0x286c2608a31090a)) (q (w 0xc4052803303d6 0xda40788111142e 0x23c174802b01aa 0xf74087408f88e6) (w 0xbbc1a4408f811e 0x27a40c6882a82ef 0x10a421684710942 0xcc01580a508e6)))) (q (q (q (w 0x23e04780d50222 0x21743e584ef0ce1 0x7ae42f88690f12 0x203c0c78a990029) (w 0x396c1c681a5103e 0x43c1ef836917de 0xac04780d5021a 0x43408783df1cae)) (q (w 0x23e01580d5011e 0x10aa087c3830905 0xac047810f030e 0x18340db80d88057) (w 0x201430886da811f 0x6dc1c040d98e0e 0x9ae0db89a4821f 0x1a008c1b70021))) (q (q (w 0x6dc5644007836e 0xf6e0db8b268703 0x2d92200c1b715a9 0x6dc52d446f836e) (w 0x11de0db8b9688e7 0x208a1d5c1b70755 0x6dc5f04483836e 0x122e0db8954890b)) (q (w 0x1c52250c1b71a25 0x6dc77c44c1836e 0x13f60db862a89af 0x6fa283c1b70fcd) (w 0x6dc0f641bf836e 0xece0db83b283db 0xeb2284c1b70ef5 0x6dc70c43ad836e))))) (q (q (q (q (w 0x111e0db84468a1f 0x18da224c1b70891 0x6dc3a94535836e 0x15260db8cee8a7f) (w 0x1232201c1b70805 0x6dc4b3448d836e 0xdce0db83728a97 0x2cda2a6c1b7196d)) (q (w 0x6dc02f454f836e 0xe60db803880bf 0xcaa0dbc1b706b5 0x4ac39c863d064e) (w 0x7244b082a1025e 0xf04524412f8386 0xcae22b8c70864f 0x2dc21adc2dd0691))) (q (q (w 0x15be1928aad0a36 0x36d22d1c22d1271 0x27cc2ae85e305be 0xd7432a89910e4a) (w 0x2254006836106c6 0xd86281840086bb 0x5fa1aec35d10ad 0x174a1b1c07f0272)) (q (w 0x2440c445038a0e 0x141e4ee8d168123 0x68c40b893b15d1 0xac20d1c06f0da6) (w 0x2d140df42c5858a 0x16a610c81e714a2 0x23e22d5c6cb0951 0x2cd43b28c971bce)))) (q (q (q (w 0x21622e7c6a30e26 0xd3a2f0c7ef156a 0x173c41389930882 0x2cea1a7c6a30e26) (w 0x173e11a827504e2 0x325c26784ef1d6d 0xd6c43087788bdf 0x149c04482590336)) (q (w 0xd7432b8981100a 0x21c040863c8beb 0xbcc324460186ba 0x5f2305c35d1186) (w 0x18361ae81811b9e 0x12409a801d0725 0xe6c07082cd0966 0xe4e1ae84610a5a))) (q (q (w 0x28b2169cb3305a5 0x3b437f421d843a 0xf2c25d841d09a6 0x37fc41240ed86ba) (w 0x61225dc19b0342 0xd7429482ab0742 0xb4e169854e8a53 0x260a144c2890ba9)) (q (w 0x153e00680d70a6e 0x1d8403781210b51 0x25042974611956a 0x18de6088ed88c57) (w 0xe3430a88ff04ad 0x197623482548c2b 0x8ac0f08e011dc1 0x19742d786510536))))))) (q (q (q (q (q (q (w 0xb3c07086b301ce 0x21fc3ff88dd105a 0x16be1ae84690fba 0x48416786510ec1) (w 0x21a40ac87ff0cf7 0x1b6673288f88d6b 0x104e4d18413099d 0x279403780671161)) (q (w 0x1a92033c189119e 0x30fc26f88cf09ce 0x1e6c45880670ffe 0x9e413e8d6c80cf) (w 0xc9457383850bd6 0x23e4467810500f2 0x19c0c58e650ffe 0x1ad446e882d0f36))) (q (q (w 0xd7443488b110fe 0x64439f87dc80cf 0x12122f5c7ff052a 0x4142f588f911da) (w 0x1ad4033818f0ffe 0x2c0098bef019a 0x21a443f80db000a 0x19e15782c30566)) (q (w 0xb0e46789930a5d 0x137c38c85eb89ce 0x117c17782e30d52 0x36c14a86b510d2) (w 0x362a033c0670f7a 0xb9c0c18be9039e 0x41456382b300de 0x20b443482af176e)))) (q (q (q (w 0x7dc29b829511ba 0xb3c328887f03fa 0x19543268657125a 0x23ac3788e21071a) (w 0x256c47884e50782 0x73c322418386ba 0x41456382e7048e 0x60c3ff424786ba)) (q (w 0x1bc4710838d0de6 0x2c0098bef11d6 0x344ad88f1000a 0x1ad406d84e50782) (w 0x153c475406780ce 0x26c0ba81928307 0x382c3798b8b14aa 0xabc1868182855f))) (q (q (w 0xab427283c11486 0x2fbc35a895b11e2 0x36c03380050016 0x83435341838026) (w 0x19c0c181b31a22 0xe6c2c287dc8307 0x2bbc33e817502fe 0x2f418e844f06aa)) (q (w 0x1da455288dd105a 0xd7427386a30d7e 0x6bc11b844e8367 0x9440a8857b05d6) (w 0xb9c041807d04a6 0x291c0828ac7156a 0xd7432a864d0cae 0x964175823a835f))))) (q (q (q (q (w 0x279c66f875704ae 0x26bc03780990f36 0x237441681af0ffe 0xb3c32882fb0986) (w 0x195c4c086a30d7e 0x23c40c1838d06ba 0x2fbc14a80bd12b6 0x21a4002800b0026)) (q (w 0x36c03384e50782 0x2d842d341838d6a 0x2fac02a41af8ffe 0x1565d581750696) (w 0x9543ff82ef1cc1 0x2e2c18e81b3074e 0x1a8c35f838d10d2 0x290c02a82cf0ca2))) (q (q (w 0x60c47c8c71055a 0x1ad400580db00ce 0x6bc0c782c280ab 0x195c38c89810c2a) (w 0x7dc10c838d059e 0x21a452184e700aa 0x36c005818318e2 0x264a02ac0670d6a)) (q (w 0x6bc64b8453031e 0x139c0028013071a 0x2c63888691486 0x6be46786b501b6) (w 0x2eac10c861f0651 0x31c45218055035e 0x1ad406d800b0306 0x17ac33f405580ce)))) (q (q (q (w 0x1bc2a68b6118ae 0x1a8c38988690d22 0x4c1fb838d11d6 0x1ad402a831b03ee) (w 0x1b2416f84ac8307 0x1ffc6e583aa835f 0x178c0d78b790de6 0xf04272845701aa)) (q (w 0x182432886fb1422 0x23ac29b82cf0dc2 0x60c478872710d2 0x7dc006800b0026) (w 0x15635a80550636 0xeaa0c1cc3f0b5d 0x1ac42f141b389aa 0x115c3708a110477))) (q (q (w 0x1ad4009854d11e2 0x1bc447542af801a 0xa8443f831b03ee 0x36c1e082af10d2) (w 0x4c037854d11e2 0x6cc270800d0d6a 0xe6c35a801300de 0x1bcc3ff8869020a)) (q (w 0x29fa0d9c0d50d6a 0x4c00280ab0a9a 0x2ae0d986b50016 0x2a2418e81b3137d) (w 0x29ca055c0db0156 0x29fc157c54d12ca 0x26ba16fc4570026 0xb7c3ff42e38132)))))) (q (q (q (q (q (w 0x1ad4009844705c6 0x21a40d9846b01aa 0xa8411d40ab8156 0x23c43708a1110d2) (w 0x34055887f08ae 0x2c0d980ab1cfa 0x30fc14b86d88157 0x21fc46e882d0ffe)) (q (w 0x2fcc47c41b386ba 0x8ee35a80ab1cca 0x1f7409784791425 0xa844b081b30476) (w 0x19544c0864d10d2 0x20b41c68e210cae 0x256c478800d11ba 0xd7443f86b50156))) (q (q (w 0x12940e0853a825f 0x2c37980a901e2 0x4bc35a80ab12b6 0x6ce006887f0542) (w 0xe6a11dc96d0dc1 0x195432682e70036 0xbb417586431aca 0x21fc3ff88dd105a)) (q (w 0x23e4150882f06ba 0x256c47881fd1cca 0x8ec183830510fe 0x6cc00682a101e2) (w 0x2ac73288f9064a 0x20ba11dc87f0d6a 0x38c3de82ef01ea 0x21fc006823b01ba)))) (q (q (q (w 0x23e403381b30ffe 0x19e35a80ab1cca 0x19440fb850d1dc1 0x21fc15082cf029e) (w 0x1ffc0338c3f0fba 0x4bc00680050366 0x23c2033c05510d2 0x2d2425c40ab8a6e)) (q (w 0x20fc0e8842f0716 0x104c32286470d06 0x3841cd8137010a 0xd7416786e70a4e) (w 0x193417381dd01c7 0x20b405e86550c72 0x19c46788b111ba 0x3402a887f0542))) (q (q (w 0x4be43487ff020a 0x4bc02a818b0cb9 0x133c6f481ee829f 0x233c4f282bd04f2) (w 0xd743cd88dd105a 0xbb40c5818f0fba 0x1c4c033814f05d6 0x4bc02a887f0d46)) (q (w 0x117c292406790d2 0x53e4f38176825f 0x15443f8067025d 0x19940b54067801a) (w 0xbac19a8dba825f 0xe9c3ab852f03de 0x20b435f87130e42 0xd743cd838d11ba))))) (q (q (q (q (w 0x1f7446789410d46 0x21a4033818f0316 0x27944a084b882d7 0x1bcc0c7818b119e) (w 0x5ae085806702d6 0x5140338941119d 0x4bc377417782d6 0x325c351865d057a)) (q (w 0x1f740bb88cf08d2 0x48474d814510fe 0x2374416800502d6 0x4be1ae80671182) (w 0x1e720b5c2ef0e41 0x1afc3ee817785de 0x4bc3de88690d46 0xe340c6814e8367))) (q (q (w 0x21a40d981450de6 0x25220a2c12f0f7a 0x5ac1ab838d04da 0x1f740e0818d0f36) (w 0x1ef4177817705ca 0x233c4c9862a829f 0x3c4097814e8367 0x201435586a30d7e)) (q (w 0x230a0a2c14510d2 0x2b743ab8669043e 0x1afc0c6879b119e 0x1ef446e882d0d46) (w 0x22c403388c1025e 0x516434835d028a 0x1ef435186bf02ed 0x21a40a287dd025e)))) (q (q (q (w 0xc744868868828b 0x55c09787bd062a 0x18e20a2c14510fe 0xa5443482ef08be) (w 0x4be09787bd028a 0x21fc39e82a11331 0xd8c0388442828b 0xaac366832d0dd6)) (q (w 0x283a0a7c35d09d2 0xd74320417786ba 0x61ae8000843f 0x191a11dc35d0c89) (w 0xd7456c429786ba 0xb8e1ae870c85bf 0x26aa186c35d0da1 0xd7436a43a786ba))) (q (q (w 0x114e1ae863c8887 0x2ac222fc35d1695 0xd741ea447986ba 0x13561ae8b7e87ab) (w 0x2a2a286c35d1581 0xd74623452586ba 0x16161ae8c008a9f 0x2c4a2d7c35d19e9)) (q (w 0xd746a445eb86ba 0x18ae1ae8d328c2b 0xcb231ec35d0cf9 0xd746b2432d86ba) (w 0x16661ae85988c83 0x147a322c35d1bd9 0xd740a1451f86ba 0x191e1ae8dc68287))))))))) (q (q (q (q (q (q (q (q (w 0x33ea32ec35d1c1d 0xd743bc466586ba 0x12de1ae84b68cfb 0x1efa33fc35d15ad) (w 0xd742b246a586ba 0x1a9e1ae88aa8acb 0x22a354c35d107d 0xd74299408b86ba)) (q (w 0x1ac61ae88508a67 0x230a35ac35d1115 0xd741b646cd86ba 0x1b461ae88d086db) (w 0x88236ac35d1655 0xd7406f422186ba 0x5461ae815081bf 0xaaa295c35d0a55))) (q (q (w 0x3b2c27a42ab86ba 0x5fa1aec869071a 0x28438f44f58822 0x1b660b48b008143) (w 0x2f0a1b6c54306d9 0x8442d046db9a4a 0x1bae5ba85a88b43 0x95a37cc2a51089)) (q (w 0x5fc37fcadf0602 0x201432886c70d2a 0x19c43c4470d859e 0xe0238ac86910be) (w 0x2d9a1c0c48b152e 0x83a390c3df0016 0xabc55a842d1212 0x1f0c0b88802841f)))) (q (q (q (w 0xc31f42af8fea 0x166390805907be 0x38f21efc2a305cd 0x1640d480591ab6) (w 0x12c417147219782 0x12e448b8b490966 0x1a8c38986570dca 0x1cb622983a685c7)) (q (w 0x33942bb822f0a9d 0x9cc6d4422f8792 0x1d4e4ce8cb48e7f 0x118a3aac67d1009) (w 0x118e3e080f91c56 0x231203dc07b12dd 0x10d40c587e10dde 0x25e476380648ec7))) (q (q (w 0x2c64578862d0812 0x1965da88a302be 0x9e413e8e050d51 0x74c1e28255099e) (w 0x10d441a88e511ea 0xfbc47d427d9106 0x239425984b109aa 0x15c4267838b082e)) (q (w 0x130c03289c704fa 0xe2c20b83c10ec6 0x1ec1c6818b0fc2 0x196608843508c6) (w 0x1940378c111869 0x4143374065886a 0x19643680651006 0x127422f8b490d51))))) (q (q (q (q (w 0xfcc365407b81fe 0x154c2e0427d873e 0xf1635187070e96 0x102613a8b2f1005) (w 0x191a049c0931d71 0x118e205838b15ee 0x250a26ac31d1359 0x13c1834647879a)) (q (w 0xb6c0704307860a 0x27cc1fd46cb8d66 0xd2429b8321125a 0x2cbc22786570caa) (w 0x1d8e41688dd11e2 0x51617780f50289 0x1de639e876710fd 0x5f419680711ccd))) (q (q (w 0x190c58d882d02fe 0x1cf441688dd05da 0xc8418f81450f7a 0x51643f877908d2) (w 0x1c642548d010a5d 0x11a635f86c5132e 0x1c82297c4530c85 0x1e3a390cd5f07ba)) (q (w 0x89a3bcc0970152 0x37c2b94227974e 0x16e42e8889c81bf 0x1d4c11f87070abe) (w 0x1d241118bb90ae6 0x202c0e581a503ee 0x182a11fc38d0e22 0x18cc6a385e90462)))) (q (q (q (w 0x1da435e819909da 0x25ec0c787a70d46 0x186c2fb8b1f1036 0x1c1c0378a2f102e) (w 0xda44ae89790d22 0x16042c4838d0396 0x1c1a305c3670352 0xe340e5838d04ea)) (q (w 0x202c11f860b0e3e 0xd9c113871103ee 0x17820d4c1a9034a 0x6a400642278ca2) (w 0x1bc11382ce8353 0x6944428bf7145e 0x4844c242278352 0x2e0a2f0c17f047f))) (q (q (w 0x12c41e5460b8996 0x89432584b30797 0x19441c5866708c2 0x89616787090df6) (w 0xfd41d284590599 0x125c3e3838b097a 0x4ec4378bdf0e92 0x1af40cc81f702f6)) (q (w 0x21438881a9034a 0x21621fac22700fe 0x6941fa80e1020a 0x1b343d343f59036) (w 0xb9c0e7818b052e 0x4c4397897b0d72 0xa840908049027a 0x864407880b0d1a)))))) (q (q (q (q (q (w 0x291c3268e791132 0x1fbc00686570caa 0x1af40cc81f707ea 0x206c0378711044e) (w 0x113a098c1a50352 0x15ea110c3390442 0x10b4208889d01d2 0x262427381b70a32)) (q (w 0x1c6452382211146 0xdc40fb82cf0cae 0x1d2435e81990e5e 0x1e43c68bdf12f6) (w 0x89c09886d30352 0x24644c240e9834a 0x4c417d84c301d2 0x694098823f034a))) (q (q (w 0x39c192897881d3 0x262401781210a16 0x7dc0d28131130a 0x1b22074c0e9101e) (w 0xc8c07341998382 0x2614090814b0e5e 0x6de58f880f03ee 0x4c41b3836901d2)) (q (w 0xda40db40e9834a 0xba098c1a506ce 0x5fa017c9890a16 0x19442f041b78242) (w 0x4c436980e9059e 0x301c1674131834a 0x1c441e4823f8716 0x2f7c3a480e9044e)))) (q (q (q (w 0x4c440d81a9034a 0xce64a686d28353 0x30d40c684350f19 0x1b9c19c81670e5e) (w 0x6a440782cf0ca2 0x3a4388822703ee 0x22340d281311036 0x180c43440e9834a)) (q (w 0x59e1d4893e8263 0x2b7c1ab8b590576 0x295a0d4c6bf0e26 0x2a4c3b9804d08ce) (w 0x1c2440a88b516aa 0xfbc25c4339859e 0xb3c373842f0832 0x5fc04283c286e3))) (q (q (w 0xade15b83528753 0x3840bf814f0751 0xe8422982aa829f 0x132420b8419003a) (w 0x53a1d4c363026a 0x194421784310866 0x14ea0a7c2cf0e12 0x70417343c3983e)) (q (w 0x116630a81ac87eb 0x1d9a24bc4a50719 0x111c213453b938e 0x180e6a1838c8bc3) (w 0xe3230acd270ecd 0x1924221464b8136 0x1af6145838c8d73 0x11e2388c2b10631))))) (q (q (q (q (w 0x16fc552843108fe 0x13b44a58765159a 0x1b844d4874f064a 0x161223cc6a30d7e) (w 0x1afc38386ff0092 0x16fe40286950d46 0xfa2397c2750ea9 0x2ef226dc06109b6)) (q (w 0x1f7a1a2c3450abe 0x21429247498242 0x1bc72482e68eab 0x1dce402839b0d56) (w 0x3823bdcdad1501 0x74364478d826a 0x14430447a78036 0xa8417347bf809e))) (q (q (w 0x1f860f08ee48faf 0x117e07e849d08bd 0x3282106c20d0719 0x6344f247e58716) (w 0x1fe6528838c8fcf 0x24320f3c1e70719 0x129c1734821864a 0x2192253c1cb1b86)) (q (w 0x208e42d885d0cce 0x2b7a209c4130735 0x142c3ea482f8642 0x20fe308838c9073) (w 0x5fa2d4c5a90719 0xfcc2d548418f7e 0x1bec1cf801d0092 0x268c070839b192e)))) (q (q (q (w 0x22e447188b7059e 0x9f21cfc52d1032 0x325c26788a9102a 0xe6c024801d0826) (w 0xb3c37d84a901c2 0x12f437d88a70956 0x104c465427d859e 0x22a13ec27d115a)) (q (w 0x33c44d143f3803a 0x14b44da44a984fa 0x208c32a80f91322 0x208e530838c8b57) (w 0x2126155852108a5 0x1fc0bf8051047d 0x2d242188b631552 0x40c33989910dca))) (q (q (w 0x195432b8c97099e 0x12f61c584bd100a 0x1a0a428cc810719 0x21ca0e8c1d10476) (w 0x177c2ee82a108c2 0x215e48a88b68d07 0x342428dc34d0a35 0x184448581de90c7)) (q (w 0x184608287d683bf 0x10cc1c58b4907a9 0x2a443cb43d58a32 0xbdc58247d790ca) (w 0x1e5407142f78f12 0x414308866f038e 0x1c9425d87d705ee 0x4cc32886e70d56))))))) (q (q (q (q (q (q (w 0x196c16788050caa 0x12c4259835e85ef 0x24041c585190866 0x21ec4388877129e) (w 0x218c353435f90fe 0x229c43a885f020a 0x1b844b6881d118e 0x161a337c8050d56)) (q (w 0x1e56009836701d2 0x114c04582ab0ce1 0x276c44f88028faf 0x139c70948798ffe) (w 0x202425e885a9117 0x223e0828861020a 0xe4a142c2850bad 0x1fec41288bd16fa))) (q (q (w 0x22b424088ea8727 0x224e44784a88baf 0x155c2298543074d 0xf3461a8537010a) (w 0x10cc1ea8b4915ee 0x12ec28c838b1202 0x22761fc8aa8912b 0x175a395c4530e55)) (q (w 0x15ba447c4a9111e 0x1b844b686a30d7e 0x21b458e88828adf 0x41420548ab918a) (w 0x23266c0856e9187 0x23460ce819b04b5 0xb3246dc7611025 0x249c25c48df9552)))) (q (q (q (w 0x140e145850291c7 0x44a476cebf055d 0x117c35441138d02 0x96c547825888bf) (w 0x12e420884d08d03 0x23fe196864291f7 0x6a621981a90b89 0x240e2a185450b81)) (q (w 0x7ba050c0a70141 0x14ca27dc42f09f6 0x13ec1788649096e 0x82411d868885e3) (w 0x244e2b788b48413 0x1aa20d4c74b0351 0x1c4c292891589f6 0x104c35180e1010a))) (q (q (w 0x2142b244138736 0xe6c13d827f00fe 0x20bc0d449178d4e 0x9ac39041a98d7e) (w 0x151455047218892 0x7f4182482f8a86 0xc8c365879c9233 0x49e35186bf024e)) (q (w 0x382365c1010301 0x394441647498e92 0x1d5407049318336 0x3ec14b47558736) (w 0x2aaa499c7550202 0x5fc37f88d10c82 0x124062808a8dff 0x22dc6908efc926b))))) (q (q (q (q (w 0x247648e891a9273 0xe3249cc9391199 0x22e4321493b9ae2 0x2eea49fc13b0c82) (w 0x1e1448380fd07de 0x1fc0bf43ef8032 0x114c22e83a6920f 0x1943cf494391ce)) (q (w 0x253632086429293 0x25a44d485d90b91 0xc9435f86c1124a 0xc245928d468b93) (w 0x1afc36089251352 0x2304464885c8613 0x9bc2cd45d99172 0x224320870d0e82))) (q (q (w 0x164c2bc459b8622 0x366430446c183fa 0x1d7c6bd82fd0af2 0xc7c19086490e8e) (w 0x15e23a0c65513e6 0x1d4a11ac1fd046a 0xd243a081e303b6 0x8ea464c53704aa)) (q (w 0x5fc3048019009a 0xa9417f82fd01c2 0x19240d6875f1af6 0xb3c328831f0642) (w 0x5fa152c65513e6 0xe8422142ff80e2 0x30414d86a4924b 0xe32352c0e10d66)))) (q (q (q (w 0x9b449d426984d2 0x10cc1d485188d67 0x24ee24584288753 0xb3c38484ef11f5) (w 0x255657a862691f7 0x1fc13f827b0ac9 0x397c3ec49578d4e 0x140e281838c92cb)) (q (w 0x259e2a385450c25 0x2ad4090806f0a99 0x234433e496b8ec2 0x4141cf496f8d2a) (w 0x1c3c1b8850092eb 0x245c499847d02f6 0x206445c84cf0972 0x1b645d881370276))) (q (q (w 0x9fe13f83568a03 0x21fc43483250ecd 0x220a1abc73d11f2 0x21c236cc8731296) (w 0xbb413f470f9732 0x1b2e04286ca84ff 0x21cc4388855044a 0x194443b880d10f6)) (q (w 0xbac37f4225859e 0x15bc3658aad0112 0x22e4452885d118a 0xb3c32886a30d7e) (w 0x22aa48bc8050d2a 0x643a7833908f2 0x245c3b7884f0276 0x28842b882d3044a)))))) (q (q (q (q (q (w 0x1d8219cc2cf0ca2 0x21fc42a894f0752 0x21dc406887310e2 0x1b9c32886a30e26) (w 0x14040bf4479859e 0x217446086cb12ae 0x206445c8eb7114a 0x140616786510bb2)) (q (w 0x3f424a828310b5 0x41477e888f0962 0x4ec00c8c5108c2 0x11e4280876f109e) (w 0x195438489f30672 0x342b88179059e 0x194409d88da8507 0xce611282cf0e12))) (q (q (w 0x8f42f18465048d 0xa8429b8647046a 0x229442e88bf0d4e 0xce445e88191172) (w 0x19544f9864d044a 0x3414186e114c6 0x1e46e887d4844b 0x217c435884f024e)) (q (w 0x89443a88a7116e 0x8e401c412782f2 0x8967348a2d19a6 0xe6a11cc6a90979) (w 0x8f616786e70552 0x40c29288dd0471 0xdc41cd817f047a 0xb8a11ec2cf0ca2)))) (q (q (q (w 0x60c11c8169085e 0xe2c57b817911ba 0xb8a0c1c2cf0df6 0x60c219882f0d62) (w 0xe2c351874b0e26 0x13ec4b382388307 0x1fc14b8183064a 0xe2c57b823d010a)) (q (w 0x1bec35187690e26 0x12c45d64183859e 0x399413e875908ae 0x48461e817b0c82) (w 0x27cc40a887102f2 0x363a11ec6070caa 0xfea13ec59d09ae 0xa0e29b88c9046a))) (q (q (w 0xa5c554842f0d61 0x2bdc166807f08c6 0x2ad43b086cb0966 0x2154449838b020a) (w 0x21dc406887b10e2 0x1944351871302f2 0x35ea171c2cf0df6 0xbac3af80e30a82)) (q (w 0x2b1c3aa813303ba 0xa8408287610c22 0x27cc32682cf0ca2 0x1cdc2ab40e38caa) (w 0x219c5fa838b0d92 0xa2c13e80e310ca 0x195439284bb05ee 0xbe0bc802f0c0e))))) (q (q (q (q (w 0x22b403684af1125 0x40c2cd428b82f2 0x2fd42938371130e 0xe341128cad10ce) (w 0xa2c25d802f01c6 0x1c942da860705c6 0x28843708a630caa 0x23d2017c179024e)) (q (w 0x23ba145c8d90ade 0x259c20942f797e6 0x1da408280e3064a 0x241c14b40e38d46) (w 0x1aa457b81030a4a 0x224c1c584fb0826 0x38c432886110da 0x1a8c38981790976))) (q (q (w 0x1c9416786fb0ca2 0x345c35943398caa 0x2cbc5f9806f0382 0x22d41508ab50c22) (w 0xbc171833910b6 0xb3c32a86510c9a 0x19d425b86ac805f 0xa0e1418762885f)) (q (w 0x115c36b8b950c41 0x11e62ef85e30bca 0x20240c144b78a6e 0x17020c1c86510b6) (w 0x303435488630b2a 0x22c468b85370aa6 0x38c11e88ad1152 0x77400d82eb052e)))) (q (q (q (w 0x11c02481330336 0x41455a87610c22 0x194c44782e30306 0x20143a586510c9a) (w 0x5e435182cf0caa 0x60e01781270986 0x6844148d2f1069 0x13ec22f423d833a)) (q (w 0x21b41028ca90826 0x216c43088551012 0xb3c37386a30e26 0xc940b9808a8827) (w 0x6c68b80490266 0x1d8440a88b51162 0x104c19c8611156a 0x1954328864d05c6))) (q (q (w 0xb8e0178183059e 0xb9c0ee819b03a1 0x7461508d090266 0x217c42e870310d9) (w 0xce62c489ac83bb 0x21a45428d2f10d9 0x26c2209cbf510ce 0xc041e085e31116)) (q (w 0x2fd41f587010606 0x2eda181c12110ca 0x1bc222fc42b177e 0x8b410444bd8782) (w 0x1a3407d819d0096 0xb9a104c0190ece 0x7a280c5271a2e 0xb9a04dc44d0136)))))))) (q (q (q (q (q (q (w 0x1954326839b1986 0x166e104817e8aa7 0x1404173805f13f9 0x139c10745d9871a) (w 0xb7c11c420f88ae 0x17c42d8cad06e2 0x21840bc81371762 0xb3c3288a211012)) (q (w 0x109a0bcc38d10ca 0x17c226885d012a 0x5fc42d878900de 0x1c240bc831102ca) (w 0x894167886d0ca2 0x39a0bcc38d1442 0xe8c32240e7863a 0x50c48f8cb50ce2))) (q (q (w 0xa8c0e0808b052e 0x130c02c8773094a 0x1a8c389880d10ee 0x1efc12586550e4a) (w 0xe6c3d3806f17da 0x8e6206887b10fa 0x20c151829902ed 0x1954326839b05ce)) (q (w 0x8ac11d8c24894b 0x5ec3488743009e 0x2c220bdc0fb0202 0x1fe03f817f00a2) (w 0x1e5217fc12505fd 0x21c2310c009001e 0x191643d88730816 0x12e233ac5bb1a8d)))) (q (q (q (w 0xc9c54946a789ce 0x21cc36c8883085a 0x220c298887e864f 0x200a356c8730f16) (w 0x1fcc3c087ff0a62 0x16745a08a728a63 0xc2a224c4490e42 0x194c14d89230996)) (q (w 0x197437c430b900a 0xf3c18581ad0b0a 0x2fd42b9857d0b1e 0x1b84531880910c2) (w 0x71643281cd038a 0x14641c5882f1735 0xc2e25984b10866 0x2a0408380ff0795))) (q (q (w 0x220c32284310eca 0xb3c37d88710db2 0x19544f98461092a 0x191621a894a8997) (w 0x2c0ae83e316cd 0x3afc4ed84b882bb 0x12cc3d38aa887c7 0x191c5ad85e31c9e)) (q (w 0xa84240851913a6 0x1fac3f887fb0ffe 0x1c6437387f70fc6 0x298c32a89f3059e) (w 0x1e9c46f46b18dc2 0x12cc03d8b49079a 0xe2c4808e4f0a32 0x21ec43f894f0e1e))))) (q (q (q (q (w 0xb3c38c86e710ee 0x1ace32a87250976 0x1ef436bc30b0901 0x1bec373838b141a) (w 0x1a8c3a582cf0e32 0x1c0e13680d88df3 0x3adc47c832f0fb9 0x31a425c85190e1e)) (q (w 0x194c16787190e12 0xcbe3518769100a 0xf740548cdd1491 0x1cde27f876c8e43) (w 0x1e2a3aaca490719 0x1db643f8c6b0ce2 0x1e2c3e6844102e1 0x18223cac87f1106))) (q (q (w 0x27cc2f1845719fe 0x10d40b8484f8caa 0x220c3c587cd10e2 0x131e263878490c7) (w 0x6ea435c2a108f1 0x1d9c38085e30242 0x19544f989d30542 0x6ee3fe86e114c6)) (q (w 0xe320ebc24b03ad 0x29c1c642198432 0x28e051838c814f 0x88a057c24b015d) (w 0x92c14842238496 0x85e10b838c8523 0xe3204bc0970719 0x2a41c6425f84be)))) (q (q (q (w 0x97612e838c8153 0xe32143c2870719 0x29a41c64893949e 0x236652a838c9157) (w 0x29fa46fc24b159d 0x2edc1c649078496 0x248e1258ba6922f 0xe32499cbcb0719)) (q (w 0x92c5af4957957a 0x25de5fb838c92cf 0xe32130c2610719 0x328c1c6498398fe) (w 0x1bce379838c930b 0xe324c5ccf90719 0x28cc1c6498f990a 0x265e5e3838c9327))) (q (q (w 0xe324ccccdb0719 0x34441c646db8db6 0x2676681838c9337 0x17a4cfce170719) (w 0x92c735405f8496 0x89612582249347 0x1c9a4d2cd530719 0x1adc1c647278496)) (q (w 0x269e1258ccc8d6f 0xe32056c0ad0719 0x2eac1c641bf837e 0xfde1fb838c9357) (w 0x20ca2d0c5a10719 0x51c1c648338496 0x26d6675838c828f 0xe32108c2110719)))))) (q (q (q (q (q (w 0xb41c647298e52 0x1d463a8838c805b 0x22ea32fc65f0719 0x35141c648bb8496) (w 0x26e651f838c936f 0xe324deca370719 0x92c4df49c395e2 0x152e2a5838c937f)) (q (w 0xe32375c6eb0719 0x9dc1c649c5994a 0x273663e838c84ef 0xe3205dc24b0175) (w 0x36c41c649db96ee 0x16e02d838c93bb 0xe32119c24b0465 0x15d41c649e197be))) (q (q (w 0x7e00f838c8aeb 0xe324f5cec70719 0x2741c64285850a 0x27be72d838c813b) (w 0xe32160c2c10719 0xa241c649f19786 0xd76125835c8513 0xe323b9c7730719)) (q (w 0x1de41c640938126 0x77e0ef838c8ef3 0x5e211cc2390719 0x26c1c641798496) (w 0x286050838c8137 0x17622a9c5530719 0x117c1c6424b8496 0x1766390838c88bf)))) (q (q (q (w 0xf82193c3270719 0xdac310409f813e 0x704136826886d7 0x20143558c0b0692) (w 0xc842b08598871b 0x146c22781e90b86 0x1586083823a87c3 0x2a44bb814b0a99)) (q (w 0x117c0fb8afa8b33 0x24d2310c3dd0a9a 0x1d8455a8ac7039e 0x1fac43d887f11e6) (w 0x66c40286ab0ce6 0x37740c88b3e8e43 0x1e746848ac70f86 0xd241a387210542))) (q (q (w 0x201435586a30d7e 0x743eb4721881a 0x12cc09a8461059a 0x1bc2a6839f10e6) (w 0x2ad408281210092 0x1fac43a887f0ec2 0x1a8c389880d10ee 0x1f5e20688050ce6)) (q (w 0x1cf435485950379 0x215c628839f127e 0x6c2a685250116 0x124099806f0336) (w 0x2ad408286110242 0x1bd2292c40d0ec2 0x10b432585511766 0x23f459a89210b82))))) (q (q (q (q (w 0x1d6c3a386a91af6 0x113c19086790c92 0x1fec3ff851b07f2 0x14943f187f70fea) (w 0xbb417587d70542 0xdac30385710e42 0x1c4c3708a1112da 0x1aac33986a30e96)) (q (w 0x3416786fb100a 0x1fac0c188748aa3 0x60e0c1866e8b2b 0xc2c337c07b0815) (w 0x1fc475f84810a32 0x1fdc3fa87fb0ffe 0x1c4c2b881830fc6 0x1bec37386a30e96))) (q (q (w 0x60e0068551059e 0xb9407c818f0f59 0xa04134878b0382 0x2014355834904da) (w 0x63c2ec876c8aa3 0x154417787ad0316 0x2a6c05486a30e26 0x1ae237ac1831442)) (q (w 0x113c1fc87c50642 0x12c4259851b057a 0x63c2ec802318a2 0x201432987130316) (w 0x288454d865513e6 0xbac35186bf04fe 0x3405486f5071a 0x14b22ecc5710306)))) (q (q (w 0x1aa4263865d020e 0x166432481ad15a2 0x113c1fc87a10642 0x1edc3d2851b057a) (w 0xe3417782eb0bb2 0x1afc370827f0dea 0x3440286530d46 0x14b60c180a90ae2)) (q (w 0x1ef415e818b0fb9 0x21fc1c682ef0a36 0x2014329852d11ba 0x60c0548571001a) (w 0xa5b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(6,114),(8,98967590600851),(10,657604719695413264),(15,8892267506061762740270),(17,106393515609144219029741656),(21,14161666199),(22,96768433127470),(23,8892258487313541898271),(28,1139543212648005808),(31,116011966996633),(32,139104395567159),(34,119307615756342),(35,265743168031678486),(42,1080984319642722416),(43,1558308699163549722),(44,14698537099),(45,1085497817961938990),(46,119860794843279),(47,8670987648569691291695),(50,9297717516134766993425),(51,131956093378672),(52,1139543211373093022),(53,14315231909132372639788),(54,139104395919438),(58,12322888955985366491143),(61,55497297305169081291326929475465396247),(63,100955857984391787460157451),(69,193132550029904561722414415878),(71,1085496717980836020),(72,716157013214765191),(73,1085458779393286190),(74,12766061198457352970266),(75,87420906364974),(77,1085481321462112302),(78,129203287711790),(79,129206509101195),(80,8855369480777396781102),(81,87420772081710),(83,113809051148334),(84,113810124955694),(85,8855491060922825105507),(86,62266173720758956741148718),(87,7600707155339020124207),(88,9335043406478376927403),(93,579418808837617502599097942063),(101,134700644655253),(104,103366643605651),(107,103366643761299),(108,927820691297132586),(111,20605366676720917908702815054700265506),(112,2080587798),(113,34760196338087698272370719),(114,65288783476244755810246792),(115,103907808591898),(116,94018043199622),(117,563012082338488349),(118,2121223766165842655979432094595885617087930002585692553222),(119,9298140885286065512464),(121,1450044),(132,14563565622),(135,116561924391106),(137,421967084667289578646179748031015021772834),(138,12987642854854053462032),(139,4243160996958571937803),(140,8634058125027579084815),(147,119860593377311),(151,131952066846832),(152,1080966172868739123),(161,222846737750257574251306500102),(162,594277112176858300195178733599),(163,10670751790),(167,19109680920556404512522981911174570010),(168,47521726409792739648291294692426006534),(169,981886983951794190),(174,129207314407563),(178,1288055334031802385),(179,31738066301526758991953954),(181,1441182120482643985),(182,1058448727440834699),(183,1080950781651681310),(184,68725986951197),(185,7583793169),(187,264949393471234821048244518918),(188,4888642602517810500999303041245215),(189,2150190451166623591223145204506647),(190,157232243359766),(191,157232243359758),(192,157232243326990),(193,76473413586228853502042158),(194,481935193277063238),(202,65288783372660314979041416),(204,752164366870962246),(209,4766876346794130171542959572434959),(210,873792345753075846),(211,873796743799586950),(212,1020096748289130143426336391202),(213,13578424996245335941165),(214,14905419600110310195234),(215,846785747436581176239911788595),(216,873797843311214726),(217,12987588811659330912368),(219,157240564899854),(221,2609486673101794648256746400310153915943804958),(222,1657386792527863825),(223,810742502202130478),(226,38882251633620000226278907387845099559),(232,421969244703354975981790823339307602886662),(233,3959816221),(234,11275657350),(235,11208278063),(238,76170369934084171735752726),(239,8670811918563824484383),(243,1058448728111824942),(244,62129386946608),(245,12987588811659330846774),(246,9335137998013873062076),(247,193520556802128),(248,1139543212648169641),(249,9002983986654507769990),(252,7870322672225898957079418149060642),(258,131955220480054),(259,10994520702001000833034),(260,2332739565541955787718727924113423),(261,10994736881380184383498),(262,102815948431406),(263,319902149271435890421924547341689542664206),(264,1139539913509019694),(267,102815813951534),(268,129205167022126),(269,193528073035868),(270,9335137998015013806219),(271,1787947744971800582),(272,4612136431718720839706),(273,1053936882281431087),(274,9335137998015013797935),(275,770195809891303502),(279,60149737269758787654810196241998233606),(281,1080977169931042863),(282,13355924648405873598509),(284,21376903659348400976158844068757473012347763384342),(285,1823976541990764550),(286,138554169499683),(287,56630151036942),(288,76473302833720013427794067),(289,15704891488),(291,51509958133621389988142747642973274122),(292,11437819058458974421017),(293,51512351762527464345837774439113285654),(298,491576),(302,97318255845422),(303,94019452526638),(304,765704855117422638),(305,481935743771099215),(306,20605062326672777517428756394535043100),(307,347),(308,96768164479022),(309,1139532216458084546),(315,8634058125025700208686),(318,76473450479735145279914129),(319,175929444196393),(321,276899940642670960994690236598636267796887114523009058),(322,132503701921838),(323,97318121644078),(324,1085495067505139758),(325,76170960229920369300398126),(327,139102919499964),(328,797231703320035375),(329,8744698040578771058832),(331,1841990940500246534),(334,64473846090296095888964230058988584994),(335,1396148323769171987),(338,20605366676720011140506098388642840607),(339,11289668611578937106450),(340,12322934001327489081358),(341,14315123814493904920648),(343,1134993977985597470),(344,12081062034),(347,175925618974771),(350,53330273763357),(352,102815008645166),(353,1585399020431212636),(354,139102986330258),(356,16443138194),(357,113259898937422),(358,5503500310),(359,428),(360,14026547292),(361,9335137998015014060238),(362,1139514620849135674),(363,6369444173129812637842476311650351),(367,15090724700481619345418),(369,927843785538019359),(376,58488567363354082089614506812867100697),(377,3154452505),(379,1134963185150214186),(380,1139513521471742109),(383,1288046537804488715),(385,4237645265776174821187930388118280944023420955),(387,1414163272303001611),(388,794823701362885652542287994922),(389,61151628041264717849776158832547536975),(390,1824012830304206920),(392,43433863667738),(403,57494222524722157626532268071169933338),(404,15839617194),(405,8634062628074497851475),(406,14351814606019314769930),(407,5111761497233135994677617039777871),(412,9334993863583336988781),(413,2515266397298923014271456770277404),(418,7969822165402928169010),(419,93698613920561147794612262),(420,458800),(423,76171182054745309906215003),(424,1441220604195176496),(425,21475328056),(426,960756330244797695202607726626),(427,76171182054763999657852959),(428,3579082731499056414794),(429,30239791308823),(430,1080925486978555926),(431,7140235196974780696416995202777146),(432,626470204061641928775583727810),(433,1288079526508879883),(437,1925315),(438,4132543599405718667321),(439,12322906976431257542670),(440,53331616178190),(441,1085496716705767618),(442,68726725247035),(445,107212048482320),(447,15906595021),(448,76171219020327889567080642),(450,53331616145430),(452,1080966169043075119),(454,5239393263330011832366),(457,8043492048107253538894),(459,1540294300586934294),(460,70730314890235468211355842),(461,2080555022),(463,981847946591199254),(467,1747451636638908488),(468,3925385819705789055910756245440643864077787163),(469,8080606260471344087182),(470,995414828620832910),(471,15637995654),(472,130307833077937),(473,76472638683373868250554515),(475,8892123369431062618246),(476,7158129427602614665262),(477,199018785882147),(478,1612416773058781282),(479,8634058125027579355278),(481,432375804153159702),(482,34156139364758386114945066),(485,16617317566374991287677719870519263238),(488,12175256455500821782538),(489,262473514573408822846990909450),(490,3925396716716939097659451161463684616247590943),(493,9335115471219307643074),(495,11437499269896189689875),(496,2256068410177738950092497929421777922392305805113181003822),(497,76171182054774997659688990),(498,995415378242396298),(499,1053955576194228362),(500,1053962173263995018),(501,4612203994514123972650),(502,1630361895557537869),(503,470969905621178988249440804485897151242255),(505,193140106259071069617402273802),(506,1396207697397170198),(507,1058448728715903022),(508,1855545175393804336),(509,4126125166682962754164105734556009662746296354),(512,76473413581743948660539586),(513,8892285520462151696560),(514,1441254145809711160),(515,1441220607818981405),(516,9297870644017105330206),(517,12618090917005437296662),(521,76171182126821593695305775),(523,1504246261309063238),(524,1504246261309063182),(525,70730204160226479834251398),(526,1504245711217672206),(528,114363102478536),(535,555357440132532991673537230454041986007074),(539,508963388043436046),(545,1837523629186318408),(547,954878033860771985),(548,9335137998014544208066),(551,491568),(553,1751918947952836614),(556,2535548817784198423388617124937762),(557,63228496027733),(559,932356184949768238),(561,465525387689567027416577501579270093455375),(564,11843796068308831895574),(566,14631469267),(567,119310703411353),(568,14228807826),(569,995414828553617550),(570,12618554814705426956343),(571,986403230916870298),(572,7505118023555179703296150748282930),(576,62128917250127),(577,98968060395688),(578,9335038905077571535002),(579,8634062628074497917066),(581,1085484072456282306),(582,8892375600152152965314),(583,1085497266461343889),(585,936862531476611143),(586,203417369329699),(587,8633913987295756763182),(591,13355960682153647882282),(592,98967590625448),(594,19109822904840388723010964683852341270),(595,886458763679755531976452726806),(596,113260301582358),(597,188022394503190),(598,188021991850006),(603,61481926848964032129402066930538176562),(604,6510313552),(605,24025620515),(606,914293953456300074),(608,986399382491603098),(611,126039851265290377382780954),(613,41875103942605961540012646663029473335),(614,1558296054712647754),(615,6510280784),(616,1558296054712582170),(617,1558295504352788506),(618,9335115465721481019453),(619,76473450484238745914065041),(621,1053958324973297819),(625,487302960712060675306353483506986502111266),(629,128107064975562),(634,10551902445167423250458),(637,1585335794821357645),(638,101716369694873),(640,93699351326417599825436694),(641,8892393609601316167726),(643,7600770183187707256847),(644,71032472508618835846717597),(646,14942272545964605792262),(647,98967926169768),(648,1139543208419901470),(650,563013731606028348),(651,1540284404378034201),(652,1585329197751697487),(653,6368961373795883984928796530057262),(654,12323479003402921959438),(655,4237311745521495003116912528462460427499331618),(656,12765628834200420605963),(657,4243233078743476396079),(658,18582477202176396544690964892760503448096312074320172644892703),(659,43433863667734),(660,960673812940915499691307376719),(661,9774940824157369249809953751065154881345405730826),(662,626470204098481358876885573678),(663,247603725516224686323537100806),(664,871585958838962462137424551966),(665,123323420671525002857349199),(666,76473450295069967499272345),(668,503638508409663170661393010583121042931746),(669,76169189527141825707958298),(670,8634058098081557733406),(671,9335137998013537468494),(676,98967590600871),(677,1085466478256726062),(678,8670956116774357254286),(679,17531121683048928624328710),(680,460561754654875399353170059310),(681,6493501639416145502230),(688,14942110416377483509770),(690,16616546745664767841152857628687286278),(691,1621357445551554600),(695,37783175091530654948974638),(697,517973337956999210),(698,716157013214765102),(706,255045873156951779398740230154),(714,9334980345085456965690),(715,13429734148749316948012),(716,8670956116772008468526),(717,5801053904892124562023781876580375),(720,8670987630975223283758),(721,2150183024433192946639856491315210),(722,1139539913509134509),(723,3691241486),(724,1058448727105191982),(725,981897976182669337),(726,1080994218401956027),(727,15089589791726120427526),(728,1135037413930401964),(729,9298240006267967209642),(735,17115838832783799473107897694283849746),(736,1657386792527921200),(737,1657386792527724592),(738,1657386792259289136),(740,794795288396265130347641397279),(743,37480722140563735369343010),(747,1080977167112478808),(752,7822351843439410290830),(757,33853944816845430664527916),(758,1675407238955171892),(759,8855419053355559485469),(762,43433930907679),(763,62265066808017147323080719),(768,14351922699557398528015),(769,1085460979356147758),(772,58830449360938),(773,111832242766699426004688923),(774,122414291183444772698447894),(776,11437499272096353927199),(777,1711436585663037500),(778,65892287042749350055206967),(779,927827290380279867),(780,12987070839973862924367),(781,927848736225615887),(782,97316980391991),(784,6369258513561415091572499624189998),(789,411077715827796721407849408258558233034758),(790,9298145413631751454874),(791,37782916774058281973399612),(792,4612194984015663063088),(793,563013732344275036),(794,4612167936025190154257),(795,360331405596942367),(796,30790016974870),(797,14161445043),(798,14942074387581001416719),(799,113813010628742),(800,14351832620417824284678),(801,14315123789751604543522),(802,563003285842812945),(803,13355924648407215857675),(804,15089887040847405711394),(805,113809185431598),(806,3449143),(807,1085481323139809415),(808,3514655),(809,3547451),(810,420),(811,424),(812,128657693171867),(813,113259361591322),(814,14942272559708702466054),(815,9335137998013403193390),(816,3186971),(817,827020117203327869744820748302),(818,34155844189827211689476125),(819,517970588104065103),(820,175925820301337),(823,31243321878943209113226972592949458249983155691554),(824,1585329197751697425),(825,3547423),(826,114852565058365539849044017),(827,12212194965348715659298),(828,14794739135668052885538),(829,10402324511),(830,130869909538296972991258638),(831,32156760415885819592554071804247473652579180855302),(832,91282754872004453815599118),(833,111833681932502646108471351),(834,3186987),(837,270242369075757094),(838,517946396431958042),(839,1053929182008328222),(840,463901001343385614),(841,24181431311148993462222862),(842,3547439),(843,270242369075757070),(844,2271877479334687806636249575604240),(845,3186995),(848,7583760431),(849,413),(850,2332742053813708535521707353694234),(851,14831853648),(852,1837523630058840140),(853,3547447),(854,871585958838962477530587340858),(856,39881586467482247743871269060022296606),(857,4868288392391880323576300313198647),(858,450385803542257681),(859,128104917188654),(860,247613398103517349159771635746),(861,6789090952341407989849),(862,132503030603822),(864,13356005718149585920045),(865,270242369075724302),(867,3547457),(868,517972787932479526),(869,1288072927828500487),(870,15052993577442152669209),(871,3285353),(872,15975330753636013957137),(873,711649014735487006),(874,143617366974359995321851920390),(875,7464798344880947003146503763738703),(876,9298140900129472380986),(877,8633913992795328143406),(878,247605539200129040543652315146),(879,3383631),(880,416),(881,9298212941231439978587),(882,3481935),(883,3514703),(884,63779392733266),(885,581891969423452990986741465134),(886,68727262249052),(887,53332421509149),(888,517972787932512298),(889,932332544376094766),(891,4243188036700694315030),(892,594257161949301555580616958007),(893,3514711),(895,53175245827228865514298211171722969094),(896,13356005721448725102666),(897,927838839681441834),(898,1139542662825083061),(899,26391433527334),(900,3514715),(901,12765628834750780792858),(902,265738769448296462),(903,8855364999164914704442),(904,6936818043812565958802),(906,1585399019894177846),(907,13577366650333239713809),(908,3514721),(909,436899747497205791),(910,1548336),(911,1080944184179867760),(913,1139540460647653546),(914,3449191),(915,8633918497493259206703),(916,9335137998015013806126),(917,1625818158386462726),(918,247613398103517339262421909510),(919,4169414546461900922894),(922,990912328639144095),(923,14020088505352818483229),(924,481918149437308975),(925,76473229105281717518114969),(926,8855419042361449373723),(927,1360130521329647633),(928,492749472668207996622193929398520897667106),(929,463901001410535438),(932,986341650613919766),(934,1085489020795371696),(935,53332421484570),(936,623994626214584608231733461038),(937,517972787999858726),(938,936862535503831086),(939,175925551767569),(944,157233854013466),(945,594281945260685584498571010096),(946,68725987041368),(947,517946946456313882),(949,129207784661197),(951,50031738740758),(952,175929444204591),(953,579412158527719138723633553430),(954,70730204155700334916419614),(955,1585320401255915597),(956,716150961068163088),(957,170158797759894530105953503904390208618523),(959,8043483056850581823504),(962,63228093358106),(963,936862535235395729),(966,50029859618835),(970,76171181910632320853614650),(974,175925820325917),(979,517972787932028935),(980,9335137988668561154249),(991,58830448975883),(995,481941791085035599),(996,139102986404021),(1003,39881606752370150358963010122562330670),(1007,986372987299758102),(1008,1360118426701742121),(1010,83568857047111),(1011,1080977170938175569),(1014,990912328639144093),(1020,842268248410013742),(1024,86867861258262),(1026,432),(1027,13651153627726985224245),(1029,80273610948662),(1031,837749804301860922),(1033,104580717454789895864631322),(1035,927821796849270862),(1037,981864992377716826),(1039,986391134678106271),(1040,68723436609561),(1041,132505111175214),(1043,12987642854854590472272),(1045,1134992878205673552),(1047,1657386792058101839),(1048,9298086840444423774296),(1049,8633923006042299793455),(1051,1135006073687965820),(1052,1139532216457232412),(1053,102260487618618),(1054,11807051246232075173935),(1055,10552596058882324152351),(1056,10552019549200142417931),(1057,8043708243432174264408),(1058,481917599077490714),(1059,138550947807286),(1060,3858174576816157536475397603896128374485172230),(1061,139102919286941),(1062,3624255518),(1063,66194370739048437453832234),(1064,1058470170803527726),(1065,1135026963468648478),(1073,76169927532035308604104762),(1077,61481926848964032129402066929933836343),(1084,76171182054748605286670366),(1088,3800385095994014294027),(1091,539769060099315557196938428422),(1093,986399379404070995),(1095,72543149947068088371052575),(1097,130303738888238),(1098,32705024531995669733905106676272539081065416425503),(1101,594245071879327059109264850984),(1102,560804450630305898493323788691621766316038),(1103,563012082338594875),(1104,53332488609809),(1109,932356186828955694),(1113,1053962167357694002),(1117,8634062628076712517679),(1121,103367400792108542334525471),(1124,60150082112818358962683669295539879970),(1128,166029410197518),(1131,98967590600806),(1132,93469830922286),(1133,856740954015643720688437813274),(1135,851278747340455983),(1136,1657386792527724591),(1137,8855148803293056827422),(1139,50032745373715),(1142,76171182000705413717958686),(1147,7342856270845887760129676859498592),(1149,3579078221298399395855),(1151,2028377149487147582856308617043978),(1152,12322934004627232383050),(1153,202317723639856),(1154,113813011112078),(1155,1053958323831988271),(1156,3383583),(1157,2629919),(1158,4026982425),(1159,1139531115805499549),(1160,1058459725644046478),(1161,5111677286176934997575028611407918),(1162,123323420671525002857357391),(1163,93468018917422),(1164,11585037196439035723821),(1165,8634004031248475471914),(1166,70730204155676696490369066),(1167,8633913959253377761318),(1169,8670987639222432776239),(1170,15052993573043636371527),(1171,8855148803293056737310),(1172,7464206541237453734074509424951330),(1173,61479310108603576808765418594160222242),(1174,3481959),(1175,108207494769468566795665455),(1176,1360219032015683619),(1177,70730204160225929273098286),(1179,981886983817855034),(1180,104580717454789895864975386),(1181,8892285520461749043342),(1182,11142297321521979711530),(1184,8855419025868775497821),(1185,156546505979483799592708013790430285086726),(1186,120906233110587044828446770),(1187,1585329197751664657),(1188,9297807599672589295695),(1189,68725987041360),(1190,2028387053007461865898507810070534),(1191,1080977172749549626),(1192,563014282167197776),(1193,1139513522008613021),(1194,76473192157763569783898250),(1195,102814673100846),(1196,7490080713748104462364),(1197,1058466323049865370),(1198,1139543212648317130),(1199,1139513522008596634),(1200,4243233054552609906714),(1201,4169401060405050540079),(1202,79721438347288),(1203,76473192009122788559372335),(1204,3383643),(1205,86446867058562760347934751),(1207,15975330754186642186254),(1208,13651644576718465384498),(1209,128650578780256),(1210,981847946591395871),(1212,1134987379708313724),(1213,80273610948704),(1214,1139531116141191322),(1215,13577366650333239574575),(1216,3481903),(1217,71032730812578761746235438),(1218,58639839069339032612814894),(1219,13355929156955920621615),(1220,14765744323),(1221,1085460978416599086),(1222,103366643884202),(1223,96767157788718),(1224,3449175),(1225,932356185352364078),(1226,6442917913),(1227,936862535235395630),(1228,936862532081082414),(1229,846779545893888046),(1230,66195846802871445372493870),(1231,71335294263840300300902446),(1232,9298140884736309698590),(1233,5132029044302060202455005937057839),(1234,1058470171943985198),(1235,1053956123802296367),(1236,3416445),(1237,1058449279075696686),(1238,9335115465721481019580),(1239,986391133402873998),(1240,14020088508102268911676),(1241,842260551895662682),(1242,1062978719843835950),(1243,1085460428459401262),(1244,66195846811884692343840814),(1245,3416411),(1246,1058448728581586990),(1247,131951059501103),(1248,13423403142),(1249,716157013416009774),(1250,1103511113872875566),(1251,138550948626493),(1252,8389001245),(1253,102265051201597),(1254,113812003971118),(1255,15089945614031377539106),(1256,1135035759427665981),(1257,8633787858466026315806),(1258,131951059468335),(1259,11807051246232075632688),(1260,981870487116439579),(1261,9298240006267967332398),(1262,932341891030114350),(1263,8855414550312466382990),(1264,129205704024110),(1265,138553096110173),(1266,131955220938833),(1267,131951059410991),(1268,131955691233424),(1269,7158178967747667476526),(1270,932336942758183047),(1271,7637668199130117226542),(1272,8633913992795328397358),(1273,3449203),(1274,13208332681418425950255),(1275,132502963200105),(1277,1135028614817284268),(1278,119852807610407),(1280,102816753819802),(1281,93469629595694),(1286,1540284403572727833),(1288,3416435),(1291,10201784459),(1292,716157013348958347),(1293,114363102060679),(1295,70730204160208885702017159),(1296,227),(1298,129207784136843),(1299,1058466322848465038),(1300,8892393606303452627088),(1301,129207784562827),(1302,1139543212648317098),(1304,113813212414094),(1306,309519770017737200168606097422),(1309,139102919450829),(1313,990912328639144083),(1314,139100771688618),(1315,3481963),(1317,68725987016733),(1324,120410617782426),(1326,11585073225236054728730),(1327,7157994304219489812526),(1329,3416427),(1334,1103503417425625244),(1335,5866744739803985289270),(1336,1139539913039519898),(1338,648548036309671951),(1339,6936818032266620067982),(1341,134702725243050),(1344,563003285842837578),(1345,130304208887976),(1346,1053944571010342955),(1347,175930249510941),(1348,986391685037965471),(1355,120410483581133),(1357,1139539913509298381),(1358,13577312604388663763017),(1359,114363101986891),(1362,1711543788650594357),(1364,284756435243629658348332335110),(1365,14315123789751940145186),(1366,175930249535544),(1367,932332544376094859),(1369,9298244509318241714379),(1370,157233854013454),(1372,114363102478471),(1373,175929444237359),(1377,891425031278863905493223014470),(1379,1396146674501828639),(1381,8634062628076712550547),(1384,981868287690743863),(1385,1441214006856900633),(1389,15089999657227509891106),(1391,21475328048),(1393,981886983818403975),(1398,1139544862318485692),(1399,14905419600110645796898),(1403,1540294299177181203),(1409,1139544860908806301),(1410,12322888965331215327246),(1411,9298240006267967471818),(1412,12322934001327489499150),(1415,8043483057952845250653),(1421,287),(1422,1288079525166899231),(1423,986403780672577695),(1424,111225787599529900205940815),(1425,120960977633482),(1428,9298212975317508284491),(1430,157240565096479),(1431,8389091376),(1437,307042983687456028022492430370),(1440,132506990485703),(1442,102816485294234),(1443,98967590600758),(1446,927828391099752463),(1447,130305953980587),(1448,1630397080533745738),(1449,1378133375638200343),(1451,1085496717980950733),(1452,1585329197751664719),(1453,1630361895557636173),(1454,13318999609771288756258),(1456,8855364983772758269967),(1457,1540287703315791951),(1459,120410080493714),(1461,102815746965650),(1462,117112015798416),(1464,175930249535536),(1468,131955220676679),(1469,8634067138824843673804),(1470,10604036119),(1472,1139544862318362829),(1476,139102986395829),(1477,103366643843242),(1478,120960977633355),(1480,1612416766616059942),(1481,765690008891220007),(1487,9298240006267967594703),(1492,1540344332862292050),(1494,112443752373284640605765714),(1495,1103511116020621519),(1496,981886976972283931),(1497,1058466322915647630),(1498,986375739837407374),(1504,120960977551507),(1506,120411087610010),(1508,8634058125027579117706),(1511,8670987648019868237962),(1513,28723388447),(1521,4243165518151660650518),(1523,109417084915129651072598090),(1524,1612345298024603689),(1526,1053944575104409658),(1527,873796744135131270),(1529,68723436568618),(1530,128650578780214),(1532,941366128016760879),(1533,91277847448039477437923375),(1534,927825092632322126),(1535,1058470171944542378),(1537,1837530227665338408),(1538,11031603344631304355874),(1541,11437499272096421175334),(1542,29922832695026112912244742),(1545,128653061865561),(1547,986404327542382734),(1548,1139531115805270173),(1549,113808983597131),(1551,6442836007),(1552,9298244509316563935374),(1557,14564253830),(1558,11879292957),(1559,132506990543049),(1561,927828394320977935),(1563,1135039063197065312),(1564,1540279456575709215),(1565,138548934869053),(1568,1085496717980688557),(1570,837768498281513018),(1575,138548934918205),(1576,24832065637),(1577,810742502202261534),(1578,9298244509318241452204),(1579,842260551761551502),(1580,111834272372443586052374544),(1582,986399381686542483),(1583,102816753819818),(1584,111834272372451282633768990),(1587,1080977166776803345),(1592,8634062630277010899082),(1594,1135039059975733295),(1595,8043492053604811366447),(1597,9335151511563211866284),(1601,8855491084563197567006),(1607,1053921485226065969),(1608,8892141388778314014750),(1609,139104060137653),(1611,6510313560),(1614,8634058125027780444298),(1615,1135039612953428137),(1616,10201383001),(1620,1080977166776803382),(1621,1630431714076123171),(1622,927828388281180175),(1625,120410617364573),(1626,13208386729564038815782),(1630,7600761199081552486428),(1632,13208337187767436369967),(1634,9298244509314483322985),(1636,138552290541639),(1637,70730204160226477888061574),(1642,247606446115881703097323814922),(1643,1085481323139948679),(1647,3758481425),(1648,12618554794364461842454),(1654,124806650757288),(1656,113260301443102),(1659,990912328102273181),(1667,1058466322915647688),(1668,11437499272096421175318),(1669,1139513522210095258),(1671,1053941280395296874),(1675,113254932537383),(1680,981897975645864011),(1685,10604445719),(1686,1085495067438088337),(1688,1396146674501730335),(1703,747805852612901954708832616486),(1709,1058466873409659027),(1715,53330340937759),(1716,1085496716705767594),(1717,1085496717511073962),(1725,112443752373284640605503538),(1726,1099010814726447257),(1728,68727060521007),(1729,1612416773058781222),(1730,108816532138533191453835302),(1732,6288294709540321106910483858055195),(1738,13651108587333000847410),(1745,123323641973908741550309414),(1746,59485224696296469153607600217912557602),(1751,9298001285247925452954),(1753,1049437680767467574),(1755,3288653839),(1756,936862535503691847),(1760,1135020366264647741),(1765,157239759790111),(1771,83572547854352),(1772,132505044066449),(1775,7583793199),(1781,1135039057962598461),(1786,119852807479319),(1793,9298240005716868702286),(1796,1139540462795194525),(1797,1080962878159519856),(1800,936862535504150543),(1806,108203104088588605979025455),(1809,86447494243346119557873678),(1811,9298239962829606887517),(1816,9298140900131283918875),(1823,1080947480969617497),(1824,8855328947281171587153),(1832,1360149213027319846),(1834,932356183070220359),(1840,1080951331475030040),(1841,12987016787981838704669),(1846,76473450416684750496833712),(1852,109412029908202684592807978),(1853,1085481319381712967),(1856,13960339651),(1863,114856807863553935649718301),(1866,58639506901844915670564998),(1871,6862904954079951667249),(1873,932332544376094855),(1875,856730678146176996341057290266),(1878,12765561280206010277919),(1880,72846451538343741617324062),(1881,1932106369059225679),(1885,1139543212648112304),(1886,87421711286296),(1887,8855364983771751915550),(1889,79167991635984),(1892,138544572727350),(1893,131948911910951),(1894,132506990543017),(1902,1080978821413699752),(1917,1504317179809054790),(1918,1558308699096301594),(1919,132503030800430),(1924,85768349917243),(1928,1099005866924220569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577855 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ed4227818b1e11 0xe342ecc2ef0a36 0x2a42968875118e 0x60c00688050ca6) (w 0x19bc28c452d8ae2 0x21c44a7835f0e1e 0x203443b887b10fe 0x1bec37386a30e26)) (q (w 0xaa43bc435f859e 0x302c1c682811b6e 0x201435583491a12 0x156a154c2cf0dce) (w 0x12bc24e849b068a 0xb740c789e5099e 0xb7617486550e4a 0x297c34681211385))) (q (q (w 0xd165c98bb503ee 0x22a430b851b089d 0xc2a24ec8050ca6 0x1d2c38982dd0816) (w 0xb3c37d86e70d46 0x146c0d4430b8902 0x1274417830b0976 0x1a8c3a585710316)) (q (w 0x195439288050ca6 0xc2e00682a90542 0x1be403d84c50599 0x120428c838b1202) (w 0x1edc3d287b10866 0xaa4177830b0f72 0x1a8c389800d0ae2 0x2b8a154c2cf0dce)))) (q (q (q (w 0x270c173818b068a 0x28c3de838d05ba 0x23ac5bc871f141a 0xd7c15082a9025e) (w 0x1aac006809d0ae2 0xaa616786fb100a 0x17641248ebd0809 0x14b41548875118e)) (q (w 0x201435f86ab0ca6 0x341b585710d46 0x20c31541838306 0x21cc55a88e70396) (w 0x1a5440687eb10f6 0x18aa124c8050ce6 0xb9c14f819d020e 0x232a154c1cb127a))) (q (q (w 0xbf415442dd8726 0x377c728824905fb 0x2014355869504ea 0x5143ff42498396) (w 0xd1c17682eb0492 0x248c1e082dd0396 0x3402f8a2b18a2 0x27cc40286ab1442)) (q (w 0x51620681830caa 0x1d0c49e804b0b45 0x14e2124c80d10f6 0xa8419082a9104a) (w 0x9fc35082bb0492 0x1a8c35f82751bbe 0x27cc40286ab0d2a 0x4fc22942a98caa))))) (q (q (q (q (w 0xa7c0fc84c7002e 0x3b2c460871f1816 0xaa4416812f10fe 0x288402f809f18a2) (w 0x1a5437086070ae2 0x19544f988050d56 0x4fe0c18145001a 0x5162a385410bbd)) (q (w 0x150c46a8cc11151 0x195439286070552 0xd1608384528617 0xb9c0fc8881053e) (w 0x22c40988c0b068f 0x2374475887f1d96 0x1aac34a830b105a 0x15c409f800d100a))) (q (q (w 0x25c3c541318306 0x4fe1a485510502 0x1d8400d819b1299 0x9220c1cab50c22) (w 0x9d46ef827f05d6 0x1afc43b887f0712 0x92640286950d46 0x21bc3f587d705c5)) (q (w 0x3a7c3e6430b90ea 0x1a8c35f8a870692 0x62c0c7879486bf 0xc2c1af82ef0f5a) (w 0x4c443a888310fe 0x190c320859a8617 0x11c118831f0202 0x20143398d670692)))) (q (q (q (w 0xa8432a89f3028a 0x11c1758524808f 0x228c47c82e304fe 0x15bc401883511a6) (w 0x19cc35589f3028a 0x201432a86bf0e96 0xa8409885710d46 0x62c4e3435f8616)) (q (w 0x146c17787c1089e 0x1276054838d0ade 0x194c1af81310ae2 0x19544f98145100a) (w 0x1e7a262c30b0542 0xd241c68281012e 0x120428c847d07c2 0x23bc47c88b50866))) (q (q (w 0x514262856f11a6 0x1c4c3a5865313e6 0x15c435188050caa 0xd7c18582a10262) (w 0x1f404185648617 0xc8440188351c46 0x1afc55d8d8104fe 0xd7e40286730d46)) (q (w 0x17c1af83570ffd 0x27cc0a28a210262 0x15c412482a10caa 0xb8c20487fe86bf) (w 0x9240988c7506be 0xaa21afc5710616 0x19544f981451b02 0x39844df438d8542)))))) (q (q (q (q (q (w 0xe3447c83251042 0xd7c2b882490262 0x82407041318616 0x15bc4018e231c62) (w 0x195433989f3028a 0x200a104c2a1100a 0x926402867312d6 0x256c270806f041d)) (q (w 0x9a2107c3dd0a9a 0x1884407826d006a 0x289c4e38159089e 0x27405485990a9a) (w 0x1ee204ec8050ca6 0x32185c797031e 0x48410741318262 0x21bc40286730ec2))) (q (q (w 0x103454d853e841f 0x2a0409c83d286bf 0xe9423087610962 0xd7c44186d90eca) (w 0x21d43f5820f10e6 0x4c42b8887710de 0x28844028673081a 0xdac29f8248841f)) (q (w 0xd7a124c40d16ae 0x15bc124435f86d6 0x28841af85710412 0x27cc15081450262) (w 0xcb414e42498caa 0x23143b781cb00fa 0x200c41a88ef1c46 0xe942f3851e853b)))) (q (q (q (w 0x268442987650a2a 0x198419681410fea 0xb9c32180bf02d2 0x1d9c30a8307033a) (w 0x72c137827105d6 0x2cbc556832517e6 0x92402f829d18ee 0x1afc10782a1028a)) (q (w 0x19cc34a86a30ed2 0x27cc40286530d56 0x4c4510835f0caa 0xf040788be28283) (w 0x265c3aa86f30706 0xc9c276842d0242 0x1c2404e88730db2 0xd7c441886f059e))) (q (q (w 0x12c43bd409d9442 0x1d941d284610f0a 0x17c43986d909da 0x21dc43a8883013a) (w 0x28841af840d0ae2 0x127204ec1410262 0xa840a288050ca6 0x45a107c65513e6)) (q (w 0xa7c083845303fe 0x72c60582e703f2 0x1a5441a88ef118a 0xa840a288050d56) (w 0xd1208bc65513e6 0x93432182e7017e 0xbac3b38307033a 0xc945f9826f04e2))))) (q (q (q (q (w 0x17c08b8b2f155a 0x2741508145041e 0x15c4510835f0282 0x1aac35186bf0262) (w 0x19544f988050ca6 0xbb417e409d801a 0x113c1a4893d0576 0x50640286ab0d2a)) (q (w 0x11141ec899f0ba5 0x1624317420f8b3e 0x9262c385830782 0x12bc2378d2b0ded) (w 0x16042e58992853b 0x26e35e809a85fb 0xbe43a802f0fd5 0x143c18e85f115d9))) (q (q (w 0x7dc75d83051dfe 0x2d5c2ce8a2d07b6 0x38c469432786d6 0x15bc45a8803106a) (w 0x194c4f98145064e 0x28842b888050caa 0x4c404e802f0542 0x15c4104802e81c7)) (q (w 0x4c451080e305a6 0x3bec61740e3813a 0x16744ae83db0782 0x218a104c36b16ae) (w 0x1eb4104818b031e 0xb3c37386fb141a 0x21d443d88710716 0x4c40718a21013a)))) (q (q (q (w 0x27cc0a289128413 0x1f021a2c2a10caa 0x33243cf8a0d031e 0x15bc46988ef00ca) (w 0x27cc1938145068a 0xb3c32a86530df6 0xa845108571100a 0x38c04e81310412)) (q (w 0x826265887280cb 0x194169887710ea 0xc9e04e81311442 0x302c19081c70c91) (w 0x1b34177890d0cd2 0x201435586a30d7e 0xa8432a89f3028a 0x1f040c7894887a7))) (q (q (w 0x234c47788c507a6 0x27cc0a2856f106a 0xc9c1508655068a 0x2742b8806505a6) (w 0x3407181311442 0x72c1a38aac80cb 0x1f8c3fd88030fe2 0x1aac34a86a30d7e)) (q (w 0x41412540e3900a 0x201435584c301c6 0x92e0988225013a 0x514125812701c5) (w 0x19544f9802f0542 0x4c45108225013a 0x12c41b640e380ca 0x2aa41368b630692))))))) (q (q (q (q (q (q (w 0x157c21684310baa 0x13ec20b80870102 0x220c1c5823f1982 0x203443b887b10e2) (w 0x1b9c35187130b6a 0x195439282cf0df6 0xa7c30081f88497 0x23bc0e5823f1816)) (q (w 0xb9a193c8b5106a 0x934577829f0ac2 0x2cbc175819d03fe 0x5141938aad17e6) (w 0x1a5435186bf0542 0x19544f988050d56 0xc9c1258874864f 0x2740ae89230782))) (q (q (w 0x1940988a21044a 0x21dc10440e381c6 0xb9c05f856082bb 0x7fc126876715de) (w 0xc9459782eb033a 0x45c0a28aad17e6 0x1a8c35f815d0542 0x19544f988050d56)) (q (w 0x2bbc083865c822f 0x2cbc17382eb0ece 0x307c1508aad064a 0x207446388d3116e) (w 0x1afc071811710ea 0x27440286ab0d46 0x1940988a21044a 0x66c0894065801a)))) (q (q (q (w 0x302c190831f03b6 0x201435582550692 0xa8432a89f3028a 0x194c16b8350813b) (w 0x38e19286c70d56 0x1702089c44d0f0d 0x27cc341411784ea 0xb8c3f541318caa)) (q (w 0x564379415d90ea 0x76e082877282b3 0x1fac08282390ec1 0x2014339887f10ea) (w 0xde41b041ff80ca 0x76e03281da8413 0x12640e985bd0aad 0x142c25c8c970f86))) (q (q (w 0x1ffc392847909ce 0x19544f989d30bc6 0x227c27381ba8473 0x1ffc11c8803064a) (w 0xa840ed87fb0fea 0x6ee032805903fe 0x1943fa86b10ff9 0x2d9c0318a0283ff)) (q (w 0x1bc09081c10016 0xe6c3b0861103b6 0x57415081ff020a 0x201435586730376) (w 0xf040fe849e8377 0x6c31f856503a2 0x1d84308806f026e 0x1aac3398105156a))))) (q (q (q (q (w 0x5143708a63100a 0x76e32a89f30542 0x1b040feca9d08b1 0x200c641889f0bd2) (w 0x1fec3fa89d30d1e 0x14dc3608d7a8473 0x74417587590aca 0x1d845638641026e)) (q (w 0x1aac3398105156a 0x5143708a63100a 0x92e32a89f30542 0x1afc11e827f0472) (w 0x1b8453186a30e96 0x19544f982a1028a 0x1d742f642398516 0x30e423f87a70a1a))) (q (q (w 0x4c455a87610532 0x19cc3038d9508c2 0x27cc16786fb100a 0x2fb443d880d0caa) (w 0x4c6439806510fa 0x1b64380864b1835 0x1fac09888830d5a 0x2fb443e887f10ea)) (q (w 0x1b8453186a30e26 0x1d9a098c1bb00ca 0x1d8c39e88c9069a 0x298c41688eb11e2) (w 0x27cc15081450dc2 0x22fa16bc0650caa 0x2c7400d819b0496 0xb5c13f8ab50c22)))) (q (q (q (w 0x1aac33986a30d7e 0x31843038065100a 0x27cc09882a10376 0x8e2125c0650caa) (w 0x8f413f81db002e 0x1a8c35f828b06ae 0x92c09881bb00ca 0x76c43c87f483b7)) (q (w 0x4c60dd81310496 0x6ec098812703fd 0x20ec24c86e8824f 0x10a4302842d0bca) (w 0x157c1c187ad097e 0x1b2417482ef021e 0x70409f8209196a 0x16405484971476))) (q (q (w 0x21ec43786550e4a 0x19443f887d17da 0x1acc4384131824e 0x4fe43a806510fa) (w 0x113c1a486ef04c9 0x163c2ab85b90b6e 0x7dc1df85730706 0x2a4098887304ee)) (q (w 0x19543928607027e 0x2fb443d8877101a 0x9fc43a812710fa 0x19435186bf10fe) (w 0x25c22f813e8263 0x1c043c581f70782 0x4c4441871707d6 0x2fb443e887f10ea)))))) (q (q (q (q (q (w 0x298c351874b10f6 0x4c609380650dc2 0xc8c26c84b712b1 0xd43b388ab1396) (w 0x1bcc4f781210296 0x70417380f102b2 0x1aac2618059092e 0x19432a89f3100a)) (q (w 0xd6054840d0542 0x48437980330835 0x9dc0fb83bf0d1a 0x1940548035027f) (w 0x19544f9886a806b 0x22bc36b88e882b3 0x1d2c38988cd11e2 0x130c16786e70d46))) (q (q (w 0x126c15f8d088377 0xe94186875d1af6 0x139c25c8c9707da 0x178c2ef815908f6) (w 0x1b8453188050d56 0x19544f982a1028a 0xa0418541db8c0e 0x27445681a905de)) (q (w 0x76c0d0853711d6 0xbac49541a18d46 0x142c41c840503a6 0x2074467897302b2) (w 0x1a8c35f81bb0342 0x19544f982a1028a 0x4c401a860700ca 0xc7c2974159824e)))) (q (q (q (w 0x66c0e780c304f6 0x302c684834904aa 0xa840a288050d56 0x1afc13f865513e6) (w 0x62c3ed41a18d46 0xf4c33287bb0377 0x23c445788e9117e 0xa840a288cd1052)) (q (w 0x25c20edc65513e6 0x1d720ffc65513e6 0xbac6bd84b3061a 0x14643238b5b0342) (w 0x177c23d81ff16b2 0x1a8c38985370bc6 0xa840a286e114c6 0x24920d0c65513e6))) (q (q (w 0x273c3bb818509d2 0x22f417584330a32 0x2742eb88ad0352 0x1a8c38981a1104a) (w 0x19544f982a1028a 0xa0c47541a183b6 0x1b845318725105a 0x19544f982a1028a)) (q (w 0x232c6ca88b683ff 0x5640ed81ff0342 0x19544f98607006a 0x4c4150812700ca) (w 0x4840a5853a806b 0x125c07883f48297 0x19405480590de6 0x178c1e0888a82b3))))) (q (q (q (q (w 0x1c4c65985188343 0x14dc2f184570d46 0x76e150865513e6 0x162c44f85e903f9) (w 0x177c0ed88b50d82 0x1b84531874b0a6e 0x19544f982a1028a 0x76e35186bf04fe)) (q (w 0xbac590827b02cd 0x175c45688ef0352 0x1d2c11e81db013a 0x1d20b3c28b0d46) (w 0x1a642298533074a 0x192423d80c71136 0x1d9c17582ed0c86 0x13ec2f185df0c8e))) (q (q (w 0x14dc1928aad046a 0x23ac47c87631162 0x1c4c35f8167105a 0x298c16786e70d46) (w 0x19544f981450dc2 0x201435581590516 0xd415081270296 0xdd203ac13100ca)) (q (w 0x234c4b98be70342 0x27cc0a58075186e 0x1943708a630caa 0xd409882a1024e) (w 0x194054813e80eb 0x31e03a8131024e 0xcbc1e9818b0f81 0xa2c47788b5118a)))) (q (q (q (w 0x3bc44f413f80ca 0x1d2c11e813f0e2e 0x31c14581270d46 0x4c4032803500ea) (w 0xcbc3f3894a81df 0x3bc47c88b11182 0x1d4063828b024e 0x23dc0988065006a)) (q (w 0xd403a80c70516 0x1943708a630262 0x1d61998cd4806b 0x18a2055c0ab11d5) (w 0x106427385bb0e3a 0x14ac3df804b0e16 0x177c23d84670bca 0xb3c38486e70bc6))) (q (q (w 0x162473c865513e6 0xf242bb858d0b1e 0x1e62063c6e114c6 0x3be45788e9086e) (w 0x5dc33c82a31289 0x394411687a7024f 0x158c55d82eb0d02 0x21f443f83890396)) (q (w 0x21dc43d8bed125e 0x1a5435186bf101a 0x19544f98725100a 0x23c2098c03500ca) (w 0x27cc15081450552 0x19432a80350262 0x2fec1a68c0a827f 0x52e15087390396)))))))) (q (q (q (q (q (q (q (w 0x162432e8e0913f9 0x394449481ad0392 0x272c13a86a104fe 0xc7c190814b11d6) (w 0x258439c8931063a 0xa840a2813f0402 0x1a8c3a586bf0262 0x27cc40286ab0d2a)) (q (w 0x4c630380350caa 0x21c209fc2b90dd1 0x1054216806f084a 0x25fc34083830782) (w 0x220c0e589f50e02 0x21ec5f6887d10fe 0x201434a86a30e96 0x1b8453186550e4a))) (q (q (w 0x566098803500ca 0xd4032838d11e1 0x52c17b416782b2 0x59c0d0c2a10402) (w 0x1aac01a813102b2 0x74201ac8050d2a 0x2ad43b081370036 0x1002098c611020a)) (q (w 0x24c20acca3b04d6 0xcdc4944167833a 0x25f420041a98b16 0xd400641d184d6) (w 0x70413689f0806b 0x311416a87c883b7 0x325c21684e71046 0x10403484af099e)))) (q (q (q (w 0x57400641fd806a 0xcea0aec87503fa 0xb840ec81fd8532 0x27c436d81c103aa) (w 0x9541a4826d0462 0x2034020860700ca 0x2014355803510ee 0x62c3d682ef001a)) (q (w 0x1d220aec16902ba 0x10fc27c83a7065a 0x133c64b82ff07da 0x26c257878b126e) (w 0x20345f6859500d2 0x21d4032887d10ee 0x19cc0ae87cd006a 0x1fac3708a63100a))) (q (q (w 0x8d65ae856683ff 0x247c65a81d90746 0x27c436d81c103aa 0xd2419a833104da) (w 0x203402085b504aa 0x1c9443d887d10ee 0xd4032800d0caa 0x113c13c878a8473)) (q (w 0xfec3d68335031e 0x2fb40ff823905de 0x195439289f3001a 0x181c2da806510f6) (w 0x1f3401a8877101a 0x9c40fe415d82ba 0x9541a482e10462 0x24f20fec8050d56))))) (q (q (q (q (w 0x138a0ffc1fb04de 0x9541a481fd0662 0xd42da8bed07f6 0x72c43b880d0c0e) (w 0x7fc32a89f30e4a 0x21f443d88050d2a 0x5760ae800d00ca 0x71c46480471199)) (q (w 0x1aac605809d0336 0x5143708a63100a 0x11e32a89f30542 0x146c22783210305) (w 0x201432986ab0ce6 0x19544f982a1028a 0x144402382ed05d6 0x16d4303815d0082))) (q (q (w 0xfea0c1c065006a 0x14dc15281c79232 0x51439288050ca6 0xbb432a89f30542) (w 0x1aac33981308463 0x5740208511100a 0x1b3c6c24131806a 0x8c46bd819b0eb6)) (q (w 0xbb40c181310a6e 0x194288804705d6 0x1c9402086070b6a 0xa8401a865513e6) (w 0x76c1a4404782ba 0x1aac02080651816 0x6ea098c035100a 0x233428d87bb057a)))) (q (q (q (w 0x514402865300ca 0xbbc32a89f30542 0x14dc3a081c68307 0x298c39288050ca6) (w 0x27cc15081450dc2 0xb9a0ddc2ed0caa 0x190c0e08453020e 0x9b413c812b13e2)) (q (w 0x272c0e98a5d060e 0x63c3cb818b0fb2 0x16d403281bb0f72 0x194c35580410c0e) (w 0x27cc1508145100a 0xbbc17580350caa 0xb9a095c13105da 0x125441286c90946))) (q (q (w 0x4c40c1812b0336 0x201435582a1008e 0x340ae865513e6 0x1bfc0c68510808f) (w 0x1e5c3ec831f04a2 0x9541a481cb0392 0x1046058cdf0f3a 0x19cc34a86a30d7e)) (q (w 0xa840a288050d56 0xd4023865513e6 0x72c308412b82ba 0x1d02098c8050d56) (w 0xc840e48825181a 0x1ce409981371b12 0x4c44748201108a 0x298c40286ab0d2a)))))) (q (q (q (q (q (w 0x27cc15081450dc2 0xd3418341318caa 0x41c14f814108a6 0x52c173882903f2) (w 0x194c35586950396 0x27cc1508145100a 0x62c4e541338caa 0x4cc47487b90e72)) (q (w 0xbbc17681310a22 0x194150812b05d6 0x57402086070b6a 0x11e0068047006a) (w 0x7e216826d003d 0x4ae1bb848d1701 0x201433980711081 0xcb415186388263))) (q (q (w 0x1ccc6c281cf0476 0xcdc56d81ad0c86 0x1a8c35f83530666 0x272209bc6550e4a) (w 0x1e9c0a8824704f2 0x36540828ab508ca 0x1aac33985df0bc6 0x4c432a89f3100a)) (q (w 0x36143d3872a8283 0xa8c16d82d90302 0x1d5c09881370282 0x1fac017809b0f16) (w 0x19cc35186bf0b6a 0xd432a8725100a 0x2fb443e8877101a 0x11c441887b00ca)))) (q (q (q (w 0x183c10d85d2805f 0xb40fb85730b12 0xd4c1a4826d193e 0x52e35187130d7e) (w 0x113c054801f02e1 0x62c4e388630f9a 0x52c17787ad031e 0x21d443d8883005e)) (q (w 0xd4032804710fa 0x20d40dd88ee803f 0x54664f802c805f 0x2cbc5f9826d03ee) (w 0x20d4464402f805e 0x1a8c35f8aad013a 0xa840a286e114c6 0xa2c017865513e6))) (q (q (w 0xd42da801f0542 0x138a00fc065008e 0x1afc1a983490666 0xbe32a87250d46) (w 0xbac04ec2ed1b49 0x220c0e581ff005e 0x21dc43e8bed10f6 0x1a5401a85b5101a)) (q (w 0x11c32a8725100a 0x4cc071403580ca 0xd40d088f511d2 0x201434a86ab003e) (w 0x7e0068065008e 0x109c1c18b911565 0x3bf201ac48b1276 0x13b444f404784ce))))) (q (q (q (q (w 0x21a442f886d10ba 0x51a032c01f10aa 0x48407340e3803e 0x192c2f0854d051e) (w 0x16240fb81bd0f12 0x2e7c1ee85810b0e 0x5fa073c86910b2 0x2ec442e80e107de)) (q (w 0x1944384874b01ce 0x217c3f48bd30d46 0x103400f88551012 0x39e07185711442) (w 0x158c2dc82a5089d 0x7041e087530aee 0x1b845318497120a 0x2d6c22d83a68267))) (q (q (w 0x5fc38a81030c82 0x4cc037864b0736 0x28ec104810f073a 0x2164430880910aa) (w 0x194400f886710d2 0x1b8453182cf0e32 0x21945fa80590c0e 0x1d7a099c0e7003e)) (q (w 0x13a42908bad052e 0x27cc38d846101fa 0x21743d3876f0caa 0x2154303813302a6) (w 0x2fd4433885f1012 0x39c43282cf0e12 0x1a92099c01f0fd2 0x211c192830317d2)))) (q (q (q (w 0x1fa4099886d00ca 0x219c43488611012 0x2194351876917ea 0x27cc392801f10aa) (w 0x39c3708a630caa 0x196006801f028e 0x2f22073c37d0411 0xbf431f41339996)) (q (w 0x51651083dd1766 0x114c4b4876906a9 0x40c0388ead0b92 0x28d423084ed01fa) (w 0x20240a2885d03ba 0xc9404d878910c2 0x1034107853f10da 0x215442c80650fd2))) (q (q (w 0x1812038c01f10be 0x2ebc1748d070b8e 0xc242018aad06f2 0x16040fb825d0b12) (w 0x28d442e83dd17fe 0x21b4192807100de 0x1fa4206820f0a7e 0x217c42a885900ca)) (q (w 0x3400f81091442 0x19da038c01f028e 0xc142c883d10536 0x51636085730afa) (w 0x327c0a281f70059 0x18d40f0826d0276 0x194c5318b71064a 0x4c435f886d108e))))))) (q (q (q (q (q (q (w 0x1a8c03688050dc2 0x202442a810917ea 0x7c432886710c2 0x103404d8789001a) (w 0x2134038801f00ca 0x10b4249402d803e 0x2ec41f7817c80cb 0x17c4dd865110ba)) (q (w 0x288437082cf0e1a 0x1fa44048855081a 0xb400f886904ea 0x1f82038c00d0ae2) (w 0x377c35082a50d2a 0x21844048bf5100a 0x21a442a800d10ce 0x360400f802d150a))) (q (q (w 0x21a43f4885500e2 0x32038c02d003e 0x7c42a802d02f2 0x2cbc136848e8277) (w 0x162435a886d0f12 0x1034084857300da 0x3443288611012 0x219c0168a8510aa)) (q (w 0x1c442f801f0276 0x35ea038c01f0fd2 0x1f431e86d50eba 0xaec0d4413b8106) (w 0x54e18e8696828b 0x57620683730a7d 0x21520bccab3084d 0x4f42df4181803e)))) (q (q (q (w 0x248c1e08efd0602 0x1c2418f8321013e 0x217413a82cf089e 0x7c430886910ca) (w 0xb402f80710302 0x306442e405f9442 0x18243e581c50782 0x219c13a81d30e0e)) (q (w 0x21a45fa8413150a 0x17c0168071003e 0x1f2a02fc00d0302 0x123c2c4818d0e6e) (w 0x1da413682730f12 0x27e43686a3165e 0x103403681090019 0x215442f809f003e))) (q (q (w 0x17c038802d003e 0x1fa4171885e805b 0x17e006802d003e 0x1c6436894b10b9) (w 0x1ae204fc0e300bd 0xaec0f2832107f2 0x7a435184b10966 0x9d410286a11bbe)) (q (w 0x202443088691952 0xb404f801f10aa 0xbc2071c01f10be 0x4f65978aad04de) (w 0x1ec43be8b050f71 0x1ecc20587b88303 0x62c02f41838f62 0xfc42e7844e80bf))))) (q (q (q (q (w 0x2a144c387410afa 0x21b41128bf510ce 0x1eac1798669027a 0x1afc3898a4700be) (w 0x16d451086a30cae 0x217c430880910aa 0x7c016885b01c6 0x12c42f5405f813e)) (q (w 0x292c27d87370966 0x16d42b8822510da 0x1c4c016885b01c6 0x113c13786a30ed2) (w 0x4f600f88550646 0x2a142bc89f70aad 0xe2c09e8bf510ce 0x219442d8a2101c6))) (q (q (w 0x9b432b8a47125a 0xb442a8323089e 0x27c02f87cb003e 0x3400f885f003e) (w 0xb64a488ee803f 0xb1202fc2fb003d 0x2884428409f89b2 0x1fc2071c01f07ba)) (q (w 0x4f600f885b107e 0x27e00f809f16d5 0x27c06b80db0481 0x9840df409f803e) (w 0x10744f2806f0346 0x35e00f8219082e 0xe2c6788b7d02f9 0x242436f813d01ae)))) (q (q (q (w 0x5841368adf0d7e 0xc7419f89b90242 0xf0404f83130636 0x276c4d285870422) (w 0x38c10c8a21136a 0x30dc2b9409f803e 0x1bc1d540d79196 0x21b43b08ab50242)) (q (w 0x4f637883eb0782 0xfac45680eb0fb1 0x2eb419687588337 0x1374090845701c2) (w 0x11f430483c109c2 0x146403f853709ce 0x20d445a88ef0902 0x19cc351871310da))) (q (q (w 0x27cc32b86e5100a 0x66e0cd81a18caa 0xc6c4ab863b18e1 0x154a0d1c01f168a) (w 0x64c18a8287052a 0xfc30284df14da 0x1d242578c1309fa 0x1ff43b081050242)) (q (w 0x15b4402867310ce 0x6a600f820d0942 0x1bc3258ab50e29 0x6ee270890509ce) (w 0x192400d82eb1a61 0x2ad43a486a90b5e 0x2df42c6858f0ec2 0xeec43288d50fb2)))))) (q (q (q (q (q (w 0x1aac33986f10af6 0x6e32b8a47100a 0x24140dd806f036d 0x1a8c389801b0782) (w 0x238a0e0c8050ce6 0x2414591864b09ce 0x7163fd86f10782 0x4840e3c3c10755)) (q (w 0x23ac3b080a10de2 0x7140e0886900aa 0x7dc40286730352 0x764425815901ce) (w 0x28ec2d68c930942 0x28600f820d013e 0x1bc409083c10375 0x1fd446588cd0ec2))) (q (q (w 0x1c4c0ac80a110be 0x27c40286730d46 0x183c0de40a183ee 0x323c3cc844f0ce2) (w 0x566351874b0e26 0x4143a481911825 0x19d20d4c7fd10ce 0x1f6c227817109fe)) (q (w 0x23d40ac81a913a2 0x566351876911e2 0x162c03781c70af5 0x4f443288ef156a) (w 0x195c52388050ce6 0x23ac25e8b668353 0x200a0ddc01f00aa 0x6a40dec7fb07d6)))) (q (q (q (w 0x7c0fb81550376 0x4845be80e08383 0x201433981a9027a 0x48c229413d83ee) (w 0x8843df801706aa 0x1c7c3ee8e271bd6 0x20b446e88f90156 0x1da435f813d00aa)) (q (w 0x7c0e082170d46 0x48e0de87fe80ab 0x7dc04f815900aa 0x35c46640558142) (w 0x27c050805501af 0xab400f405583ee 0x4f619f801e8143 0x7a0acc33d003d))) (q (q (w 0x86400f41a9842a 0x58e0b1801e837b 0x7a0b0c161003d 0x57c00f415582aa) (w 0x56e0ad801e82bf 0x7a0a4c149003d 0x53400f415782ae 0x706189801e829b)) (q (w 0x7a0e2c317003d 0xc5400f41c78632 0x74e1a1801e839f 0x82a0edc31b003d) (w 0x17c15341dd80be 0x7a602f820683c3 0x7a0fcc20d003d 0x84c00f4201842e))))) (q (q (q (q (w 0x81e1a0801e840b 0x7a104c30f003d 0x280400f420b9366 0x83e53d801e841b) (w 0x7a109c907003d 0x26bc00f42159712 0x866521801e842f 0x7a10dc957003d)) (q (w 0x17c2a7422592ce 0x8e662b801e8463 0x2d4a11ec983003d 0x1fe400f424180be) (w 0x92e649801e848f 0x7a132c7ed003d 0x261400f426798be 0x346068801e84f7))) (q (q (w 0x3352141c05f0db9 0x317400f428780be 0xa3e02f8d4e8517 0x7a14dcd0b003d) (w 0x267400f429f9336 0xa9602f88868543 0x7a0a1c05f0285 0x268c00f42a79096)) (q (w 0xab66d7801e8553 0x7a15ec727003d 0x263400f42bf99ee 0xb5e5c5801e85ab) (w 0x7a171c9ab003d 0x1cd400f42f187ee 0xbde2d0801e85e7 0x7a17dcacb003d)))) (q (q (q (w 0xbe400f42fd8e46 0xbfe284801e85f3 0x7a180c833003d 0x1ca400f4303936a) (w 0xc1e3a8801e860b 0x7a184c65f003d 0x22ec00f41e783ce 0x5b60b6801e8617)) (q (w 0x7a187c535003d 0x2c7c00f43138b5a 0xc5e2d2801e862b 0x7a18cc9bd003d) (w 0x2dac00f431b94ee 0xc864a9801e863f 0x7a191cc41003d 0x2a2400f43258e76))) (q (q (w 0xcbe522801e864f 0x7a19ac6eb003d 0x271400f433b9606 0xcfe4e6801e867b) (w 0x7a1a0c05f0da9 0x2d1400f434393b6 0xd1e4f0801e868b 0x7a1a6c81f003d)) (q (w 0xa1400f435193d6 0xb06160801e850b 0x7a1abc90f003d 0x87400f43618b52) (w 0xdb641f801e843b 0x7a117c05f045d 0x1c4400f437592be 0x7e0ef801e8713))))))))) (q (q (q (q (q (q (q (q (w 0x5ea0efc05f08c5 0x17c03a417b80be 0x31e02f80c680eb 0x5020fec05f03f9) (w 0x17c09d414180be 0x22bc1ea88e880bf 0x233447888290ffa 0x1b9435187130986)) (q (w 0x27c16786fb0cae 0x142c058413b80aa 0xd22058c1d306ae 0x20542dd81ad05d6) (w 0x146425c830d10b6 0x223c27384b30962 0x92c25081d91646 0x15142c6858f0782))) (q (q (w 0x14dc2b986090b12 0xd5e0fb86a30e26 0x14642738b8d0035 0xd5c43288ad04fe) (w 0x7dc35187130d7e 0x27c073813b03f2 0x138200dc0550162 0x16241e086270412)) (q (w 0x14dc2b984e70c12 0x6c3f887fb0a32 0x1540fb86a30e26 0x2cb40dd401b8276) (w 0x201433988690ffe 0xcac25640b183ee 0x1d84082838b0242 0x217c3fa88cb114e)))) (q (q (q (w 0x201433980b10036 0x80404f82cf0df6 0xafa00dc13b00aa 0x15ec28c83c109ce) (w 0x66c0d0858b1236 0x195c52386a30e26 0x12e40a184f48163 0xafc42784e70546)) (q (w 0x1b2c261816902aa 0xf341e088050ce6 0xbb434c41438c12 0x275c5438aa51142) (w 0x164c0a187dd1c4e 0x23ac47c80ab0ae6 0x21a441688dd1162 0x1a8c3b486bf0162))) (q (q (w 0x4ec00d80d70246 0x6e02a81f7013e 0x1e2202ac8d9037d 0x5ba091c86902e6) (w 0x1bc3258123156a 0x92c16b831d00aa 0x20143398a3b0626 0x225442d413b865e)) (q (w 0x1d845be84b30962 0x19cc3518713111e 0x195c49686e5100a 0x50e07082cf0df6) (w 0x5a6115822d089d 0x3040618bf50bc5 0x5a411840c181f6 0x130c0a141738096))))) (q (q (q (q (w 0x50e09d81a30242 0x2014339876110bd 0x50c3b088688337 0x48440286730336) (w 0x5ba0a1c13b0346 0xb5c003831d04c2 0x1b4c28c84e7042a 0x50c3ff87f10fea)) (q (w 0x4ec0d1816302c2 0x4ee3518713065e 0x76c31d817504c9 0x50e0aa8345038a) (w 0x6861a2824700a9 0x1d8455a812100de 0x1f2c27f8e8e8377 0x6ec42f886d10ce))) (q (q (w 0x19cc35187690286 0x27c00d813b100a 0x192c1e0845e8287 0x1c5c29b87810e02) (w 0x1fec3fa88030ffa 0x1a8c3a581430ffe 0x6c09d8657148e 0x3ac4574143813e)) (q (w 0x8c2075c8f50fb6 0x5cc05841bb8096 0x55409d819b01d6 0x2014339817f0032) (w 0x68c09080e10182 0x1f72058c65513e6 0x237446788f90442 0x23b43fa40eb905a)))) (q (q (q (w 0x4840aa80eb0162 0x6c09d81430346 0x32cc25c401b813e 0xe5401b8e410056) (w 0xde1d583d7021e 0x43a00dc01b0019 0x29c245864f152e 0x36c4fd8218813f)) (q (w 0x2c6171831f068a 0xa2209dc6c715bd 0x15427286b7083e 0x76c06d854b0022) (w 0xa1418f81a3068a 0x6f405882f08287 0x2b7c485836c8163 0x11bc69584ab19e2))) (q (q (w 0x1bf430284af008a 0xd2c09d820f04ce 0x22d209dc1bd063a 0x12a2016c8d3005a) (w 0x1814257846f1a56 0x4ec16a81c10592 0x5540b082a104da 0xca4182805b0162)) (q (w 0xa140de80e31ad6 0x2c600d800d1442 0x122c12e8c2b0851 0x1a45e28403013e) (w 0x5640c9409f92fa 0x73c16381948277 0xc4013813b02b3 0x17fc20f826903aa)))))) (q (q (q (q (q (w 0x174c2e884a108ee 0x50c04d8285193e 0xa438e8158804f 0x173421483af0066) (w 0x143c10685f30c0a 0x9c1368eff04ba 0xde41be8bc50b62 0xa140a1809f0702)) (q (w 0x9e00d809b0162 0x1f0a014c09b0325 0x6a018c8030442 0x9e01381550052) (w 0x17445e083ff16f5 0x4477f856b1cda 0x43a014c1cf0536 0x2b42b4850306fe))) (q (q (w 0xa40028c9f060e 0x121c63880db08d6 0xc7407982850436 0x31c424380db039e) (w 0x2c4013801b0436 0xe2c0cc8092813f 0x2df4433885b1016 0x19cc32d80e10ec2)) (q (w 0x14440184093900a 0x24c3f187f70fea 0x4840aa816302c2 0x6c0068285013e) (w 0x277200dc0b1004e 0x21b2013c0a7143e 0x1c2018c86507d6 0x39e442d40719952)))) (q (q (q (w 0x22c2049c86510ba 0x27e47588c11cf2 0x2b7a053ca250479 0x41409140ad845a) (w 0x249c37740b18736 0x192c05887f30f86 0xd8418e81d300de 0x37d2058c1bd038a)) (q (w 0xb3c07087091dfa 0x3cc02387f281e7 0x161c1e080b10242 0x2302023ca21037a) (w 0xb342308819113a 0x5c013838304da 0x12425981331792 0x41455a839f00de))) (q (q (w 0x314440286730d46 0x1f2a00bc65513e6 0x3654094829506ea 0xcfc00b886710ba) (w 0xd02024c65513e6 0x2fd42308d95027e 0x3f4081880910ce 0x1d840bf804d1bea)) (q (w 0x19cc02480f302fa 0x12632a89f3100a 0xc741df864b02dd 0x6bc0ed81cf0706) (w 0x1fcc6308461052a 0xe4c02487e90ffa 0x27cc16786fb081a 0x251a024c0470caa))))) (q (q (q (q (w 0x22c14b874f0d52 0x3f4081880910d2 0x1d840bf804d1bea 0x201433980f302fa) (w 0x27cc62886a30e26 0xcec3e1408b8caa 0x1ba427384ef0bca 0x1fcc4e984610f0a)) (q (w 0xe4c02481210116 0x11e206800d008e 0x2884053821b0479 0xdd430586088093) (w 0x27cc45787d10a6e 0x71445681f70caa 0x22f2053c7d103a6 0x2c645288c1112a))) (q (q (w 0xea447588c310d1 0x11840948495014e 0x236c25984b10162 0x24b44f98c51111e) (w 0x1c4c37386fb0e12 0xb3c32b86550ce6 0x11c02488050d46 0x17bc24087d08163)) (q (w 0x2c6058800c8247 0xdbc025816903d1 0x1b9c5238e790d0a 0xb3c32b800d0a52) (w 0x1ff43f984cf0972 0x1fdc3f887fb1d7e 0x6c02380490162 0x19cc09088da8163)))) (q (q (q (w 0x4ee1678709100a 0x1e9c064858f0375 0x134c2bb8609018e 0x1ff43f989d31612) (w 0x1fdc3f8853d0ff6 0x1c24523813b0ffe 0x12416786570dce 0x2c40068121008e)) (q (w 0x5c415240478036 0x1e4405f81010882 0x1bc325817f0736 0x7dc02983c108be) (w 0x231429b83eb0e02 0x217446088bd117e 0x195c52388050ce6 0xe9a029ca210686))) (q (q (w 0xae40f083c70d36 0x1c042ee84b30962 0x2fd44368ec91b2a 0x5c09a886910ce) (w 0x3144045839308c2 0x291c19f840d00a6 0xd0c32a89f30cae 0x192c54f40179442)) (q (w 0x14c44e9842d0aee 0x200c42987fd1906 0x291c35187130ff6 0x5c51083430cae) (w 0x5e00680470036 0x1b2c029c8e7045d 0x22d4594853700fe 0x23e446288ef11ea))))))) (q (q (q (q (q (q (w 0x20143398a210686 0x195c52382cf0dce 0xe9c34281e88117 0x18c427b8a9d0456) (w 0x146403f83eb0b16 0x230445e88bf09f6 0x201433988a51172 0x1b9c351874b0e26)) (q (w 0x380c48d407f859e 0x10cc04f88f08163 0x10441f9409f8162 0x4d409c84cd095a) (w 0x236c2308105156a 0x13b4633809f033a 0x291c045807f1296 0x1c433986fb0e12))) (q (q (w 0xd0c40282cf0cae 0x5c0068a2107c6 0xdb200bc01b008e 0x5c3fa885f1636) (w 0x276414a8374808f 0x343b08d950242 0x5fa038c8b710be 0x1d403789b10992)) (q (w 0x7dc1e083cf08be 0x231c46780d717ce 0x1c400688d3119a 0x233445b88cb0fea) (w 0x291c35187690ce6 0x9fc32a89f30cae 0x11c40286c7119e 0x1d600b885f0036)))) (q (q (q (w 0x239c11789730019 0x229c69083630d96 0x195c3398a4700ea 0x217c02388cd100a) (w 0x6c00b88b70fea 0x15402e81f0802f 0x167418482fd19da 0xb5a023c1bd145a)) (q (w 0x17941078613063a 0xba4568846f0c0a 0xca42c488c5003e 0xdb433589a9037a) (w 0x23bc1c88452803f 0x4e425984ed0556 0x125425684cd026a 0x7c2308efd072e))) (q (q (w 0x26ec508899118a2 0x4141b6866b0cda 0x6f451085870782 0x15619e8f10803f) (w 0xc7425a82d70f56 0x1184276824906b2 0x3442e810910da 0x6f451085870782)) (q (w 0xb5c02a87a280bb 0x9241ac831d096a 0x26844018461053a 0xf0402e801f0fe6) (w 0x2884194858700b6 0x11c0de8d69001a 0x7e00d8017050a 0x13c41d083910e59))))) (q (q (q (q (w 0x12b409a813909e6 0x264477e84cd19c2 0x1184335866d1376 0x161c1e0810506da) (w 0x22dc469800d1442 0x1fd446588c7103a 0x11c0de801f10be 0x12400d8017050a)) (q (w 0x9e4227401f8036 0x12bc4ba8044808f 0x1034288806d001a 0x11600b82850036) (w 0x46202ac5930505 0xb6c364839b0706 0x14dc0a5814105b2 0x22f445f88c50f22))) (q (q (w 0xcfc04d87f31032 0x327c159883680b7 0xd2411b826d1676 0x17641a85b51ace) (w 0x1741fd8237008d 0x16d42b98609078e 0x19544f98657125a 0x23d429b88e5106a)) (q (w 0x11e40286c70eae 0x113c1a482eb050d 0x11c0fb815104da 0x1e7c29b87570262) (w 0xa1447288ef11ea 0x13aa023c8050d8e 0x31542e985b107fe 0x1514319405d850a)))) (q (q (q (w 0x118454040758a8e 0x372c213407f8782 0x11c4a5842d00fe 0x11e40286730136) (w 0x1f0c18e814d038d 0x2724227825d0142 0x9b455c84270362 0x208c02e807f18a6)) (q (w 0x11c4018853085a 0x11400d833f00b6 0x11e00b8285003e 0x113c19b8adb085d) (w 0x2a94216805d04da 0x13b44a5843b17d2 0x21b43c4814b0eca 0x2194433885d17ea))) (q (q (w 0x24b4023880910c2 0x1a8c32b86c70ed2 0x11400d809b100a 0xb5a023c017003e) (w 0x3202dc605041e 0x742864047808e 0x1574400839b0e62 0x50416c82db1b0a)) (q (w 0x344b98131026e 0x195c363892d0eae 0x234c4668793100a 0x232c463881d116e) (w 0x114023885f0fea 0x7c04d85b50036 0x16bc399401d802e 0x14dc1c281df1586)))))) (q (q (q (q (q (w 0x37d455a86cb0716 0x229440c88bd117e 0x195c49686fb10ba 0x236c32a89f318a2) (w 0xb3c38488050ce6 0xa5c04282de808b 0x1ddc5d484950d52 0x4d409c8129014e)) (q (w 0x1a8c389804508c2 0x19544f98c510df6 0x201433988db0242 0x2332023c2cf0e12) (w 0x144402388cb00e2 0x201433982850b6a 0x11e006865513e6 0x11600685b50089))) (q (q (w 0x1efc09a87a7052d 0xfb446d8ab50d52 0x22bc29b87651296 0x22b440a88a9116a) (w 0xb3c38488050ce6 0x340228657148e 0x2ca429b805280bb 0x195c52388ef11ea)) (q (w 0x1c6402867306c6 0xcdc37682630b2d 0x110c1aa85e708ba 0x143414b84530e8a) (w 0x1d4218814f026a 0x1b2c03884ed1296 0x17465583630eee 0x201433986c70b6a)))) (q (q (q (w 0x291c35187690e26 0x176022800d0cae 0x2fa42bb8aa500a9 0x52c1e4836309da) (w 0x2fd442d886d0126 0x174430886510ce 0x201433986c7008a 0x291c49686a30ed2)) (q (w 0x1dd2022c00d0cae 0x1143f989a108c2 0x14a022c047001a 0x25cc1b186cb1a42) (w 0x1fd445b88a7119a 0x19cc523804510be 0x6c00688050cae 0x5e00f801d002e))) (q (q (w 0x6e0bc83bd0851 0x81c14f401d8a6e 0x3b744cb401f8022 0x11e2778784808b) (w 0x32743aa839912a9 0xec44d640538152 0x4cc0138c9d00a6 0x13bc38540278152)) (q (w 0x156085835080a7 0x11e45280470fa1 0x291c609849f1941 0x2ed400686570fbe) (w 0x16448b89ef03ee 0xeac1e080f101c6 0x5c0af86f30152 0x174168899880bb))))) (q (q (q (q (w 0x1bcc01584df09ce 0x208a02ec01702be 0x5d428985b316da 0xc0c26f84830c3e) (w 0x1dac04b863b05ee 0xbc417183451442 0x5c0af81bd06c2 0x106437888ac80e3)) (q (w 0x3bc1358bc10782 0x7c4f28067007e 0x15d4235813d0052 0x36c193815f05f6) (w 0x7e00b8c1700de 0x10c1bb83e70c59 0x20c40da84af023e 0x62c27e801f055a))) (q (q (w 0x1bc0a385170302 0x36c0678c170aea 0xd4463882fb08ae 0x68c16081f703f2) (w 0xb3c37d86e702be 0x3402e8071002e 0x1f7c3f28bfc803f 0x115c0788029859a)) (q (w 0x28c4e18c71042e 0x174038801f0006 0x1ed200fc01702be 0x42c18e803f921a) (w 0x263a021c97b04f6 0x1bcc02189c30c3a 0x10e00b815f00b2 0x213c6388457035d)))) (q (q (q (w 0x68c4b982c103ee 0xe2c466885f02be 0xb3c37d88cb114e 0x217c0218071001a) (w 0x4ca00fc01f002e 0x1bcc1b089330066 0x124021c0a9067e 0x19e0f9811e80bb)) (q (w 0x1c6067846d0912 0x17140f782810efd 0x157c2b5812f13ca 0x128406e811d03ea) (w 0x1d627e818b0536 0x14742f28d7d13c9 0x25c445984a100ff 0x1c403a82950142))) (q (q (w 0xd4412f825d09fa 0x62404b806f03f2 0x1fc4594071802e 0xcbc14a848312e2) (w 0x12bc03881db068a 0x1d2c389818b1086 0x27cc16786e70d46 0x7c021805d0caa)) (q (w 0x5c0c4809700de 0x1d625a85aa80e3 0x1c403780970301 0x1d416786e70312) (w 0x1c600b801f0086 0x2fbc0c1805503b5 0x1bec160807101e2 0x7c0218075059e)))))))) (q (q (q (w 0xedc0724055802e 0xd4412e84fd0942 0x1c4616815080e3 0x279465e82851046) (w 0x278c25784b9085a 0x198c0c0818b1062 0x1b9c0c4806f012e 0x10c02e8075059e)) (q (w 0x15602a8017003e 0x60c0858351063d 0x1bec03a805501e2 0x5c00f8043059e) (w 0x1d40c14055801a 0x624078800d00bb 0x15437d80a31386 0x7c00b8043059e))) (w 0xab 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(6,114),(8,98967590600851),(10,657604719695413264),(11,13020413998),(13,7261726632733512488302100442046562),(14,59488064575352934304170806822050816103),(15,14698430510),(17,106393515609144219029741656),(19,5132029051556353170072805615681582),(20,66196289376097227659427862),(21,14161666199),(22,138552290705532),(23,20771459319060794355302235635292880930),(24,9297676989236349681706),(26,59488064575352934451744788000841457702),(27,2676387546405838346537417983089882683063459937),(28,1139543212648005808),(31,83569326653495),(32,139104395567159),(33,981898528891813934),(34,594273788073855473903673270318),(35,65894057930180428655345690),(36,129207247683630),(41,104576031436796394391969818),(42,106662963453998),(43,1558308699163549722),(44,14698537099),(45,1044953873423728810),(46,103371201285292025642229782),(47,503638508409643349111883699165301341044751),(50,932323193627697223),(51,604180027954615716467614810246),(52,1139543211373093022),(53,14315231909132372639788),(54,139104395919438),(58,981897976182743065),(61,55497297305169081291326929475465396247),(71,1085496717980836020),(72,716157013214765191),(73,109415830383344830013423658),(74,12766061198457352970266),(78,487302960712060675306537977972070140919842),(80,12148170899),(81,87420772081710),(84,113810124955694),(85,1080992561147805795),(86,175925082038315),(87,7600707155339020124207),(93,579418808837617502599097942063),(96,13651644520081872052243),(101,134700644655253),(104,12617703571),(108,927820691297132586),(111,20605366676720917908702815054700265506),(112,2080587798),(115,9335133493865161072834),(116,94018043199622),(117,1135039057962598426),(118,2121223766165842655979432094595885617087930002585692553222),(121,981847945651675162),(132,14563565622),(135,116561924391106),(137,1085481322938622097),(138,12987642854854053462032),(139,1657386792527921199),(145,72543592885121180576260184),(147,276878198096094069708012885209620697684364234598924294),(149,76473561187228333670768834),(151,131952066846832),(158,16980091061),(162,7464236253309738527827062205841442),(164,10671595675),(169,851206721006551054),(171,10671579283),(173,10671579275),(174,1139543212648161474),(175,14698143899),(178,1288055334031802385),(179,166042362306595),(181,1441182120482643985),(182,129203287834763),(187,264949393471234821048244518918),(189,262474420197709230964178378775),(190,157232243359766),(191,157232243359758),(193,103371201285292025641631766),(194,481935193277063238),(208,93468824289326),(210,873792345753075846),(211,873796743799586950),(212,15772000427),(213,13578424996245335941165),(214,14905419600110310195234),(217,12987588811659330912368),(219,157240564899854),(222,15771983918),(226,12617859226),(227,103366039781530),(231,12617924762),(232,626470204061641925476780359834),(233,16980091037),(235,11208278063),(237,11946770586),(238,1342130966025822218),(243,129203958825006),(245,12987588811659330846774),(246,9335137998013873062076),(247,193520556802128),(248,1139543212648169641),(252,11611234350),(254,2515303547287054543458491374518300),(255,11142315362309238022189),(258,11611234443),(260,12684976283),(261,87421577379930),(264,1139539913509019694),(265,128657021624367),(266,16980345013),(270,1139543212648317067),(271,1787947744971800582),(272,4612136431718720839706),(273,1053936882281431087),(274,9335106441476708581423),(275,770195809891303502),(281,1080977169931042863),(282,277330306792363168098576302114),(284,87421443268750),(285,1823976541990764550),(287,56630151036942),(288,168229104672791),(289,15704891488),(293,16980476085),(298,491576),(305,481935743771099215),(306,120960977617053),(315,8634058125025700208686),(318,76473450479735145279914129),(319,175929444196393),(325,120410080772243),(327,91284894117780385517895718),(328,797231703320035375),(329,8744698040578771058832),(331,1841990940500246534),(333,139100369076378),(339,16980336797),(340,626468389196880210121209200687),(342,1135006074090520730),(343,1134993977985597470),(344,12081062034),(347,175925618974771),(350,1053940179675463727),(353,1585399020431212636),(354,139102986330258),(356,16443138194),(357,113259898937422),(358,5503500310),(359,428),(361,9335137998015014060238),(362,12617982122),(363,12617941162),(366,981871587903717454),(377,120960977617055),(380,139099630723229),(383,8670956116774760235165),(384,1053945678844493871),(389,1053962723153567791),(390,1824012830304206920),(391,9335137975472005456025),(392,43433863667738),(394,120410617757855),(395,139103993348269),(396,129204428587054),(397,846764151456030862),(399,11409768594),(400,139100167594141),(401,132506923581613),(402,9335110974765834608793),(406,14351814606019314769930),(407,16979959978),(410,71031734422651215754674222),(412,9334993863583336988781),(413,139104597278877),(415,13892673582),(418,12148097178),(419,15772180526),(420,458800),(422,120408470012063),(423,76171182054745309906215003),(425,21475328056),(429,30239791308823),(430,1080925486978555926),(431,1139543212648317135),(437,1925315),(440,53331616178190),(441,1085496716705767618),(445,107212048482320),(448,76171219020327889567080642),(452,846775697401921682),(457,8043492048107253538894),(461,2080555022),(470,995414828620832910),(473,76472638683373868250554515),(476,7158129427602614665262),(481,432375804153159702),(482,34156139364758386114945066),(485,16617317566374991287677719870519263238),(493,9335115471219307643074),(495,11437499269896189689875),(498,995415378242396298),(500,1053962173263995018),(508,1855545175393804336),(509,4126125166682962754164105734556009662746296354),(513,8892285520462151696560),(515,1441220607818981405),(517,12618090917005437296662),(524,1504246261309063182),(528,114363102478536),(547,954878033860771985),(548,9335137998014544208066),(551,491568),(553,1751918947952836614),(557,63228496027733),(564,11843796068308831895574),(567,119310703411353),(568,14228807826),(569,995414828553617550),(570,12618554814705426956343),(577,98968060395688),(578,9335038905077571535002),(579,8634062628074497917066),(581,1085484072456282306),(582,8892375600152152965314),(583,1085497266461343889),(592,98967590625448),(594,19109822904840388723010964683852341270),(595,886458763679755531976452726806),(598,188021991850006),(604,6510313552),(605,24025620515),(606,914293953456300074),(608,986399382491603098),(614,1558296054712647754),(615,6510280784),(616,1558296054712582170),(618,9335115465721481019453),(619,76473450484238745914065041),(621,1053958324973297819),(638,101716369694873),(640,93699351326417599825436694),(643,7600770183187707256847),(646,14942272545964605792262),(647,98967926169768),(648,1139543208419901470),(652,1585329197751697487),(657,4243233078743476396079),(659,43433863667734),(663,247603725516224686323537100806),(665,123323420671525002857349199),(671,9335137998013537468494),(676,98967590600871),(678,8670956116774357254286),(697,517973337956999210),(706,255045873156951779398740230154),(723,3691241486),(736,1657386792527921200),(737,1657386792527724592),(762,43433930907679),(763,62265066808017147323080719),(768,14351922699557398528015),(769,1085460979356147758),(772,58830449360938),(774,122414291183444772698447894),(780,12987070839973862924367),(781,927848736225615887),(789,411077715827796721407849408258558233034758),(790,9298145413631751454874),(795,360331405596942367),(797,14161445043),(798,14942074387581001416719),(801,14315123789751604543522),(802,563003285842812945),(804,15089887040847405711394),(806,3449143),(808,3514655),(810,420),(811,424),(812,128657693171867),(819,517970588104065103),(825,3547423),(829,10402324511),(830,130869909538296972991258638),(831,32156760415885819592554071804247473652579180855302),(834,3186987),(837,270242369075757094),(840,463901001343385614),(841,24181431311148993462222862),(842,3547439),(848,7583760431),(849,413),(851,14831853648),(852,1837523630058840140),(853,3547447),(858,450385803542257681),(861,6789090952341407989849),(865,270242369075724302),(867,3547457),(868,517972787932479526),(870,15052993577442152669209),(872,15975330753636013957137),(875,7464798344880947003146503763738703),(880,416),(881,9298212941231439978587),(883,3514703),(884,63779392733266),(887,53332421509149),(893,3514711),(896,13356005721448725102666),(897,927838839681441834),(898,1139542662825083061),(899,26391433527334),(900,3514715),(908,3514721),(910,1548336),(911,1080944184179867760),(914,3449191),(917,1625818158386462726),(919,4169414546461900922894),(927,1360130521329647633),(929,463901001410535438),(934,1085489020795371696),(937,517972787999858726),(938,936862535503831086),(949,129207784661197),(952,175929444204591),(959,8043483056850581823504),(962,63228093358106),(966,50029859618835),(979,517972787932028935),(980,9335137988668561154249),(991,58830448975883),(995,481941791085035599),(1007,986372987299758102),(1026,432),(1027,13651153627726985224245),(1033,104580717454789895864631322),(1035,927821796849270862),(1037,981864992377716826),(1043,12987642854854590472272),(1045,1134992878205673552),(1054,11807051246232075173935),(1057,8043708243432174264408),(1060,3858174576816157536475397603896128374485172230),(1063,66194370739048437453832234),(1065,1135026963468648478),(1097,130303738888238),(1128,166029410197518),(1131,98967590600806),(1132,93469830922286),(1135,851278747340455983),(1136,1657386792527724591),(1139,50032745373715),(1149,3579078221298399395855),(1151,2028377149487147582856308617043978),(1153,202317723639856),(1158,4026982425),(1160,1058459725644046478),(1162,123323420671525002857357391),(1166,70730204155676696490369066),(1174,3481959),(1180,104580717454789895864975386),(1182,11142297321521979711530),(1184,8855419025868775497821),(1185,156546505979483799592708013790430285086726),(1189,68725987041360),(1192,563014282167197776),(1197,1058466323049865370),(1198,1139543212648317130),(1201,4169401060405050540079),(1202,79721438347288),(1207,15975330754186642186254),(1208,13651644576718465384498),(1209,128650578780256),(1212,1134987379708313724),(1213,80273610948704),(1215,13577366650333239574575),(1216,3481903),(1220,14765744323),(1221,1085460978416599086),(1226,6442917913),(1227,936862535235395630),(1235,1053956123802296367),(1243,1085460428459401262),(1247,131951059501103),(1248,13423403142),(1252,8389001245),(1257,8633787858466026315806),(1258,131951059468335),(1263,8855414550312466382990),(1265,138553096110173),(1266,131955220938833),(1267,131951059410991),(1268,131955691233424),(1270,932336942758183047),(1273,3449203),(1274,13208332681418425950255),(1278,119852807610407),(1281,93469629595694),(1288,3416435),(1291,10201784459),(1292,716157013348958347),(1293,114363102060679),(1296,227),(1300,8892393606303452627088),(1302,1139543212648317098),(1304,113813212414094),(1315,3481963),(1324,120410617782426),(1329,3416427),(1335,5866744739803985289270),(1336,1139539913039519898),(1338,648548036309671951),(1344,563003285842837578),(1345,130304208887976),(1365,14315123789751940145186),(1367,932332544376094859),(1369,9298244509318241714379),(1370,157233854013454),(1372,114363102478471),(1373,175929444237359),(1384,981868287690743863),(1385,1441214006856900633),(1391,21475328048),(1399,14905419600110645796898),(1403,1540294299177181203),(1411,9298240006267967471818),(1415,8043483057952845250653),(1440,132506990485703),(1443,98967590600758),(1446,927828391099752463),(1447,130305953980587),(1448,1630397080533745738),(1451,1085496717980950733),(1456,8855364983772758269967),(1459,120410080493714),(1487,9298240006267967594703),(1497,1058466322915647630),(1511,8670987648019868237962),(1524,1612345298024603689),(1527,873796744135131270),(1530,128650578780214),(1532,941366128016760879),(1535,1058470171944542378),(1537,1837530227665338408),(1538,11031603344631304355874),(1542,29922832695026112912244742),(1545,128653061865561),(1551,6442836007),(1552,9298244509316563935374),(1561,927828394320977935),(1565,138548934869053),(1575,138548934918205),(1576,24832065637),(1577,810742502202261534),(1580,111834272372443586052374544),(1597,9335151511563211866284),(1608,8892141388778314014750),(1615,1135039612953428137),(1616,10201383001),(1622,927828388281180175),(1632,13208337187767436369967),(1634,9298244509314483322985),(1643,1085481323139948679),(1656,113260301443102),(1671,1053941280395296874),(1675,113254932537383),(1686,1085495067438088337),(1688,1396146674501730335),(1709,1058466873409659027),(1725,112443752373284640605503538),(1729,1612416773058781222),(1730,108816532138533191453835302),(1745,123323641973908741550309414),(1746,59485224696296469153607600217912557602),(1753,1049437680767467574),(1756,936862535503691847),(1760,1135020366264647741),(1771,83572547854352),(1772,132505044066449),(1775,7583793199),(1797,1080962878159519856),(1800,936862535504150543),(1806,108203104088588605979025455),(1811,9298239962829606887517),(1823,1080947480969617497),(1832,1360149213027319846),(1834,932356183070220359),(1841,12987016787981838704669),(1853,1085481319381712967),(1856,13960339651),(1866,58639506901844915670564998),(1873,932332544376094855),(1875,856730678146176996341057290266),(1880,72846451538343741617324062),(1881,1932106369059225679),(1885,1139543212648112304),(1889,79167991635984),(1893,131948911910951),(1894,132506990543017),(1918,1558308699096301594)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577855 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x28842c188930525 0x2e418c81e7037a 0x103419a8319132e 0x56c01340718152) (w 0x12f43aa4027802e 0x1e1421688bd117e 0x3413b81f70972 0x9dc104802713c6)) (q (w 0x524090801f00e2 0x1c600b805502b6 0x1fe038801f0091 0x4841058b0f00ad) (w 0x15e0ab815b0292 0x13f401d86bb1085 0x398c3d9403b831e 0xec042c1b30f42))) (q (q (w 0x1c1463d80070196 0x82435187130292 0x1e1448e88be8077 0x85412584e70b12) (w 0x3c4086805c8117 0xec4db8006812f 0x11c0fb81f90116 0x28c03a81490242)) (q (w 0x1bec3848057012e 0x1c7416b4007859e 0x1dfc4a082150502 0xee4f284b909ce) (w 0x1c4c01d818f0109 0xc3c2a440858d46 0xee450188d9032e 0x1c19780850c06)))) (q (q (q (w 0x524090804702ae 0x1c2402b80a300ea 0x154038807f059e 0x1e42003c017003e) (w 0x1e1421a87b3031e 0x1d400389e30972 0x524090801f008e 0x3400b807100aa)) (q (w 0xd7c1088044800f 0x103419a81e70632 0x82401340458152 0x10c19f804504ee) (w 0x278c3c24027802e 0x1c45b8a21004e 0x7c02181490242 0x3b200bc00d002e))) (q (q (w 0x3e407f83a508b6 0x98c3738709020e 0xb3c4b982cd030a 0x1242308667119a) (w 0x22dc40e88c710be 0x3446588a70716 0x1e00f8007002e 0x21a2008c3450021)) (q (w 0x219a00bc8670062 0xf24371401f8126 0x382013c7851dfa 0xb3c328817f0032) (w 0xcbc1a284828063 0xc7456f404383b6 0x1262378066808b 0x394412b893d0a0d))))) (q (q (q (q (w 0x5ec0bf405584ea 0x15341c940678736 0x9d449e80551196 0x2f43154071800e) (w 0x7dc129807f8712 0x1afc13f8071010b 0x377c35082bb063a 0x19f4041806f0bea)) (q (w 0x195c4c08167100a 0x1a8c3a582751206 0x2bdc02f4071800e 0x1d2c08b83c50aaa) (w 0x260472882750d46 0x3f4306408b8cae 0x22c11b81ad0b0a 0xaec32b89811ca2))) (q (q (w 0x19f403e8ddf0d42 0x1d2c13a8903100a 0x2d1c0ec80850d46 0x216c2a6831710ba) (w 0x1bc041807110ca 0x181c51085f50cfa 0xb3c37d8651100a 0x26040b386e11422)) (q (w 0x1a8415d831d0cae 0x1d2c13a89031bbe 0xa3a038c0070d46 0x24e116808b980a) (w 0x1fa40e5893d04fe 0x1afc2b880710ff6 0xaec32b898102ce 0x9d44818ddf0d42)))) (q (q (q (w 0x1c600386a30e96 0x744223803d0175 0x1e5c16e80e700b2 0x7dc49e80550f72) (w 0x19f403786b50bea 0x195c4c08167100a 0x2b4c3a582751206 0xf600386a30d7e)) (q (w 0x1cc40d681cb0355 0xe2405e823b0c56 0xc7435f827f007a 0x1c46ef86a10576) (w 0x201433e807d0106 0x240c32b898102ce 0x1c351874b04ea 0x7dc062884e807b))) (q (q (w 0x1e341c480e110ba 0x219c02f80bd0182 0x181c33e803d17ea 0x59c3708a11100a) (w 0xaec18e86571302 0x9d44818ddf0d42 0x1c400386a30e96 0x7dc3d3807e807b)) (q (w 0x72c49e874304fe 0xf43fd87e90ffa 0xc7415d890300e2 0x377c350827502ce) (w 0x195c35f874b1302 0x113a01ec0070d46 0xbac577805f8c56 0x414698860d0f1a)))))) (q (q (q (q (q (w 0xc5c4608e0b03b2 0x1bc5b080830a9a 0x19444c0864d00ce 0x288416786570caa) (w 0x21a43ff88dd105a 0xf40038ecb11d6 0xcc40bb40718ae2 0x95413880c10202)) (q (w 0xfec0fe834906ba 0x260449680df03fe 0x1b8432b86c91422 0x3b2c03880ab11e2) (w 0x23743ff886911d6 0x1c303803d105a 0x22f428681ac807b 0x2e7c070833700e3))) (q (q (w 0x24f402a835b11de 0x1afc13f8ddf0e0e 0x1cbc04186a105d6 0x1a8c3a582751206) (w 0x15632b898102ce 0xbac3978083010a 0x59c13f8903063a 0x288413a8ddf0d42)) (q (w 0x2604351874b0d7e 0x250c266407f8cae 0x13b421e84390782 0x217c42e8b071296) (w 0x1f46568b9f1222 0x1cbc3c4806f0106 0x2024430886d0d6a 0xb3c3848a2100fe)))) (q (q (q (w 0x21634281dc80ff 0xcdc19986430096 0x377c13f8e5104b2 0x1fa440181cb04ea) (w 0x1fc3f187f70ff6 0x1a8c32b86bf1302 0x514477407f8ae2 0x2f41c4409b91d2)) (q (w 0x24f404fc62b03ee 0xbac041809b0396 0x9fc481867d063a 0x9d46ef86a102ce) (w 0x1a8c3a586bf100a 0x32b2051c6571302 0x94c364806f00ca 0x219c397897f0e02))) (q (q (w 0x21944368bf5002e 0x298c051880910c2 0x196351874b0dc2 0xf04051ce110fe1) (w 0xe0c216840f04b2 0x1b244bf82750e02 0x1ff440181cb13a6 0x260403287fb0fd2)) (q (w 0x1a8c32b8a630e96 0xb82032c07f0dc2 0xa3a03fc29905d6 0x1a1c577844f066e) (w 0xf04473821f0c7a 0x2e7c48888c1160e 0x1bc5b0808300fa 0x1e6c47c857100ce))))) (q (q (q (q (w 0x23743ff882d0d6a 0xba053c6571302 0x2ac47881ff013a 0x193403f80a7005f) (w 0x19543288981125a 0x23e476582cf0cae 0x20b446e886911d6 0x1c510803d00ca)) (q (w 0x1d4c2a18176807b 0x19c060810104e2 0xb3c328839b0e86 0x1954326807f13e6) (w 0x9344b74065833a 0x9b475d409d84a6 0x144429f83db0bea 0xc8c047859d05a6))) (q (q (w 0x22ba047c00706be 0x2a63cc8d0f1bb2 0x162440a848f0f05 0x1b242b9854301be) (w 0x1dc13680a91c3a 0x72c348893d0112 0x7fc2a183fa8157 0x2a41a485371c3a)) (q (w 0x1940448077049e 0x16d40e580ab033a 0x27cc32b892d1302 0x41429340a98caa) (w 0x1b443cb8dd9115a 0x2a441288d511ae 0x2a640286070082 0x7341f8845300d5)))) (q (q (q (w 0x260412d85730c12 0xe3c395406b8cae 0x1ac12686c91b0a 0x2fc3df827104de) (w 0xc4429380890bea 0x4245fa886700da 0x16d4054880910ca 0x1ae32b892d0c0e)) (q (w 0x1ac3f480410a21 0xf45108007011e 0x1944468806680d7 0x19e32b8981059e) (w 0x13e12d804f03b9 0x78c10182971b45 0x1d0c34880c10202 0x156432a89f30736))) (q (q (w 0x23e32b892d0396 0x1e9c2c9804d0a5d 0x13634885730c12 0x19340e5810505cd) (w 0x34c2054c0070caa 0x72c2ac8d8503ca 0x10b422681148157 0x2c6037854d0852)) (q (w 0x15041768aab00bd 0x18f422987310156 0x260403e80830b6a 0xa64151857100ce) (w 0x24b408282e50152 0x72c32a864d0cae 0x17e054819f000e 0x1dc4568dd90f2d))))))) (q (q (q (q (q (q (w 0x235c2d380b98112 0xf4191800700be 0x2ffc429405f9442 0x10b41e084190fe2) (w 0x9b40fb8eb10b0e 0x2ee3fd87430d22 0x2b7c383831d013d 0x1a8c35f807f04e6)) (q (w 0x195432686571302 0x1fdc3f18dd90f02 0x1ec267409f83b2 0x3ac42168b4d0972) (w 0x27c61987f11922 0x314c3fb87e30032 0x1b9c05d81cb0646 0x1ac02f87fb059e))) (q (q (w 0x660038a21007a 0x376404f80730f01 0x76c2bf84c080e7 0x10b422882af10a6) (w 0x30cc6488eb10ba2 0x64173829500e6 0x1954373864d0176 0x314c0e5856b059e)) (q (w 0x1c191805f0ff6 0x6601e806b1442 0x23440338537011d 0xb3202fc6571302) (w 0x14dc2ed87991cf6 0xa8c31e87310156 0x16d408280a9033e 0x19543268657125a)))) (q (q (q (w 0x1ce003807700de 0xad45f481770099 0x38417282e7018a 0x22a440a8537020a) (w 0x22403988af116a 0x16d40e5805f0106 0x19543268657125a 0x2a0c16b404d800e)) (q (w 0x113414685d3048a 0x2e4456879711ae 0x1342d3808900ee 0x7ec11a404d800e) (w 0x1ce3a1869103c6 0x254426f84570dd1 0x1fd415785770a0a 0x10ac21683c110a6))) (q (q (w 0x291c4968035003a 0x274c40187fd0cae 0xd6678806f0ff6 0xe0c1d1880700e6) (w 0x274c0e58e1d13ea 0x1fdc3fd87fd1006 0x24b44f9804d0fc6 0x1c00c86570caa)) (q (w 0x6601e806b0b6a 0x217c1c380210cfd 0x9b42ea842d0c6e 0xe6c0bf80bf12de) (w 0x1c643738651100a 0x32b44048861059e 0x1ad43c48dd910b6 0x16d41918b471b66))))) (q (q (q (q (w 0x1363f488611012 0x17a42ef8241056d 0x1afc43082290b0a 0x1a7432a89f30d46) (w 0x640481cd0002 0x2d1c64f826d0cf9 0x300a03dc8611012 0x841d181e3052e)) (q (w 0x86364875304b2 0x1efc010800100f5 0x16d41cd817f0182 0x1944402886d1012) (w 0x27cc32b8981059e 0x219c5fa88650caa 0x29d4226801c8003 0x219c000806f195a))) (q (q (w 0x21b432b892d009a 0x1ac00c88650fd2 0x601e8a21000e 0x3aec216826d0d25) (w 0x7dc2508ecd0782 0x167429f895d07b6 0x661918007145a 0xa6a00ec1f70689)) (q (w 0xc9201ec0a9052a 0x2b4c08b87b90abe 0x92c2c4803d11d6 0x1a8c3a586bf0002) (w 0x288402a403d800e 0x19440e580a6809b 0x7dc02688eb059e 0xacc510803d068a)))) (q (q (q (w 0x190a01ec0070002 0x24c728404d810a 0x9d46ef877105da 0x1fec3ff81cb00ab) (w 0xacc01e87e30fee 0x260435186bf0002 0xf62b880070cae 0x1624302855f0b81)) (q (w 0x1ae174824b0be2 0xf0472888e70b09 0xd14583833703ee 0x244442e806b10da) (w 0x1f46568a750a9a 0x377c397877100de 0x1fa4084886904ea 0xf4404886110ca))) (q (q (w 0x1afc00082b31442 0x195c4c086a30e96 0x4f4382403d800e 0x158c08284a480f7) (w 0x195c4968e1d0a86 0x1f402640858396 0x194481822d010a 0x1dc40b382ed1ca2)) (q (w 0x1d2c35f82751bbe 0x72c32b89810d46 0x237401788f8809b 0x72c03d804d105a) (w 0x195c49689810566 0xc74382809a805f 0x23ac13a8ddf0ee2 0x1d2c35f802f104a)))))) (q (q (q (q (q (w 0x30c2f1402f8d46 0x1e9c0bb82a305ce 0x158c13a8e510e86 0x1ff44e981cb1c3a) (w 0xbc3fb87fb0ffe 0x195c49689810566 0xbe32a89f30c9a 0x10b41e08db90d91)) (q (w 0x5c4bf8701013a 0x1bc656870510da 0x219c6ef872f063a 0x21943f4886917ea) (w 0xf4017880910c2 0x195c402874b148e 0xbe00080070d46 0x95a01ec1cb0e0d))) (q (q (w 0x1c2026c6571302 0xcdc456817d0a9a 0x7240e1835b00de 0x13422785f50ca2) (w 0xacc00382cf0e0e 0x1fec46a88250002 0x94455a406591de 0xf7a038c2cf0ca2)) (q (w 0x96c03e863d065a 0x19544c0864d00e2 0x1945778aab0cae 0x209400082b3000e) (w 0x400e87fb11aa 0x1c62ce824a80cb 0x196017800100ca 0x2a414a8045038d)))) (q (q (q (w 0x1a8c35f803d03ee 0x360c0584045800e 0x30344fa40859a5a 0x2c405483830546) (w 0x1f404180010566 0x19c03b826f04e2 0x1c6432b892d0ae2 0xbc0328045059e)) (q (w 0xa8c280408f800e 0x2bbc555863d065a 0x11404788151152 0x195432680010566) (w 0x194033807d0112 0xf7a022c0070ae2 0x7401e406781f6 0x15fc213401d800e))) (q (q (w 0xb9a047c48f089a 0x1fc430082a301fe 0x7dc348806f011e 0x9cc5558781068a) (w 0x4159801d04da 0x195432681cb005e 0x1fdc3f1800700ca 0x9b401e401d808a)) (q (w 0x4f4516803903ee 0x28840038065003a 0xa3a00ec02f0002 0x239c28685850d12) (w 0x109c27683c109a2 0xcdc2a6844d10ba 0x1bc041807d195a 0x25bc227885f0f12))))) (q (q (q (q (w 0x20242b882b30d6a 0x1c2440287e910c2 0x1c32b8981059e 0xde417f404590da) (w 0x8fc42d40658806 0x21743e58b5700ca 0x1614286812500a2 0x20245108007039a)) (q (w 0x2fc027886510c2 0x19442b8839b02fe 0x1c32b8981059e 0x32b41288084809f) (w 0x9bc3c48685009e 0x9b435a8aef1556 0xbc00082b3008a 0x1c643f488611012))) (q (q (w 0x219432b892d059e 0x40388007003a 0x70c47f401d805e 0x9641cd81fb0406) (w 0x11632b8981009a 0xd244e482ef12c9 0x1c02280770f2e 0x23bc46a88250566)) (q (w 0x4940c887d8809f 0x5fc07a832d0f72 0x209416786510736 0x944033863c80a3) (w 0x2bbc555879700a2 0xacc02780518d6a 0x1c32a864d0002 0x23a43fd88d5104a)))) (q (q (q (w 0xeb4036404f803a 0x22b43cb844d042a 0x114037808900ee 0x14446a88250566) (w 0x23543fd88e9009e 0xbc00082b3104a 0x1c00e86550c9a 0x14dc05681dc808b)) (q (w 0xa5c34387330156 0x16d40338083043e 0x12e025819d0396 0x1ff436483830069) (w 0x1afc01e87430096 0x193432b892d0d46 0x1c02281cb0caa 0x156201ac02f003a))) (q (q (w 0x9c41378c0d198a 0x19c02f808300fa 0x24b42da82b30372 0x72c32a864d0cae) (w 0x9bc6d2404f84da 0x1f8c3fb89d304e2 0x41598035009e 0x195c496802f0b6a)) (q (w 0x1c02281cb003a 0x6e40258510806b 0x1a8c35f803d0e86 0x19543268657125a) (w 0x2243a6806c8097 0x1c288821500be 0x12c13685b50372 0xbc0008045006a)))))))) (q (q (q (q (q (q (q (w 0x161201ac007003a 0xe6c10181fb0182 0x195c4c0804d04b2 0xd12022c65513e6) (w 0x113421383c116a2 0x291c0378cad14ea 0x12e43387e90cae 0xacc010826f0b09)) (q (w 0x1efc43088090b6a 0xe6c0bf80450182 0xb3c32882b30096 0x19544f986571302) (w 0x2fd43f4886510c2 0xbc00e803510ce 0x19ec000c001000e 0xf0477e87f2803b))) (q (q (w 0x4090858717fe 0x23c3c040219442 0x1a44136827300de 0x1c01081f7007a) (w 0xf0411f40218ff6 0x288434881f70b0e 0xb3c38480210fe2 0xbe00e80070ff6)) (q (w 0x14ca01ac4a70959 0x3fc14b87f5122a 0x33c401a87f70fc6 0x20404387f10ff6) (w 0x193401087f1005e 0x1bec3848719125a 0x200c16786570caa 0x3ca010c007003a)))) (q (q (q (w 0x1bc5d984270782 0x1e24328844d02fe 0xc4435a82cf10b6 0x8440488610fd2) (w 0x860008121000e 0x9d413f83370115 0x1ffc0e5807f1576 0x1f8c3fb87fb1006)) (q (w 0x1a8c35f8571003a 0x195432686571302 0x2c1a017c0070042 0x244442f885d012a) (w 0x1bc6568a75173e 0x1fa443688690e5e 0x1c24017880910c2 0x28840038021059e))) (q (q (w 0x132010c0010242 0x2d04214802f80de 0x1244136810f0916 0xe426c83fd07ca) (w 0x7dc10486270c46 0x28b42ce821d12ba 0x144201cca21000e 0x1fc02a87ff0646)) (q (w 0x195435f89810c9a 0x1f8c2b886a30cae 0x743fd81cb0fee 0xf60108a21000e) (w 0x3dc11d86af05e9 0x1ac5a381d901fa 0x9d43508ddf0576 0x1d2c0bf831700fa))))) (q (q (q (q (w 0x1a8c07080310ca2 0x20240908a21059e 0x21a400381090fd2 0xf400080210072) (w 0xfa413282ae8043 0x10b4030865909b6 0x1fdc3f180728063 0xe8c32a89f3100e)) (q (w 0x24b470e81cb0d92 0xc4214403d8cae 0x1bc678842b1462 0x200c4e985b5007a) (w 0x72c3fe86c90706 0x10b405140318ff6 0x25fc3a183c1082a 0xc43ff82750e02))) (q (q (w 0x200c0e586c90706 0x743fd87fd13a6 0x291c351874b0002 0x7600380210cae) (w 0x49a018c0df0d91 0x1e9c127834903ca 0x19543928e1d13e6 0x72c03f803103f6)) (q (w 0x1ca018c8050d56 0x1fc018825904ea 0xe8c40286ab0d2a 0x1b2432a87251c3a) (w 0x1ff44e980318396 0x19ec3fd87e30fee 0x1c000801d0c0e 0xaec6bd401d8042)))) (q (q (q (w 0x1afc3b88ddf0482 0xf632a89f30d46 0x2fd401e806910d1 0x1a7c188885b0212) (w 0x384060863d0eba 0x4840bf865513e6 0x1c40286730002 0x743f488090042)) (q (w 0x39542ae403d8c0e 0x94c12785c30782 0x21a400b858b0e02 0x195439286a30e96) (w 0x21945fa86e114c6 0x5e436806f10ce 0xf400b844d0035 0x5fc3c4885b00de))) (q (q (w 0x1fa443281650622 0x19cc392801d17ea 0x8409088050caa 0xc7a000c0070002) (w 0x2b4c3da4017834a 0x6e40286c70246 0xc00282b10449 0x63c0468a18803b)) (q (w 0xf600382a90043 0x13418e81f705ad 0x62403782751bbe 0x2c097822517de) (w 0x740008007007a 0x14c3da401d800e 0x2b441658c130f42 0x6cc350801b15a6)))))) (q (q (q (q (q (w 0x4840af8813031e 0x4003818d003a 0x1b1c16787190e12 0xc744df401b900a) (w 0x3a5200ec2b1039e 0x1401ec007015e 0x1c00e800b044a 0x3acc68b401d8002)) (q (w 0x139c022c6c5183e 0xbcc0fb8adf0d16 0x34406a834d063a 0x12e003827517de) (w 0xd340e781f702a5 0x307c4b18d16809f 0x15b40fa86c305d2 0x9d416b8043063a))) (q (q (w 0x15b42fd81f48087 0x237c5a784a10c46 0xc5427380430352 0x13c0b6863b05e6) (w 0x2d402780a104ea 0x12c0c4806f0166 0x5c09783b304ea 0x40b6800703ae)) (q (w 0x114345404394e2 0xd4a022c2751576 0x21a471f82ef08d2 0x139c02288cf0f7a) (w 0x73c238831d05e6 0x92c1ed82b106f2 0x2d9c07881f7169e 0x14048818f063e)))) (q (q (q (w 0x40038a710086 0x6cc60f8e508087 0x7dc048818f012e 0x4003831f002e) (w 0x1a5416787190df6 0x7dc0174045900a 0xbe18e81c50636 0x11409782751576)) (q (w 0x5b402188050d8e 0x10e000818d000e 0x60a00dc07b0035 0x1bec0788097132a) (w 0x23ec3d0404b859e 0x307c68b89fd00ea 0x201434a8e51009a 0x7dc5e7404d84ea))) (q (q (w 0x1c640c781b3009a 0x4840ad815f059e 0x1c0c6801b0086 0x65a00dca210002) (w 0x2bc00b83210472 0x10e0038001007a 0x13618f81f701b1 0x1c0b68043000a)) (q (w 0x1ec00e40438002 0x1c00d89e70086 0x3640fb803a803b 0x8cc00e815f0292) (w 0x4003801b13ce 0xac40dc82228037 0x1400ec2bd063e 0x9d40178dde8077))))) (q (q (q (q (w 0x1b5c60f4043825e 0x377c7288dc1189e 0x1a5416787190dce 0x13e351874b100a) (w 0x13c4678e270585 0x11426182cf0e32 0xc7c0c781f7031a 0x1c2b8816d0086)) (q (w 0x5a022c01b0002 0x1c00080430042 0x1c7c30c897a809f 0x14640d8979102e) (w 0x12a02fc5231199 0x63c0c6883d090e 0x13c00180050122 0x1c02288050d8e))) (q (q (w 0xf2022c01b0002 0x7dc18f81db0016 0x1144f3800101b2 0x279c026403d800e) (w 0x1c022803d000a 0x370428c8c3a807b 0xb3c07587191bbe 0x4840af814913c6)) (q (w 0x6c0008007007a 0xf6568885c8037 0xbc2274045869e 0x1ef420387a0805f) (w 0x12e41e82ef0f82 0x13611381a7038d 0xc7c0b68205134d 0x6c0008007002e)))) (q (q (q (w 0x10e00080070086 0x6cc2bf84d51bbd 0x634225848507d2 0xb24302404f800e) (w 0x115419082e9076a 0x13c0cb89d513be 0x10ac000831f000e 0x20ac42f404f9462)) (q (w 0x12e40286c70096 0x1c1c60f80370089 0x6344f389d513d2 0x286c216804f0096) (w 0xb3c38c831f03ee 0x43401580250066 0x144f68ea3014a 0x400380430006))) (q (q (w 0x2c3c3c240258036 0x5240ad81210416 0x2382015c15f02ae 0x1c216844b0672) (w 0xf0477e803c806f 0x1a8418e80371572 0x1c0c781b31bbe 0xb3c38c87090002)) (q (w 0x1f6201bc6a30e96 0x27f40e584410dde 0x1b1c02a8c1f1d86 0x8a01ec8050d2a) (w 0x90c32483f90d52 0x1ec15883010452 0x1a8c13f803d0ae2 0x27cc62888050d8e))))))) (q (q (q (q (q (q (w 0x26fc15d831d0caa 0xb3c38c81eb13aa 0x25043c288c08047 0xdc011403d919e) (w 0x59c01581570036 0xf413a88050d2a 0x484000815f0292 0x1f4a00dc007004a)) (q (w 0x278c3c288c5080e 0x2014363803d0036 0x94090815f0292 0x8e200dc001000e) (w 0x8e005818f015e 0xc7c00b806316cd 0xae0fb831e804b 0x1e3c3cb85230f31))) (q (q (w 0x7e00f80d904e6 0x5c0b680210056 0x1c01286e114c6 0x7c428740258002) (w 0x167451684d70496 0xd4537402b84fa 0x1f7c24c82cb1942 0xb3c37d80f10052)) (q (w 0x195439288050d56 0x15ac5a78010806f 0x2d431685d50ba6 0xc8c015818d016e) (w 0x624003830b1442 0x2c0038189015e 0xc7401f885e8023 0x1dac00880d1006e)))) (q (q (q (w 0x94011830b1442 0x4600380010036 0x118427683cb0999 0x1f0408384310cce) (w 0x1eac3d887b90f66 0x1d402e88270f4a 0xb3c38c87090df6 0x232c07c840a8057)) (q (w 0x229c42f88b70f6a 0x1bec51082d30056 0x148c3dd4037859e 0xf0a01ec7ab0f72) (w 0xf403a885f01f2 0xfe32a89f312e2 0x229c42f805f1195 0xfc14a82250056))) (q (q (w 0x19544f98c51006e 0x2c05e80230022 0x6c0008007004a 0x40b680168023) (w 0x12d425387aa802f 0xa43ef82cb1942 0x195439288050d56 0x2443818a288047)) (q (w 0x7dc003802301e2 0x2d9c2bf8a2116ae 0x44002831f0036 0xac415640238002) (w 0xa4403781b50032 0x4340c58a290312 0x2d5c2bf8023031e 0xc7c0d4800716ce))))) (q (q (q (q (w 0x6c5108011000a 0x191476140198002 0xb412d89fd1a2e 0x25c0c4809100de) (w 0xb3c40286fb0d2a 0x1c510801905a6 0x1418f81f70036 0x1c00e80010022)) (q (w 0x6600880050006 0x1c940c480f10069 0x195403786fb0d56 0xe2c11f82cf100a) (w 0xf0400080071196 0x6442f88a716ce 0x3282011c011000a 0x63c07884750816))) (q (q (w 0x1a5439f87930122 0x22dc16788050df6 0x1c18f81f70046 0x229c00880050002) (w 0x144a002c01910be 0x11ac0ba844906e6 0x256c1ee8d5b0516 0x6c0ae80048023)) (q (w 0x27040898dd68033 0x9b4139840306f2 0x34418e825515be 0x1400080070216) (w 0x8e40286c70036 0x10841e08a810f25 0x4541bc8461085a 0x9cc201879f0f22)))) (q (q (q (w 0x62404c802f04da 0x6400383730046 0x5c00882cf0e32 0x46000801b000a) (w 0x1ed200bc1d303d9 0x209c08a885f02d6 0x201438c86c7002e 0x44c2168197059e)) (q (w 0x153408680331436 0x4466b80a51d46 0x6c0028001000e 0x5e5f782248023) (w 0x1c04c80210312 0x5e00b80068033 0x5c50b811b00d9 0x4400d8005081a))) (q (q (w 0x65c25f806c802f 0x6c20682a7090a 0xcec23781968043 0x17e43d4848d0256) (w 0x84206806d0bfa 0x5c55782a90426 0x1400080070032 0xaf200bc0110036)) (q (w 0x66003805917de 0x234c3ea8bf91391 0x278c214842d03de 0x1c64610818b1382) (w 0x860888187059e 0x8400580d30579 0x6400d8017000e 0x2e00080050022)))))) (q (q (q (q (q (w 0x14142ff8049032d 0x107c1c08ab30922 0x33418a82f314b2 0x1c00e82bd0426) (w 0x2abc00b80110036 0x1400581890132 0x9cc38e40178002 0x560038015009a)) (q (w 0xbc14a827318b1 0x1c32a89f3057a 0x62404c8015002e 0x1034008800b155e) (w 0xea002c001000a 0x1c00880050006 0x1611087d28007 0x1e1445b8819118a))) (q (q (w 0x314401c800b93c6 0x48400d865513e6 0x4001815f0292 0x1e9429b80308023) (w 0x563db87bb0f72 0x1f2c42e805310cd 0xc3200bc85f10b6 0xbac577824f06e2)) (q (w 0x2014363825515be 0x33043c288bc8033 0x16c162855f09ce 0x6418e830105aa) (w 0x210c25784b30962 0x12ec01e818f003e 0x1954392804700ea 0x5c02086e114c6)))) (q (q (q (w 0x7dc32a89f318a2 0x1d401e818f003e 0x1b845318939008e 0x1200bc2cf0e12) (w 0x5c4f18ea7004e 0x314449c80470976 0x1954384872513e6 0x6c0038011059e)) (q (w 0x57c0ab81490242 0x15a002c0010006 0x243400a401182be 0x4ac312846f063a) (w 0x17f408485f908e6 0x1c303803900da 0x2c00080a5081a 0x1c244f9801118a2))) (q (q (w 0x48400d82cf0caa 0x4001815f0292 0x24000c00d000a 0x161b480008007) (w 0x2003c3650001 0x4c0004009801e 0x3e1b380008017 0x2008c8110001)) (q (w 0x2c07440139122 0x1fba00ac0090006 0x427281210622 0x4442800f000a) (w 0x44009872e802f 0xc3f7871f0c36 0x66004800b0002 0x2c3a00dc36b0001))))) (q (q (q (q (w 0x7625c805105f2 0x444686a71311 0x7c3e38888803f 0x1c7c442888d0866) (w 0x641a38899112e 0x2c00180090002 0x10cc18a801c8033 0x641678719111a)) (q (w 0x2400a88850e3e 0x14000800b0006 0x262c1bd4019801e 0x64442806f00f2) (w 0x6600a80030002 0x1400781b709c9 0xf2411f8896803b 0x186c00b80219112))) (q (q (w 0x4442801b1132 0x194400e8020802f 0x1fbc00b8019059e 0x4442801b1132) (w 0x2c3c17c88a2802f 0x5c18a80208033 0x1400d8899110a 0xa5a00ec00f0002)) (q (w 0x1f3c36688fb025a 0x22140c7818d0f5e 0x223400b83151112 0x1400080130022) (w 0x17dc0408087001e 0xc0048885003a 0x32010c0010016 0x1bc0d081211dfa)))) (q (q (q (w 0x841678709003a 0x5c18a88890792 0x54442801b1132 0x36002800f0002) (w 0x22244a580190971 0x2400a888d062a 0x14000800b0006 0x10b47404003801e)) (q (w 0xe000800d0006 0x3c003842b0019 0x340038422800b 0x1fbc0004007801e) (w 0x226400040038006 0x1bc00240098036 0x1e2168006800b 0x40c07e849b1091))) (q (w 0xe6c38484b31112 0xb3c267801f0972 0x240018011111a 0x1c00280010026) (w 0x0 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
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
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h31 h32 h43 h55 h59 h60 h61 h80 h95 h96 h112 h123 h124 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u107 := (R u43 Z2170 43)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3051 123) 124) 127)
  have good : Claims4 f s2577855 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3978 u121 121),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1038,(R u98 Z1938 98),(R u124 Z3111 124)⟩,⟨⟨Z316,(R Z4062 u121 121),Z316,Z316⟩,(R u32 Z1202 32),(R u34 Z2132 34),Z3498⟩,⟨Z529,Z1455,Z2354,Z3733⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 (R Z1745 u66 66) 98),(R (R Z2747 u119 119) u125 125),Z3897⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4002,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1071,Z1997,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z342,(R Z4098 u121 121),Z342,Z342⟩,Z1248,(R u43 Z2183 43),Z3572⟩,⟨Z618,(R u32 Z1502 32),(R u63 Z2398 63),Z3773⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1801 34),Z2783,Z3918⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4022,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1113 82),Z2031,Z3321⟩,⟨⟨(R u1 Z420 1),Z4129,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1306 18),(R (R Z2271 u107 107) u112 112),Z3615⟩,⟨Z640,Z1535,(R u34 (R u18 Z2551 18) 34),Z3810⟩,⟨Z917,Z1852,(R Z2881 u55 55),Z3939⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4042 u91 91),(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1176 u95 95),(R u43 Z2076 43),Z3441⟩,⟨⟨(R Z483 u2 2),(R Z4147 u121 121),(R Z483 u2 2),(R Z483 u2 2)⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3682⟩,⟨Z663,(R u34 (R u1 Z1668 1) 34),Z2653,Z3854⟩,⟨(R u18 Z981 18),Z1894,(R (R Z2935 u59 59) u61 61),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3983 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1046,(R u98 Z1949 98),Z3190⟩,⟨⟨Z320,Z4084,Z320,Z320⟩,Z1215,(R u98 Z2151 98),Z3524⟩,⟨Z533,(R (R Z1471 u31 31) u61 61),Z2364,Z3739⟩,⟨(R (R Z776 u95 95) u111 111),(R u43 Z1754 43),Z2753,(R Z3901 u91 91)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4007,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1076,(R (R Z2009 u111 111) u119 119),(R Z3228 u125 125)⟩,⟨⟨Z346,Z4106,Z346,Z346⟩,Z1259,(R (R u43 Z2193 43) u59 59),Z3578⟩,⟨Z622,Z1507,Z2446,Z3791⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1813 34),Z2794,Z3922⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4027,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1126,Z2043,Z3328⟩,⟨⟨(R u1 Z426 1),(R Z4134 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1323 82),Z2285,Z3620⟩,⟨Z647,(R Z1547 u96 96),(R u98 (R u82 Z2577 82) 98),Z3823⟩,⟨Z934,Z1866,Z2898,Z3943⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4046 u91 91),(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1180 u95 95) u119 119),Z2089,Z3460⟩,⟨⟨Z498,(R Z4153 u115 115),Z498,Z498⟩,Z1394,Z2330,Z3689⟩,⟨Z671,(R u98 (R u65 Z1694 65) 98),(R u124 Z2690 124),Z3873⟩,⟨(R u82 Z998 82),Z1903,Z2972,(R Z3964 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3990,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1053,Z1962,(R Z3198 u61 61)⟩,⟨⟨Z331,Z4089,Z331,Z331⟩,(R Z1229 u96 96),(R u98 Z2160 98),Z3540⟩,⟨(R (R Z562 u91 91) u107 107),(R Z1494 u95 95),(R Z2377 u112 112),Z3756⟩,⟨(R u80 Z814 80),(R u43 Z1766 43),Z2761,Z3908⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4011 u121 121),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1087 18),Z2016,(R u63 Z3266 63)⟩,⟨⟨Z353,Z4110,Z353,Z353⟩,(R (R Z1285 u91 91) u121 121),(R u43 Z2224 43),Z3589⟩,⟨Z628,(R u32 Z1512 32),(R Z2459 u16 16),Z3799⟩,⟨(R u82 Z903 82),(R u98 Z1829 98),Z2804,Z3928⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4031 u121 121),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1135,Z2056,Z3337⟩,⟨⟨(R u65 Z443 65),(R (R Z4138 u112 112) u121 121),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1331 82),(R Z2300 u61 61),Z3637⟩,⟨Z652,(R u32 (R Z1628 u31 31) 32),Z2597,Z3835⟩,⟨Z940,Z1874,(R (R Z2907 u119 119) u128 128),Z3949⟩⟩,⟨⟨⟨Z302,Z4053,Z302,Z302⟩,(R u32 Z1187 32),(R (R Z2114 u107 107) u121 121),Z3465⟩,⟨⟨Z512,Z4158,Z512,Z512⟩,(R u32 Z1406 32),Z2335,Z3706⟩,⟨(R u80 Z700 80),(R u98 Z1730 98),Z2700,Z3881⟩,⟨(R u82 Z1009 82),(R u34 Z1911 34),(R u124 Z3004 124),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3997,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1064,(R Z1982 u55 55),Z3220⟩,⟨⟨Z335,Z4094,Z335,Z335⟩,Z1239,(R u43 Z2172 43),Z3546⟩,⟨(R u80 Z597 80),(R Z1498 u125 125),(R u63 Z2390 63),Z3762⟩,⟨Z830,(R (R Z1796 u107 107) u115 115),Z2778,Z3913⟩⟩,⟨⟨⟨Z172,(R Z4017 u91 91),Z172,Z172⟩,(R u82 Z1103 82),Z2025,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R u80 Z399 80),Z4125,(R u80 Z399 80),(R u80 Z399 80)⟩,(R u18 Z1297 18),Z2241,Z3596⟩,⟨Z633,(R u32 Z1516 32),Z2511,Z3805⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),Z2872,(R Z3934 u115 115)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4037 u91 91),(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1154 u31 31) u55 55),(R u43 Z2065 43),Z3385⟩,⟨⟨(R u65 Z450 65),Z4143,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1343,Z2311,Z3661⟩,⟨Z657,(R u32 (R Z1632 u16 16) 32),(R (R Z2616 u55 55) u59 59),Z3842⟩,⟨Z970,Z1881,Z2922,(R Z3955 u115 115)⟩⟩,⟨⟨⟨Z309,Z4058,Z309,Z309⟩,(R u32 Z1196 32),(R u34 Z2122 34),Z3491⟩,⟨⟨(R u43 Z522 43),Z4164,(R u43 Z522 43),(R u43 Z522 43)⟩,(R u124 Z1440 124),Z2342,Z3721⟩,⟨Z724,(R u98 Z1736 98),(R (R Z2722 u55 55) u61 61),Z3885⟩,⟨Z1025,(R u34 Z1922 34),(R u124 (R u123 Z3100 123) 124),Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3980,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1039,(R u98 Z1942 98),(R u124 Z3112 124)⟩,⟨⟨Z317,Z4064,Z317,Z317⟩,Z1205,(R u34 Z2134 34),Z3505⟩,⟨(R u43 Z530 43),Z1464,Z2361,Z3735⟩,⟨(R Z750 u31 31),Z1746,(R (R Z2748 u119 119) u125 125),Z3898⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4003,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1072,(R (R Z2005 u111 111) u119 119),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z343,Z4102,Z343,Z343⟩,Z1251,(R u43 Z2185 43),Z3574⟩,⟨Z619,(R u32 Z1503 32),(R u63 (R u43 Z2399 43) 63),Z3786⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1802 34),Z2787,Z3919⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4024,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1115 82),Z2034,Z3323⟩,⟨⟨(R u1 Z421 1),(R Z4130 u121 121),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1316 82),Z2276,Z3617⟩,⟨Z643,Z1536,(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨Z922,Z1854,(R Z2883 u55 55),Z3940⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4043 u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1177 u95 95) u119 119),(R u43 Z2077 43),Z3445⟩,⟨⟨Z486,(R Z4148 u121 121),Z486,Z486⟩,(R (R Z1364 u31 31) u59 59),(R Z2327 u125 125),Z3683⟩,⟨Z664,(R u34 (R u1 Z1669 1) 34),Z2654,Z3861⟩,⟨(R u18 Z983 18),Z1898,(R (R Z2938 u59 59) u61 61),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3984 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1048,(R u98 Z1950 98),Z3194⟩,⟨⟨Z323,(R Z4085 u112 112),Z323,Z323⟩,Z1218,(R u98 Z2152 98),Z3536⟩,⟨Z539,(R (R Z1473 u31 31) u61 61),Z2365,Z3741⟩,⟨(R u80 Z804 80),(R u43 Z1763 43),Z2755,Z3902⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4008,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1077 18),(R (R Z2010 u111 111) u119 119),(R Z3229 u128 128)⟩,⟨⟨Z347,Z4107,Z347,Z347⟩,Z1260,(R (R u43 Z2195 43) u59 59),Z3579⟩,⟨Z624,Z1508,Z2452,Z3793⟩,⟨(R u18 Z890 18),(R u98 Z1826 98),Z2795,(R Z3923 u91 91)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4028 u115 115),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1129,Z2044,Z3331⟩,⟨⟨(R u65 Z437 65),(R (R Z4135 u112 112) u115 115),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1325 82),Z2294,Z3632⟩,⟨Z648,(R Z1552 u96 96),(R u98 (R u82 Z2583 82) 98),Z3826⟩,⟨Z935,Z1867,Z2901,(R Z3944 u91 91)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4047 u91 91) u121 121),(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1181 u95 95) u119 119),Z2097,Z3462⟩,⟨⟨Z501,(R Z4154 u115 115),Z501,Z501⟩,(R u32 Z1395 32),Z2331,Z3691⟩,⟨(R Z694 u16 16),(R u98 (R u65 Z1695 65) 98),(R u124 Z2691 124),Z3874⟩,⟨(R u82 Z1000 82),Z1905,(R Z2989 u60 60),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3992,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1057,Z1965,(R Z3199 u61 61)⟩,⟨⟨Z332,Z4090,Z332,Z332⟩,(R Z1234 u96 96),(R u98 Z2161 98),Z3542⟩,⟨(R (R Z563 u91 91) u107 107),(R (R Z1495 u95 95) u125 125),(R Z2381 u112 112),Z3758⟩,⟨(R (R (R u80 Z827 80) u96 96) u112 112),Z1769,Z2762,(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4012 u121 121),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1088 18),Z2019,(R u63 Z3267 63)⟩,⟨⟨(R u80 Z384 80),(R Z4111 u121 121),(R u80 Z384 80),(R u80 Z384 80)⟩,Z1288,(R u43 Z2228 43),Z3591⟩,⟨Z630,(R u32 Z1513 32),(R Z2460 u16 16),Z3800⟩,⟨(R u82 Z906 82),(R u98 Z1836 98),Z2805,Z3930⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4033,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1141,(R Z2059 u112 112),Z3339⟩,⟨⟨(R u65 Z446 65),(R Z4140 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1332 82),(R Z2302 u61 61),Z3639⟩,⟨Z653,(R u32 (R (R Z1629 u16 16) u31 31) 32),Z2598,Z3837⟩,⟨Z949,Z1875,(R (R Z2909 u119 119) u128 128),Z3951⟩⟩,⟨⟨⟨Z306,Z4055,Z306,Z306⟩,(R u32 Z1190 32),(R (R Z2116 u107 107) u121 121),Z3467⟩,⟨⟨(R u43 Z516 43),(R Z4159 u121 121),(R u43 Z516 43),(R u43 Z516 43)⟩,(R u32 Z1411 32),Z2337,Z3716⟩,⟨(R u80 Z701 80),(R u98 Z1731 98),Z2710,Z3882⟩,⟨(R u82 Z1012 82),(R u34 Z1916 34),(R u124 Z3007 124),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3998,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1065,(R Z1983 u55 55),Z3221⟩,⟨⟨Z336,Z4095,Z336,Z336⟩,Z1242,(R u43 Z2174 43),Z3553⟩,⟨(R u80 Z598 80),(R (R Z1499 u95 95) u125 125),(R u63 Z2392 63),Z3763⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1798 u107 107) u115 115),Z2779,Z3914⟩⟩,⟨⟨⟨Z175,Z4018,Z175,Z175⟩,(R u82 Z1107 82),Z2026,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z402,Z4126,Z402,Z402⟩,(R u18 Z1299 18),(R Z2249 u60 60),Z3602⟩,⟨Z634,Z1525,Z2513,Z3806⟩,⟨(R u82 Z912 82),(R u98 Z1840 98),Z2875,Z3935⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4038 u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1155 u31 31) u55 55),(R u43 Z2067 43),Z3417⟩,⟨⟨(R u65 Z452 65),Z4144,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1344,Z2320,Z3665⟩,⟨Z658,Z1659,(R (R Z2619 u55 55) u59 59),Z3847⟩,⟨(R u18 Z971 18),Z1886,Z2932,Z3956⟩⟩,⟨⟨⟨Z310,(R Z4059 u115 115),Z310,Z310⟩,(R u32 Z1197 32),(R u34 Z2125 34),Z3493⟩,⟨⟨Z524,(R Z4166 u121 121),Z524,Z524⟩,Z1447,Z2343,Z3722⟩,⟨Z735,(R u98 Z1737 98),(R (R Z2724 u55 55) u61 61),Z3886⟩,⟨Z1027,(R u98 Z1932 98),(R u124 (R u123 Z3101 123) 124),(R Z3975 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3981,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1043,(R u98 Z1943 98),(R (R u124 Z3123 124) u128 128)⟩,⟨⟨Z318,Z4080,Z318,Z318⟩,Z1212,(R u98 Z2145 98),Z3517⟩,⟨(R u43 Z531 43),(R (R Z1469 u31 31) u61 61),Z2362,Z3737⟩,⟨(R u80 Z752 80),(R u43 Z1751 43),(R (R Z2750 u119 119) u125 125),Z3899⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4005 u115 115),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1074,(R Z2006 u111 111),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z344,Z4104,Z344,Z344⟩,Z1254,(R u43 Z2188 43),Z3575⟩,⟨Z620,(R u32 Z1504 32),(R u63 (R u43 Z2401 43) 63),Z3787⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1810 34),Z2788,Z3920⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4025 u112 112),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1120 82),Z2040,Z3325⟩,⟨⟨(R u1 Z423 1),Z4132,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1319 82),Z2281,Z3618⟩,⟨Z645,Z1545,(R u34 (R u18 Z2560 18) 34),Z3816⟩,⟨Z924,Z1855,(R Z2884 u55 55),Z3941⟩⟩,⟨⟨⟨Z244,(R (R Z4044 u91 91) u115 115),Z244,Z244⟩,(R Z1178 u119 119),(R u43 Z2080 43),Z3451⟩,⟨⟨Z488,Z4151,Z488,Z488⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3684⟩,⟨Z665,(R u98 (R u65 Z1689 65) 98),(R Z2671 u60 60),Z3866⟩,⟨(R u18 Z985 18),Z1900,Z2965,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3985,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1051,Z1958,Z3195⟩,⟨⟨Z328,(R Z4086 u112 112),Z328,Z328⟩,Z1224,(R u98 Z2154 98),Z3538⟩,⟨Z543,Z1478,Z2374,Z3745⟩,⟨(R u80 Z805 80),(R u43 Z1764 43),Z2756,Z3905⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4009,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1081 18),Z2011,(R u63 Z3235 63)⟩,⟨⟨Z348,(R Z4108 u115 115),Z348,Z348⟩,Z1267,(R (R u43 Z2196 43) u59 59),Z3582⟩,⟨Z625,Z1509,Z2456,Z3794⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1827 98),Z2800,Z3924⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4029,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1130,Z2047,Z3333⟩,⟨⟨(R u65 Z440 65),(R Z4136 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1328 82),(R Z2297 u61 61),Z3633⟩,⟨Z650,(R u32 Z1617 32),(R u98 (R u82 Z2586 82) 98),Z3829⟩,⟨Z936,Z1868,Z2904,Z3945⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z4049 u91 91),(R Z299 u66 66),(R Z299 u66 66)⟩,Z1182,(R (R Z2111 u107 107) u121 121),Z3463⟩,⟨⟨(R Z506 u66 66),(R (R Z4155 u115 115) u121 121),(R Z506 u66 66),(R Z506 u66 66)⟩,(R u32 Z1399 32),Z2332,Z3697⟩,⟨(R Z695 u16 16),(R u34 Z1723 34),(R u124 Z2693 124),Z3875⟩,⟨(R u82 Z1007 82),(R u34 Z1906 34),(R Z2991 u60 60),Z3967⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3993,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1058,Z1971,(R Z3200 u61 61)⟩,⟨⟨Z333,(R Z4091 u115 115),Z333,Z333⟩,Z1235,(R u98 Z2163 98),Z3543⟩,⟨(R (R Z564 u91 91) u107 107),(R (R Z1496 u95 95) u125 125),(R u63 Z2385 63),Z3759⟩,⟨(R (R (R u80 Z828 80) u96 96) u112 112),Z1779,Z2769,Z3910⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4015,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1089 18),Z2020,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u80 Z387 80),Z4113,(R u80 Z387 80),(R u80 Z387 80)⟩,(R u18 Z1290 18),(R u43 Z2230 43),Z3594⟩,⟨Z631,(R u32 Z1514 32),Z2488,Z3801⟩,⟨(R u82 Z907 82),(R u98 Z1837 98),Z2859,(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4034 u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1151 u31 31) u55 55),(R Z2063 u112 112),Z3341⟩,⟨⟨(R u65 Z447 65),(R Z4141 u115 115),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1334 82),Z2307,Z3641⟩,⟨Z654,(R u32 (R (R Z1630 u16 16) u31 31) 32),Z2604,Z3839⟩,⟨(R (R Z967 u91 91) u115 115),Z1877,(R (R Z2910 u119 119) u128 128),(R Z3952 u112 112)⟩⟩,⟨⟨⟨Z307,(R Z4056 u112 112),Z307,Z307⟩,(R u32 Z1191 32),Z2117,Z3488⟩,⟨⟨Z518,Z4161,Z518,Z518⟩,(R Z1418 u60 60),Z2339,Z3718⟩,⟨(R u80 Z713 80),(R u98 Z1732 98),Z2719,Z3883⟩,⟨Z1021,(R u34 Z1917 34),(R Z3016 u121 121),(R Z3972 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3999 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1069,(R Z1984 u55 55),Z3222⟩,⟨⟨Z340,Z4096,Z340,Z340⟩,Z1245,(R u43 Z2179 43),Z3559⟩,⟨(R u80 Z602 80),Z1500,(R u63 (R u43 Z2394 43) 63),Z3764⟩,⟨(R u18 (R u1 Z836 1) 18),Z1799,Z2781,(R Z3915 u121 121)⟩⟩,⟨⟨⟨Z185,Z4020,Z185,Z185⟩,(R u82 Z1108 82),Z2028,Z3317⟩,⟨⟨Z406,(R Z4127 u115 115),Z406,Z406⟩,(R u18 Z1302 18),(R u124 Z2265 124),Z3613⟩,⟨Z637,Z1532,(R (R Z2538 u115 115) u121 121),Z3808⟩,⟨(R u82 Z914 82),(R u98 Z1841 98),Z2878,Z3936⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4040 u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1158,Z2070,Z3422⟩,⟨⟨Z455,Z4145,Z455,Z455⟩,Z1349,(R (R Z2323 u111 111) u125 125),Z3670⟩,⟨Z659,(R u34 (R u1 Z1663 1) 34),(R (R Z2620 u55 55) u59 59),Z3848⟩,⟨(R u18 Z972 18),Z1892,(R (R Z2933 u59 59) u61 61),Z3957⟩⟩,⟨⟨⟨Z314,Z4060,Z314,Z314⟩,(R u32 Z1199 32),(R u34 Z2128 34),Z3495⟩,⟨(R u43 Z525 43),Z1452,Z2344,Z3724⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1739 98),(R (R Z2726 u55 55) u61 61),Z3895⟩,⟨Z1032,(R u98 Z1936 98),(R u124 (R u123 Z3105 123) 124),Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3982,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1044,(R u98 Z1948 98),Z3177⟩,⟨⟨Z319,Z4083,Z319,Z319⟩,Z1214,(R u98 Z2148 98),Z3521⟩,⟨(R u43 Z532 43),(R (R Z1470 u31 31) u61 61),Z2363,Z3738⟩,⟨(R u80 Z755 80),Z1752,(R (R Z2752 u119 119) u125 125),Z3900⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4006 u115 115),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1075,(R (R Z2008 u111 111) u119 119),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z345,(R Z4105 u112 112),Z345,Z345⟩,Z1256,(R (R u43 Z2191 43) u59 59),Z3577⟩,⟨Z621,Z1506,(R u63 Z2402 63),Z3789⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1811 34),Z2793,Z3921⟩⟩,⟨⟨⟨Z194,Z4026,Z194,Z194⟩,(R u82 Z1121 82),Z2041,Z3327⟩,⟨⟨(R u1 Z424 1),(R Z4133 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1322 82),Z2283,Z3619⟩,⟨Z646,Z1546,(R u34 (R u18 Z2561 18) 34),Z3817⟩,⟨Z926,Z1860,Z2897,Z3942⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4045 u91 91),(R Z270 u2 2),(R Z270 u2 2)⟩,(R (R Z1179 u95 95) u119 119),Z2083,Z3456⟩,⟨⟨Z497,Z4152,Z497,Z497⟩,(R (R Z1367 u31 31) u59 59),Z2329,Z3686⟩,⟨Z669,(R u98 (R u65 Z1692 65) 98),(R Z2673 u60 60),Z3868⟩,⟨(R u82 Z997 82),Z1901,Z2971,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3986,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1052,Z1959,Z3197⟩,⟨⟨Z330,Z4088,Z330,Z330⟩,Z1227,(R u98 Z2157 98),Z3539⟩,⟨(R (R Z561 u91 91) u107 107),Z1481,Z2375,Z3749⟩,⟨(R u80 Z808 80),Z1765,Z2757,Z3906⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4010,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1083 18),Z2013,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z349,Z4109,Z349,Z349⟩,(R (R Z1283 u91 91) u121 121),Z2223,Z3586⟩,⟨Z626,Z1510,(R Z2458 u16 16),Z3797⟩,⟨(R u82 Z901 82),(R u98 Z1828 98),Z2802,Z3927⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4030,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1132,Z2053,Z3335⟩,⟨⟨(R u65 Z441 65),(R Z4137 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1329 82),(R Z2299 u61 61),Z3635⟩,⟨Z651,(R u32 (R (R Z1627 u16 16) u31 31) 32),(R u98 (R u82 Z2587 82) 98),Z3830⟩,⟨Z937,Z1872,(R (R Z2906 u119 119) u128 128),Z3948⟩⟩,⟨⟨⟨Z300,Z4052,Z300,Z300⟩,(R u32 Z1184 32),(R Z2112 u107 107),Z3464⟩,⟨⟨(R Z510 u66 66),(R Z4157 u115 115),(R Z510 u66 66),(R Z510 u66 66)⟩,(R u32 Z1400 32),Z2333,Z3703⟩,⟨(R Z697 u16 16),(R u34 (R Z1729 u2 2) 34),(R Z2696 u115 115),Z3880⟩,⟨(R u82 Z1008 82),(R u34 Z1910 34),(R u124 Z3003 124),Z3968⟩⟩⟩,⟨⟨⟨⟨Z88,Z3994,Z88,Z88⟩,Z1063,(R Z1979 u55 55),(R Z3201 u61 61)⟩,⟨⟨Z334,(R Z4092 u115 115),Z334,Z334⟩,Z1236,Z2166,Z3545⟩,⟨Z565,(R (R Z1497 u95 95) u125 125),(R u63 (R u43 Z2388 43) 63),Z3760⟩,⟨(R (R (R u80 Z829 80) u96 96) u112 112),(R Z1795 u115 115),Z2776,(R Z3912 u115 115)⟩⟩,⟨⟨⟨Z139,Z4016,Z139,Z139⟩,(R u18 Z1094 18),Z2021,(R u63 Z3272 63)⟩,⟨⟨(R u80 Z388 80),(R Z4124 u112 112),(R u80 Z388 80),(R u80 Z388 80)⟩,(R u18 Z1293 18),Z2236,Z3595⟩,⟨Z632,(R u32 Z1515 32),Z2499,Z3803⟩,⟨(R u82 Z909 82),(R u98 Z1838 98),Z2871,Z3932⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4036 u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1153 u31 31) u55 55),Z2064,Z3372⟩,⟨⟨(R u65 Z449 65),(R Z4142 u115 115),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1337,Z2309,Z3651⟩,⟨Z656,(R u32 (R (R Z1631 u16 16) u31 31) 32),(R (R Z2615 u55 55) u59 59),Z3841⟩,⟨(R (R Z969 u91 91) u115 115),Z1880,(R Z2911 u128 128),Z3953⟩⟩,⟨⟨⟨Z308,Z4057,Z308,Z308⟩,Z1192,(R u34 Z2119 34),Z3489⟩,⟨⟨(R u43 Z519 43),(R Z4162 u121 121),(R u43 Z519 43),(R u43 Z519 43)⟩,(R u124 Z1436 124),Z2341,Z3719⟩,⟨Z722,(R u98 Z1735 98),(R (R Z2721 u55 55) u61 61),Z3884⟩,⟨Z1023,(R u34 Z1918 34),(R u124 (R u123 Z3099 123) 124),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4000 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1070,Z1988,Z3223⟩,⟨⟨Z341,(R Z4097 u121 121),Z341,Z341⟩,Z1247,(R u43 Z2181 43),Z3560⟩,⟨Z615,(R u32 Z1501 32),(R u63 Z2396 63),Z3765⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1800 34),Z2782,Z3917⟩⟩,⟨⟨⟨Z187,Z4021,Z187,Z187⟩,(R u82 Z1109 82),Z2029,Z3318⟩,⟨⟨(R u1 Z417 1),Z4128,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1303 18),(R u124 Z2269 124),Z3614⟩,⟨Z638,Z1533,Z2541,Z3809⟩,⟨(R u82 (R Z916 u66 66) 82),Z1850,(R Z2880 u55 55),(R Z3937 u121 121)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4041 u91 91) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1167,Z2074,Z3430⟩,⟨⟨Z478,Z4146,Z478,Z478⟩,Z1355,(R (R Z2325 u111 111) u125 125),Z3680⟩,⟨Z660,(R u34 (R u1 Z1666 1) 34),Z2647,Z3849⟩,⟨(R u18 Z974 18),Z1893,(R (R Z2934 u59 59) u61 61),(R Z3958 u121 121)⟩⟩,⟨⟨⟨Z315,Z4061,Z315,Z315⟩,(R u32 Z1200 32),(R u34 Z2131 34),Z3496⟩,⟨(R u43 Z528 43),Z1453,Z2345,Z3725⟩,⟨(R (R Z748 u16 16) u31 31),(R u98 Z1742 98),Z2736,Z3896⟩,⟨Z1037,(R u98 Z1937 98),(R u124 (R u123 Z3106 123) 124),Z3977⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
