import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2576592 : Store4 := (node (node (node (node (node (lf 548871) (lf 62125695688721) (lf 53332555816989) (lf 100065759117336)) (node (lf 5301985295) (lf 1126003273486385306) (lf 136905372803273) (lf 131953610063926)) (node (lf 14563877013) (lf 15638077641) (lf 134706483585203) (lf 133055940280416)) (node (lf 1008911880453062808) (lf 133604958691475) (lf 1007727) (lf 1008911880453062808))) (node (node (lf 9597689991) (lf 63225878470707) (lf 576514084792107088) (lf 100066027552796)) (node (lf 7674638256168252850316) (lf 532543) (lf 138004481728683) (lf 12483264570)) (node (lf 102264984453258) (lf 7315497035) (lf 16645005554) (lf 136355146301546)) (node (lf 126455515504774) (lf 16443416725) (lf 8657969217) (lf 126455515504774))) (node (node (lf 109960827576454) (lf 531458844581576742) (lf 1013431976714698912) (lf 12885426211)) (node (lf 14161240211) (lf 581699) (lf 7584211047) (lf 15033172035)) (node (lf 34087008124942) (lf 43435743043599) (lf 576527280676700248) (lf 34087008124942)) (node (lf 129205167022219) (lf 5973385241) (lf 3227973) (lf 129205167022219))) (node (node (lf 7453250302387237781643) (lf 1531963) (lf 4353927054535982596166) (lf 126455514972206)) (node (lf 3691175955) (lf 1630279) (lf 132506990739664) (lf 16107044942)) (node (lf 53330676293661) (lf 62128917192777) (lf 8255135803) (lf 53330676293661)) (node (lf 61026049777679) (lf 123709622395033) (lf 100065222246416) (lf 61026049777679)))) (node (node (node (lf 1204359) (lf 11879702673) (lf 68725718605853) (lf 10201186328)) (node (lf 95667176464522) (lf 68723839311931) (lf 136355549880520) (lf 105565599039546)) (node (lf 1269787) (lf 1663051) (lf 1126034063570518194) (lf 15704342629)) (node (lf 811043) (lf 1744981) (lf 909375) (lf 811043))) (node (node (lf 10134610055) (lf 92487031319405306755432466) (lf 4722803382616941264928) (lf 10469621788)) (node (lf 1812111379) (lf 4228309039) (lf 1126029664986939562) (lf 123158187999296)) (node (lf 121508719730837) (lf 15906480331) (lf 8121147495) (lf 16107143280)) (node (lf 58827831894059) (lf 5973270551) (lf 3293443) (lf 58827831894059))) (node (node (lf 5033287691) (lf 12282388647) (lf 63229100089443) (lf 16107044899)) (node (lf 86321931657363) (lf 1630403) (lf 7449960527) (lf 15705071722)) (node (lf 2214830097) (lf 495439944778072078) (lf 16712016089) (lf 2214830097)) (node (lf 1400973) (lf 8120901705) (lf 3342675) (lf 1400973))) (node (node (lf 10537279629) (lf 4501284810151336230938) (lf 128108608643239) (lf 136351119769646)) (node (lf 450583) (lf 127007083520135) (lf 1085497268139327664) (lf 15033172058)) (node (lf 53330676293649) (lf 132505178579089) (lf 138004951548090) (lf 53330676293649)) (node (lf 4058562945234340462606) (lf 51133398278171) (lf 9664315408) (lf 4058562945234340462606)))) (node (node (node (lf 1597587) (lf 132503030849681) (lf 123709890928797) (lf 126454038577176)) (node (lf 114908697059469) (lf 11658900734477227950108) (lf 4501501009324950700106) (lf 12482986042)) (node (lf 6107127827) (lf 50033081278475) (lf 2007157) (lf 1015909)) (node (lf 30239724199943) (lf 14832804051) (lf 8658067577) (lf 30239724199943))) (node (node (lf 13355901063) (lf 133603213598867) (lf 123710025179345) (lf 128653330300956)) (node (lf 5570256915) (lf 576496490592567344) (lf 68727060930637) (lf 131954281152576)) (node (lf 8117414157133615939724) (lf 14027432077) (lf 974963) (lf 8117414157133615939724)) (node (lf 11745452171) (lf 7986536471) (lf 3326245) (lf 11745452171))) (node (node (lf 11476770955) (lf 12953510041) (lf 133606435250403) (lf 102266258800686)) (node (lf 116558434312338) (lf 11953940565911115726914) (lf 7449731119) (lf 16643981379)) (node (lf 4362346521) (lf 53331750412365) (lf 8389615723) (lf 4362346521)) (node (lf 1941681) (lf 53332287332377) (lf 3309929) (lf 1941681))) (node (node (lf 1140973575) (lf 103916399648923) (lf 127558852591782) (lf 12214362166)) (node (lf 83573018345606) (lf 5973286983) (lf 65428660052019) (lf 16107044954)) (node (lf 106113677893777) (lf 132506252353681) (lf 4722929499901061201980) (lf 106113677893777)) (node (lf 792729753094504590) (lf 549489738181656650) (lf 128652524994576) (lf 792729753094504590)))) (node (node (node (lf 1543626759) (lf 132504104607889) (lf 121510263619740) (lf 136349643374616)) (node (lf 114910844559501) (lf 12953559197) (lf 138004616012003) (lf 128655343566906)) (node (lf 102814874558603) (lf 112163810721930) (lf 68727329415221) (lf 136354877866086)) (node (lf 127005875364007) (lf 16443449557) (lf 8658034801) (lf 127005875364007))) (node (node (lf 40133852274697) (lf 133053390676114) (lf 123709890896033) (lf 10469998620)) (node (lf 10403111059) (lf 12953559217) (lf 15906726093) (lf 639043)) (node (lf 4228079639) (lf 44535523139655) (lf 974903) (lf 4228079639)) (node (lf 15771984011) (lf 64876689539094) (lf 3309875) (lf 15771984011))) (node (node (lf 13624270987) (lf 12886392984) (lf 827491) (lf 11677581358)) (node (lf 1677910023) (lf 1679561) (lf 62129722499121) (lf 737358)) (node (lf 6510092321) (lf 62127843434569) (lf 8255332443) (lf 6510092321)) (node (lf 1062952877965000844) (lf 136904298930389) (lf 3187075) (lf 1062952877965000844))) (node (node (lf 3154239499) (lf 138001260044443) (lf 108807751488355205353373736) (lf 123157516910646)) (node (lf 396334361072549896) (lf 14564270279) (lf 4501537042520552914994) (lf 15033213024)) (node (lf 123705863905425) (lf 6107603027) (lf 1056887) (lf 123705863905425)) (node (lf 1450033) (lf 1810525) (lf 9664692240) (lf 1450033))))) (node (node (node (node (lf 548883) (lf 62126769446953) (lf 68725718605909) (lf 102264782405656)) (node (lf 96216999387275) (lf 1126002723126591642) (lf 1117024664621465800) (lf 133053121708086)) (node (lf 14563942553) (lf 14027399305) (lf 138005018599603) (lf 136354475212896)) (node (lf 319523) (lf 133055135768770) (lf 1007679) (lf 319523))) (node (node (lf 10134560903) (lf 63225610002451) (lf 576514084792107040) (lf 102265050841116)) (node (lf 7674638256168252850312) (lf 4228341815) (lf 1126029664987136202) (lf 13087801408)) (node (lf 1286173) (lf 6241787981) (lf 16443654356) (lf 15704490090)) (node (lf 126456052375686) (lf 9003002018649834406036) (lf 8657838145) (lf 126456052375686))) (node (node (lf 109961364447366) (lf 531458844581576726) (lf 1013431976446263456) (lf 737315)) (node (lf 14161436819) (lf 614467) (lf 7584211023) (lf 15435874371)) (node (lf 34086605471758) (lf 61028197556239) (lf 576527280676601944) (lf 34086605471758)) (node (lf 1053944579064422538) (lf 6510288969) (lf 3293509) (lf 1053944579064422538))) (node (node (lf 9731940491) (lf 33539064487963) (lf 4353927054535982596134) (lf 128654538260526)) (node (lf 188435) (lf 5302198343) (lf 132506990739632) (lf 16241279054)) (node (lf 35736342700049) (lf 62128917192721) (lf 16846315755) (lf 35736342700049)) (node (lf 4058562945784431853606) (lf 136904298930329) (lf 102264245534736) (lf 4058562945784431853606)))) (node (node (node (lf 1597575) (lf 16174686383) (lf 68725987057749) (lf 10201284632)) (node (lf 95667176464518) (lf 68723570860061) (lf 1925227) (lf 12482797626)) (node (lf 3959660571) (lf 50033081294923) (lf 1126034063570387122) (lf 16107044965)) (node (lf 1315106070263562274) (lf 5973385299) (lf 576527830432464958) (lf 1315106070263562274))) (node (node (lf 11208351879) (lf 102816619585683) (lf 123710025212121) (lf 10469720092)) (node (lf 1812127763) (lf 516151) (lf 1126029114627145898) (lf 12885729344)) (node (lf 6936696433977169445004) (lf 13758980237) (lf 991351) (lf 136355683172466)) (node (lf 58827026554891) (lf 7986683927) (lf 3326211) (lf 58827026554891))) (node (node (lf 2885902347) (lf 12282388631) (lf 106993846205060452603936802) (lf 16643981347)) (node (lf 117108525670547) (lf 1663171) (lf 7449960495) (lf 16107044931)) (node (lf 4362346525) (lf 495439944778039310) (lf 136905574121688) (lf 4362346525)) (node (lf 1941675) (lf 5973286937) (lf 3318163) (lf 1941675))) (node (node (lf 112710479126669) (lf 4501284810151336165402) (lf 127008828350631) (lf 11677958190)) (node (lf 100615582834835) (lf 109964519030918) (lf 1990771) (lf 827482)) (node (lf 88521223381137) (lf 132506252353737) (lf 68726792364093) (lf 88521223381137)) (node (lf 97318524510375) (lf 51133398212635) (lf 9664413712) (lf 97318524510375)))) (node (node (node (lf 106662426919046) (lf 12953460881) (lf 123709890863261) (lf 128653061865496)) (node (lf 114908697059465) (lf 12953559227) (lf 4501501009324950700074) (lf 123157785346106)) (node (lf 6107127819) (lf 99740291179273090748661770) (lf 68727597867123) (lf 128658296356966)) (node (lf 56628540203047) (lf 16443416787) (lf 8658067569) (lf 56628540203047))) (node (node (lf 13356032135) (lf 102266796662930) (lf 123710025179297) (lf 131951865233436)) (node (lf 10403094675) (lf 576496490592567328) (lf 13429734148749317144652) (lf 133053792796736)) (node (lf 8117414155484147122316) (lf 15906611405) (lf 7986896951) (lf 8117414155484147122316)) (node (lf 15772016811) (lf 64877092290630) (lf 3260711) (lf 15772016811))) (node (node (lf 13624254603) (lf 16711688375) (lf 128658297348290) (lf 105564793733166)) (node (lf 1237015) (lf 1646787) (lf 1974385) (lf 16644595832)) (node (lf 6509830169) (lf 62127843434573) (lf 8389615707) (lf 6509830169)) (node (lf 1548429) (lf 66526963769417) (lf 3244397) (lf 1548429))) (node (node (lf 3154255887) (lf 102816351084699) (lf 127008761233574) (lf 13087719478)) (node (lf 100065692762246) (lf 5973352521) (lf 63228563054643) (lf 16241279066)) (node (lf 123705863938193) (lf 1008921229187940496) (lf 4722929499900524331068) (lf 123705863938193)) (node (lf 96768768688270) (lf 549489738181656602) (lf 131951059927056) (lf 96768768688270)))) (node (node (node (lf 4764852231) (lf 1080969475564880016) (lf 1835231) (lf 10201563160)) (node (lf 6493974569610265067656) (lf 4362592315) (lf 130307900334283) (lf 131953878499386)) (node (lf 85772310036618) (lf 128656485138570) (lf 68727597867093) (lf 15436054630)) (node (lf 127005338427527) (lf 14564368533) (lf 8658034785) (lf 127005338427527))) (node (node (lf 84122371432583) (lf 4094074931) (lf 123709622460577) (lf 11677319203)) (node (lf 12013723795) (lf 12953559201) (lf 16175177933) (lf 1597518)) (node (lf 17593931055118) (lf 61028331806795) (lf 2039929) (lf 17593931055118)) (node (lf 102816082649227) (lf 1777753) (lf 3178813) (lf 102816082649227))) (node (node (lf 11476885643) (lf 16644571318) (lf 893029) (lf 11677679662)) (node (lf 3691192343) (lf 1745097) (lf 132507057856721) (lf 15033172046)) (node (lf 18143888220177) (lf 62128917192783) (lf 8255332411) (lf 18143888220177)) (node (lf 1433647) (lf 123709622493337) (lf 83572547584016) (lf 1433647))) (node (node (lf 5301723147) (lf 846779546229620890) (lf 136905372803303) (lf 12214640694)) (node (lf 10268893333) (lf 15638012103) (lf 4501537041969656250418) (lf 126458870415456)) (node (lf 123708011454617) (lf 7718264915) (lf 1056879) (lf 123708011454617)) (node (lf 35737416622121) (lf 53332555817045) (lf 85772107743256) (lf 35737416622121))))) (node (node (node (node (lf 9518817198302440800262) (lf 62126769446929) (lf 51133398294557) (lf 105563317338136)) (node (lf 96216999387271) (lf 1548349) (lf 131957033582792) (lf 136351656640566)) (node (lf 14563877001) (lf 15638143177) (lf 133605898215603) (lf 15033401440)) (node (lf 352291) (lf 116562394103954) (lf 974959) (lf 352291))) (node (node (lf 11208302727) (lf 63225878437907) (lf 576514084792041504) (lf 105563585773596)) (node (lf 7674638256168252833928) (lf 4228341807) (lf 1126029664987136170) (lf 12885540928)) (node (lf 121506572230805) (lf 14027432139) (lf 16645005524) (lf 133057014022256)) (node (lf 7046766631) (lf 7986683987) (lf 3162371) (lf 7046766631))) (node (node (lf 1138699) (lf 531458844581478422) (lf 1013430876934635680) (lf 15435874339)) (node (lf 7748434236364146507923) (lf 680003) (lf 7584210991) (lf 15436636262)) (node (lf 1318945) (lf 61028197523471) (lf 16712114409) (lf 1318945)) (node (lf 1450155) (lf 8120967257) (lf 3342661) (lf 1450155))) (node (node (lf 10537246859) (lf 33539064422427) (lf 4353927054535982366758) (lf 131953073193006)) (node (lf 3691175943) (lf 6912860231) (lf 132506990543024) (lf 16643981390)) (node (lf 53328528744465) (lf 132506252353741) (lf 16846315707) (lf 53328528744465)) (node (lf 4058562945784431853582) (lf 136903761928345) (lf 105562780467216) (lf 4058562945784431853582)))) (node (node (node (lf 1204363) (lf 106114751783057) (lf 68725987057741) (lf 123155503644696)) (node (lf 95667109314694) (lf 68723839311925) (lf 61030211084363) (lf 13087752250)) (node (lf 6107144219) (lf 58829979623499) (lf 1099011914909499570) (lf 16241279077)) (node (lf 1368103) (lf 6241820693) (lf 2056415) (lf 1368103))) (node (node (lf 13355835527) (lf 133603213631667) (lf 123710025212113) (lf 123155772080156)) (node (lf 5570224147) (lf 516143) (lf 1941613) (lf 126456722931776)) (node (lf 8117288054694580748428) (lf 14832771277) (lf 8121147447) (lf 16241361010)) (node (lf 10994520702000933650442) (lf 5570617367) (lf 3350935) (lf 10994520702000933650442))) (node (node (lf 9597722763) (lf 12282290327) (lf 106994141352965631956762658) (lf 1015843)) (node (lf 117108525703317) (lf 1728707) (lf 7449927759) (lf 16107724912)) (node (lf 6509830173) (lf 495439394686681102) (lf 2056315) (lf 6509830173)) (node (lf 1548465) (lf 8120901657) (lf 3309923) (lf 1548465))) (node (node (lf 13758603405) (lf 4501284809600976371738) (lf 127558852821190) (lf 102266795671606)) (node (lf 100615582834823) (lf 1646665) (lf 65428794531891) (lf 15435874394)) (node (lf 106113677893785) (lf 123709085524113) (lf 4722929499901061333084) (lf 106113677893785)) (node (lf 96218744414351) (lf 67626072694859) (lf 123154966773776) (lf 96218744414351)))) (node (node (node (lf 1105927) (lf 16174817457) (lf 123160135106716) (lf 131951596797976)) (node (lf 114909770817679) (lf 106115557187741) (lf 4501501009324950503466) (lf 12483076154)) (node (lf 6107389979) (lf 129206375243915) (lf 66528306159669) (lf 131956831289446)) (node (lf 88858040197222780681601030) (lf 14295916693) (lf 8658067553) (lf 88858040197222780681601030))) (node (node (lf 7305658333200028598407) (lf 133053390700723) (lf 123710025113761) (lf 133051376877596)) (node (lf 12013707411) (lf 4722659250934311682080) (lf 132507057873101) (lf 136352327729216)) (node (lf 8117414157133615890572) (lf 15906480269) (lf 974951) (lf 8117414157133615890572)) (node (lf 12550758539) (lf 64877092290582) (lf 3309867) (lf 12550758539))) (node (node (lf 10403045515) (lf 16711606425) (lf 133056343859394) (lf 11677491246)) (node (lf 1677910035) (lf 1679555) (lf 62129856946257) (lf 1015875)) (node (lf 4362346513) (lf 44535523155985) (lf 8389615675) (lf 4362346513)) (node (lf 1941693) (lf 53332287234073) (lf 3285391) (lf 1941693))) (node (node (lf 5301739535) (lf 138001260109995) (lf 1908841) (lf 12214452278)) (node (lf 1253401) (lf 5436416009) (lf 4501537042520553046098) (lf 16643981402)) (node (lf 123708011454621) (lf 1080978823225868432) (lf 4612235521360850026556) (lf 123708011454621)) (node (lf 96768768655502) (lf 549489738181591066) (lf 133050571571216) (lf 96768768655502)))) (node (node (node (lf 2617434119) (lf 1466419) (lf 1843297) (lf 10469269532)) (node (lf 7674566190327676371080) (lf 4362592311) (lf 130307900334251) (lf 133053390143546)) (node (lf 102265051635858) (lf 1679437) (lf 68727597867061) (lf 131957099724906)) (node (lf 127005875298439) (lf 16443482325) (lf 8658034753) (lf 127005875298439))) (node (node (lf 110510650499207) (lf 7852171315) (lf 1013431976714764496) (lf 12214255651)) (node (lf 14161207443) (lf 12953460897) (lf 131957302051020) (lf 737347)) (node (lf 34087008157718) (lf 44535523139599) (lf 4722911483303528562776) (lf 34087008157718)) (node (lf 129205167055019) (lf 6510288981) (lf 3350935) (lf 129205167055019))) (node (node (lf 13624369291) (lf 16644489368) (lf 958565) (lf 123156980039726)) (node (lf 204823) (lf 1745101) (lf 132507057660081) (lf 15435874382)) (node (lf 35736342732817) (lf 53331750412305) (lf 8255266907) (lf 35736342732817)) (node (lf 26941189349391) (lf 136903762026649) (lf 85771570872336) (lf 26941189349391))) (node (node (lf 3154239495) (lf 1126003273486450858) (lf 132506789404873) (lf 126456051843126)) (node (lf 10268893321) (lf 13490512009) (lf 138005152948451) (lf 128657893703776)) (node (lf 123708011454609) (lf 6107586579) (lf 1056831) (lf 123708011454609)) (node (lf 35737416622097) (lf 53332555817037) (lf 10200834072) (lf 35737416622097))))) (node (node (node (node (lf 1138823) (lf 12953460911) (lf 68725718605901) (lf 13087473688)) (node (lf 79174434898054) (lf 35738222026781) (lf 136355080093896) (lf 12214829110)) (node (lf 7969714099905612644488) (lf 15638012041) (lf 1126034063570518226) (lf 15435874405)) (node (lf 417827) (lf 133055068520594) (lf 974911) (lf 417827))) (node (node (lf 13355786375) (lf 92484965266054652776169490) (lf 576514084523606048) (lf 13087506460)) (node (lf 1204243) (lf 516155) (lf 1062978719843958954) (lf 12885639232)) (node (lf 121506572181645) (lf 14832738507) (lf 8121147507) (lf 136355548954736)) (node (lf 1400875) (lf 5973368855) (lf 3187075) (lf 1400875))) (node (node (lf 1812062219) (lf 4353710854812276670486) (lf 1859683) (lf 15704342563)) (node (lf 29139004497941) (lf 811075) (lf 7449960551) (lf 15704342595)) (node (lf 2214830105) (lf 495439944778072134) (lf 16712114393) (lf 2214830105)) (node (lf 1548459) (lf 6510288921) (lf 3342667) (lf 1548459))) (node (node (lf 13758472331) (lf 4501284810151336230954) (lf 4353927053985891008550) (lf 133052584837166)) (node (lf 188423) (lf 5302181895) (lf 132506722107568) (lf 1015886)) (node (lf 53330676293657) (lf 123709085556881) (lf 16846250171) (lf 53330676293657)) (node (lf 4058562945784431820814) (lf 1117012018828214424) (lf 13087408144) (lf 4058562945784431820814)))) (node (node (node (lf 1597579) (lf 132504104607919) (lf 68725987057693) (lf 10201374744)) (node (lf 1187857) (lf 68723839311901) (lf 59930564976683) (lf 12482887738)) (node (lf 50031738724379) (lf 58829979639883) (lf 1126033512673722546) (lf 16643981413)) (node (lf 30239724216359) (lf 14564368595) (lf 2048222) (lf 30239724216359))) (node (node (lf 11208417415) (lf 133602945163411) (lf 123710025212065) (lf 126454307012636)) (node (lf 3422773267) (lf 1581121) (lf 68727060930667) (lf 128655746220096)) (node (lf 8117414157133615939732) (lf 15906513101) (lf 7986896999) (lf 16644014200)) (node (lf 12550791339) (lf 7986634775) (lf 3178789) (lf 12550791339))) (node (node (lf 10403029131) (lf 100617260679318) (lf 106994141370980030466244642) (lf 100067235512366)) (node (lf 85772108734610) (lf 1859779) (lf 7449927727) (lf 16241942642)) (node (lf 2214797329) (lf 1712209) (lf 8389615731) (lf 2214797329)) (node (lf 1450125) (lf 66526963769429) (lf 3342691) (lf 1450125))) (node (node (lf 1171471) (lf 103916399648939) (lf 127558852821158) (lf 105565330604086)) (node (lf 819738705199775878) (lf 5436416071) (lf 64329148424243) (lf 15704342618)) (node (lf 123705863938201) (lf 132505178546321) (lf 4722929499901061333052) (lf 123705863938201)) (node (lf 96768768688294) (lf 50033349713947) (lf 126453501706256) (lf 96768768688294)))) (node (node (node (lf 1006706695) (lf 16174686353) (lf 123160135041180) (lf 133051108442136)) (node (lf 114908697043081) (lf 12685107357) (lf 4501501008774590709802) (lf 126456320278586)) (node (lf 102814874558611) (lf 128656552321218) (lf 68727329415253) (lf 133056342933606)) (node (lf 100617059360903) (lf 14832836821) (lf 8658067521) (lf 100617059360903))) (node (node (lf 22541666230281) (lf 133053122240658) (lf 123709890961617) (lf 136349911810076)) (node (lf 14161191059) (lf 576496490592469024) (lf 16175177963) (lf 12885917760)) (node (lf 2214813719) (lf 8707854109071898132620) (lf 7986798647) (lf 2214813719)) (node (lf 15772115115) (lf 64877092192278) (lf 3277107) (lf 15772115115))) (node (node (lf 11476787339) (lf 16711688345) (lf 133056612294850) (lf 13087653934)) (node (lf 1677910035) (lf 1745091) (lf 62129856946225) (lf 1597564)) (node (lf 6509830161) (lf 53331750412361) (lf 8255332459) (lf 6509830161)) (node (lf 1941645) (lf 66526963769369) (lf 3252619) (lf 1941645))) (node (node (lf 43433863553039) (lf 138001260109979) (lf 66528037642343) (lf 12214550582)) (node (lf 396334361072549908) (lf 14027399367) (lf 4501537042520553046066) (lf 1015898)) (node (lf 106113677861009) (lf 1728595) (lf 1056891) (lf 106113677861009)) (node (lf 96218677297294) (lf 549489187821797402) (lf 136349106503696) (lf 96218677297294)))) (node (node (node (lf 4764917767) (lf 63225610018867) (lf 53332555800609) (lf 95667980976156)) (node (lf 7674638247921714299016) (lf 4362592303) (lf 130307900137643) (lf 136351925076026)) (node (lf 102265051635850) (lf 5436448843) (lf 136905641320661) (lf 133056611369066)) (node (lf 100067236438150) (lf 14832803989) (lf 8657969249) (lf 100067236438150))) (node (node (lf 110511187435657) (lf 1499191) (lf 1013431976714764448) (lf 12482723875)) (node (lf 12013756563) (lf 106115489988768) (lf 7584211051) (lf 1597530)) (node (lf 34087008157710) (lf 61028331806735) (lf 576527280676700264) (lf 34087008157710)) (node (lf 129204361715851) (lf 8120901717) (lf 3178821) (lf 129204361715851))) (node (node (lf 13624500363) (lf 16644571288) (lf 1892455) (lf 11677769774)) (node (lf 3691192343) (lf 116561924391106) (lf 132506789224625) (lf 15704342606)) (node (lf 53328528777233) (lf 62127843434513) (lf 8255266875) (lf 53328528777233)) (node (lf 26941189316623) (lf 136904298930377) (lf 95667175669776) (lf 26941189316623))) (node (node (lf 5301723143) (lf 1126003273486450842) (lf 136904835915977) (lf 128655075131446)) (node (lf 119307280490633) (lf 14564335817) (lf 134706483716275) (lf 131956428636256)) (node (lf 1008894837687255184) (lf 102158438020455122562727954) (lf 1007735) (lf 1008894837687255184)) (node (lf 62126769446959) (lf 68725987057755) (lf 95667712540696) (lf 62126769446959))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cc610082050ca5 0x1cc42ef81ff0bc9 0x1cce26183468e63 0x1cd626084c30db9) (w 0x1cde16082c708c1 0x118239cc2ff05bd 0x1314330473b8a52 0x133c332473d8e2a)) (q (w 0x79239ec73d0982 0x7f415b473f80e6 0x1d0e0c984668e83 0x9fa3a2c1150279) (w 0x114423647478212 0x11dc294853c8e93 0x1d360ac84268e97 0x1d3e37681150d2d))) (q (q (w 0x5023a8c5610b15 0x13042c547538542 0xb2c16784a28eab 0x1d66296853e8eaf) (w 0x7da3adc169084d 0xd3c213475d837a 0x1d8608482808ebf 0x14f23b1c1ff056d)) (q (w 0xaac337476588ea 0x15742af86908ecf 0x12fc26387148ed3 0x14ac29a87188ed7) (w 0x1dbe08a813e8edb 0x1a123b8c52b0cd1 0x7923b9c52b0a72 0x5542f647758352)))) (q (q (q (w 0xa6c328477782b2 0x8c40094779853e 0x1df614482b08ef7 0x150a3bfc0250085) (w 0x164254478188ee 0x82c25b878383e6 0xa143a347858366 0x1e2606d81408f0f)) (q (w 0xaca3c5c2ab02a6 0x16540ac878d8512 0x1e460cc846e8f1f 0xad23c9c2a10569) (w 0xdac22147958536 0x45c08c80128f2f 0x1a442a986a08f33 0x1e762cb87048f37))) (q (q (w 0x4643cfc6bf0025 0x4a3d0c691022e 0x1a8c00947a38dae 0x1e9e34680128f4b) (w 0x16c416885ad0b89 0x16c60e882be8b5b 0x4723d4c19903dd 0x1cba08ec11f001a)) (q (w 0x2e4079411f8a56 0x1eb629c866e8f57 0xafa3d7c6730025 0x14e434347b1840e) (w 0x1ed60cc824e8f67 0x19b23dbc52b0e05 0x153c2b847b98526 0x1ef62df82d08f77))))) (q (q (q (q (w 0x1dca3dfc52b0d3d 0x130c35247c187c6 0x7da3e2c6b10f87 0x92400987c780aa) (w 0x6bc140827d017e 0x1f2e0de81ee8f93 0x1f362b381bd0951 0x1f3e35a85270d65)) (q (w 0x1f46337852d0d69 0x1f4e33c852d0e05 0x12923eac5310d65 0x164435a47d788a2) (w 0x11ec39447d98b2e 0xdec1f947db8e36 0x16542c887028fbb 0x198423d86648fbf))) (q (q (w 0x1f8e10a82be8fc3 0x1f9630d85930c29 0x1da434c85610ddd 0x1f9e15386508ed3) (w 0x66423847e9855a 0x1fb60cc81f68fd7 0x1fbe38b837b0dd9 0x1fc614482870c71)) (q (w 0x1aca3f9c54f0b15 0x1fd62b286a706f6 0x1fde30f828f0cd5 0x1fe632984d10d49) (w 0x1fee15082ad0ca5 0x1ff616482cf08e5 0x16340dd87c70501 0x1ffe35d80128f8f)))) (q (q (q (w 0x2006316810d0dd1 0x13942718301090d 0x131c260871c9007 0x201e085862e900b) (w 0xc1427348098d2e 0x132c332480b85fe 0x12fc331480d8e3a 0x115a406c80d098a)) (q (w 0x203e007805d0952 0x1bf2408c3c50cd1 0x1ba2409c65d0996 0x205631687050812) (w 0x205e0e381d50951 0x91240cc5130a81 0xa3c159481b81be 0xa2c0d4826a903b))) (q (q (w 0x20861e68540903f 0x124a411c22104d1 0x12bc2b64825895e 0x20a610e827c904f) (w 0x16bc2ecc5d90b49 0x6ae0d5818b000a 0x1eea415c4750a7d 0x1694002482d8516)) (q (w 0x12bc2b945a58b4e 0x20be28984f88b4f 0x90a418c1f90569 0x7e415b4833843a) (w 0x1a7c0d48668906b 0x20e60c98244906f 0x12aa41dc19303d1 0x15ca41ec05b00ba)))))) (q (q (q (q (q (w 0x164255483f895a 0x6f40f9484180ae 0x211611082409087 0x7ca423c0db0485) (w 0x10a2424c1c7039a 0x12b4270442986c6 0x213628986e69097 0x17ca427c4750a85)) (q (w 0x7fc428c66503fa 0x1cc4428485383b6 0x215614585a690a3 0x14fa42bc28b0c49) (w 0x121c270485988ee 0x216e1ef82de890f 0x15b242ec51309e9 0x1aba42fc4e1095a))) (q (q (w 0x148c2a548618952 0x219603b81e490c7 0x152a433c22109f1 0x111c2484869890a) (w 0x21b60ea85b090d7 0x93a437c5670945 0x17642df48718342 0xb7a2dfc2d1000a)) (q (w 0x8b412745d986d6 0x110c196843e90e7 0xb6416e83e710eb 0x21e6116828290ef) (w 0x62a43dc2930501 0x14442b845ad8b5a 0x110417f843e90fb 0x22060c9824690ff)))) (q (q (q (w 0x1ada441c4090ae5 0x105a442c5950b46 0x109a20ac41505ba 0x6dc141441786c6) (w 0xe742834887845a 0x222e2b0865a9113 0x143a446c0dd0279 0x9a2447c565045a)) (q (w 0x162a448c2a70512 0x16542c548938a4e 0x225e2b087dc912b 0x226618583110b7d) (w 0x226e18082f708e1 0x207244ec10b1119 0x1674159481d8b2e 0x10fc0b98374913f))) (q (q (w 0x228616e82db087a 0x1242451c5a10b15 0x22962a884bf095e 0x4f2453c47b09cd) (w 0x22ae08a88a9854e 0x22b62bc83ab0845 0x16fa457c11507e9 0xb7a458c37d06f2)) (q (w 0x216a459c3e107b6 0xd942ec485b87b2 0xc3c08683f48bb3 0x74427048b58aba) (w 0xc3c24b48b789ce 0x22ee0d880129173 0x1d409f48bd8336 0xa9c085813c917f))))) (q (q (q (q (w 0x150e1eb85429183 0x17ea461c5650b1d 0x10a462c5db0292 0x231e05280a10042) (w 0xc4c2d585bd0b8d 0x14a42c54313800a 0x23262a9865a8b8f 0x11bc2878249033d)) (q (w 0xbac16d82fb070a 0x1222465c4510ac6 0x1422466c51f096e 0x158c16f88cd0492) (w 0x234632b8384919f 0x2344469c5250a0d 0x67c46782db08fe 0x158c32b846d08e6))) (q (q (w 0x129418a88cb08a2 0x11442b186570956 0x70411948cb801a 0x158c22888cb0a1e) (w 0x37c1db48cf801a 0x23561e683b691a3 0x1d41a648d78bfe 0x205c2d848d98bbe)) (q (w 0x235246dc25b0b63 0x233c33080db05ca 0x235632785ff0a5a 0x237603a835d0691) (w 0x236a46fc0750281 0x199246dc56302f2 0x23861a7835f09ce 0x4f246dc8db0081)))) (q (q (q (w 0x194c30f810d0296 0x158c08385b1019a 0x1d43a945b18556 0x5ec2ef865311c7) (w 0x236c2d8814502f2 0x106c07980e907b6 0x2354327853b001a 0x21a22d8c6590cb6)) (q (w 0x14dc1db48d5896e 0x37c2ff48db8c9e 0xeec17288db07ba 0x1984327851f11aa) (w 0x23962c8866a91b7 0x19a2473c0e9076d 0x233c32c88db0b62 0x233e1ff866a8b63))) (q (q (w 0x19aa46dc1530846 0x54c44648e98b2a 0x147c46a83dd0bfe 0x3a409e48eb8556) (w 0x107420d48ed8556 0x23c62a9866a91df 0x23ce2b181c110f1 0x109a47ac1b91195)) (q (w 0x1fa43a848f786ae 0xffc21148f98ca2 0x23f61ae842691f7 0x222c47fc7e90b15) (w 0x196426686510a6a 0x16c447a866111e6 0x240640b827c9117 0x196c47c8563045a))))))) (q (q (q (q (q (q (w 0x1964266805b0a6a 0x16c444588f50cc2 0x222e474865c8b63 0x19a428f88d510b6) (w 0x23d42d888e991ca 0x15ba2d8c2dd0cae 0x15be1198281050a 0x154c2b788f311fd)) (q (w 0x19a433588e50a52 0x1984288851f099a 0x196c46585070a1e 0x17c02e849b0cb2) (w 0x12b42b1800d0b62 0x197408a88ea8937 0x235432b82dd10b6 0x158c28f850708a2))) (q (q (w 0x142c3bd86510cb6 0x195c24d85630a3e 0x16c6155858a8adf 0x1964266865b0aa6) (w 0x19a429686610cd6 0x72c255456f8ade 0x23a2479c56311d7 0x235a474c2dd0cae)) (q (w 0x8bc06280d301d6 0x235e29486570026 0xb9446b80b910e1 0x147c1d086690cb2) (w 0x15bc327822f0a16 0x23cc228866111d2 0x195c24d80130ac6 0x235e266858a8adf)))) (q (q (q (w 0xc642b748f38cc2 0x126e16e86570936 0x19742ff88db0cb5 0x23541dd885b07ba) (w 0x15be16e86570a3e 0x223c116849d1201 0x171416848d58ac6 0x236e2aa858a8b8b)) (q (w 0x196c29488d511f1 0xec0eb809c91ab 0x1bc03a85df02f2 0x22641a3834d069e) (w 0xf241e6837d0bfe 0x193c07483b70772 0x23bc32e865b11aa 0x14a432c84cd05ca))) (q (q (w 0x18ec32a856f0cd2 0x126c00a83890cbe 0xaac327456f8cc2 0xb7432b831891ab) (w 0x15be24d80070ade 0x11b447ac03308dd 0x158c2288507119a 0x2334474856e919b)) (q (w 0x1d2c332449b8936 0x1d2e2b1858e8adf 0x1cf4466c4770e75 0x126c3a548e98cca) (w 0x23a647486608937 0x109247cc2ab108d 0x136c2a548ff869e 0x240e1ff84209203))))) (q (q (q (q (w 0x3a4482c2ab0485 0x24262a9858a920f 0x1182485c4090c3d 0x14d42c5490d888e) (w 0x15be2b78660921f 0x9a2488c2e5068d 0xd2a489c28b021e 0x108a48ac5df00ea)) (q (w 0x454448491782ce 0x23a417286589233 0x24761a784209237 0x247e30f840907e9) (w 0x1972485c90b115d 0x1994434859f10b6 0x1cf42d849218cae 0x248e3f4890e8b63))) (q (q (w 0xf8c2ff80dd076d 0x8b432749258776 0xb7a493c7e90556 0x195c24d89298972) (w 0x24ae08a83f28937 0xeca496c39310d1 0x216c496492f85ca 0x14a41d9492d85be)) (q (w 0x14d4330493185ca 0xaac443864e9267 0x3042c585630fd2 0x196c1c288878aa6) (w 0x24cc39e849b0cae 0x19ac16e86650b3e 0x56415f8652926b 0x7440ea8423028a)))) (q (q (q (w 0x19ac332859f07fe 0xe4c32d88691022 0x195c49a82df071e 0x221c33549358936) (w 0x126c32b82dd070a 0x221e32d89330e7a 0x238422281790bbd 0xd1a470c659069e)) (q (w 0x118422384ab0612 0x24c41e685ff11c2 0x196417281d10396 0x19a4241866508ee) (w 0xb7c496838f0722 0xddc2b18657110e 0x1974499873d0936 0x19aa241c661126a))) (q (q (w 0x199424188878b26 0x194c1e389168907 0x1fec2c548e18bfe 0x120e25b8482922f) (w 0x12aa498c4cd0cb1 0xe4c49449338612 0x17062e082d09253 0x158c06189290a11)) (q (w 0x1c465492988a2 0xb740e584ab0632 0x11442b18929070a 0x120e32b849b0906) (w 0x11b4237803305d5 0x11b2494c4750937 0x11ec2a549358912 0x24e61ff83f0926f)))))) (q (q (q (q (q (w 0x24ee328811504d9 0x27249ec0db0279 0x1cf42c5493f8076 0x25062a986610a6a) (w 0x177a4a1c2530ff5 0xd7c220894582e6 0x14d42d84947869e 0x25022d8c5530cc2)) (q (w 0x221c2d8864f1286 0x251422245b18cca 0x196a4a0c34f06be 0xb422d8c66b0b62) (w 0xffc32d49438b86 0x23a64748668928b 0x14f239dc2e50e75 0x252623b85290b32))) (q (q (w 0x252e29485991211 0x193c11685250a15 0x158c4a587e90556 0x199433586690cc2) (w 0x16c632d85b10e7a 0x11e239ec36909c9 0x11e62308467034a 0x177a4a5c0750691)) (q (w 0x1394210835d042e 0x19741ff8595123a 0x11e24a6c4830cd6 0x172c2e685d1089e) (w 0xf0c1de82d10b86 0x133429a82e5129a 0x18ec32a865d0cb2 0x198424584eb0cbe)))) (q (q (q (w 0x16c429d84d3063a 0x162a168c65705be 0x85432987fb0b2e 0x19642728535099a) (w 0x19ac2a982d106ca 0x195c16f86610906 0xffc21242d18b62 0x19ac334859b08f3)) (q (w 0xda432e85df02ae 0xb44243834f0bb2 0x16c432b82df0906 0x8642ef42d18cb6) (w 0x16c60ac81570ca6 0x24222e1c561115d 0x147c28589270a6a 0x24c4330856305a2))) (q (q (w 0xb9423045d18cc2 0x22be08783f488c3 0x33a2e8c5d10cd5 0xe8c15f80b50532) (w 0x95c272842d086a 0x1974329885b042a 0xb7432b85950b2e 0x2484335851f0a16)) (q (w 0x196a490c51f05ba 0x158c3a589210ba2 0x121a2e8c2d10906 0x1fea48ec56f123a) (w 0x11dc39d492182f6 0x1cee06683a288ef 0x1294251805f0631 0x249c484866a9263))))) (q (q (q (q (w 0x19a447285290cb6 0x142c32c8661099a 0x19824a6c5d10ac6 0xd3c48a491b9236) (w 0x246c243891586e2 0x24c426682e5088e 0x198433486570cb2 0x196c1ff891c9237)) (q (w 0x19ac48d865d1022 0xb742b1894d0a22 0xb442e8866911ca 0xe5c22142d18906) (w 0x6dc49d45d18882 0x196c3358553124e 0x1144287821d034e 0x120c2b182d10fae))) (q (q (w 0x246e23d84e085a3 0x162a48ec5930b15 0x4341f9493b924e 0x154c4a7c61f129b) (w 0x43445f49518cd6 0x195c49688e892a7 0xc62474c66105ca 0x24b6254828300ba)) (q (w 0x121a4aac0750bbd 0x193c474891504a6 0x19643fd82e50556 0x16244938509088e) (w 0xe4c33084830ac6 0x23a6168865705be 0x154c330853511ad 0x23a4335865b0cb2)))) (q (q (q (w 0x1156167845491d3 0xbaa1c2c2cd0709 0xb2c18c42eb8592 0xe0e16683828633) (w 0xc5a1c3c2cd070d 0xb2c18d43178596 0x214615788508637 0x1fea3ebc5630fad)) (q (w 0x168c3a64957855e 0x8a60c382288e9b 0x652113c187044d 0x116c25941958306) (w 0xdfe162837e8967 0x11320d6c1850359 0x624225444d8312 0x113e0c4844e8897))) (q (q (w 0x1df23dcc2510f71 0x167c20b477d8536 0x207e2aa881e92b3 0x228244ac5531129) (w 0xb0c18948a18822 0x1e3e150878e8627 0x6aa4adc2a3048d 0xb0c44c41ab830a)) (q (w 0x2276153889c9133 0x22424aec5a30845 0xb1445848918aaa 0x239e29c88e69163) (w 0x162a3f9c5970fe5 0x53c455495f8a72 0x10a62cf842892c3 0x122d4c5a90009)))))))) (q (q (q (q (q (q (q (w 0x16bc0c540058b56 0x16ae2eb85c08317 0x16a22d7c5d50b65 0x172c4a145a98b96) (w 0x162de80048b67 0x112a226c2c70899 0xb1c227444b858e 0x113622c844c889f)) (q (w 0x113a225c4590895 0xb3c229444f88b2 0x170616780128b7b 0x4a2e5c6c50025) (w 0x1b3400945d58d9e 0x250e36980128baf 0x4a4b1c6c90025 0x165c3be49658bce))) (q (q (w 0xa96152881e8efb 0x2272407c05b101d 0x55c45f481f828e 0x25a62ca88fa92cf) (w 0x193c17280df0771 0x95c12986590bfe 0x16442cb86690ca6 0x198429a837711d2)) (q (w 0x16ca474c2d10cd6 0xecc4b5c3c9077e 0x193c07483b892db 0xb940d0824f12df) (w 0x14d400480bd0186 0xb441bb83850cb2 0x23a647482dd0cc2 0x14924b8c0c30709)))) (q (q (q (w 0xe1406185090a8a 0x17c24d831905ba 0x23a422887d70946 0x195c2b1848305a2) (w 0x131c187891091d3 0x25ce263858a9223 0x244432c49758aba 0x131c49d4977869e)) (q (w 0x23a4331865b0aba 0x193a4bcc6610a6a 0xa8c329897b84a6 0x114c4bc850c8547) (w 0x17fa4bcc8e90cae 0x94c12b864f108e 0x16442cb86690ca6 0x19ac4bc85790afa))) (q (q (w 0x195c229850d043a 0x230c3f4497991d2 0x14a42c8858b12fb 0x25e428f866b0cd2) (w 0x195c16f8661098e 0x23a4331865b0aba 0x19844bb843c92f3 0xe4447486630cb6)) (q (w 0x195c16f8979071e 0x25e62b287e892ef 0x195c22989270a12 0x454446497f91d2) (w 0x5140b789818bfe 0x26162ae858a9307 0x104c1f9810f0c3d 0x14d44ba498787f2))))) (q (q (q (q (w 0x23a4331865b0cc2 0xccc272497592fe 0x21d421e82bd12ff 0x152445b487586ca) (w 0x194c43a83651313 0x16442cb86650cd2 0x196243ac66b0b26 0x21d44ba498b861e)) (q (w 0x1594491487592ee 0x157433084c70b1e 0x248e47486630cb6 0x25d600480bd10e1) (w 0x263614181c704fd 0xa243ca498f8182 0x264e47286689323 0x104c30f83f91169))) (q (q (w 0xfd42478574932b 0x43c145855d04d6 0x198c1fc84130c3e 0x1944335857d0a22) (w 0x5140bd89808aeb 0x230c32885750882 0x165c332865306ca 0x25dc474866b0b26)) (q (w 0xc3c1fb45758afa 0x26062d485b892ef 0x196c43a85751245 0xd9444386648aeb) (w 0x248e08688ec90eb 0x143a444c3911111 0x24ec1c9c5090726 0x24ee2ae8535098e)))) (q (q (q (w 0x19624cbc8b50c3d 0xe124cac65b132a 0x249c3f4850f131e 0x114c49d858b1333) (w 0x14d42c684c70cae 0x15d432d855d0cc2 0x193a49dc8e90cc6 0x19aa4cdc253120e)) (q (w 0x19a44cd86530b2e 0xb7c1c9821d11ca 0x14d42c6865708a6 0x24ec47485750cc2) (w 0x26764ca86629337 0x234a4cfc99b11d2 0x236229dc2dd0a76 0x249422248d982fa))) (q (q (w 0x19ac2cb865311b2 0x195c229853b0cd2 0xc3c29a858d098e 0xb9447486630cb6) (w 0x21d433085750cb2 0x114e4cf893b1336 0xe14061897512dd 0x266c16e845306ee)) (q (w 0x198432c853505ca 0x14ee18788a488a7 0x162a2bac4c91309 0x1dc42c548d98992) (w 0x24ee295858a924b 0x25be33188a50cc9 0x22924bac0510259 0x198c3328985888e)))))) (q (q (q (q (q (w 0x1044457861e9337 0x267e187865107f2 0x24d2441c28b1105 0x25bc223834705c2) (w 0x228442d86630992 0x12bc441861f128e 0x267c18786510cca 0x1594335865b0cb2)) (q (w 0x195c16f858f0a9a 0x251e474866308a6 0x187c4b7c4090b85 0x147c49b499f82ea) (w 0x25f64be89251343 0x268e17382e30b7d 0x162a4d2c299057d 0x25f442d877112f2))) (q (q (w 0x198c32c84c9128e 0x195c16f845311d2 0x162a4a3c58f0a9a 0x10444cb497d8a9a) (w 0x26141c9499787f2 0x11ca4c2c30f124e 0x111c32783930492 0xd1c452853905c2)) (q (w 0x198c33284c90b16 0x26a620488b4934f 0x269c4a089ab8c3e 0x114c3328997130a) (w 0xc3c2c6865705be 0x251c32d855d0cb2 0x247a4c2c8e90cc6 0xa0c13e8109052a)))) (q (q (q (w 0x247e2ae8497034e 0xd3c1b889550691 0x247e223891e92ab 0x1fa449387fb0726) (w 0x162c331830f0992 0x114c4c289a10ee2 0x13242c6865705be 0x251c32d855d0cb2)) (q (w 0x261633588e90cc6 0x9a4335856b07e9 0x12441168651022a 0x874493895f0c9e) (w 0xe64283850b088e 0xc3c2ae8985071e 0x163432c865b0992 0x198c32b82df128e))) (q (q (w 0x111c49a456b91d2 0xd3c1a3849105c2 0x1fa448f87fa928f 0x24a248fc9271332) (w 0x5cc2224929888e 0xd2403a85df06ce 0x26544d4861f1282 0x196418784c90ad6)) (q (w 0x247a4a0c8e90cc6 0x23a4331830f0992 0x261606e88de923f 0x5bc0b985ff0bbe) (w 0x5144d4861f132b 0xd9448f899d088a 0xb7432c89410cca 0x247e47486630ad6))))) (q (q (q (q (w 0x14ea4a0c35f1295 0xb744cc8659088e 0x23a433286630ad6 0x266600285ce932f) (w 0xd9c4cec1730881 0x157449249a78826 0x26be331880d135b 0x195c2a4899b0935)) (q (w 0x19644d78663061e 0x247c4748453132e 0x94c12883e6932f 0x266e3fd82ab0c9e) (w 0x21aa2e4c0050b91 0x11ec270849b095a 0x21ac4d6866290d7 0x266c32c84c9061e))) (q (q (w 0x195c48f899706ca 0x15742b582dd08a6 0x252a48fc8e90cc6 0x177c4068659061e) (w 0x198c1a7836706ca 0x4fa4cbc56b11d2 0x434446499b80de 0x5d42ff861f135b)) (q (w 0x22324d7c14502f6 0x247c33549b182a2 0x15ca4bcc979123f 0xfe42ae8925091a) (w 0xfd4209861f0516 0x187c08783f90aba 0x23a4331856b0826 0x247c2b286510cd6)))) (q (q (q (w 0xc3c4a3492592f2 0x19944068659095e 0x15742b5845306ca 0x251e33588e90cc6) (w 0x23a44bcc98b0cc5 0xf9c0b7890a9317 0x262c33586630aba 0x24944a3843d0882)) (q (w 0x16342b582dd11d2 0x242e48f85650ca2 0x2152492c47b116d 0x12bc44148558aba) (w 0x104c30f89250cca 0x19ac331855d0882 0x11ec41884e69107 0x251c42a8664928f))) (q (q (w 0x187a42ac2890812 0x267c32988551306 0x265c441814512f2 0x19ac328890b0fd2) (w 0x198c48f858d0aca 0x15ae2b5845311d2 0x227a42ac0e90281 0x15ac32d4883850a)) (q (w 0x242e1ec89a08ad7 0x164c2c886650cd2 0x15ac32b82df0cd6 0x23942b5491f88a6) (w 0x25e6443856a91cb 0x19a44bc886b0cc9 0x196432d830f11ca 0x114c47486630cae))))))) (q (q (q (q (q (q (w 0x247c43a857b0aee 0x10b42c7456b8ad6 0x21d612885fe90d7 0x2532472c5590fb9) (w 0x187c1fc88e986f6 0x199c32d85590822 0x25e62b5865705be 0x13d24c1c8270cc5)) (q (w 0x15641f9498b888e 0x13be27783f2932f 0x260a4cfc44908c1 0x199c33485130ab2) (w 0x1de415149b38cca 0x43c1f942a38ca2 0x26d626384608ef3 0x13be2b884ef1225))) (q (q (w 0xafa4dbc5590b15 0x26614a81310132 0xdd24dcc21d09f1 0x1fec0ba84450132) (w 0x434328861f136e 0x265c2618109022a 0x199429389790cb2 0x2662b5866706f6)) (q (w 0xf344ddc0dd0769 0x5bc4dfc5ff137b 0x72c49987329383 0x198422a82e51262) (w 0x270e32c86650cae 0xa544e2c213057d 0xb844b649c78ff6 0x111c22589350b9a)))) (q (q (q (w 0x270c22f852709ea 0x187c4e08445069e 0x144c04c8409080e 0x25e432a865f0cd6) (w 0x122c2ac86690a4e 0x2662b5866706f6 0xd0444c83c90765 0x4f409f80e301ce)) (q (w 0xa3c2b843c987ee 0x144c4b6c5590812 0x144c4b686529387 0x2726261858a92db) (w 0x271c30f84091365 0x26ce1ba87e90cd6 0x15d249ac9350cc1 0x25e422286591366))) (q (q (w 0x198c33386690a4e 0x26fa4d9c0990ad6 0x271e293837b1242 0x26cc2c5856b0cce) (w 0x26440686690a4e 0x2662b586670ab2 0x199c4d9c5271375 0xac00949cb8ad6)) (q (w 0x17fc1dd89ca939b 0x195c16f837b07b6 0x20624e5c56b0cce 0x156444949cf8a4e) (w 0x2644e5866893a3 0x272e17188988133 0x9444df49d385ce 0x26fe3fd82ab0c9e))))) (q (q (q (q (w 0x275649884db0935 0x132433086631316 0x144427a49d7899a 0x275c4e849d9888e) (w 0xdec4df866b0a26 0x25e432b84450cb2 0x199c2ac86690a4e 0x26ca04cc0990ad6)) (q (w 0x15ac333837b0776 0x13d4494853c937f 0x26fc2ff49298a4e 0x195c16f809907b6) (w 0xf344e740998cd2 0x187a490c9210bfe 0x5bc2ef89bf92a6 0xf342ff89d782f2))) (q (q (w 0x5144eb49db828a 0x27764dd85fe93af 0xdec4e389db13ae 0x26fa4ebc6590a4e) (w 0x112a4dfc14502ea 0x275c33349999332 0xdec49749d78ad6 0x2486490866a925f)) (q (w 0x26633489d70131 0x162a4ebc5131291 0x3b408349db8aae 0xb84172893493bf) (w 0x278629389c8926b 0x156c2c549e38cd2 0x279e0a7888c93cb 0x4ea04cc0990cb5)))) (q (q (q (w 0xc3c1a349e9821a 0x25b433549eb8992 0x270430f8921135e 0x163421f852706f6) (w 0x198c4d4866a9243 0x2624b6c7e90ace 0x199c4bc86691242 0xc8418940998ad6)) (q (w 0x26604c865a8627 0x24d2190c4091059 0x35c44c482d888e 0x19aa06bc2e705c6) (w 0xdec4d949218a26 0xf6c2ff83bb0cd2 0x199c32b82df0132 0x12c42d640998ad6))) (q (q (w 0x26604c865a926b 0x25ea4d9c289113d 0x27be3fd89ed8556 0x13ec10e81b71259) (w 0x195c4368931088e 0x50a496c65b0ab2 0xb8c1d488990222 0x197c4aa891505ce)) (q (w 0xdc42ef80750c76 0x27c614982be922b 0x8844bd49f3842a 0x21b4498844709f6) (w 0x194432d85590cae 0x27644ea492d925a 0x14c4496497b926e 0x15ac333865b06f6)))))) (q (q (q (q (q (w 0x2724332492d8132 0x1564298865913ab 0x7c07189ca93b3 0x24540a083b3003f) (w 0x1d431d865f12aa 0x198248ac3710bbe 0x55448a84cd12f6 0x194c4ec83710bbe)) (q (w 0x19642228389125a 0x196c1bd85590a62 0x25e44f7856b0cce 0x195c16f809907b2) (w 0x24542ba8662922b 0x196432d853113de 0x245604c856b0cce 0x187c204810d132d))) (q (q (w 0xdec32d87fb02ea 0x196c48a856b0cce 0xdec27a492d8cd6 0x1564278891292ab) (w 0x133433044f192a2 0x19ac3fb87f3128e 0x25ee06e81408fef 0x26bc32989950fed)) (q (w 0x163c21a853113b2 0x24b448a81450132 0x19642b586670cb6 0x196445089aa8fef) (w 0x26432b82df07b2 0x5d44b6861e922b 0x24b44ab8652925b 0x13c44db492d8cb2)))) (q (q (q (w 0x198c20485670ca2 0x228448a84c30c3e 0x19642b586670cca 0xf642c6843f125a) (w 0x1fdc4bc865705be 0x24b44be44f18132 0xb7c1ec858d087e 0x2643fb89790cae)) (q (w 0x245625b84e29143 0x1e343294957857a 0x1e360a2847b12ae 0x198429784cd1141) (w 0x199c2b386510f1a 0x10fc49686590ad6 0x25e43fb858d09e2 0x26432b82df07b2))) (q (q (w 0x1324298858a89e3 0x15ac33384f10cc6 0x10fc49686590a9a 0x195c16f83d90b1a) (w 0x19ac04c87f712f2 0x102408784ee8133 0x13c646c866289df 0x253a04cc0990cb5)) (q (w 0x156404c83f90826 0x1e362b5866706f6 0x1fde086840907e5 0x248427a882d0695) (w 0x177c33280750986 0x11141a7836706ca 0x196404c837b0f1a 0x199c33485270ab2))))) (q (q (q (q (w 0x10bc2c7478d8ad6 0x199c4e38668905b 0x228632d878d0ad6 0x248630f840912a1) (w 0x4341e4840507e5 0x22841bd89c10c3e 0x156432c863b0cbe 0x15ac33386690a4e)) (q (w 0xf2632d878d028a 0x193a202c55907e1 0x1e3615587fb04a2 0x4d409880b301a1) (w 0xb743c683e69143 0x13823c6c3c90132 0x130c33287658eca 0x149c199832d13a2))) (q (q (w 0x1992496c5130776 0x1564220836513c2 0x199c04c8659125a 0x24a42b7492d8ad6) (w 0x12d43b2456f8cae 0x13c43b2c5130a4e 0x24b4218837b0ade 0x149c2ac86590132)) (q (w 0x15ac33385130776 0x196c3c6866b0cd2 0xce4210456f8792 0x236219cc3b307e2) (w 0xdec19c478d8ab2 0x16c441584e29253 0x19ac289856d095a 0x15b22d8c6690a4e)))) (q (q (q (w 0x174c33585130966 0x16c421283510b56 0xf4c33286550cbe 0x149c46c8669079e) (w 0x212a259c66913c6 0x144c29e856d08ea 0x10841a785270cd6 0x278c33286690966)) (q (w 0x13de22384f68967 0x12ca29ec219057d 0xc0427144b3919e 0x114446945ab89ca) (w 0x11c1a645b18ac6 0x7444c85a507ea 0x173422783b708ce 0x10841a885b30f7a))) (q (q (w 0xb9419c837906fa 0x174e330801d899a 0x120c16d82ed0b62 0x18ec32a865f0916) (w 0xce41bb84b30cce 0x641a644839022 0x22c4415c2e7076e 0x1084025835706a2)) (q (w 0x132418783f5092a 0x197c25684830cc6 0x120e40883390c76 0x24c400e84510cc1) (w 0x158c16882d905da 0x195432f86570916 0xce41bb86670c76 0x125c172844c803b))))))))) (q (q (q (q (q (q (q (q (w 0x1694023804b069a 0x16cc3de85cd1056 0xfd4210835706a2 0x7433184c9061e) (w 0xce41be83790906 0x12cc31d86550cbe 0x128a00ec7711022 0x233c00e404b88a2)) (q (w 0xde62898826803b 0x163a00ec01d0cb5 0x23ac02544838a9a 0xbec237449788a2) (w 0xd6c21344b388e6 0x12c19389309023 0x8dc141404b88a2 0x212e08c8280904f))) (q (q (w 0x23c432d41c18382 0x1764220401d803a 0xeec1f089dc919f 0xb9407383b891b3) (w 0xfdc22582251132 0x16cc2e684f509f2 0x4544cb84070806 0x195432f856f05da)) (q (w 0x187c4e0848b0c76 0xdec33585130642 0x7432e87710cb6 0x1dc427886670cd2) (w 0x12dc49842258ca2 0x158c16c865708a2 0x8942b5877111e6 0x1dc4278801d0cba)))) (q (q (q (w 0x217a112c77113aa 0x159c2c745b388fa 0x1dc4278822510bf 0x15bc21983c8844b) (w 0x19a44e089208793 0xdec3b8801d0cba 0x13342d986608867 0x10cc22283f9136e)) (q (w 0xdec1e4836b11b2 0x199c28982250cb6 0x19743b8866b0cd2 0x1dc44794225803a) (w 0x10ce23e88b68793 0x8942b5836b0792 0x263a00ec01d0cba 0x1d2433042258186))) (q (q (w 0x24d410182b08793 0x15cc2b8851d0a36 0x1dc400e89d48407 0xb941e48662803b) (w 0x1d41a4834b061e 0xdb418082f70bbe 0x232400e43c9869e 0x6dc255401d8cd6)) (q (w 0xdac1b280988a37 0x112c27a451d887a 0xf261e4856a8adf 0x128a2d9c30f0691) (w 0x23fc4a3477191d6 0x23ae1ad842491b3 0x11bc2368033033d 0x8e611c824e91e3))))) (q (q (q (q (w 0xdca479c109027d 0x248627184e1042e 0x1d32496c48105bd 0xbe424d474d8776) (w 0xf7416f493588da 0xe7443143e587ca 0x253e23d8937128f 0x1ce61cb832d0e71)) (q (w 0x254616d848110c5 0x8da4abc4b509c1 0x25b613e8281017e 0x25e616d830110c5) (w 0x11ec4a884b71241 0x133426186610cca 0xb7423d88629243 0x130c49086610cca))) (q (q (w 0x19ac00e8895099a 0x1974333865b0a62 0x2486115824e912b 0x14742c681c50949) (w 0x14724bec4e507f2 0x21bc2c68651130e 0x25f41f883090946 0xd94431847b08aa)) (q (w 0x254404c82dd096a 0xdec00e88950ab2 0x26228ec65b0cce 0x2752437c2db05ba) (w 0x199c29885590a3a 0x130c3f0451d8cb6 0x1e3432d47e1899a 0x14c428e86630cce)))) (q (q (q (w 0x1564494451d8cce 0xffc28e83bb0cce 0x19ac33385310cb6 0x1f842c5478d8cba) (w 0x24a6297892e912b 0x26ea497c5d912ad 0x14c41f185ff0776 0x147400e878d06f6)) (q (w 0x24d228ec65b0cce 0x9f23c6c65708a2 0xa24328822d036e 0x94c3298571050a) (w 0xa2446c49578ac6 0x261e17f843292fb 0x7412a825311c1 0x19ac29c864f07fe))) (q (q (w 0x73c09a48e18cba 0x8b413f498f839a 0x2386470865a932b 0x23842a988950039) (w 0x1e3417685d2912b 0x195432f848b05a2 0xddc28e84eb0c76 0x23841dd865d0672)) (q (w 0x154c1ff889509e2 0x19ac32d88e10cba 0x154c470858a85a3 0x23c428889568673) (w 0x19943318451126e 0x133426184c90cc2 0x154c1ff88950672 0xb4432e801d0a3a)))))) (q (q (q (q (q (w 0x1422168c65b0cd6 0x243a19cc50712e2 0x15ac23f86610986 0x232400e851d05a2) (w 0x158c4c144f18cd6 0x13c42a585110cd6 0xb4428e856b07be 0x127c46545d3803a)) (q (w 0x125c17489310632 0x14d4330874908a2 0xb442b582d90cae 0x19ac2e989830a3a) (w 0xf7c278854b0a22 0x74168851d0ad6 0x19ac46484c30b16 0x176424088b685d3))) (q (q (w 0x195c174866509e3 0xb4428e856b10de 0x3743a942e9803a 0x177c2ff865300ea) (w 0x5140b9816f02ea 0x174c1e484448ba7 0xfe400e83df0986 0xb442b584090c3e)) (q (w 0xba4335865b0a3a 0x21bc32b84f085d3 0xba433243c98ad6 0x74168851d0792) (w 0xb4614584ee803b 0x1962174c37b0765 0x11ec0d0401d803a 0x12dc10b84e48793)))) (q (q (q (w 0x13c62ab897289df 0x50a28ec0bb04fd 0x144c3dd45d3822a 0x108426a856c8c77) (w 0x3a445544218a26 0x96012804089ab 0x197e27281d5057d 0x8c4141478d842a)) (q (w 0x1eee10e84fa8463 0x177a44ac5210745 0xdec1da48c992b2 0x23863bd827e9197) (w 0x14c4487c0dd1195 0x255e20083f49263 0x199c33083bb1251 0x19a4240847b08a6))) (q (q (w 0x742c986650b22 0x114c4d7844288a7 0x194c44586590cb6 0x139a229c01d0b2e) (w 0x164c3328453042a 0x19ac00e85970ca6 0x165c4df865288a7 0x43c44b4971803a)) (q (w 0xafc14986511307 0x10fc1fc84110c3e 0x196432d84df12e2 0x17641ec85970ca6) (w 0x177c2c886690cae 0xd9448f866706e2 0x1994445845306d6 0x194600e866b0b26))))) (q (q (q (q (w 0x152c1ce8971087d 0x742c8866907b2 0x17641b885df0ca2 0x19ac2c9866508a6) (w 0x222c32c865b0cae 0xdec2024453803a 0xb7c19984e0880b 0x247e15e84e68ca3)) (q (w 0x199a4b8c47b08d9 0xf8c2b585ff121e 0x222c1dd857907be 0x196c00e8993003a) (w 0x221e443801c8ad7 0x222e03a814f12f5 0xdc412b85df0bfe 0x15ac4d78659088a))) (q (q (w 0x165c32988870cca 0x742ca865d0cb6 0x10b4217878c8ad7 0x165c32e86530ad6) (w 0x114c00e866b0b2a 0x744c988870cca 0x114e4938666803b 0x3c22b5c9ed0039)) (q (w 0x5c446448878172 0x111c23148c9828a 0x161c2be881888c7 0x54c43a864e921f) (w 0x15f421148758556 0x264e0a2801d124f 0x742be88750845 0xa8e14982a290eb)))) (q (q (q (w 0x109243ac94510e9 0x17fc2ef836302ca 0x742be82570426 0x265e12888d48bbf) (w 0x26ae33483d70bfe 0xa8c15f89450bbd 0x199400e88751356 0x19ac32e89930547)) (q (w 0x103c464861e8bbf 0x197415186650bbe 0x15ac33442a38cd6 0x265c2ff82a307ae) (w 0x1a1a151c65d003a 0x132433a456b87fe 0x6ec14045df8cfe 0x2326207895c90eb))) (q (q (w 0x7d24a2c4510955 0xffc33b4993841a 0x169e2a885a69357 0x62a146c28d0565) (w 0x44c2d4418b83f6 0x104416f41fb8222 0x59c47e49af8826 0x83c108866f0bc2)) (q (w 0xf7c30086791016 0x15ec1dd867307ca 0x193c261868105b2 0x15ec2a043e589a2) (w 0xeec2a049bf8b0a 0x1a1428985850af6 0x1a0c34383e51383 0x19f4264867f0e92))))))) (q (q (q (q (q (q (w 0x19d418282f9099a 0xf962bd88fa85f3 0x178433782190cbd 0x197e0a2815702b2) (w 0x26ec30043e587ca 0x19e41bd87651166 0xeec339868507ca 0xf962ef85850af6)) (q (w 0x24bc266847b0cf9 0x19cc1ec885b0cea 0xffc32f84228ecb 0xeec1f287650cf2) (w 0x19dc34185df0af6 0x133433a43e58d0e 0xe3c283465f8cfa 0x134432747658732))) (q (q (w 0x13943eb867503d6 0x11cc3b282df096a 0xf942b1865f08a2 0xf962ef82f90ce6) (w 0x197e34084c30ce9 0x2140fa43e587ca 0x162408a89669377 0xd3c2bd8902938f)) (q (w 0x271c33b49038cee 0x178433c87cd0cda 0xda4197832506ca 0x193c261868107ca) (w 0x240c34349c789a2 0xeec21886791207 0x138a4e8c58f07ca 0xdca24cc46d0932)))) (q (q (q (w 0x11ec1ec84990422 0x158c34386831382 0x133433e83e513a2 0x134432784c30d02) (w 0x19cc17c89c705be 0x12660de828087cb 0x19d24e0c75b0cdd 0x11443b243e587ca)) (q (w 0x2746455866c938f 0x177a4eac20b03e5 0x264434343e587ca 0x16141dd82e893b3) (w 0x158c34183e505c2 0x7140fb49dd8cee 0x24bc42d49e183ea 0x27042f0492f87b2))) (q (q (w 0x138c1a78369041e 0x15ec1dd84b51236 0x24bc33c84d10c9e 0x1a04266867d08f6) (w 0x19d4264867f0986 0x8440fa49c18ce6 0x7da4f6c37313c7 0xcc4f6891b093a)) (q (w 0x2704175849b005a 0xbe4339847b125e 0x19f4264867f07ca 0x193c2618681099a) (w 0x1d6a4e0c67509a2 0x84433785e106ba 0x144c4df435d841e 0x19f41dd89c70d06))))) (q (q (q (q (w 0x1a1c4e08685099a 0x132433f867305be 0x19fa3adc67505f2 0x26fe33a84c913ba) (w 0x12d4272475b8eb6 0x132433f84c30d02 0x1344327857b06ba 0x1d6c48184c30d02)) (q (w 0x19b21aec3bb0cea 0x17840de815513b2 0x83c10881f70cde 0x1394016803303f2) (w 0x15ec2c7843105d6 0x132433f83e505f2 0xd7433c84d10c9e 0xd7633a84c30d02))) (q (q (w 0x1a1c4e388190d05 0x26fc1ae84b505be 0x19f434089c10d0a 0x132426684c30cfe) (w 0x15ec2c282f90cea 0xc6217cc3bb0ce6 0xd7625584a50652 0x4d21f2c2131349)) (q (w 0x231a3adc1310166 0x9f2481c0a5060e 0x232a4dfc281017e 0x1d2c34148cb8a62) (w 0x43c15249c18cfe 0x276618783f4938f 0x124a4eec10d027d 0x6340f349ed8352)))) (q (q (q (w 0x251e4a3854a93df 0x200a4fac48510c5 0x1eec12749f78416 0x27e619283728f77) (w 0x143a4fdc0bb0025 0x6ec41349fd8466 0x2806102899093ff 0x138a501c47b0345)) (q (w 0x67c2394a058396 0x884141868e940f 0x8042f14a09843a 0x28360d482669417) (w 0x283e015802d08e5 0x12aa508c48109c1 0x236a194c4a50652 0x1cc2f44a138b26))) (q (q (w 0x167c4084a158102 0x285e04081409023 0xed250cc1ff0f25 0x46a50dc0e90a72) (w 0x55c2f24a1d826a 0x37c1234a1f8d52 0x1a3c08586289443 0x1a6c08586329447)) (q (w 0x289e25b84a4944b 0xc62514c5390ced 0x754255828100ba 0x8cc0db8329094a) (w 0x28ae28385090186 0xc6400382eb140d 0x1dde3bb8a1e945b 0x1a9250fc5a10e51)))))) (q (q (q (q (q (w 0x160c4ab4a2f8102 0x114e156845292af 0x6b60d685a90b69 0x1ec22dac1c703dd) (w 0xa9c3dc867902f6 0xfd23d8c2510556 0x1544e647b98b06 0x6bc4e6c1f303de)) (q (w 0x1f72518c2ab0ce6 0x19dc343868307fe 0x42451889bf0aca 0x28c615581af0b06) (w 0x1a0c33b840f11d1 0x28c414085650d0e 0x5b415587b10c42 0x160c14981af057e))) (q (q (w 0xab44cb47b184a2 0xa9c33647b18f62 0x9443d888e98556 0x255e18789568f63) (w 0x23523d8c2070f61 0x159411b48d5855a 0x235211bc28104f6 0x27323d8c2510f62)) (q (w 0x6bc4cbc281137e 0x1d9e15087669463 0x16ca519c37b09f1 0x15f442c4a3586be) (w 0x13dc50748598b0e 0x28de10589cc89ef 0x1ab40fb84f70f91 0x144c51b86b110b2)))) (q (q (q (w 0x87411682490d66 0x161c2c1827d0502 0x6bc12a86b50d46 0x1d9c3fd82a70d12) (w 0x13de15087b10d6e 0x1f260cb80ed049d 0x46431284090ad9 0x15f413b87c90f4a)) (q (w 0x1acc28986a70b06 0x159c35784af0aca 0x28d62c48a3484ef 0x82403785e50d4a) (w 0x9ec12481ef03ee 0x6bc12a86b504ee 0x1abc35b87670ff6 0x1a2427b86a70ace))) (q (q (w 0x9de15087b1054e 0x7bc27bc24904f5 0x1ac41058a371473 0x1a240d786a304ee) (w 0x1d9c15087fb054e 0xdec3fb42778f62 0x1acc35386250b06 0x26fc13d8565022e)) (q (w 0x1a240d782770456 0x1adc3b387fb054e 0x1ac213bc2a10f62 0x144c356880310b2) (w 0x15940f786b30332 0x27dc3584a3b8d6a 0x1ab435a851310b2 0xe4c29248598542))))) (q (q (q (q (w 0x21643598a3d8a12 0xa8435b848b0b7a 0x142c204887c90b3 0x273422a80c10d4e) (w 0xa0c42c86af094a 0x160c2be81990492 0x7bc15086b70d46 0xa5c0ea86251476)) (q (w 0x1adc13b8285039a 0x9541508689035e 0x1ec415387fb0ece 0x1ec618786a684ef) (w 0x41a42cc2e508cd 0x12cc175487d8082 0x28fe22884729477 0x11ba520c2e50d59))) (q (q (w 0xe441c24a4388a2 0x6bc4248280948b 0xffc2008638948f 0x292e2ec84e69493) (w 0x23f6347857d11f9 0x104c22083310269 0x293e2b3835c949b 0x2924315840f0ded)) (q (w 0x294642686e29493 0x294e2fc85130be9 0x29562c3857d0a81 0x28d2487c3d7121d) (w 0xb9433a4a5780ee 0xc4418588b094b3 0x297615587ae94b7 0x293a52fc36308f1)))) (q (q (q (w 0xf1c4934a4f837a 0x29860de84aa924f 0x298e16c82db0831 0x19e240aca491029) (w 0xaac3404a498556 0x124e223849294cb 0x235410389f10ecd 0x66c0fa4a678ece)) (q (w 0xdb416f4a69941e 0xbc0fa4a6b86ce 0x158c22a4a6d8052 0x289a537c4a9094e) (w 0xb741b94a718366 0x72c0e881ee94e7 0x29de01f810694eb 0xb6c16985d90865))) (q (q (w 0x29ee23d84e294f3 0x1de253ec46903dd 0xdec27d47798ac2 0x2a061b782de94ff) (w 0xc162a483050911 0x2a0e17580090709 0xb7a542c2490965 0x482543c4b508fa)) (q (w 0xdc2d64a8980ba 0x166c39740378072 0x1aa201cc7df0e0a 0x180a2d6c8850f3a) (w 0x12223cec69f079a 0x75440147df8602 0xf141e6860c910b 0x18641e387029517)))))))) (q (q (q (q (q (q (q (w 0x137c0f94a8b9516 0x1ee2546c301090a 0xb741ba4a8f8612 0xf1c3094a9185b6) (w 0x15c0f74a938dfa 0x2a5e0cc8802952b 0x2a660e381d503de 0x7d23c1c1bf0f05)) (q (w 0x22cc3cb4a95952a 0xdc450a4a9b85b2 0x28ae2b18a2a953b 0x28e249ec1471279) (w 0xd6c33a4a39835e 0x20433a4a9f8d02 0x1dd626587749543 0x23a222bc2cf08ad))) (q (q (w 0x13443f04aa394ce 0x7062b381c08fc3 0x8c24c8c5971321 0x164431d42318aca) (w 0x169e2c985a68c77 0x244a552c1b313a9 0x14c417449138aa6 0x26b60a389ac85d3)) (q (w 0x23aa146c5910519 0x157c4f648eb8b3e 0x273e2c889ce93db 0x28021bcc55706f1) (w 0x159c28d4a018b42 0x2a9e2b184968a37 0x23220d6c1850359 0x14e441048c982c2)))) (q (q (q (w 0x224e2c888929553 0x12a4e1c5911385 0x165c2b8404b8ac6 0xa7614e82b69557) (w 0x2472556c4c90b65 0xa7c3b14aaf897e 0xb462ac82d09563 0x22a14dc29b12f9)) (q (w 0xc62044c089000e 0x22e25184a500be 0x1dba3fbc5530fed 0xaac42a497d854e) (w 0x27b626589ec9567 0x27fa1bcc59906f1 0x153c44949ff801a 0x2ad626488b89127))) (q (q (w 0x26f24a0c4c31281 0x154455749bd8a56 0x13c629784f0955f 0x1082558c5a11561) (w 0x168c14d44218af6 0x23662d188d88537 0x8e255bc53113b5 0x2aee4748ab9832e)) (q (w 0x2332555c28f1555 0x23d417548cd8982 0xdca47ac74908a2 0x72c0f74abd865e) (w 0x3c00887a4957f 0x2b0e145863a9583 0x200a562c3250631 0x6640f981cb04a6))))) (q (q (q (q (w 0xb9438d4ac783ea 0x213c2714ac98dce 0x2b36060850e9597 0x22ee560822f1175) (w 0x115a560c9110ded 0x12cc2444acf8942 0x24a4374446f88de 0x2b4637d86db0e02)) (q (w 0x1f5a569c8890671 0xe840684ad5838a 0x2b661bd83f695af 0x218251dca3b08e5) (w 0x1ba2430c309061e 0x163a56dc7011196 0x280c0f74add886a 0x8da501c1af04ba))) (q (q (w 0x2c00481af146e 0x2b7e05c811a946f 0x2b8610782bb1471 0x1a7c1268abf1595) (w 0x83c2c3857d04a6 0xa9c0758603078e 0x2b8e0d981ee9597 0x1a4c05c8ae11595)) (q (w 0x2b2e15380b915c2 0x5f41078087158d 0x341078a6d1596 0x1d44f48676958f) (w 0x5f42f086751597 0x2b1c0a280d30556 0x19dc086895695c3 0x7cc33a81bd0cfe)))) (q (q (q (w 0x1884474817f012a 0x83c13b82ab0cf2 0xaac563862115c2 0x139c13b8a0292af) (w 0x23a41078a6d12ae 0x6bc13d4957958e 0x2b1c4748957052a 0x2a624abc0bb0172)) (q (w 0x83c15f8aa304a6 0x2a540d787a69407 0x29b4153824d03de 0xc1c0214aa3841e) (w 0x280c4ab8aa2860f 0x178456586209547 0x3bc0bb816d0cea 0x34c53689571546))) (q (q (w 0x280c0a282ab041e 0x161c2be854281df 0x23a41498a368a87 0x1a1c4d4867692af) (w 0x188415586750556 0xffc4934a378556 0x5d433c86870cee 0x9dc3008a03028a)) (q (w 0xaac33f8a370556 0x297414989be924f 0x7cc2b389570106 0x83c4748927037a) (w 0x249c2b38784946f 0x7cc51b808711d2 0x23a44ab8927037a 0x1540434785841e)))))) (q (q (q (q (q (w 0x7bc0f981971472 0x255e1078785124f 0x108c38088e50dd1 0x9f42b288151516) (w 0x924084817102fa 0xa4c51c895704ee 0x83c2be81ef04a6 0x6bc3c28a03028a)) (q (w 0x1a3c4d4869092af 0xa9c34c86a10c46 0xa9c47e85e2946f 0x5c40ba869307ae) (w 0x27dc34f84b7146e 0x66413b82530c06 0x1e145018145054e 0x140c56e48fd92ae))) (q (q (w 0x2455d8a0f0d26 0x11d404a80870a86 0x93c27184e51006 0x1a7c13b86030396) (w 0x1e140778a03054e 0x2a540fa81ef12ae 0x1e14129820f11fa 0x3bc12988d481df)) (q (w 0x1e1620487b88a87 0x1fa23dcc4090c75 0x114a47ec0ef13e6 0x10f42c6827d11ca) (w 0x106404c84091016 0x13940e584bb0cd6 0x21bc30f85d9021a 0x196c32b857d02ea)))) (q (q (q (w 0x213c2734657855a 0x255e2c3857d10df 0x114c501c56504f9 0xf5c3af8956946f) (w 0x5142be86570cba 0xab42ff86690576 0x150c07787e904ee 0x19aa077c8fd042a)) (q (w 0x20943314543855a 0x28f40d381b7088e 0x199c229856504fa 0x161c2be882088a7) (w 0x239232bc2770bfe 0x1d7e086865d8812 0x195c334465b8cb6 0x199a32bc8d504a6))) (q (q (w 0x19a40e28513146e 0x20864f882530572 0xaec334851308a5 0x150c32b882104a6) (w 0x160c3f488d50cca 0x4ea229c0ef0b12 0x81c51c413b81ba 0x344e645438526)) (q (w 0x2408d4657801e 0x195c0f980871043 0x5f40ba81af0a86 0xa4c2298207057e) (w 0x150e0cc846e88a7 0x195e39485130e49 0x1b8431989a90e39 0x1bd2472c7290de2))))) (q (q (q (q (w 0x188247ec6370812 0x26ac21249578556 0xd8c53381450afa 0x5c40778a650bc2) (w 0x1d9c4ab81751492 0x255e15588e914ce 0x10244d5c2ab0ced 0x17408d4a3792ae)) (q (w 0x19d251cc9bf0502 0x1f743414a5d8556 0x255c2c182ab021a 0x23a44d58565146e) (w 0x180403a813a92af 0x21ec08482ab0bc2 0x255c0bd8145035e 0x23a4533817d11aa))) (q (q (w 0x19fa09dca5d0ece 0x235625684af0f9a 0x17840bb83c70c01 0xaac211842506c6) (w 0x23a453381450afa 0x28dc3b380ef14ca 0x146a09dc13b1492 0x121b1c2cf0596)) (q (w 0xa5c14040d981b2 0x255e04281f68a37 0x9ea4d5c22d1405 0x292614a8a37822e) (w 0x1292532ca8b0845 0xf344654aa38ace 0xa0c02a88489577 0x2b2e0cb81f6958f)))) (q (q (q (w 0x2a52563cac704f9 0x7442524ae1839a 0x273e1e689ce95cb 0x23c24a4c3cd1291) (w 0x144c5554ae788f6 0x2ba603a897c9557 0x19d2575c1af137d 0x9aa576c6dd0326)) (q (w 0x1f9c00e4aef854e 0x2bc6085862a8fcf 0x26d2579c13f12fa 0x1dd24dac52f0892) (w 0xa9c5064775854e 0x1b6c18786e8941b 0x208e2ad882295eb 0x170a578c11515e1))) (q (q (w 0x14dc2324af7861e 0x14cc12144658326 0x6a433f4af98442 0x14cc4224afb8cda) (w 0x4343114afd854e 0x2c0606e860295ff 0x2c0e07480dd0c01 0x2c1633f85b30ce9)) (q (w 0x2c1e0a781530bd9 0x2c26311807313b9 0x162a585c3cd1261 0x55c4be4b0d81de) (w 0xa9c5094b0f80e6 0x2c46040834c9427 0x912589c4cf05ca 0xa9c1344b1581d2))))))) (q (q (q (q (q (q (w 0x2c5e0ff82b084d3 0xaca58cc1b71355 0x5140a04b1b8296 0x2006400813c963b) (w 0x1d4a58fc14b0c59 0xdec4334b2180e6 0x2c8e153858a90cf 0x10618180930081)) (q (w 0xd24172830f0e25 0x1cc43584b258696 0x1df4357473190a6 0x132c36f48538e46) (w 0x12bc4f64b2789a2 0x2ca60a8861093db 0x297415384530d1d 0x297615682a10d4a))) (q (q (w 0x5f4595c20d057d 0xb3416b88d2965b 0x8b42854b2f859e 0xb94266834a9663) (w 0x2cd62b083f49667 0x28253ac19914e9 0x4c259bc1d703a2 0x1cc09f4b3987f2)) (q (w 0x103420585c49677 0x23de1e988f68817 0x2b1a59ec4cb0b15 0xc242e14ac78376) (w 0x2d060df81f2967f 0x28ea5a1c4bf1425 0xa9c1594b45941e 0x29ea5a3c2890b2e)))) (q (q (q (w 0xdc42724b498396 0x2d362c288249697 0x2d3e1dd83f90889 0x110c21f841114d5) (w 0x2d4e4d388b316a3 0x12425aac1551401 0xe4c1c24b57861e 0x123c1fa4b598a1e)) (q (w 0x242c2ec448f8ae6 0x2d7603781f496b7 0x169252fc59314bd 0x1dcc2c540e581ca) (w 0x2d86459843e96bf 0xada5b1c02b0345 0xdc42224b658b42 0x292e2408a4a96cf))) (q (q (w 0x10fa5b4ca6b0889 0x4d25b5c8cf07b2 0xa9c4114b6d8736 0x11041ed8a6a9047) (w 0xa9c49e4b6f887e 0x11445734b718216 0x2dd619982de96e7 0x13a25bbc4e51016)) (q (w 0x158c4a249039206 0x8841538266928b 0xa2c085882284cf 0x38607080e496f3) (w 0x1104221841310b5 0x1f403c85a881cb 0x30e061823296f7 0x2dda4cec3711339))))) (q (q (q (q (w 0xa144114b77872e 0x7140e884a896fb 0x139c25d892c96ff 0xda4540492d89ca) (w 0x282540c92d06d3 0xfe42e14b8180d2 0x20d641a81ee9707 0x2e1623e836f09cd)) (q (w 0x2e1e14482a7113d 0x25f25c4c2a70ea9 0x16418c4b8b8102 0x2e3e42d843e971b) (w 0x3925b7c17916dd 0x2dfa5c8c4110bb2 0x20143894b9380b2 0x1324371476b8ed6))) (q (q (w 0x154c37748058e3e 0x153c3794b958aa2 0x14ac298872a972f 0x8a64c082289733) (w 0x260639783ff0de9 0x2e6e39789690de9 0x1634425c1bb1095 0x874441827e973b)) (q (w 0x2e7e2c6898c9107 0x2e860ea81cb0501 0x1c825d1c4cb156d 0x66451d4ba589e2) (w 0xb0416283b8974f 0x77c0fa801c9753 0x77e0fc806f031a 0x2be0c380af0451)))) (q (q (q (w 0x1e4a114c0730bd5 0x5144764bab83fa 0x2ebe1dd8a1a975b 0x12e42544bb186f6) (w 0x2ece01f809e8973 0x18a25cbc553172d 0xb943a14bb5851e 0x255e0de89568e87)) (q (w 0x141628085051455 0x8745dbc539120d 0x7540e68a7a9773 0x2ef649186389777) (w 0x1bda5dfc0811565 0x156437b4bbd977a 0x6dc25c4bc18e5a 0x2f1603981409787))) (q (q (w 0x2f1e00e8a2f0281 0x17725e4c4d10db5 0x1bc5594bcb821a 0x2ef65de8686979b) (w 0x1b825e7c9230c65 0x1a1a5e8c4c9097e 0x2f025e9c13b0556 0x133c36e4b97972e)) (q (w 0x2e8c37e4bc189a2 0x2f5e2c986fe97ab 0x2f6629c85350cf9 0x6bc5edc20903e5) (w 0x2f7e1d383f297bb 0x2f862ac855d0e3d 0x13e61bd855909f1 0x4f25e7cbcf0d01)))))) (q (q (q (q (q (w 0xed25efc42317be 0x2f8e211813d07d2 0x1b7a5f2c55d0df9 0x1b825f3c6d90aba) (w 0x17925f4c4d1098a 0x1c625f5c6a500ee 0x28ba5d2c72b174a 0xffc3784bed83fe)) (q (w 0xffc2f54bef8e52 0x16345d04bf18bf2 0x28bc4ee86249743 0xa3c3944bf38d4e) (w 0x15408d4bf58c66 0x18cc08686f08237 0x2fe64ee862097ef 0x2f7a5fdc97d0d41))) (q (q (w 0x1a4a5efc1150ac2 0x2ff633c86e909aa 0x28ca5ffc47b0dd9 0x1bda519c5850b02) (w 0x2af453d4c0192fa 0x300e2aa86f6957b 0x25f2602c7690b15 0xa244c8826b03ba)) (q (w 0x18da0eec561022a 0x1a9a135c6210a5a 0x30265178c0792fa 0x3a433b4c0b8d12) (w 0x17ac2a985f8981b 0x168e2d18792981f 0x11b23a0c2a10e81 0x2e02608c2cf0592)))) (q (q (q (w 0xa8415b4b81842e 0x109418f83f49827 0x248c31b431f87fa 0x1bbc2ab86f2982b) (w 0x6d41404be197c2 0x30665cb858a982f 0x1c4104c1b9732 0xacc3b18bf49043)) (q (w 0x307e5cc858a983b 0xa5c14081c90255 0xa5c60b4c218b1a 0x7043bd4c178b1a) (w 0x4820e0c58d04fe 0x19d2611c0070012 0x4543364c2591da 0x30a6035812c984f))) (q (q (w 0x1a42615c0cd0259 0x300a584c5e31612 0xffc5ef4c038ac2 0x20de41b8720985b) (w 0x1b8a617c5530dcd 0xb245034c318a4e 0x1772619c2cf0016 0xa2437b4c35850e)) (q (w 0x1e6e601879a986f 0x248a0eec2a103b9 0x12dc0ec4c398296 0x12a261dc069036e) (w 0x52c4ee4c3d8632 0xd762c6835c987f 0x5860b081690bb9 0x31062de819d0b81))))) (q (q (q (q (w 0x1c8a39ec4b50e79 0x2e565ca86f70aba 0x1bc23a1c5390e85 0x1c5a621c7290aa6) (w 0x29fa622c5350a62 0x7542714c478442 0x1c8c1ff86ee9893 0x31360e9812c9897)) (q (w 0x313e2c681c70949 0x163428380c30a11 0x31460a689228187 0x1a9a629c4ad1235) (w 0x174c3534c559196 0x31660a6862498af 0x1892224c44914fd 0x4dc1f94c5b8802))) (q (q (w 0x19f262ec37b1196 0x188a62fc5330a5e 0x155c3914c61829a 0x55c2ee4c638a9e) (w 0x157437a4c65829a 0x5dc15f4c678e42 0x18dc4e386f482ef 0x271e34f87210e5e)) (q (w 0x1ca2634c0e90ce9 0x1c722cfc59f0b2a 0x1cba635c69b0352 0x1a3a636c6870a5a) (w 0x282c34d4c6f8102 0x31c607782a29417 0x31ce31189dd0d21 0x31d62ad85550e59)))) (q (q (q (w 0x31d4350854f0d39 0x19b4296869e98eb 0x31e62a986ec98ef 0x271263dc52b0dc9) (w 0x31c400e49c58526 0x5640a9860498e3 0x19dc2b0866c98fb 0xf1c06e8be298ff)) (q (w 0x8a6114814097c7 0x32060a9814d0bf5 0x25ea641ca230279 0x15744ec4c858102) (w 0x1bd408a869e93b3 0x50403985e2990f 0x322e06e8bc49913 0x32363048a231119))) (q (q (w 0x1ca2647c40f0c6d 0x2fba648c72309de 0x1cba4accbf112b2 0x1cc2ed4bef991e) (w 0x1bca647c13f111a 0x3744554c939126 0x186c4d68638992b 0x299640a8a64992f)) (q (w 0x32660ab81530bb5 0x1c6a64dc5350dd9 0x14ac37a4c9d8a6a 0x32862958636993f) (w 0x1c9a4e3c52b138d 0xe7c0684ca38a56 0x17c2068c12b0262 0x1b9a652c2ad1916)))))))))) (q (q (q (q (w 0x329e06e8153142e 0x32a634788ab0db1 0x285c6414cab942e 0x285c36c4c83855a) (w 0x32be49886f6995b 0x32b2658c02910e5 0xf1c0a98ca712d2 0x1c6a1e3c2ad01ba)) (q (w 0x1c9247dc6ed11f6 0x23aa653c6f11196 0xab465548eb87fe 0x1a8408a86f69957) (w 0xf960b883e4995b 0x1cc2f581150bc5 0x32ce1568141027a 0x32d629385290e2d))) (q (q (w 0x1c9265bc52f0e55 0x1c8a65cc7291126 0x1c6265dc6a10352 0x1c9a65accb5196e) (w 0x2f842c54cb79972 0x1c9429387269973 0x30c661886e4997b 0x32fe392852f0e29)) (q (w 0x1b62660c1a915dd 0x182a661c68f0ac2 0x4343484b0f961e 0x2fbe5f78422998b) (w 0x176a663c2ad0b15 0x94430183e5161e 0x18ec30b4b0f878e 0x42c15286130e96)))) (w 0x2c3c2fd840f0516 0x94c301861b0c32 0x103e1e388ef04a2 0x230646088ab0c55)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725388294),(14,11677450286),(15,247615514018881117783767400471),(18,109962371137673),(27,2028448957263792763382466160500745),(28,16644833409),(32,114908562792582),(37,8966180598543021744322),(68,11678122127),(69,1126029664987136204),(76,8301953677456122576942),(87,282270278373146871828672757766),(97,9003105606939492958390),(104,56825417187140972361957516),(107,2028466290842674116884622544674839),(108,123615100178949695544115210),(112,14351864157160289263626),(114,75263934305757314929655965),(119,16174817343),(141,85772310036623),(142,12483526811),(143,16644014199),(157,12214837311),(176,702640713217089569),(187,869298093987930257),(197,117269494144196338226946082),(202,10846928735012546469894),(213,2170465435547780508135207559380998),(214,19949416053143155257720838),(224,4929207432910592668744105266987142),(238,4612095881731566329888),(239,34088149114895),(253,14942272563556993163270),(257,11693407061300033432589942695273096705749320957986),(274,137453114974355),(275,11289668611578937106450),(276,5313067651282829049878),(280,1094477525197996179),(283,6936818044912077586578),(284,8929061901822569136274),(307,4501523500931586908202),(308,549472143847866394),(309,1116992773615968284),(315,1253439),(326,4612230989720588820512),(333,5050916748228279694518374927654944),(334,576496490122706976),(337,1080987068824666158),(338,4612167936026263920666),(360,38690238431650550066405405),(372,63228026224710),(373,13423403142),(380,119309226336310),(386,16108036313),(387,128103306305670),(393,269902967976462551764787347462),(395,15705145547),(396,13691871370),(397,15705137290),(399,38690127670121315522838554),(400,38690238436167345779466269),(404,1126029114627170474),(412,1126034063570518228),(430,1058470172212674698),(433,15772180667),(436,1085484072456175761),(444,4612231017211802509404),(447,12470512453668838203410),(449,16242082003),(450,14228807826),(451,16242073746),(457,1126033512673747122),(483,6509944857),(484,9187564044322335940742),(498,12953297041),(514,63228093358154),(517,123315045737123898500644930),(519,869296994945605679),(522,15034196124),(523,4722875442959757869073),(528,2535603294400293739227754827317336),(532,4169401060405654323217),(537,132506654998729),(548,36876591447820373215371314),(549,194620672491619),(550,194621209362531),(551,194621209395299),(553,8301904130713999368238),(554,16242229475),(555,16242262243),(560,4353927054535982596175),(561,8375353294700285845542),(562,4058752127206894788655),(567,1117024664487215270),(571,4464621033075656900687),(572,4722929486155488034848),(577,1818747),(579,9150670557827942711496),(583,2596457951153420675193134142283802),(585,8375371309099063795754),(587,1126033513277874378),(588,9224430486133851676826),(589,1044962122311205058),(601,127008761258150),(604,1126029113217859754),(618,50031738937376),(631,132506923434129),(632,576523981403512894),(635,6936818045461833506970),(636,531488535422394418),(642,1094503916228755635),(653,1126002722589614234),(654,9224218816399394660499),(669,4612194984015730270287),(670,1085473625686147217),(673,9150666051479267631279),(693,819708464737247286),(695,876498424405501562999670620242),(698,4722897966455654572094),(719,16107184225),(721,436884902009765920),(722,14351864145614343323654),(723,563012083009683516),(724,14942159955973048975366),(725,132506990485680),(726,15033958529),(727,3285287),(728,9150679564477508780242),(729,4058765631409378418702),(730,103915661418662),(734,15705358563),(735,2028448957264014187361744988487686),(736,124804368777350),(737,50583642390587),(738,15052993570294320398402),(739,4722915988552020713534),(740,12507189738243388162054),(741,1035908187906162790),(744,1013431976244936864),(745,409861654910779406),(746,1089951383434608754),(747,1080944184179867760),(748,1085491219483205826),(751,128655075172406),(797,563016481593065532),(808,72846340916443688849703106),(811,1090003059340124272),(813,783695062357098525),(814,563013181447053338),(815,131953610055734),(920,8855301942176215605295),(921,508950743660183622),(922,15435964527),(923,531485236149411907),(924,121510599205058),(925,73752592536779443454320793),(926,1085496716571312273),(927,4058562945784431853585),(928,576496489585704977),(929,4058747620859092328495),(930,409861654910861334),(931,1126003273486450715),(932,1094503917638443206),(933,16309379294),(934,119303521828929),(935,126456320278555),(936,4722897968104921874491),(937,35736275566606),(938,4722915986902954598462),(939,137454793089219),(940,576527280542384183),(941,8117414157133615882380),(942,1058448728514674830),(943,68727195000861),(944,1126003273486385179),(945,4722875425365827117088),(946,1126033512673779925),(947,12886392895),(948,15704998011),(949,131957100691567),(950,16644882551),(951,409861654910861326),(952,137454725906634),(953,16644489335),(954,481917598943272974),(955,123158188392481),(956,414381199000559645),(957,8965991420966902775942),(958,68723839295536),(959,109962371203209),(960,4722911483303327227992),(961,9224435015571264102539),(962,4612095886679636942874),(963,1126002723125698587),(964,279253415614423054),(965,53330005139470),(966,132505111371936),(967,68725986828347),(968,1044962122311065775),(969,576496490458251296),(970,4722659249834732945440),(971,8892344075504450085024),(972,873801142584434822),(973,1523835),(974,1116994972370542650),(975,80273610948698),(976,707150362641645626),(977,80273610948732),(978,864771402066083904),(979,837749804301860922),(980,1040432131049119914),(981,100065961238662),(982,105565331054656),(983,819735405792378934),(984,864749957629435968),(985,12214829175),(986,1040432131183337622),(987,136354475204704),(988,4612231017210325729309),(989,453136230334535913870138818642),(990,14315123807345938333762),(991,136351925067834),(992,1013429225385042039),(993,105560700477504),(994,131954281144384),(995,8228094636420488282251),(996,824256600088977543),(997,1058448728581857446),(998,1062978718233223343),(999,1117025761380720704),(1000,1116998272918937664),(1001,1117015865104982112),(1002,133053792837696),(1003,1094504467595583658),(1004,136352327803005),(1005,1121524408642306150),(1006,549502382632558618),(1007,136355549880529),(1008,1121524411997741135),(1009,132504104698016),(1010,131951596937240),(1011,12483674158),(1012,12483674175),(1013,1044962120432017583),(1014,1040432130981970062),(1015,133056342835283),(1016,85766269542459),(1017,4612217506412718727230),(1018,1130509072136298560),(1019,68725584314397),(1020,105564794118208),(1021,12886327359),(1022,15503745190),(1023,80273610948686),(1024,8264843959344468066326),(1025,1117025214578606256),(1026,133056611369071),(1027,1035913683047768091),(1028,1035930179346415643),(1029,132505715417264),(1030,131957100232815),(1031,9224462037722206527627),(1032,508960090113040416),(1033,1053965469784858720),(1034,15033663581),(1035,137454725710013),(1036,4722929499351439794264),(1037,531458844581478425),(1038,562985691710226461),(1039,3959660569),(1040,10470252679),(1041,517946946456313882),(1042,37783433377478385054007338),(1043,75566792792319196128297106),(1044,1126003273486385203),(1045,4353927045738278764551),(1046,137454054776993),(1047,37783433413511580656222258),(1048,6530723898583773839392),(1049,806209208646557718),(1050,52896777248792998891208736),(1051,9150639005139001606187),(1052,4353895506245625176086),(1053,33249260347934903093248014),(1054,1126029114626760843),(1055,8744333220418295660604),(1056,1126029114626662539),(1057,1058448728581857422),(1058,4353949549441422123046),(1059,531458844581576729),(1060,12685009038),(1061,9224218816400803995787),(1062,66528306159694),(1063,1049409090042642520),(1064,1080959577744744497),(1065,1053947873034985520),(1066,34088551710734),(1067,7084252354570109820987),(1068,4353927053985891082278),(1069,1121520016837673154),(1070,37783433413511580656353362),(1071,15772401851),(1072,619041353350362786845071859776),(1073,1121529363693240532),(1074,33248374904215516744073233),(1075,36876591452328370083684407),(1076,9187577558973267247304),(1077,137454054777041),(1078,15906381984),(1079,72845455270019982232043608),(1080,8486326530506415587462),(1081,1094477526070509718),(1082,9224218816400803971211),(1083,9150598492535645274264),(1084,9224466514380846350490),(1085,1126006022265454746),(1086,534850549165912247018506551430),(1087,1013431976714641568),(1088,35667111987164161644027926),(1089,619026542606899267359222423584),(1090,1117025214175617200),(1091,85222352937094),(1092,1126033512673812693),(1093,43434870251537),(1094,34087008157721),(1095,1094498968359362743),(1096,562985691509047322),(1097,563016481593212990),(1098,74962330031149363827982484),(1099,517964540789874714),(1100,2028466290842674116885172300431366),(1101,127007620407462),(1102,32437740740633),(1103,544971293200973856),(1104,66498742345056558871937164),(1105,4501537040870949789758),(1106,563012083009732682),(1107,1121528813870252208),(1108,32437740716054),(1109,50031738748950),(1110,535981688145313815),(1111,4501419935183594283037),(1112,247615513981974117185715519494),(1113,1013429226861772953),(1114,481935743771074589),(1115,16175136976),(1116,36876296263881448235851818),(1117,601696894284350887331099623488),(1118,8523269556600267137170),(1119,355818457570426897),(1120,85765866651670),(1121,16309272763),(1122,702645114417455128),(1123,62871522110311706454532236),(1124,563003285641371677),(1125,63228026224662),(1126,544997684231815238),(1127,72846082666534654858248352),(1128,531473139239411737),(1129,9224489063168194805970),(1130,500184299868763656465291255862),(1131,4722915986902283313214),(1132,5050916748227246654317405447618592),(1133,4722929497701635047483),(1134,495449290626908177),(1135,355818457570394129),(1136,619043469044415206315850285190),(1137,355820106837835793),(1138,131957100085360),(1139,5906153527),(1140,12483739711),(1141,4612194978517702271008),(1142,3691249690),(1143,1826913),(1144,1044962122311057582),(1145,85216312164366),(1146,1094503917638443208),(1147,4722911471756173189152),(1148,64874877435929),(1149,8486078790740300464160),(1150,1116978477884440669),(1151,941322697374924832),(1152,9187577559523492823249),(1153,596758433233548811791408177292),(1154,64874877435926),(1155,7919296562),(1156,4722929497701635285054),(1157,9187573055923462873301),(1158,8375353294700285845574),(1159,4612231017210728407065),(1160,481941791085035599),(1161,4612095880082298912797),(1162,132506923630768),(1163,7084333421016562712686),(1164,4612235507614068727858),(1165,1121528814205984976),(1166,4612235522460697346110),(1167,1085495067505336481),(1168,842273746773524627),(1169,50031470313501),(1170,136905372786896),(1171,56826413428426639160983696),(1172,517970588104065103),(1173,549489738181656635),(1174,9187564032779745771696),(1175,75264524660127665011499202),(1176,63228026224665),(1177,1126029114626883659),(1178,1044962122311344322),(1179,1121530463808970968),(1180,4612235510914348630090),(1181,576527830633791550),(1182,279253415413104665),(1183,62870046267194771252543623),(1184,62127709175825),(1185,1116972981198831736),(1186,1094503917571096746),(1187,1121529363693281496),(1188,544999334170386457),(1189,495439944778072081),(1190,549489738181656605),(1191,9187568552323835470040),(1192,1121529364297220297),(1193,3357663239872708845585),(1194,4501537042520553046107),(1195,8670811983992216232071),(1196,8855085727059481919520),(1197,4353697344013394558998),(1198,436899747295928352),(1199,576527829895200823),(1200,409860003361636369),(1201,1053922586415644778),(1202,657604719695413264),(1203,436892598725197841),(1204,563003285842886688),(1205,14942407690241203339330),(1206,9224462011331243327658),(1207,562999986166915101),(1208,1121528813870399686),(1209,4722915986902551945278),(1210,66497229585940075653529739),(1211,4501487489178541875226),(1212,1121529362619441353),(1213,34087008149518),(1214,50031738748942),(1215,1085489020191482032),(1216,136347495702621),(1217,517964540789874717),(1218,355818457570418705),(1219,132506655072457),(1220,136905372672208),(1221,8375371313497647243346),(1222,137451504287898),(1223,990889235539271828),(1224,562985691509030944),(1225,869290946491195534),(1226,9224466514930870706330),(1227,75565021909394468820607146),(1228,262474119589653374185372729350),(1229,78619242397722),(1230,8892344075504718160017),(1231,35667554925223303713710159),(1232,9187573055923462799573),(1233,2028448958170856148560897942634506),(1234,106114684551325),(1235,1013431975707648145),(1236,563008783400951837),(1237,1094478076094898346),(1238,50031940050969),(1239,1013431425616593053),(1240,35738288865305),(1241,4612230989720588869664),(1242,517972787999858767),(1243,4722897970854976249918),(1244,6604483882421530288210),(1245,792729752825897095),(1246,8120844313),(1247,1126003273486385299),(1248,999899180485656630),(1249,4612231017210325770269),(1250,106115422748817),(1251,9150639005137793638447),(1252,4722915986902954401854),(1253,2028466290842674116884622544617478),(1254,7158129430352400441490),(1255,68727597850649),(1256,6863008500583537836054),(1257,247615514018881117783767400466),(1258,132502896590990),(1259,4612231017211802476632),(1260,481935743771074586),(1261,4722897970854976380990),(1262,409861653098897422),(1263,65288746488181016082055303),(1264,11745411214),(1265,1085463728604979342),(1266,4722897970854976012347),(1267,34086605496337),(1268,409845160223096846),(1269,481935193277063238),(1270,4612194984015730008111),(1271,6161707950666083065870),(1272,106115422879904),(1273,132504104689824),(1274,75264561576132710451806408),(1275,1117025214578606255),(1276,1008921229120831632),(1277,873796744135131270),(1278,75566829861463123251609746),(1279,75566792792319196463841419),(1280,4612194960923368357905),(1281,1094478076094857386),(1282,132506721845419),(1283,8523413684433464967302),(1284,75564136312516954435280947),(1285,8855274904080005603375),(1286,4501487472134567903279),(1287,127008760782983),(1288,1121528814205796553),(1289,563014832191553595),(1290,9664061455),(1291,355818458577109014),(1292,4722875425365692899360),(1293,5906251831),(1294,544750442702745451429784289418),(1295,131950053392449),(1296,4353710854812276670489),(1297,102265051004955),(1298,1080966175620202523),(1299,1126032413766205610),(1300,12214788186),(1301,1099011915513610422),(1302,69823804929912089393676462),(1303,105557411618831),(1304,9224245838549129494703),(1305,522480786143404082),(1306,34156102417216049057505294),(1307,6936818042713054355603),(1308,9224286370945775779996),(1309,127008760971398),(1310,1126036262593773746),(1311,1094503917571063974),(1312,1035933472713662528),(1313,1094503917638443174),(1314,14832787602),(1315,1126002722925133966),(1316,7121285483450149871763),(1317,75264524615080672010715312),(1318,68010268631032906560807060),(1319,1058470169796796554),(1320,133049028091982),(1321,1089950282781990928),(1322,66528238829631),(1323,34156102417216049057751057),(1324,100062470922294),(1325,247615513981987629636415406086),(1326,15100133439),(1327,4612194978517701885969),(1328,9224430507025579335855),(1329,14832705692),(1330,74961665660097144055144480),(1331,102816552321087),(1332,1040455770549117063),(1333,1013426478418247825),(1334,96768768532615),(1335,1062978720112394410),(1336,1126032413766205615),(1337,1008923428546740368),(1338,130307631538351),(1339,65289410570967669760229521),(1340,132506655137993),(1341,1121528814205984944),(1342,8597223194668955984042),(1343,4501537041969656324146),(1344,9187564032778806100113),(1345,116562394153159),(1346,1040455772226904243),(1347,72846525446946367144100034),(1348,111612913737874),(1349,136354475475033),(1350,8597218681173656813710),(1351,914281307998511130),(1352,131955691233424),(1353,1053965468308422745),(1354,96768768655499),(1355,74962293209700666021634215),(1356,9150670531986265079983),(1357,72846082666524208289546393),(1358,1085491219280551951),(1359,1080963972637270070),(1360,100059182391311),(1361,1062978719843836074),(1362,132506923163790),(1363,133606435250378),(1364,576527280541982745),(1365,37783433413509929845137437),(1366,481935193277063182),(1367,563014832191529022),(1368,62126769430560),(1369,3691249678),(1370,4501487493027436552234),(1371,576523981604872254),(1372,73146875099735434166681735),(1373,544998782937538582),(1374,616566985868155841590272065680),(1375,130303940485286),(1376,558505184578895951),(1377,4612231017210392829981),(1378,14027415690),(1379,1126002723126632587),(1380,15436054599),(1381,824254950485901447),(1382,9224466535820987424915),(1383,138004951490731),(1384,1089997568694026328),(1385,1126034063570518237),(1386,1094504467595583665),(1387,134700376170642),(1388,549502382565310490),(1389,1089994261569142806),(1390,137454054678689),(1391,85772310077578),(1392,103915594236043),(1393,129204428857510),(1394,1126029114626941098),(1395,9187564043226314096814),(1396,409871000759697425),(1397,1126003273486426259),(1398,1035927975088218151),(1399,549472143847800858),(1400,10469466139),(1401,702595630689943566),(1402,123152483745867),(1403,481935743771074619),(1404,517948045967941654),(1405,8633913996085943459883),(1406,63225878470694),(1407,837755298705260571),(1408,102264782405655),(1409,12215058455),(1410,70728875557744629156069390),(1411,123154966257689),(1412,56220806644783689098453024),(1413,66528171745305),(1414,8892199908633018810478),(1416,495439394686681135),(1417,56630151036975),(1418,64875347238950),(1419,4722875425365827223599),(1420,1094503914685292727),(1421,576496490592567325),(1422,88514846965774),(1423,1008892084880941089),(1424,292759816449998865),(1425,576527830432464955),(1426,70730646445175705273229326),(1427,15704383535),(1428,1035911484024561697),(1429,869298093920878737),(1430,1013416031648342161),(1431,137455598461123),(1432,9224471048768611377335),(1433,56630218186766),(1434,414381198463688730),(1435,1067467471634702478),(1436,6936696433977169379421),(1437,279249017567920145),(1438,4722915986902551609391),(1439,111606604980283),(1440,1058442681200525451),(1441,563014832191529019),(1442,127008760971407),(1443,68723839295520),(1444,1121528813869990059),(1445,1085497267669303441),(1446,37783433404501632085671978),(1447,1013424276105830489),(1448,68010268680575800996765841),(1449,68010268581477917295583377),(1450,563012080190840849),(1451,36876296268389996135407695),(1452,1126033512673460370),(1453,75264598474125007858049218),(1454,96768768655375),(1455,9150404786069051392062),(1456,68010268698595699346112665),(1457,126456052375695),(1458,508942496181911584),(1459,8892344074404938121361),(1460,68010194893609404044935313),(1461,75264524615086170843922592),(1462,66498926925102680015872140),(1463,8302034753245873905809),(1464,32439284244505),(1465,75264598474127207283736750),(1466,1067474621950394562),(1467,8892326058356624605360),(1468,563013179299782685),(1469,14942159963120948363279),(1470,851243555451494426),(1471,137454725710001),(1472,8892267480221964443790),(1473,121502142382139),(1474,1085494517279621265),(1475,563016478237351968),(1476,4722915986902954598459),(1477,409871000759820320),(1478,13691871375),(1479,75263934305763912670789792),(1480,616566985646785912103169687709),(1481,1126029111338328203),(1482,1917051),(1483,1982587),(1484,16644980855),(1485,1116958684795830304),(1486,8228094636420488208523),(1487,122608097312922),(1488,130307094700186),(1489,576523981403177007),(1490,74962330094207449487573054),(1491,1040455771018879110),(1492,7919394838),(1493,4722659249833927507985),(1494,10804977690),(1495,14563295287),(1496,119304729878583),(1497,62871559003796005113151628),(1498,702630266581557309),(1499,450610),(1500,1466423),(1501,136905372786877),(1502,100066028126240),(1503,43434400669728),(1504,15435948079),(1505,1126029113217859771),(1506,279249017567887377),(1507,7084333385828163387414),(1508,123152752181295),(1509,702640712814125072),(1510,9597018144),(1511,8855256896282190110752),(1512,16107036779),(1513,1491007),(1514,70730425165324809264414767),(1515,1080987064529297504),(1516,15436529783),(1517,96218677125262),(1518,102816082436238),(1519,38689205310399630901993504),(1520,16242262139),(1521,38689980096168724839792665),(1522,1053965466362183771),(1523,15704481870),(1524,16107036719),(1525,864770297587687439),(1526,864753254150823951),(1527,74959156776784735723257888),(1528,79171347521552),(1529,7084252321034870841376),(1530,1080949679992610877),(1531,131951865233435),(1532,55011880586478279404552206),(1533,837737706519003150),(1534,1008908583326973984),(1535,1121528814003601498),(1536,68173680607246),(1537,1007675),(1538,8633913966403424993342),(1539,864726316786909198),(1540,864726316787032096),(1541,864793387331870752),(1542,12214550551),(1543,9664684048),(1544,15571148995),(1545,70373106647072),(1546,9150287688078612422688),(1547,1004405531778171019),(1548,1089941486487584830),(1549,1117025757085679678),(1550,72541305137525238454935584),(1551,9150675002046693621822),(1552,8228090117976245878932),(1553,12483518599),(1554,100060792881178),(1555,837769592356388891),(1556,66498483964537087903039633),(1557,66498779112442267255906444),(1558,38690238350585756773736480),(1559,8255135822),(1560,136355683164238),(1561,127006680727726),(1562,5756032705081943482384),(1563,49482385825851),(1564,50032141590557),(1565,72846451448275597360603281),(1566,9224435015573143109770),(1567,409863304379605006),(1568,8634098644228005576842),(1569,16107135088),(1570,16242229367),(1571,36876591447815424607477815),(1572,132506721951920),(1573,128649974784093),(1574,8117418660733243310228),(1575,1062978719844131005),(1576,53332421304349),(1577,1121528813870252141),(1578,864754356279836694),(1579,7083837988769439596558),(1580,864776896872185889),(1581,7084252339178893434944),(1582,4501523518525920706593),(1583,126456051982451),(1584,837755299107913761),(1585,15704481907),(1586,85771571437601),(1587,136355146326136),(1588,12214452247),(1589,8855491099955487432747),(1590,136351656673399),(1591,102258474082319),(1592,123158255747118),(1593,6862891391050576035854),(1594,16241868923),(1595,1116994974384054330),(1596,126452226809958),(1597,16643973198),(1598,105563317608481),(1599,102266796204086),(1600,85772108308513),(1601,837755295752257558),(1602,355818458577109017),(1603,136351925075995),(1604,56220363553628550863257622),(1605,279249017567911953),(1606,6862891440529941708832),(1607,5608458750842059882522),(1608,936828445408493674),(1609,8928787148156680486974),(1610,50031738748953),(1611,702645113075753022),(1612,83572548182049),(1613,15436013658),(1614,15436054647),(1615,16643973210),(1616,136349911801884),(1617,136355548946544),(1618,8633724803119682158617),(1619,1090003058735906838),(1620,102259816136726),(1621,102257735761942),(1622,12483264539),(1623,68177439162393),(1624,8965959893569615552647),(1625,837748698682490902),(1626,136355684073591),(1627,9150675063618673688638),(1628,8929278044364891603006),(1629,1053944575707963435),(1630,1117025764601946224),(1631,1090003066655006832),(1632,4501487472134567878682),(1633,12483256398),(1634,102258473934875),(1635,576527830432464943)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576592,get4 s2576592 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576592 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9441e382530c31 0x230c4498616961f 0x184c2658b0f055a 0x186c477840f10be) (w 0x12aa1e3c251078e 0x169c378440f9472 0x2c3e29a862e9473 0x105e2fc84170e51)) (q (w 0x33262c78503141d 0x332e10a8c49057d 0x26c05083030085 0x1a74487869e8087) (w 0x243e15386030d42 0x18dc39582d10de9 0x1f8a168c69f0e5e 0x1dc3724ccd8532))) (q (q (w 0x840204ccf8bee 0x2cc62b28b308083 0x305a398c1db0e61 0xa9c1364c178232) (w 0x244e153891284db 0x2ad25e1c5671785 0xaac49e4ab58aba 0x2a6e1698a9a927b)) (q (w 0x30ea58ac5391629 0x13343a14c3b842e 0x114e15684528e87 0x219a668c52d1035) (w 0xa9c57948678ab2 0x28362af8a0c95e7 0x2d4a525c2db1495 0x5545d54b5382d6)))) (q (q (q (w 0x2c860aa8b209757 0x1502623c559188d 0x13440f24cd38b36 0x335e2c8853e99ab) (w 0x247266cc2a9048d 0x15e41594cdb8992 0x123e2a8848e99bb 0x80a48ec54f1239)) (q (w 0x158c28342038b42 0xaac58a4cdf88a2 0x2be61538af8962b 0x30ea2cdc59b11ed) (w 0xbfc4bc48f7852e 0x219e29c886685ff 0x3212169c2d31495 0x14e46234979855a))) (q (q (w 0x10862c084209497 0x2a0214ec59d0539 0xab450b4a81842e 0x15462a88cda9877) (w 0x3172623c58719b9 0xb6c53945598ab2 0x31761538b3c94e7 0x17da642c52b199d)) (q (w 0x1dc5994ccf8a56 0xf1c5ea870099b7 0x5b4498860c97ab 0x1a4c37483210c5a) (w 0x1c042898bd510be 0x2a2a5eac3c70e0a 0xab43818bd504a2 0x322c2fd4bd5878e))))) (q (q (q (q (w 0x322c30c4cdd8bba 0x322c30b4ce18bee 0x32bc30d4ce38bea 0x32943094caf8a26) (w 0x19743174ca58996 0x197640486ed0e36 0x17ec30583210c35 0x217c65980dd1602)) (q (w 0x186a404ccaf194a 0x331c2a785f91916 0x338c5cc82ad1012 0x1fdc3054809855a) (w 0x176c0398141074e 0xf342fd861b079a 0x3384404c2ad1012 0x2f540ba817d02f6))) (q (q (w 0x17b25eac2ad028a 0x504400807302e2 0xab40a2860d01ba 0x9fa400c251078e) (w 0x2c0411685650576 0x424086810b0452 0x5ec1568cdd191e 0x2f54400817502fa)) (q (w 0x37456d4229828a 0x1a4a400ca8b0c1a 0x8a256dc6e91156 0xb34283422984a6) (w 0x31ac10085f097ab 0x17441f34c6b8352 0x1ee2645c44307cf 0x43c31c47b98516)))) (q (q (q (w 0x1a442048622991f 0x23f44c1869e994b 0x32be31b872f0dea 0x1b6452883210c51) (w 0x32ce37386e50d1e 0x29221f3c80b07cd 0x325c37b480b8456 0x306e1568c1a9493)) (q (w 0x325e2f5814f0c15 0x2582663c14f0bb9 0x2c2c378496181ba 0x131439387250c2a) (w 0x18e266ec2511836 0x22cc2214ce1828e 0x23140a38cc699c7 0x233a404c809118b))) (q (q (w 0x110a663c43f07b6 0xf9e1b8821907ce 0x1cac390885f1965 0x20041f38ccd1012) (w 0x134466e8229078e 0x94c1288c1b0996 0xf9e17286ec878f 0x1a3a400c1c51355)) (q (w 0xa9c34c869114ae 0x202615385e30d36 0x20223c0c7810d2d 0x1e743c048098e96) (w 0x2cca3c0c69f0d36 0x1d2c6024a5786be 0xafc40082131012 0x1dd2404c3c70452)))))) (q (q (q (q (q (w 0x1efc2958721190a 0x7e440482130e96 0xf1c11482bf1002 0x20263a5880c9003) (w 0x1f8c1e381db1002 0x169c34c47e38452 0x1a8465285a69003 0xa6434c869b050a)) (q (w 0x1da459187e30526 0x271a2d3c7e30526 0x1f8c14985a70532 0x76c40483c70e96) (w 0x213c66545a7878e 0x1efc34f82510f3a 0xf1c2d382291186 0x20261e686128fc7))) (q (q (w 0xf1c3a588c31809 0x271a3f1c7e3054e 0x230c3a587e3199a 0x2c9c1e385a70452) (w 0x4a114c3c70e96 0x275c37d43c78456 0x169e38287010dfe 0x20540a2842315a1)) (q (w 0x195a3f1c2511516 0x256452a8a530852 0x105c4b48c928853 0x105e3b585a70852) (w 0x105c214cb9b0e05 0x94454587e302e2 0xa8c22b8543028a 0x130447d41718452)))) (q (q (q (w 0x185406e8ca6882f 0x51460f84170fc7 0x1a4a20bca8b18ea 0x1334370480d878a) (w 0x265a427c7350e2a 0x1a4a47dc1bd06c6 0x217c487495990be 0x243e12882a712b2)) (q (w 0x224a47dc56711f5 0x1c0437f86fb0982 0x94448784170e0a 0xa8c0b882bd11f6) (w 0x94454584290452 0xaf40f74417828a 0x6642c7846f0942 0xa8c0b884170853))) (q (q (w 0x144c4a441718452 0x19ac33085ff082f 0x128633386650cd2 0x162a2ffc3cd0c21) (w 0x1dac5f08b9908a6 0x105c34b466182e2 0x180c350869d0d36 0x1dac5f08b23082f)) (q (w 0x1a5c3ce89d6921f 0xa9c350869d0d36 0x243e5cc890e9293 0x186434f889d0c6d) (w 0x5d40a28661121e 0x23ea330c17102f6 0x114c00e489d840e 0x105c34f489d913a))))) (q (q (q (q (w 0x1d5432e8716882f 0x279a487cc750cbb 0x243c2f98615144a 0x2b0c30d490f854e) (w 0x243a4acc5fb0c2e 0x1972487c4171732 0x105c1538c751732 0x198444e890e882f)) (q (w 0x5f40bd81750452 0x196c30f465d82e2 0x115c2a186670cd6 0x217c21487e68c3f) (w 0x5c40ba865d0c3e 0xa4c3f341718452 0x5c615d81708853 0x83c5ee809510dd))) (q (q (w 0x2e641148c7102fe 0x1c0a0bfca8b02e2 0x514545817f17de 0x1b3c498860682ff) (w 0x202c13d89cd0f42 0x7bc0bf81970492 0x31c410788030396 0x5c41288a8b04c2)) (q (w 0x13c438d417f8452 0x131c38b461f8e46 0x131c38d465b8e3e 0x196c40c865d8e46) (w 0x1862330cc750b16 0x1bc077866112f6 0x200c0e584b703e6 0x2e640bf87e7041e)))) (q (q (q (w 0x5c41288a8b028a 0x6bc0f7417f8452 0x31c40cc820f0cc3 0x200e0b8817f0452) (w 0x7bc0fa8acf1689 0x200c3f38199041e 0x5c4114817f0b1e 0x1bec26686da82ff)) (q (w 0x202e26686e69007 0x249a0bfc2bb02fd 0xaec107817d035e 0x227622b8a0e90df) (w 0x72c0d9808713ee 0x243e0f781f5152a 0x2e6460f88190cb5 0x187c396465b98ea))) (q (q (w 0x20244b985fe8c3f 0x12dc30f8ba50cb6 0x2e644878a970332 0x31d4107817d02f6) (w 0x8a4077801d10de 0x27c20b8c17102fe 0x11ba0bfc2a3040e 0x17fe42f819908ae)) (q (w 0x5fe114817102fd 0x2a2c2d38c8114c9 0x169c657872a8b4f 0xafc12881c70f52) (w 0x81c4d245a7840e 0xa8c0bf85a70c3f 0x12820bfc1710452 0xde2151c2070452))))))) (q (q (q (q (q (q (w 0x19ac04c887f07f2 0x198c33386650cd2 0x21dc151885f0bfe 0x9440bf81710452) (w 0x1f9a04cc17113e2 0xa8e1148099040e 0x2e642c584c10fc5 0x1e741e6895886f3)) (q (w 0xde41dd843f07f2 0x1c521bcc94918ea 0x1a7a1bcc379082e 0xde439387191712) (w 0x31d40bf8b990532 0xa8c12882bf0132 0x2b3c0f7417f82e2 0x5fc2a181990b1e))) (q (q (w 0x8a404c87e70546 0xafc54c87e68133 0x5c404c821513e6 0x1d2c3b540998452) (w 0x1db4153878082e3 0x230c24182510b16 0x2640b8c1710eda 0x1a6c412869882ff)) (q (w 0xa8e15385890d42 0x34c151806f1639 0x150c2238503049e 0x6640fa81ef034e) (w 0x120c15e817f0b1e 0x8a446187e70e96 0x16d415f417f8132 0x5c4151c2070332)))) (q (q (q (w 0x8a446187e702fe 0x1db458641718132 0x131c34b417f8ed2 0x131c37743798d32) (w 0x5141bc897d0dda 0x1bc0bf81d5057e 0x83c4fb81cb03e6 0x1d2c11488c30fce)) (q (w 0x93a0bfc09902e2 0x6640fa8a6d1992 0x22ac37a4417841e 0x25420b80868943) (w 0x7d427281c7057e 0x66455f81ef152a 0x5fc46187e7041e 0x26604c81710452))) (q (q (w 0x17da0b8c1470c59 0xffc376417f829e 0x105e0d981f28453 0x18d2210c3ff0841) (w 0x1dd22d3c617028e 0x51c4f445b58102 0x17fe31186030d22 0x13ec27a8519044d)) (q (w 0x196e26486dc8a33 0x1bb2331c80b0e35 0x2312332c6970ac2 0x130437d46698426) (w 0x2aec34847758dfe 0x1f8e2ad869a8f03 0x1bf2405c80d0d3d 0x2762406c6930abe))))) (q (q (q (q (w 0x20c5a04819821e 0x7cc0e4804290df 0x5960b285e490ef 0x21fe0f18bed03d1) (w 0x180a487c29704f5 0x21ca493c68902ce 0xf1c13f41a18342 0x1a3c3a286d89293)) (q (w 0x5960b2860492b3 0x25ce3d385610f3d 0x25ee34485610d4d 0x31624d2cc5b0d4d) (w 0x56435249c782b2 0x29560ac86ac93af 0x1abc35389770d49 0x2a2e0ac897a94cb))) (q (q (w 0x21e254bc83715dd 0x131c35748798aca 0xa246234ac38d5a 0x2c364b486a095a3) (w 0x252258ec4b713ed 0x1334347487590ea 0x290435249498d2e 0x196e32d87129683)) (q (w 0x1b7a5c4c0c1070d 0x196e32d84c7099a 0x2b325cdc0c10709 0x59c2ed4acd817e) (w 0x57c2f2416782d2 0x18220afc1610c4a 0x6bc0fb416182a2 0x2e9639881e682d3)))) (q (q (q (w 0x180a5f6ca010d21 0x58c30a4bef911a 0x31c01b4c058be6 0x24d201bc0f701f2) (w 0xe7428640c788f6 0x37c57c49358722 0xb3400889fc9837 0xb1c4cc4c47859e)) (q (w 0x3166296867e9333 0x1c8439782a50c6d 0x16642c8872898b7 0x1b9c4ec86f698e3) (w 0x323c37b4c858e46 0x2f44261871c991f 0x28e651c86ee9927 0x1392653c1a919a9))) (q (q (w 0x164c3934abf957e 0x163404c8caf8b22 0x5540a585dc9967 0x50403a85ea9993) (w 0x17e23a2c9590e8a 0x2c1c306495980ea 0x275c36d4b079932 0x32660ac86ae93af)) (q (w 0x5643534cd58dfa 0x5443064cdd8dd2 0x18aa672cc7d0d52 0x51c3024ce78296) (w 0x5442fd4ce98c4a 0x1a9c1448a3899d7 0x316662c87209473 0x2422676c1510d45)))))) (q (q (q (q (q (w 0x27643574cef854e 0x18340b185ec99e3 0x1324357416382ce 0x132436c41678d4a) (w 0x66455f4cf38dde 0xcb44bf4cf58422 0x1a9426686ac92ff 0x1b6426686ec99ef)) (q (w 0xc9c5bf897e99f3 0x1ad429486ac99f7 0x2f4464986de99fb 0x324e1b6844297a3) (w 0x33fe2c985970d61 0x2ba2680cae90bf1 0x31c43974d0382aa 0x33ae0a58cea9a0b))) (q (q (w 0x341e35281550bd1 0x34261308b8b0fcd 0x1aa2685c8190c59 0x1bf24e3c9c7163e) (w 0x2e1258fc6db0992 0x34c09e4d0d8422 0x34462b0892a9a1f 0x1b6a689c2f70e91)) (q (w 0x342e37e86e91a16 0x58e0b181650d51 0x1b820b2c5370cf1 0x324a68ac6e50b32) (w 0x27643644c9382fa 0x1cbc2ce86b69a2f 0x33ac674459d8fb2 0x2ed65da86e68fb3)))) (q (q (q (w 0x1ada674c8b50e45 0x162a675c6390296 0x32bc6824d19972a 0x18a40a386089a0b) (w 0x1b9c67486389a37 0x1a14086893c99d3 0x1a9a49ec6190c6e 0x18a268ec6f70b2e)) (q (w 0x64c2f04d1f8fee 0x212c4704d218bde 0x348e0d7828091c3 0x4a4ddc19b1375) (w 0x265402d8d25822e 0x5643494d279356 0x59437d4d298d12 0x1b6c2ca86e682cb))) (q (q (w 0x34b608b85c09a57 0x212e4258d2511c1 0x1ffa470c1191a59 0x1ada692c119022e) (w 0x265a50fccff143e 0x33fe15981f9050a 0x1c12696c155117d 0x178a2cfc59f17ae)) (q (w 0x20409f4bd780ea 0x33fe67f82b69a5f 0x19e2698c1590e05 0x15743054d3382b2) (w 0x22fc2f04d358c26 0x34e63a986a49a6f 0x34ee4ca805b1355 0x51422183711991))))) (q (q (q (q (w 0x294652886e49a7b 0x34fe29685330e55 0x34fc34185270d09 0x1b9426487209a7f) (w 0x1b9c26487229a83 0xfd419d84249a87 0x2b2e0148aca8677 0xfda570cae10f8d)) (q (w 0x16543964d458212 0x352618483f49a8f 0x94c12b8b030279 0x1cb42cb86b30afa) (w 0x169a6a5c6f3021a 0x1acc0918d4b04ae 0x33326a5c72d0b2e 0x352c31a8d4d82ea))) (q (q (w 0x352e39685970d66 0x726a7c1690039 0x42c09f4d5183e6 0x2f561678bd49aa7) (w 0x216c25d854909c1 0x355e5ea8d558bb2 0x94c58185790769 0x19ba6acc3e30776)) (q (w 0x186a6adc6870b2e 0x1ab26aec6050b2e 0x247a6afc71b0b2e 0x44467443b8876) (w 0x14342a482330876 0x16f41298d5906ee 0x355c2b285630b1a 0x11ec21d8cca8a1b)))) (q (q (q (w 0xb24063443b8a1a 0xb3c2ec40c792e2 0x1b5c2cb86a28a1b 0x13824b8cd55123f) (w 0x10ec4b84d558976 0x2c0c0a0443b8a8e 0x25be187896e8a8f 0x165c37380770bf1)) (q (w 0x12dc045497197d6 0x176410a892c97d7 0x35662a288b69aaf 0x163c21a85451995) (w 0x25926accbd51ab2 0x5140be8115117e 0x159421f86bf0d1a 0x4435d8d590b1a))) (q (q (w 0x15f46ab800b001e 0x247c2ec49658876 0x7445084d5792ca 0x355416f4a1185a6) (w 0x247c6ab85451422 0xb941a64d5592ca 0x1b9c2cb86a49ab3 0x11d422384609ac3)) (q (w 0x24dc2a583391abe 0x35842bd85791aaa 0x10f42c6843b12ca 0x243221dc43b1aae) (w 0x1186172857b0af2 0x3746ad82551ab9 0xddc1dc896581d2 0x357c17284610a0e)))))))) (q (q (q (q (q (q (q (w 0x35562c685791ac2 0x4246abc57d0279 0x141c0618381046e 0x13940e584b70b7a) (w 0x94c15e82bb1606 0x16340a28d5504ae 0x11d4485843d088a 0x10ec1ec851f0a96)) (q (w 0x2c264608b08857b 0x29bc18c8783003a 0x30c46281c70b7a 0x2c0c4f98ccd057e) (w 0xb742be858d086a 0x2f5c2ff4d5586e2 0x15942ffcc8d1182 0x5140ba8b030b1e))) (q (q (w 0x95c1298d55087e 0x137c1b8890b0afa 0x147c15e89010a96 0x2f5a6aac43b07b2) (w 0x259446181411156 0xf6421f81450afa 0xaf46aa8d6106e2 0x355468e8d4b0876)) (q (w 0x243428342bd9a96 0x152c23a857b0af2 0x25941dc83770a3e 0x357c17282bd0b1a) (w 0x242c1ec8d551ac2 0xaf66a585790876 0x163420c84611111 0x1abc45a86248877)))) (q (q (q (w 0x11866b08ce90b2e 0x347245ac58d19f5 0xfe421d88b508c2 0x2dd221dcd611abe) (w 0x22d62a584e10a3e 0x22d423a847b0875 0x10b42158a11135e 0x10ee48f82bd1a96)) (q (w 0x15ec2bc890d1111 0x10ee21d858e916b 0x165c6428c8f0d41 0x1a2440c86a4921b) (w 0x159448686af0c4a 0x352c4d7843b0ac6 0x347448f82bd07f2 0x24362cb87228877))) (q (q (w 0x22d221dca110875 0x152c23a8d5f0ac6 0x357c17284610a3e 0x17644d78d611216) (w 0x347421d836b086e 0x247c15e83f91a96 0x11865db86748877 0x19f245ac57d0281)) (q (w 0x43c33b4b75976e 0xb94232866d0c42 0x746ab846116ea 0x340d1808703e2) (w 0x2c0c10e82330012 0x72c20c8253126a 0x15ec10a84e512fe 0x24942de85650afa))))) (q (q (q (q (w 0x7c62b188b708ea 0x94c4628b030bfd 0x159421d857d04ae 0x5f40f844619a96) (w 0x95c0a281750872 0x7c615e8d4b0876 0x110c666837108c1 0x7c62c6843b03e2)) (q (w 0x16f425b886b09c9 0x7c410a890b1112 0x10e615e8d4b0876 0x20b421c8ccd0831) (w 0x10ec0f8821512fe 0x2bcc63941f1857a 0x7c421b89888873 0x285459941f1857a))) (q (q (w 0x10de1848348857b 0x7d2230c2e5076d 0x11960d18a95010e 0x18a4304881f0d1d) (w 0x12dc22b849a8bff 0x207e23d8a7b1822 0x15a456e42d385a6 0x72c0d782bf09ca)) (q (w 0xac0f9882d838e 0x7ba435c2d30346 0x22a416c86b105a 0x7ca435c36509b6) (w 0x6cc4bfc1ef16c6 0x13ac169882d1313 0xdec68f42d383e2 0x2b7637386d9105b)))) (q (q (q (w 0x2bfa5b1c30f0cfd 0x2cfa57fc13d1156 0x2f2c2f54b758812 0x22d42be8073027a) (w 0x2c0c0be8175028a 0x15f400e817b04a6 0x22d410782d2916b 0x2f3c37842d384a6)) (q (w 0x15f452448b58b26 0xb4c0ba8145116a 0x237c37048b582f6 0x103e0de840e9493) (w 0x7625e5cb530c69 0x8143c94bcf835e 0xf441ea85c4840b 0xf560a7814087a3))) (q (q (w 0x1bc0a0479380ea 0x33a612a861698e7 0x1b8c29c868312f2 0x33a60a88ce899f7) (w 0x33ee29c868319f6 0x7bc51d81b308ad 0x66468fc2091376 0x185a6a5c5390d06)) (q (w 0x17d412a88e301ba 0x1b8c29c86831a96 0x33a42c38cfb003a 0x1aca674c5390d06) (w 0x14e43418ce904a6 0x110a674cb99188a 0x2041a54cfb96ee 0xd441fe84249a97)))))) (q (q (q (q (q (w 0xa5c0348bce86a3 0x28de1158a36979f 0x3556003800d01e1 0x2a61c680a90b7d) (w 0x29ea1c6c8f31741 0x13142c548f3896e 0x356e268858a9aaf 0xf9431a4d638dc6)) (q (w 0x1acc0ab814d0bea 0x1ce40524d6582b2 0x1bc0a14d67820e 0x10fc64989ae9ad3) (w 0x35ae04081429927 0x26412e4d6d855a 0x2ddc2204d6f8b32 0x50a5bbc21906e2))) (q (q (w 0x35bc3924d718212 0x324c42d872b16ee 0x359438089a7028a 0x33a46b14b778d9e) (w 0x2ddc0a785f49927 0x17d22d3c5a70c2e 0x18d427282190292 0x110445989af0666)) (q (w 0x51454d86cf0886 0x2dde2d38d650e02 0x26bc6b1c1490c69 0x17642fa83db087e) (w 0x1b3c54d8b7706e2 0x169c6b28701028a 0x35be08a86f296ef 0x84c5268d630be9)))) (q (q (q (w 0x1b3c45981450572 0x169c0808d650e02 0x17d46b38b6e949b 0x74c14c86350292) (w 0x4040828a4d057e 0x359438081450d9e 0x2cfc0304a4d8b4e 0x314020803b0baa)) (q (w 0xe44379811d020e 0x5242fa8a6b073e 0xa6434e82350c6a 0x1b3c14981d3038e) (w 0x306211ac3f9028a 0xafc1038667098a 0x293421f8443046a 0x94412b872b0b32))) (q (q (w 0x1c040a28ce904ee 0x2ddc39285a71aca 0x18d46b8812a846b 0x199c2fa814900e6) (w 0xae41038213039e 0x8d407d827701a6 0x26a15cc5a7028a 0x42c0a485f51ad2)) (q (w 0x74c14c869d0c6a 0x3f415c82bf0526 0x34c2d3814504ee 0x55435940fd846a) (w 0x2f2a11ac5f501fa 0x1b3c07e86b30296 0x8d66b28701046a 0x1ac09680ff0149))))) (q (q (q (q (w 0x8d40a886168573 0x228a07ec0fd0d66 0x22cc2224235853e 0x28622d3c179073f) (w 0x131411a45d5851e 0x160c09c8a64846b 0xb9424585870772 0x29d44d584548273)) (q (w 0x6f43e684ab03aa 0x1634184830f0d5e 0x8ac05c82828d9f 0x228e0a786048f9b) (w 0xdec1dc4a4d8bca 0x29d656580f094cb 0x2b8459fc249158d 0xdec6a24ae18b1a))) (q (q (w 0x21cc0e686b30502 0x1b3c3d2819703de 0x29742c6858314ea 0x6bc13b841b0d4e) (w 0x1a243fd876715c2 0x1e1435b4277854e 0xa5c36781090c4a 0x9dc1158aeb0506)) (q (w 0x1fec1538689035e 0x1a9c52e858d0ece 0x1ec41a442778836 0x28d4358458386be) (w 0x46448746cf8416 0x1a9a3c2c2a70d12 0x7543c186af1352 0x1a223d8c625039a)))) (q (q (q (w 0x243e3fd82a7035e 0x1a2435387f50fed 0xa5c51b4a35854e 0x143c42f85bc946f) (w 0x1a9c3fb837b0d66 0x189451a82830182 0x4c48786b7146e 0x1a8c12781970332)) (q (w 0x1d9c3fd82a70d12 0x4e43574a3584ee 0xa9c34485670fea 0x4e452786ae8feb) (w 0x1a94153868906f6 0x1fec35684550d4e 0x1a243b3822d0d66 0x159c44e4139854e))) (q (q (w 0x4c09c858f02d2 0x8b4124822b0d46 0x1fec3b38277146a 0x1ec209cc2a70d12) (w 0x1c35188750a36 0x1fec0dd86b70d4a 0x1a2409c80550ece 0x1fd43564277854e)) (q (w 0x1abc3678a950332 0x179413b85670d4e 0x1d9c03780830d4a 0x1fec15386890272) (w 0x18944d486a484ef 0x924367c6b70f0a 0x6ec13b876703ee 0x1fec15386890272))))))) (q (q (q (q (q (q (w 0x2cfc3ae47858d4e 0x9dc3c286af0ace 0x1fec15386890272 0x7340f741398ece) (w 0x159c0de827d04ef 0x9343fd82a70d12 0x1e163b381390496 0x1d9c09c824b0d9d)) (q (w 0x2e40e6827a8d9f 0x7bc35386cf0f4a 0x1fec15386891596 0x1d9c09c824b049a) (w 0x4e648787850d5e 0xd22367c2e10771 0x664239476786be 0x1ec647786a88f0b))) (q (q (w 0x16345278b9d081d 0x7063cc81c0881f 0x138c272845510d5 0x353a3ccc58d14f6) (w 0x29023fac06f0102 0x2923fdc2e108da 0xee243ac1cd03a6 0x1a9c21d837b0af2)) (q (w 0x287c2ce847b1682 0x22762ce89650b5a 0x10ec477c4090fb9 0x15dc35b8a1f0b3a) (w 0x243e31285ad0d4e 0x115c1bd87fb0771 0x1a9435385790d66 0x10d44c74a35913a)))) (q (q (q (w 0xe8425b84e109c6 0x24bc2a58863128e 0x10ec2758965146a 0x1a8c4878a1f0b3a) (w 0x138a270c89d0b5a 0xa5c5d08281038a 0x42444e858d143e 0x43431281150d12)) (q (w 0x2b62270c6a709c2 0x26b430a489d861e 0x52c4b2813c921f 0x13842cb857d0c72) (w 0x25942ce498f8b3a 0x28d60a2813c92cb 0x28de1f189b10c35 0x1d42fc817316cd))) (q (q (w 0x25444b289af0286 0x1b9c2be898f146e 0x1ca421d84eb123e 0x165c2d6859d0b42) (w 0x2b241dc498f89c2 0x1ca42bc8937146f 0x28da520c6f706f6 0x308251bc5970af2)) (q (w 0xe8451b8925086a 0x13ac4b28a410a46 0x1684394843b06f6 0x43431c81090b3a) (w 0x1bdc4c781150d42 0x259627085970b5a 0xeec1f189310c35 0x1bdc2ce843b12ca))))) (q (q (q (q (w 0x13842cb85a10e52 0x24c421d44e18b5a 0x16741f18d5d0776 0x259668e85ad143e) (w 0x1a824c7c3270631 0x189251bc6890b2e 0x287c21d837b0ef2 0x18e2520c5ad0b3a)) (q (w 0xdec52085970ef2 0x167450f843b1a3a 0x217c51b4a418b5a 0x138421e83f91482) (w 0x26ba51bc5ad12ca 0x10f448f8a3712a2 0x16b421d84eb09c2 0x28de2ce8a1f12ca))) (q (q (w 0x26d4486c90d0d5d 0x357c6b088b708ea 0x13ac270843d129e 0x287c4b285ad0876) (w 0x357a21eca370b3a 0xd3c6b084e19666 0x262c24d49b580de 0x26d451bc9370a22)) (q (w 0x167421d85790aee 0x287c21e836b12ca 0x34724dac5ad123e 0x287c21d89b506f6) (w 0x13824dac5ad0b3a 0x167403789b508f6 0x287c21e834f1ac2 0x744b8834a89c3)))) (q (q (q (w 0x35842be857b154a 0x138421e8371069e 0x28da270c5ad143e 0x13841728d5f08f6) (w 0x15e42bb8d1d06f6 0x35844b2859d0876 0x247c50f843d06d6 0x28144ea44e18b5a)) (q (w 0x27ac68e49658416 0x11ec4cf8d5e92e3 0x10ec2bd857908ea 0x16b450f8d610b3a) (w 0x35824dac4e1121a 0x243421e834f12e2 0x126c6af490d89c2 0x115c4da890d05ca))) (q (q (w 0x247c21e836b09c2 0x167450f843b09d6 0x19ba21dcd610b5a 0x1386344843d89aa) (w 0x1a6a2cec221176d 0x88434d45ad90ce 0x247e23d8c10921b 0x17924b8c00905d5)) (q (w 0x5444bc47678ece 0x9b6110826c936b 0x267e2bd8579133d 0x11ec4f5cc110935) (w 0x287e48886c4940b 0x162a51bc2a10271 0x2bfc3484a418876 0xc9404548c19182)))))) (q (q (q (q (q (w 0x29c432c4a758946 0x279257fc65b1782 0x82c51849e5854e 0x2dde63c871a96cf) (w 0x1b9a5cecc7b0b15 0x31ec5e5c6d91212 0x2c6c3144c799a2a 0x31e652e8c789637)) (q (w 0x19d268ac1bd19fd 0x213c68ec199162a 0x30bc36c4d45831a 0x226c4b88238985f) (w 0x3a433a81990fd6 0xbdc236497181a6 0xb43ae449b8936 0x11ae23582f705d6))) (q (q (w 0x19642358d4508e1 0x1aec3ef849b17d2 0x19d2235c84f17a2 0x1b3c37187eb1496) (w 0xdec235868f12e2 0x126c22384510dc6 0x31ec36c86bb0fbe 0x2fa432c884f17a2)) (q (w 0x1b3e661858a88d7 0x3472235c46b18f1 0x33bc3474971831a 0x347636c82930dce) (w 0x4146aec9af0889 0x41603480a5007e 0x248a6afc11716b1 0x2122491c6290292)))) (q (q (q (w 0x25141ae840f00b2 0x146a207c1bd08a2 0x35860de89571a4a 0x9446b08d071a71) (w 0x50a69cc06f0b1a 0x1b6469c8629021a 0x34c3dd4d3980de 0x6645a284471a72)) (q (w 0x1b641bd81bd0fda 0x29fc6b88a088f77 0x1d740378b45088e 0x16340de86e318f6) (w 0x1eec6a2867501d2 0x103c3718b0b0c12 0x31ec37286d914ba 0x19644278bd10b02))) (q (q (w 0x2d3a3ddcc7917d2 0x4f4465892b028a 0x24ae52e837b022a 0x11ba504c0e90db2) (w 0x2824371845112e2 0x2f442c0846b0cea 0x31e45f48659109e 0x1b8a4b8c7bb0d1e)) (q (w 0x24ae36c84511256 0x3468f808713c1 0x24ac06982390012 0x25c40cc846f08a2) (w 0x213c32c87bb0d1e 0x31e42c08be917a2 0x2b2c043446b88d6 0x6cc68f8d5503ee))))) (q (q (q (q (w 0x196622b824f04aa 0x87432c82210ce9 0xdec298844709f6 0x7140fa46598dc6) (w 0x24ae5a289e08f77 0x330c23586d90cb2 0x211433a46598d1e 0x297432c818d0332)) (q (w 0x196637185310d1e 0x1822422c5930dcd 0x94c12a86a51362 0x2826422858a92e3) (w 0x297437086590e6a 0x196637185311986 0x282239ac8450dc1 0x14c432c801d17d2))) (q (q (w 0x330c52e86e10dc6 0x17a40a787448cb3 0x213a422c68f0426 0x34745a7cbd108a2) (w 0x2f42422c845057e 0x34740ea81c7094a 0x17a450a83d498f7 0xf561038213003a)) (q (w 0xf544228c7b057d 0x18245818539175a 0x163412982570cea 0x1a3c08a846b14ba) (w 0x196632c87350db2 0x223433a82550c11 0x6cc5ed484591da 0x77c3be86e6975b)))) (q (q (q (w 0x19d40748143162a 0x21140a8860904aa 0x11ac52e86590d4a 0x196636c868f022a) (w 0x5d414a83d5057d 0x297406e89ad0c52 0x18221eac6590db2 0xf5623583d504ae)) (q (w 0x26c23bec0dd0c11 0x5442c682b30f0e 0x223c1128b588f0f 0x52c3144225845a) (w 0xa1414b8b1a908b 0x2edc4b886749637 0x9f4140821d0212 0x6dc1ea86a51636))) (q (q (w 0x11ac37086e70b26 0xf5632c858d14ba 0x1b8433a85391411 0xf545e88be714ba) (w 0x2c6e1298a409413 0x14c4674822d0f0d 0x10ec35286091636 0x2f44504825304aa)) (q (w 0x11ac32c83d517ce 0xebc09e43d594ba 0x50c1d6834c875f 0x196651b858a88d7) (w 0x2a3a504cabb0d3d 0x205c3118ca5021a 0x1a84348858d0532 0x27a43114a8f854e))))))))) (q (q (q (q (q (q (q (q (w 0x27a603a82a70d22 0x200258dc1750c3d 0x3bc34d8285151e 0x1a843f48b1b194a) (w 0x2c044f44801854e 0x94459688c50bc6 0x23a458d8a5d1002 0x2f4a3f4c2a70fd2)) (q (w 0x17ea229c7e908a6 0x5f40bd85dd130a 0xd041dc47e9828a 0x2dfa400c3f70286) (w 0x15944ca4437886e 0x1d0468a801c93d3 0x2976157843b0ace 0x28a53ec4df14f9))) (q (q (w 0x30a2547c0850076 0x26bc6634b1b8826 0x132446e4a9b9536 0x1fd40a048dd861e) (w 0x2f6e29c867e8feb 0x265a5f3c2950501 0x265e0d78293040e 0x106a5b3cbbb16cd)) (q (w 0x77c1224c2982f6 0x31ee10e898c83bf 0x34760ea81d111f5 0x34e62b3845711e1) (w 0x34526a2c4bf0b15 0x5bc54d4d158ace 0x15cc24683f49537 0x19d444e867e891b)))) (q (q (q (w 0x19b26b0c6830cee 0x282a533c2a714ce 0x282e0f381e918d6 0x2b41c580490b7d) (w 0x6418f87790b86 0xbcc085813d027e 0x1712024c4250846 0x1712179c3bd0786)) (q (w 0x19da18fc35906a6 0x71415f43539196 0xef620489d886b3 0x15ca1e1c2af1481) (w 0xeca2dfc2890aaa 0x15f44874a419162 0x10ec12b86330de2 0xf9421d490f9a0a))) (q (q (w 0x1b842be888a98d7 0x243e4878c6b0be6 0x341448782570c29 0x159469c490f8876) (w 0x34e6228835c98d7 0x1c726b1c58d16a5 0x52c40e44f189e2 0xa4c3588729146e)) (q (w 0x1fca6b3c2970c66 0x6bc27b47f38ed6 0x94c68244f79ace 0x175a6b8c43b1ad3) (w 0x13c26b9c1170232 0x1c5457585671ae2 0x6bc4d581990e4a 0x1fcc35844f19ace))))) (q (q (q (q (w 0x7cc13e82070ace 0x26ac65f87250492 0x175c02a8199035e 0x13dc6b3872909e2) (w 0x32cc57544f1832e 0x32cc13e47f384a6 0x175c02d824904a6 0x13dc2788a370fe6)) (q (w 0x13c60cb87291ace 0xada27bc2530131 0x81c2f986b102aa 0x7dc0f7808303f2) (w 0x1fce6b884f10376 0x15f43e384f7146d 0x13c40dd87f304ee 0x1fce2c689968f8f))) (q (q (w 0x15f451b82530132 0x341404c4aeb8d9a 0x94c36687f31967 0x10ec57588348fe7) (w 0x5a404285f302aa 0x1f1c11585d709e2 0x276a41ac7f30d62 0x20d40de871d17a2)) (q (w 0x1fcc21d8aeb0e4a 0x20d62788873197a 0x162a4edca0f0fd9 0x2f442ab89db197e) (w 0x21cc392871d08ae 0x6bc3f9843b15d6 0x13c43e3822b0bae 0x17cc6028a5c8aaf)))) (q (q (q (w 0x20d412a855712ae 0x8ac2eb87f30d62 0x2bac3e384f10d9a 0x2b7a278c4f1049e) (w 0x2b2c13d8d7300aa 0x92c126816904ee 0x1a9a125c1af09e2 0x52c31b424d99ce)) (q (w 0x3f455942778d6a 0x45434d44f18d06 0x31f435445578de2 0x1fce2998b228f8f) (w 0x234241ac57f1699 0xd141db48d1879a 0x29760cf8470941f 0x164439281f10e55))) (q (q (w 0x130c1a44acb8b26 0x147605c851c95d7 0x29da5a6c3950265 0x2fc08d4a7782d6) (w 0x30161d081068237 0x109a63ec0591589 0x71453d4cbd878a 0x16840aa8204997f)) (q (w 0x339e10581ee840b 0x1b726b3c1d70951 0x1b6437186df0892 0x33a2224cc45172e) (w 0x25043734d738a62 0x2e3a6bac7290bf2 0x269e4d789a702e6 0x27a532c2e514c9)))))) (q (q (q (q (q (w 0x6ec6734b8f8392 0x289e2b38a268377 0x17ba6bbc29f0271 0x2b043914d7988c2) (w 0x35dc2c547db8fb6 0x35cc60c4ac18876 0x35f61568d2e9af7 0xad26bfc1b503b1)) (q (w 0x1a926c0c6b117ea 0x1b8431486e70baa 0xc5618a84a88bab 0x360e0a2809b0eed) (w 0x10ec3568bab0bdd 0x1c03180429757 0xdc415987b080c7 0x85c5d087d909ca))) (q (q (w 0x28dc21d8255182e 0xa04142808904a6 0x15e2c6805700aa 0x1ec60848a37027d) (w 0x85c0e68a150502 0x1f640da858d1b0b 0x15141c684e29b0f 0x10b454e83870746)) (q (w 0x3c1b285d910b6 0x9c46bf438d946e 0x27e425d806700c2 0xe340c0806306e6) (w 0x6d402b82ff1b0e 0x7460b80cf0fb2 0x9541158253146e 0x28543d84067845a)))) (q (q (q (w 0xc1c5d081d7013e 0x1f6400384e709ca 0x19c6c2825504a6 0x15c60b81b50fb2) (w 0x9541298a37003a 0x9240dd40578b1a 0x25e4302405780ae 0x1f642ea8c1d00cf)) (q (w 0x35c451b801d146e 0x2b8460b825504a6 0x6f4551405780ae 0x6066878872819f) (w 0x1bd20dac58d15a5 0x66457141bb992a 0xe36294875484e3 0x14a62c68b750945))) (q (q (w 0x7ca2eac84f0b15 0x342c349475598e6 0x304450f47b1902a 0x27e636486bf10b7) (w 0x1fda48bc43b122d 0x32fa1d7c10d075e 0xa2431189ab0396 0x2a8e60e82b3050a)) (q (w 0x1aa21d7ca37075d 0x17642f286a511ba 0x1a2246ec6a306d2 0xe3c1ff8b3117be) (w 0x242c28f89a10d52 0x12bc358891b11ba 0x4ca1c7c4ad0876 0xe541c083911512))))) (q (q (q (q (w 0x11442b18cdf0672 0x2376517897c895f 0x6cc0db801d0d12 0xe3c35787d71513) (w 0x1ad46b98a37095a 0x1ab429c866f0a56 0x28dc544438f8a6a 0xb84588801c9513)) (q (w 0x11fc3a487910d4a 0x2c64257851f05be 0x129419481d703aa 0x114455383091512) (w 0x35cc2c28a370ac6 0x14e4337852b0d6a 0x12be29a86ad0d46 0x12562bf85850929))) (q (q (w 0x69c24a830f0d49 0x14e433786af0fda 0x194c4cd85350d5a 0x2d6224ac11511ba) (w 0x26ac08b81a70926 0x15942bf8585132a 0x1a2414b8d73045a 0xe3c25786af092a)) (q (w 0x14e451b86250cde 0x6740c0438f875e 0x42408b8b590b82 0x159414b89951a76) (w 0x2b7a0c0cd73045a 0x7224ac7b5158e 0x6044c684951546 0xe3c1d78a370876)))) (q (q (q (w 0x6066b9822d0aca 0x2c644ca85bd1abd 0x8b42b28b0f052e 0x3b443944959ae6) (w 0xa5c693819d04be 0x12540c086370da6 0x35cc2b283af0a56 0x12565b189408303)) (q (w 0x297c34088ff1249 0xf7412c44af87fe 0x721eeca811342 0x4f40848d231562) (w 0x12bc2f083dd0d02 0x14ac3428d730aca 0x188414b867317b2 0x10ec51b838f075e))) (q (q (w 0x22b429c81810cf2 0x14e40c0867907fe 0x22b65ad8924895f 0xf5403481091a6d) (w 0x33421f8135025e 0x19d246ec16f0822 0x29ac49f48ff9a6e 0x45c00988ff00d2)) (q (w 0x23740b786730232 0x237603782970f82 0x23746918aa10039 0x22b414b8565027e) (w 0x14ac3428bd90ce6 0x237629c8b031ae6 0x42469187630039 0x1a0414b856511ba))))))) (q (q (q (q (q (q (w 0x1a145ec8673115a 0x1d8e29c8d730a56 0x1d400e8bdd0bc1 0x50433a806f0102) (w 0x60431084af0ec6 0xebc29c8a370876 0x11e43494181871e 0x1a3449288ad069e)) (q (w 0x7403789e0895f 0x12bc34d8ab10282 0x28dc21d82551602 0x1a5c295869f071e) (w 0x60429c866d0a6a 0x2ac434d47639ae6 0x1a7c1c7843b095e 0x66400e8d730a56))) (q (q (w 0x1a5c29c866d0ec6 0x60651b85350302 0x22321c7c1991255 0x1842257c1150b0e) (w 0x2f643b684af04aa 0x247c36644af8a6a 0x237615581428ec7 0x94c04c8c790835)) (q (w 0x28dc07785890afa 0x12bc64d492b97a6 0x13de6b484f6895f 0x1cb249fc99b1091) (w 0xe404c472d9596 0x26562c886e49283 0x266e37382530132 0x106c6a682510bfd)))) (q (q (q (w 0xf5420d45ff9336 0x25022ffc99b0bfe 0x13da52fc41b04a6 0x20b227bca5f07aa) (w 0x1b6437184f71a9a 0x20b64cd841b0dce 0x26ac4cdc1cb09c9 0x27cc10a8293086a)) (q (w 0x17fc41684f70836 0x13de2ff882d1186 0x17fe019803110e5 0x1472416c02b1961) (w 0x21e228ec7cd038e 0xb3444747cd838e 0x27a2447c0130b82 0x157c35747cd8f9a))) (q (q (w 0x5242f24a5f8d12 0x1ba2544ccc90c4a 0x3bc51b4aa397ca 0x2b1e2b28d3a81df) (w 0x10ea24cc5670931 0x159c53042d385a6 0x289e0db8a2694c3 0x352a50cc5a11431)) (q (w 0xa844d84acb89a2 0x2b7e0b98b1a95a7 0x22b2570c2a71aa5 0x149c41748ad923e) (w 0x19a633487d8905f 0x349a425c5651095 0x15946914b118aca 0x2bfe57f884e9637))))) (q (q (q (q (w 0x2d9a5adcd1d019d 0xab40f24b63923e 0x20ee267883a96cf 0x329a5bac2ab0279) (w 0x14c44db4be5854e 0xab61568bc4936f 0x10ea24dcc110935 0x14d423048b5916a)) (q (w 0xf7648f83dc88c3 0x2f8a5efc2a717bd 0x16642e34be382a6 0x21fe6bb887e8b8f) (w 0xae22d0c5a10565 0x2e5c6b042b982d6 0x329e21d8d8098f3 0x2f1a60ec29f1839))) (q (q (w 0x15ec19d4bc78272 0x1e1e15087868677 0x25c2658c4c91211 0x31c42c549719256) (w 0xa7e14f82b698e3 0x12201bc15b006d 0x11a42534049854e 0x275402c8a6f09c6)) (q (w 0x82c0d981ef096e 0xabc21d82b4997f 0x20be2a7882e856b 0x20ea1c6c5990719) (w 0x55447142a98552 0x165e2cb85be9077 0x21fa2dfc4c50b8d 0x24ac64645c7898a)))) (q (q (q (w 0x21de104887690ff 0x412495c5311961 0x20400e410582d6 0x1afc2ae86c882d7) (w 0x2d760fc8b5c991b 0x2502658c16d06b1 0x5d43f449418836 0x26b42ee47e988a6)) (q (w 0x26142f54cc98bb6 0x27743f449858c16 0x332403a8453028a 0x5ec0a284f7130a) (w 0x264229817d02ea 0x26a437a47e99282 0x332639786370e42 0x1bd266fc0750285))) (q (q (w 0x342e31b85f712a6 0x1bdc31c89530bf1 0x51427b8d0b0b22 0x15f44a0817d02ea) (w 0x2c2c30d47e98fd2 0x325434f49538e5e 0x254e4a985910c32 0x2c2e37a85910ded)) (q (w 0x1bc04084170039 0x17e42c885f6882f 0x2c941f3834a9a17 0x343e06e860a87cf) (w 0x7468588491655 0x1fa427b808100ea 0x175268ec57d00de 0x212415f4d238eda)))))) (q (q (q (q (q (w 0x1fa40378d27840e 0x26427b845302d6 0x240a0b5c9411a3a 0x14f412881d303aa) (w 0x1fa44a083710432 0x18e440c87228a7b 0x18dc4b787209033 0x1a8240cc8190b22)) (q (w 0x1f72481c69f0b22 0x1f7268ec637021e 0x1cb468e8591191e 0x240c585879b0e96) (w 0x33344f9809907f2 0xfe440c87e91282 0x240c5858ccd09ee 0x20663f489f30132))) (q (q (w 0x1fa410a8a99057d 0x186c01b86389533 0x18da68ec64d0e22 0x192c3878619006e) (w 0x254a01bcd1d0b22 0xda4a9cb0b118a 0x18da01bc2c30616 0x2c2c0878c8f0b22)) (q (w 0x5ac1a484f68617 0x2642bd878d069e 0x35c01b4c8f8fd2 0x1d2c1c4872d05d2) (w 0x1c3c30c87210bb2 0x9442c886d30c96 0xeec29e8d0b0f1a 0x33344a08819087e)))) (q (q (q (w 0x2645858c8f061e 0x1cb201bc4f70fd2 0xdc391874b12a6 0x2645858c8f061e) (w 0x27cc128853d09ee 0xde4a087e9199a 0x23145858b8b1205 0x205c49d872081af)) (q (w 0xd244c28309061e 0x114c26888c501ae 0x2a6401b84290b1a 0xafc128878d069e) (w 0x33344f982150f36 0x1fa40b5894109ee 0x12a439040378a7a 0xfdc4178309061e))) (q (q (w 0x279c30b40d786f6 0x273c30544298bea 0x35e5cb80d70dea 0x35c30d89e70bf1) (w 0x9f4084821d0852 0x2642c684530502 0x26ac0e882511a0a 0x27141498359057e)) (q (w 0x1fa401b894109ee 0xfc40848b388133 0x174c2f140d787ee 0x3746558c97029e) (w 0x14f62958a128853 0x10a430c86150c06 0x114c0b5825109a2 0x13dc04c80371282))))) (q (q (q (q (w 0x185e3f4861e8853 0x348c151c7e90545 0x2643cd8037195e 0x25042298429003a) (w 0x32bc63882d08853 0x231a168c76d0f36 0x205c63e831905b2 0x213c1688a3d0b7a)) (q (w 0x7bc04181990492 0x74c12881c71a4e 0x16341068b2b0c2e 0x26401b894108a6) (w 0x232168c7e90852 0x21d4050802100b2 0x205c1848349069e 0x185e10982bf03a6))) (q (q (w 0x162a214c3e50851 0xdc657894108a6 0xb443f384d10f36 0x316a387c4f70132) (w 0x20fc29448198a56 0xa2c204881908a2 0x327c3df8ca115e2 0xdc657870f0eda)) (q (w 0x26416887e70f36 0x1f9c2688c1f0852 0x13dc657879b05a2 0x25042298099006e) (w 0x10a608f858a85a3 0xdc3b484d11a0a 0xb444a084530132 0xb4408f452989ee)))) (q (q (q (w 0x4fc5788cc48e1f 0x114c04c816b0292 0x69c49947e79282 0x188c2cc87509033) (w 0x1f9c31586370c66 0x25042298099006e 0x166638784f709a2 0x178c57982511189)) (q (w 0x166604c816b0b32 0x13440ed816b0c2d 0x16643f4858d09ee 0x2643cd416b8a52) (w 0x1cbc1c687288a53 0x114c01b82a30e36 0x74294894105a2 0x5ae4a0845302d6))) (q (q (w 0x22fc0a782510c35 0x26427b85f9195a 0xf944a082d108a6 0xde01b8cb302d6) (w 0x18ca04ccacf08e5 0x1c520b5c6390b26 0xa9c3a2425199b6 0x1c142aa86928547)) (q (w 0xb4657a894a854f 0x2b1201bc253006d 0xc9418b425380ba 0xe36077801c862f) (w 0x1bf436d82d10bd9 0x14d4257869685a3 0x249c5808a1688a7 0x13de51b868f0d26)))))))) (q (q (q (q (q (q (q (w 0x2eac0a08b331a0d 0x5545a34529946e 0x2c0430d86050bb6 0xdc454e852901ba) (w 0x12bc2c54529869e 0x14a427b8d830f36 0x2f0451b84e50876 0x1c63e84e3060e)) (q (w 0xa1453784e5158a 0x73401b825503a6 0xc1e5dd81c703aa 0xc1c43c8455144d) (w 0x71c5378ac500ba 0x7540e684e51776 0x139463e89d5071a 0x71c5dd81cd14de))) (q (q (w 0x5c4306430783aa 0xdc5e941719902 0x2b14254438d946e 0x32fc10584e5095f) (w 0x7ca27bc4b70366 0x1392294c84115ca 0xca425a8a75038a 0x182c06d86768b33)) (q (w 0xd7441e82368c2f 0x32b4642470f8b1a 0x47402781348e8b 0x3134097404f8242) (w 0x1a84040876e823b 0x187a3a8c6e70dee 0x454347476f82da 0x4544bb47e78db2)))) (q (q (q (w 0x1bc45c5869a8fd3 0x20fe0d98d38905f 0x163419a832b0945 0x1634294835c8657) (w 0x14a602a8120866b 0x1bc50a89e10039 0xc6e02c831a9083 0x249e004800d010d)) (q (w 0x163443d829306b1 0x24ce086862090f7 0x24ee0378a151a9d 0x1ad24a0c0db1875) (w 0x1004024494b9a62 0x1006250869e8093 0x1492250c2f706e5 0xdc47443998732))) (q (q (w 0x14dc34b48e9946e 0x23a421c45378cda 0x25de104886e92a7 0x2616272849d12fd) (w 0x1a942f28ae90d11 0xffc3734a138d4e 0x29be04086e0942f 0x1fc4311828f0d41)) (q (w 0x13e027812e8fe3 0x1c6250bca170db1 0x22a54cc6e5099a 0xc9e22284a3064e) (w 0x128e35884c10d59 0x2bce39484c10e35 0x1aca57ac0e90cf9 0x19422adc6890ab6))))) (q (q (q (q (w 0x17b2328c3970e72 0x57c31686a902ba 0x57e3f882b282bb 0x2bd239cc35b0d35) (w 0xed41d98a1b14b2 0x1ab423086a48767 0x3941b689a694b3 0x11ec328894e81cb)) (q (w 0x269e26686088ca3 0x2cae2f78b330bd1 0x19dc35385330785 0x30d259cc8e90de6) (w 0x208c4be8a1300ea 0x1a0424a85e09717 0x25f403a85f4892b 0x10e22fac1151716))) (q (q (w 0x23a424a85f517ae 0x19d429c86ce8873 0x10ec5e88b390872 0x46c13e443991d2) (w 0x1644c7411b8502 0x43408a862280b3 0x1b3e1878b348beb 0x17d657885f50d21)) (q (w 0x1a9259ac0e911b9 0x1bd2143c629050e 0x354259cc6ed08ee 0x1a8a5c5c06f0102) (w 0x29ac2d34bab8296 0x2eae5d5862697a7 0x23fa60fc3710b4d 0x292a47fc13d01d2)))) (q (q (q (w 0x23a44604c35888e 0x2044c9801c989b 0x23040a188c500de 0x2c8a460c5f511d2) (w 0x2ccc33248e98a56 0x10ec03a835f0b16 0x1bc468185f28ccb 0x17824c9c69b0d62)) (q (w 0x17aa62dc66f02aa 0x19da638c6a702aa 0x12545144c27984e 0x5546094c858a72) (w 0x1ac421d87310be6 0x30fe0408c3e991f 0x28dc37886b10c66 0x2f4e5e98614995f))) (q (q (w 0xbaa033c0670d49 0x2fe460645ff8bfe 0x2fe60408c3b01d2 0x30e63188c390cfd) (w 0x32ce4ee8ab30c41 0x17ca65fc14b0c65 0x1c3a5e9c6cd17a6 0x1c3e13e89bf09fe)) (q (w 0x1574187846b07ed 0x2baa2aec081146e 0x27410d49bf861e 0x584352409d839e) (w 0x74c0e489aa82c3 0x139453e84a495d7 0x2542662c58d09c6 0x2e43da495189d6)))))) (q (q (q (q (q (w 0x55459d4cdb845e 0xbd405445878b0e 0xbd657086248153 0x22da68ec11511b9) (w 0x120436282db0bb2 0x1ab41af82bc8903 0x17ca15ec5e50d62 0x14e45824d2382aa)) (q (w 0x12a45ca858b1452 0x1ac2582c1e5034e 0x303c2c54d239a46 0x179454d88a2981f) (w 0x179c54d48a38d46 0x228c0a881550bb6 0x34de1bd8d109147 0x28ce28982211465))) (q (q (w 0x32f621d8cbd0d69 0x1ada69cc11507ed 0x7145c74d3b87fe 0x352e3a085ee971f) (w 0x116437589550e19 0x17ca22ecb9708ba 0xdc12f470d80e6 0x1bd449886189a9f)) (q (w 0x354e0a886189aa3 0x2ae25f7c26917dd 0x32b44464ab98012 0x154c30d4d5f8c36) (w 0x16543914d618c16 0x10ec32d858a9ad3 0x6bc6734d71946e 0x203c61e4d77832e)))) (q (q (q (w 0x12dc2b38749036e 0x28dc60e8bf2901f 0x24241264bf38876 0x28dc21d8d5a983b) (w 0x165a61ec5530c52 0x13664c8842509b2 0x11ba2cbc5271239 0x3b455c491d8336)) (q (w 0x165e2cb86369323 0x129255cc4c30c51 0x2ae42cb44a583aa 0x165426b85728b2f) (w 0x1a7c367872089af 0x2ae6485850c8d9f 0x93a475c8eb0d4d 0x24018823904ea))) (q (q (w 0x26656780991476 0x22642e685170add 0x9d6188830f0b52 0x191a28bca090c05) (w 0x6160c28189156a 0x2d8c2b282ff06e5 0x11b21b9c1af12fe 0x46c2b284570942)) (q (w 0x2541b9825d02da 0x27cc14989d512fe 0x138c273832f035e 0x1bc6594095806e) (w 0xdc1c681af13aa 0x9744f8816d028a 0x6bc4bf411b806e 0xdc08d847b02db))))) (q (q (q (q (w 0x165423c4095812a 0xdce1c6858a8237 0x28dc01b82ab0d05 0x1286039878888f3) (w 0x199c5cb84791925 0x351c39687008adf 0x17122b7c56f0c8f 0x108c21383fb06ae)) (q (w 0x11021abc35107a2 0x2b41fb43d199f6 0xcda333c111027a 0x83c04a43378976) (w 0x1cb6323858a812b 0x3062504c56712d9 0x191e67484790c8e 0xdf61be80e31001))) (q (q (w 0xa565f3829506b1 0x1a721d4c3a90695 0x43408a8635052e 0x20441ad83a88c6b) (w 0x1c5c25b8cc48753 0x130c26681b30e4a 0x20062b786e3100a 0x1a7440286350931)) (q (w 0x424323856f022a 0x133437146358de6 0x191a371c6470e2e 0x82c2b746f39002) (w 0x6cc3f646f38de6 0x4fc074806f0d06 0x1c5e2b78479027a 0xf5438f87011aca)))) (q (q (q (w 0x1bcc39284c3097e 0x18d632386350dc6 0x217a323c06f09e1 0x3f438b46f38c6a) (w 0x66c4ab47018c6a 0xd945c684a68e2f 0x129e27184e508d2 0x1bcc34e8d6f0e01)) (q (w 0x11ec24d88a68d3b 0x3a40ef829c8de7 0x18d407e868309e2 0x7ba07ec47919d2) (w 0x3f40cc858f0132 0x15bc31a86f30e56 0x1c9207ec69d08ae 0x11e467480fd1a8a))) (q (q (w 0x10ec34e871f17c2 0x63458a40fd855e 0x3f435980370d06 0x77c32381f483bf) (w 0x3f43598635006e 0x33a439640fd8ade 0x1c9425f8be108f2 0x1c7c07e856f041e)) (q (w 0x1a7465c40fd8d3a 0x3f421d847919d2 0x338a07ec69d100a 0x3f437141df82f6) (w 0x26ec17587ea81fb 0x11e60cc8ce6853b 0x2dfc10483090ecd 0x130c0f7875d00de))))))) (q (q (q (q (q (q (w 0x11e435881990d4a 0x11e601b81bd0ace 0x1a24278c13918ad 0x1fb403780d308f2) (w 0x13c22b7c0370f6a 0x6cc2b744f1806e 0x1bc06e84f08adf 0x11e4344819913c2)) (q (w 0x29fc35344f1806e 0x82c12a846f088e 0x3f42b7821d0332 0xdc32984790ab6) (w 0x194c27886050faa 0x194c0cc8ae3006e 0x29a445d4479806e 0x13c60cc803703de))) (q (q (w 0x13c40e281d10fad 0x194c23c856f08a2 0x59c2c54479806e 0x11e45f081390876) (w 0x4e601b87d5006e 0xdc00980eb04bd 0x115c4ed8a3a89e3 0x21c1058a948ab7)) (q (w 0x297c474456f8052 0x10ec2b788730d12 0x66409c847902ce 0x15be01b86b50ca6) (w 0x82c456889b1579 0x194c0cc856f124a 0x2d0a2b7c0370272 0x160c3584635906a)))) (q (q (q (w 0x11e40b386af0bca 0x15be01b86a50ade 0x15bc2c1c7bb0fd9 0x15be01b86530332) (w 0x179401b80750d49 0x194a2b7c0370ade 0x191e2b780370412 0x29ec35888250d6d)) (q (w 0x69c35784f10396 0x1ed423c8b9502ce 0x1e941178a3b088e 0x1a8c0f78a950272) (w 0x15bc32389bb0332 0x186a2b7c0370ca6 0x16d2323c6190b22 0x102445745b583fe))) (q (q (w 0x1a0e01b825c8ca7 0x3f234ec1fd0bb5 0xff43de46b3947e 0x56430643fb87f6) (w 0x1b8e4d3861087fb 0x3f2379c5950c35 0x232c30547018e96 0x178403a86748e3f)) (q (w 0x17dc03a86e48e4b 0xb3c1658a608e57 0x1bce379860c8e5b 0x1d2e30a80df0d01) (w 0x14e45ed81a90cd9 0x1eee12b843a8ecf 0x256a3f5c1151ad5 0x184c389819301be))))) (q (q (q (q (w 0x88422b87bb15ce 0x76c2bc81f109d6 0x1bf421d80370cfe 0x32ea3ddc71d1ad2) (w 0x1a643dd88370b22 0xb4c4f9480183b6 0x200439185910e42 0x35a437e843b0e3a)) (q (w 0x20042c987229003 0x1a4c2ca8cba9003 0x1b4a402c8010352 0x17ca412c6d70b22) (w 0x20cc13e425184a2 0x20d64ca86e69067 0x17ca41bc9f30875 0x6aa457c5f90b26))) (q (q (w 0x63c0c88223043e 0x15f42bc82450486 0x1c2c365874b031f 0x64621d80370b26) (w 0x1b5430d80df031d 0x1a020c8c1910e22 0x10ec01b86870b26 0x3f412b81908357)) (q (w 0x6460d58d050876 0x15f42bc88470c35 0x10ec68282570356 0x164c3a58242843f) (w 0x95c13e821d043e 0x6ac0c885650526 0x15f42bc88371a0a 0x20040d3843b006e)))) (q (q (q (w 0x15f42bc881a8323 0x95c301421f8326 0x1a5c481843b043e 0x13ac22b8ae70352) (w 0x240c2c9869b03e2 0xdc0c88afb1976 0x20040d481db0876 0x201441b859e8323)) (q (w 0x280c07e41918322 0x1e220c7c18f043a 0x15f42c986150e1a 0x88e2b280fc843f) (w 0x15f410f84a10c35 0x2f1210fc8af0356 0x51410f44a18afa 0x10ec2cf817d02f6))) (q (q (w 0x3222386c191043f 0x10ec2be880502fa 0x6440a288010352 0x1bec2ca871a8353) (w 0x1b542ca86c0900b 0x165437c481b85a6 0x230c07e46f98e22 0xe40bd8646906f)) (q (w 0x51425046478876 0x63c12144a18322 0x20042be85790576 0xe440d86f90876) (w 0x64438681a70352 0x5f41698d0a831f 0x64421d84a1031e 0x1644343418f8e1a)))))) (q (q (q (w 0xdc16981a98d0a 0x165434342bb8876 0xdc15d84a18cf2 0x3a40c742bb8876) (w 0x63e0c8870d0576 0x12820c8cd690df9 0x6a215dc43b006e 0x191c68582ad01b6)) (q (w 0x10ec01b814505a6 0x191e2c9861a8943 0x1be62be857b0e7d 0x1c52249c4ad0925) (w 0x6a2386c71b0b26 0x34aa0d4c43b006e 0x1654350473f8102 0x15dc13348018d26))) (q (w 0x85424984e29037 0x15ec2bb847b15ce 0x7a2249c43b006e 0x124c40281930e7e) (w 0x15ec0c880390576 0x6460c781db0afa 0x117c21d82571109 0x927)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089733908562725388294),(14,11677450286),(15,247615514018881117783767400471),(18,109962371137673),(27,1581239),(28,16644833409),(32,14026924169),(33,53198639705774138227523718),(36,21270122634147627136059035694873706525),(37,8966180598543021744322),(39,66497856892333821558685842),(43,9187482954240879911051),(44,14832722063),(49,6493974573458757107851),(51,864774695634198560),(68,11678122127),(69,1126029664987136204),(74,72846414716920335800066139),(76,9261355523117893902502),(78,594274090083949449775426945160),(84,136128400686889749762659555718424179056646),(87,282270278373146871828672757766),(97,9003105606939492958390),(99,1121528813870399705),(103,1062978719843836079),(104,56825417187140972361957516),(107,465513817596995778698006904906),(108,123615100178949695544115210),(112,14351864157160289263626),(114,75263934305749616066535569),(119,1974335),(126,1982578),(130,68009752072652649521160337),(141,563003285842821152),(142,990879889489084564),(143,16644014199),(156,1089998115698114606),(157,12214837311),(174,1008911880117420065),(175,6862891427334929760288),(176,105563317452833),(177,1008911879848984609),(178,1035951071812313184),(179,128655746261056),(180,102816082608270),(181,131951865372700),(182,1035930730847666351),(184,123155772538913),(187,869298093987930257),(191,1116971880478416921),(192,7084112739684938367008),(194,128648968003619),(197,117269494144196338226946082),(199,128651517878315),(200,1085496168090181679),(202,10846928735012546469894),(208,73450729886136376067539078),(212,16644055094),(213,16107184182),(214,19949416053143155257720838),(218,1099011914909606109),(221,1116958682245234713),(224,601709891712718831633801912454),(238,4612095881731566329888),(239,68010268644552503817937049),(248,1121528813466951794),(253,14942272563556993163270),(257,1393962652810086960464033542832548501860614178),(258,62126769537041),(271,131952200917039),(273,16845856882),(274,1126033512673534135),(275,11289668611578937106450),(276,1035896640617848925),(280,1094477525197996179),(282,549504033309073455),(283,6936818044912077586578),(284,8929061901822569136274),(293,1080966727188471920),(294,105563585986593),(296,72544035327731581237977135),(297,14027415707),(307,4501523500931586908202),(308,549472143847866394),(309,1116992773615968284),(310,4501523500381562552346),(312,1058472918307438767),(314,766339072451075673715203620719883846060395560151489331206),(315,1116998271174115361),(323,864776895597092923),(326,4612230989720588820512),(330,9224241334397934215322),(333,5050916748228279694518374927654944),(334,70126220834231088546439313),(335,576496489652936736),(337,837748699487797270),(338,4612167936026263920666),(339,123157785567328),(340,463901001343385614),(342,25840670916625),(346,292768064666468384),(348,4462667441652123926058495919726737),(349,15033442358),(350,72544035543921955470573615),(360,8634085111984821108816),(361,1121528813467213953),(372,63228026224710),(373,13423403142),(377,15052993577442018426946),(378,7084252321034669391886),(380,119309226336310),(383,136905439715529),(386,16108036313),(387,1121528814138532023),(389,1116978478152376347),(393,269902967976462551764787347462),(394,9224435015573210218635),(395,15705186507),(396,13691871370),(397,15705137295),(399,123314603015258981840576578),(400,38690238436167345779466269),(403,619041354937035052439700111520),(404,1126029114627170474),(405,1058470172212961421),(410,1058470172212715690),(411,8892321549808993648780),(412,1126034063570518228),(413,302090920856209824533436432410),(424,4722803382066581446688),(425,819718360006049814),(427,8275540061166663158907882950623257),(428,106115489947808),(430,1058470172212674698),(433,15772180667),(436,1085484072456175761),(441,70376932425838),(444,1053968769125048378),(446,36876591339718586243694611),(447,12470512453668838203410),(449,16242082003),(450,14228807826),(451,16242073746),(454,63),(455,127008761110703),(457,1126033512673747122),(460,16645005529),(463,68010194857576208979460249),(468,34156213124702086998712334),(471,7084112739684938154013),(473,1035927977772908626),(478,4612167953620597448730),(481,549504033107746878),(483,7158178974346951868550),(484,9187564044322335940742),(488,72846082666528056580374688),(490,131956496654414),(494,75264598474125005643235473),(498,12953297041),(499,8634112114888874254350),(509,117269494288334069109948482),(510,1008889883777048600),(512,1116994970222592022),(514,63228093358154),(517,123315045737123898500644930),(519,8966176092743833968815),(522,15034196124),(523,1058442674757419023),(528,309521584070648515997811302488),(532,9150161589490150129726),(537,132506654998729),(539,75566534492826579461857294),(540,40214015230212555244149918090671374368),(541,1572993),(542,7084369429468723765280),(548,1089999768119787570),(549,194620672491619),(550,194621209362531),(551,194621209395299),(553,126456320417824),(554,16242229475),(555,16242262243),(558,16241311845),(560,56630755057686),(561,8375353294700285845542),(562,8486322025807343648902),(565,33248522554743594743447566),(567,1117024664487215270),(571,4464621033075656900687),(572,1058472918306521134),(576,9187564042676491329638),(577,1818747),(579,9150670557827942711496),(582,2596457951153568316700270065582106),(583,316950432936937920507253448730),(585,8892181920624868860007),(586,72544183072838549678710838),(587,1126033513277874378),(588,1058449279075868826),(589,127558852821201),(592,8892344041964513009711),(593,1080990367291924544),(594,1126029114627039402),(595,4888645093211510583189242364878991),(599,9224435015573478654090),(601,127008761258150),(604,1126029113217859754),(618,50031738937376),(619,309521886228307428464094838833),(620,316950433158321367939996409888),(624,7084387493896824291360),(631,132506923434129),(632,9150458859503095988358),(635,137455128633519),(636,531488535422394418),(642,1094503916228755635),(646,1085492319867273425),(651,74960263689512800171278358),(652,50845506442066525737877566898722750482),(653,1126002722589614234),(654,1126002723461980307),(660,102264984453263),(667,1035930181091385402),(669,4612194984015730270287),(670,563016481458995259),(673,9150666051479267631279),(675,819738699226152974),(680,4612217505313005887550),(683,131953878499355),(684,517964540790112289),(685,73148646203343692121850022),(686,58032498107133609696944154),(693,819708464737247286),(695,127005874454574),(698,4722897966455654572094),(705,1040432130981937294),(707,535964092939321361),(715,74959156763271189135605788),(716,1126032413766205645),(717,544988886527975456),(718,7718002743),(719,16107962497),(720,508942496182009888),(721,436884902009765920),(722,14351864145614343323654),(723,68010194857576208979402897),(724,14942159955973048975366),(725,132506990485680),(726,72542411888153956646084663),(727,3285287),(728,9150679564477508780242),(729,4058765631409378418702),(730,4169446089253559164975),(734,15705358563),(735,4501550551669362114607),(736,124804368777350),(737,50583642390587),(738,15052993570294320398402),(739,864753254016565286),(740,12507189738243388162054),(741,1035908187906162790),(744,1013431976244936864),(745,409861654910779406),(746,8855473053671812415550),(747,1080944184179867760),(748,1085491219483205826),(751,128655075172406),(762,12483526683),(767,1094484673970004151),(779,100065759412247),(783,106114617442461),(794,4612194984015730008106),(797,563016481593065532),(803,83571541680152),(808,75264561580636860170436802),(809,4612235507614672707613),(811,1090003059340124272),(812,864761505387561070),(813,15705358447),(814,128658296504431),(815,131953610055734),(816,102816149790886),(817,15436054639),(818,4665429634034374336182317472006161),(819,4501415422237312548883),(820,97317249286177),(833,16644579480),(846,5608458752491461664792),(857,1058472919313989746),(871,614088988508725350115566018586),(881,126454038650904),(889,123155503915032),(892,580990743364321297),(896,15772401778),(902,131956831428710),(903,5071209064983081958030962792513706),(907,8671010148973494280327),(911,684610371184689174),(914,100065222246415),(917,136349106503695),(918,129205704024239),(920,1080969473349263407),(921,508950743660183622),(922,16107184206),(923,531485236149411907),(924,8855274878243026100282),(925,73752592536779443454320793),(926,1085496716571312273),(928,576496489585704977),(929,463924642990972975),(930,128655343714396),(931,1126003273486450715),(932,1094503917638443206),(933,1080963976328511511),(934,119303521828929),(935,126456320278555),(936,837737704572968992),(937,35736275566606),(938,6494042137343201378326),(939,137454793089219),(940,576527280542384183),(941,8117414157133615882380),(942,1058448728514674830),(943,68727195000861),(944,1126003273486385179),(945,136904701403248),(946,1126033512673779925),(947,8633913996090305536043),(948,15704998011),(949,131957100691567),(950,16644882551),(951,106114617417881),(952,137454725906634),(953,16644489335),(954,1080990369439408224),(955,123158188392481),(956,414381199000559645),(957,8965991420966902775942),(958,10201186327),(959,109962371203209),(960,6862733794200676147222),(961,9224435015571264102539),(962,1040455772025577647),(963,8228090127869903642649),(964,279253415614423054),(965,53330005139470),(966,132505111371936),(967,68725986828347),(968,1044962122311065775),(969,355818457100632081),(970,4722659249834732945440),(971,8892344075504450085024),(972,616567288468599684212614488240),(973,1523835),(974,1116994972370542650),(975,80273610948698),(976,707150362641645626),(977,80273610948732),(978,864771402066083904),(979,837749804301860922),(980,1040432131049119914),(981,100065961238662),(982,105565331054656),(983,819735405792378934),(984,1053965470590533728),(985,12214829175),(986,1040432131183337622),(987,136354475204704),(988,4612231017210325721117),(989,75264265928263093891588143),(990,14315123807345938333762),(991,136351925067834),(992,1013429225385042039),(993,105560700477504),(994,131954281144384),(995,1008911879848329249),(996,824256600088977543),(997,1058448728581857446),(998,133603213631642),(999,1117025761380720704),(1000,1116998272918937664),(1001,1117015865104982112),(1002,133053792837696),(1003,1094504467595583658),(1004,105563586494497),(1005,75264266396644052610711631),(1006,549502382632558618),(1007,136355549880529),(1008,1121524411997741135),(1009,1080966173405634672),(1010,131951596937240),(1011,12482887707),(1012,4501487489178541875259),(1013,3357663239874520932374),(1014,1040432130981970062),(1015,133056342835283),(1016,102265050898493),(1017,4722915985253485469751),(1018,6899829924540386115606),(1019,68725584314397),(1020,105564794118208),(1021,8560307169275436130368),(1022,15503745190),(1023,80273610948686),(1024,123157785616442),(1025,126458870489184),(1026,126458870636646),(1027,1035913683047768091),(1028,1053925883809448025),(1029,1117015865373171770),(1030,1053965470590263392),(1031,4888642616424737656740314982342811),(1032,508960090113040416),(1033,1053965469784858720),(1034,15033663581),(1035,137454725710013),(1036,1126029114626105387),(1037,4759777917963520630826),(1038,562985691710226461),(1039,9187568552323835297968),(1040,10470252679),(1041,517946946456313882),(1042,16644595841),(1043,75566792792319196128297106),(1044,1126003273486385203),(1045,4353927045738278764551),(1046,1094477526070321287),(1047,8855274886489228828704),(1048,6530723898583773839392),(1049,619026846056059985400145829910),(1050,16644055118),(1051,14899699826),(1052,4353895506245625176086),(1053,43435071553553),(1054,1126029114626760843),(1055,8966176092743833870474),(1056,91269129289743),(1057,1058448728581857422),(1058,85767141990433),(1060,12685009038),(1061,73449401725068867697614982),(1062,66528306159694),(1063,16108011631),(1064,1080959577744744497),(1065,1053947873034985520),(1066,34088551710734),(1067,7084252354570109820987),(1068,4353927053985891082278),(1069,8560167510958548844623),(1070,37783433413511580656353362),(1071,15772401851),(1072,619041353350362786845071859776),(1073,1121529363693240532),(1074,33248374904215516744073233),(1075,522480784800964663),(1076,9187577558973267247304),(1077,75566756115031872128164049),(1078,15906381984),(1079,1058442681200550027),(1080,8486326530506415587462),(1081,1094477526070509718),(1082,936852637080494216),(1083,6457081085311338004614),(1084,1094477526070542490),(1085,1004408832326369434),(1086,534850549165912247018506551430),(1087,837755302799065120),(1088,35667111987164161644027926),(1089,619026542606899267359222423584),(1091,85222352937094),(1092,1126033512673812693),(1093,43434870251537),(1094,34087008157721),(1095,8965959893568273334406),(1096,562985691509047322),(1097,563016481593212990),(1098,74962330031149363827982484),(1099,517964540789874714),(1100,2028466290842674116885172300431366),(1101,127007620407462),(1102,4501523526772257841178),(1103,544971293200973856),(1104,66498742345056558871937164),(1105,72846082666519258004062241),(1106,563012083009732682),(1107,1121528813870252208),(1108,32437740716054),(1109,50031738748950),(1110,1121529914053157089),(1111,131951060066320),(1112,247615513981974117185715519494),(1113,1013429226861772953),(1114,1121520014488510593),(1115,16175136976),(1116,36876296263881448235851818),(1118,8523269556600267137170),(1119,355818457570426897),(1120,58337533732884587884437526),(1122,85772108693537),(1123,62871522110311706454532236),(1124,563003285641371677),(1125,63228026224662),(1126,544997684231815238),(1127,72846082666534654858248352),(1128,545000430795939865),(1129,9224489063168194805970),(1130,500184299868763656465291255862),(1131,4722915986902283313214),(1132,5050916748227246654317405447618592),(1133,4722929497701635047483),(1134,30238314774542),(1135,355818457570394129),(1136,1022419930287661190),(1137,355820106837835793),(1138,131957100085360),(1139,5906153527),(1141,58033051536480717282738208),(1142,3691249690),(1143,4612235520809952845850),(1144,1044962122311057582),(1145,1121528814138876080),(1146,1094503917638443208),(1147,1085496715363197073),(1148,64874877435929),(1149,1058449279075877039),(1150,1116978477884440669),(1151,819734301179641882),(1152,9187577559523492823249),(1153,136351925149754),(1154,64874877435926),(1155,7919296562),(1156,4722929497701635285054),(1157,9187573055923462873301),(1158,8855274888140710928435),(1159,16107184240),(1160,481941791085035599),(1161,562999985160208413),(1162,132506923630768),(1163,864786794154999918),(1164,4612235507614068727858),(1165,1121528814205984976),(1166,9150666051479267565703),(1167,136905372786883),(1168,842273746773524627),(1169,702611574883803153),(1170,136905372786896),(1171,9866182799),(1172,517970588104065103),(1173,38690238431659348105748542),(1174,9187564032779745771696),(1175,75264524660127665011499202),(1176,63228026224665),(1177,819740900195745819),(1178,1094498969097773234),(1179,1121530463808970968),(1180,4612235510914348630090),(1181,842264399447572495),(1182,9150404801464227528795),(1183,851276541001465882),(1184,355814610286411801),(1185,1116972981198831736),(1186,1094503917571096746),(1187,1121529363693281496),(1188,126456320352314),(1189,1117015865776078881),(1190,549489738181656605),(1191,9187568552323835470040),(1192,1121528812863561843),(1193,102265050628110),(1194,4501537042520553046107),(1196,79173159346191),(1198,436899747295928352),(1199,576527829895200823),(1200,50031738691601),(1201,1053922586415644778),(1202,132506721837198),(1203,436892598725197841),(1204,563003285842886688),(1205,14942407690241203339330),(1206,9224462011331243327658),(1207,4612167953620597694493),(1208,136901479219226),(1209,837749804301860987),(1210,66497229585940075653529739),(1211,129204361502859),(1212,43433863675929),(1213,105565599522880),(1214,50031738748942),(1215,1035927981665935530),(1216,136347495702621),(1217,517964540789874717),(1218,596758131813980357348623253679),(1219,132506655072457),(1220,1058472368484516015),(1221,8375371313497647243346),(1222,137451504287898),(1223,14832722058),(1224,8929061901823173140615),(1225,8855301948773285888079),(1227,1126006572424061103),(1228,32040297801453765893636102),(1229,132505111232683),(1230,8892344075504718160017),(1231,4759777943805064175695),(1232,9187573055923462799573),(1233,2028448958170856148560897942634506),(1234,864776896872423488),(1236,563008783400951837),(1237,1094478076094898346),(1238,50031940050969),(1239,1013431425616593053),(1240,35738288865305),(1241,4612230989720588869664),(1242,43435071758361),(1243,576523981604741182),(1244,6604483882421530288210),(1245,1040428282691068039),(1246,8120844313),(1247,4169446095851635728398),(1248,999899180485656630),(1249,4612231017210325770269),(1250,106115422748817),(1251,123158188490785),(1252,4722915986902954401854),(1253,2028466290842674116884622544617478),(1254,7158129430352400441490),(1255,68727597850649),(1256,6863008500583537836054),(1257,247615514018881117783767400466),(1258,132502896590990),(1259,123158187851809),(1260,481935743771074586),(1262,409861653098897422),(1263,65288746488181016082055303),(1264,11745411214),(1265,1085463728604979342),(1266,576525631207882811),(1267,34086605496337),(1268,1094478076094898330),(1269,127558852821192),(1270,4612194984015730008111),(1271,6161707950666083065870),(1272,106115422879904),(1273,132504104689824),(1274,75264561576132710451806408),(1275,1117025214578606255),(1276,1053969869240401999),(1277,873796744135131270),(1278,75566829861463123251609746),(1279,75566792792319196463841419),(1280,4612194960923368357905),(1282,1121528813870399688),(1283,8523413684433464967302),(1284,8929282580954498908330),(1285,4868357717035150229519525099126798),(1286,481918149437308975),(1287,4353931549337905709071),(1288,1121528813467599049),(1289,864793392700719136),(1290,9664061455),(1291,6510321742),(1292,508942496047685664),(1293,5906251831),(1294,544750442702745451429784289418),(1295,8486380534663710638159),(1296,4353710854812276670489),(1297,102265051004955),(1298,1080966175620202523),(1299,132506923581627),(1300,12214788186),(1301,1099011915513610422),(1302,69823804929912089393676462),(1303,105557411618831),(1304,9224245838549129494703),(1305,37783396492997985571397687),(1306,88514846998550),(1307,1572927),(1308,72544183117864100659150907),(1309,127008760971398),(1310,1126036262593773746),(1312,19608141404119560614573677599959105542),(1313,1094503917638443174),(1314,14832787602),(1315,1126002722925133966),(1316,8854941592625858396177),(1317,517967839324758071),(1318,864774701003046945),(1319,1058470169796796554),(1320,136355683147854),(1321,1089950282781990928),(1322,1035933474257379361),(1323,508963388043436046),(1324,1035933473317584918),(1325,247615513981987629636415406086),(1326,8560329690579020923014),(1329,14832705692),(1330,4353949571983558172694),(1331,100066296062006),(1332,1040455770549117063),(1333,1013426478418247825),(1334,96768768532615),(1335,131948911910927),(1336,1126032413766205615),(1337,123159598211216),(1338,1126029664987136209),(1339,65289410557456870878118033),(1340,132506655137993),(1341,1121528814205984944),(1342,72846377854976078946623658),(1344,1121528812595069073),(1345,116562394153159),(1346,1040455772226904243),(1347,72846525446946367144100034),(1348,105563586428961),(1349,864793391291703329),(1350,8597218681173656813710),(1351,62870636662092568835793031),(1352,131955691233424),(1353,1053965468308422745),(1354,96768768655499),(1355,5030616993865470451630607920750618),(1356,136354877866095),(1357,8892344075502973329561),(1358,1085491219280551951),(1359,1080963972637270070),(1360,100059182391311),(1361,128657893843040),(1362,132506923163790),(1363,133606435250378),(1364,576527280541982745),(1365,37783433413509929845137437),(1366,481935193277063182),(1367,563014832191529022),(1368,62126769430560),(1369,3691249678),(1370,481939042305957930),(1371,576523981604872254),(1372,75264598474125007992398033),(1373,544998782937538582),(1375,1085481871218172070),(1376,864758206584176687),(1377,1053968769527701568),(1378,14027415690),(1379,1094478076094898315),(1380,15436054599),(1381,43985767284783),(1382,1126033512673271955),(1384,563015378725724192),(1385,4362289177),(1386,1094504467595583665),(1387,134700376170642),(1388,549502382565310490),(1389,1008908577555087382),(1390,10469924942),(1391,8301958157414907936913),(1392,32437740740622),(1393,129204428857510),(1394,1126029114626941098),(1395,9187564043226314096814),(1396,409871000759697425),(1397,133603213631629),(1398,1035927975088218151),(1399,549472143847800858),(1400,10469466139),(1401,131956831387759),(1402,126456051843095),(1403,481935743771074619),(1404,63225878470678),(1405,8633913996085943459883),(1406,63225878470694),(1407,1126026365847330894),(1408,102264782405655),(1409,12215058455),(1410,340321583244311507283247445483862486278158),(1411,123155504037921),(1412,56220806644783688360132630),(1413,16644055130),(1414,6862625694617493258272),(1415,126454307151900),(1416,73449401725068868234485894),(1417,56630151036975),(1418,450598),(1419,4722875425365827223599),(1420,1094503914685292727),(1421,1094478076094832794),(1422,1117025214511497391),(1423,128657893744736),(1424,35737282199569),(1425,576527830432464955),(1426,70730646445175705273229326),(1427,15704383535),(1428,1035911484024561697),(1429,1035907084501254158),(1430,1013416031648342161),(1431,137455598461123),(1432,1099011913835569335),(1433,56630218186766),(1434,3691200526),(1435,1067467471634702478),(1436,74961886827348152835326031),(1437,279249017567920145),(1438,4722915986902551609391),(1439,9224214310602153451659),(1440,126456722677824),(1442,127008760971407),(1443,68723839295520),(1444,1121528813869990059),(1445,1085497267669303441),(1446,66498779342142890883367052),(1447,133606770761839),(1448,68010268680575800996765841),(1449,8302034738949739716753),(1450,563012080190840849),(1451,36876296268389996135407695),(1452,1126033512673460370),(1453,129207784399023),(1454,96218407903247),(1455,9150404786069051392062),(1456,68010268698595699346112665),(1458,508942496181911584),(1459,495422350444281870),(1460,68010194893609404044935313),(1461,75264524615086170843922592),(1462,66498926925102680015872140),(1463,8302034753245873905809),(1464,32439284244505),(1465,75264598474127207283736750),(1466,30238717460502),(1467,15436046438),(1468,563013179299782685),(1469,14942159963120948363279),(1470,851243555451494426),(1471,137454725710001),(1472,8892267480221964443790),(1473,121502142382139),(1474,1085494517279621265),(1475,563016478237351968),(1476,16242073755),(1477,792726998207676431),(1479,936842740469186696),(1480,616566985646785912103169687709),(1481,1126029111338328203),(1482,1917051),(1483,1982587),(1484,16644980855),(1485,14228807835),(1486,9150161588389832933438),(1487,122608097312922),(1488,130307094700186),(1489,576523981403177007),(1490,594269252609481757427342032910),(1491,1040455771018879110),(1492,7919394838),(1493,107215269888033),(1494,129204361502862),(1495,14563295287),(1496,119304729878583),(1497,62871559003796005113151628),(1498,85767141990461),(1499,450610),(1500,1466423),(1501,136905372786877),(1502,100066028126240),(1503,43434400669728),(1504,15435948079),(1505,129206375235771),(1507,864786790261981206),(1508,123152752181295),(1509,576525630872076350),(1510,9597018144),(1511,8707705472689995227281),(1512,16108044399),(1513,594279229051858122553564528656),(1514,137455330025667),(1515,837748700830187535),(1516,15436529783),(1517,128655075237994),(1518,102816082436238),(1519,4722803382617142419488),(1521,4722897960958096293913),(1522,3947959048583220944910),(1524,16107036719),(1525,1126032413766205644),(1526,56219662807054924290195473),(1527,460559638296591628321845149722),(1528,79171347521552),(1529,1080969474154553376),(1530,1080949679992610877),(1531,131951865233435),(1532,6715317447807017017376),(1533,837737706519003150),(1534,1008908583326973984),(1535,1121528814003601498),(1536,68173680607246),(1537,1007675),(1538,74054676404190571306074248),(1539,864726316786909198),(1540,864726316787032096),(1541,864793387331870752),(1542,12214550551),(1543,5313238818859222810640),(1544,15571148995),(1545,70373106647072),(1546,9150287688078612422688),(1547,122608097140875),(1548,1089941486487584830),(1549,63225878470681),(1550,475416127915480493800712290337),(1551,72846082657518658302189713),(1552,8228090117976245878932),(1553,12483518599),(1554,100060792881178),(1555,102266795638811),(1556,122608499826841),(1557,66498779112442267255906444),(1558,38690238350585756773736480),(1559,1007694),(1560,136355683164238),(1561,127006680727726),(1562,1022380343439089719),(1563,49482385825851),(1564,8633895967397272838209),(1565,43433863675926),(1566,58034195288668028480643100),(1567,3357663241523989700637),(1568,8634098644228005576842),(1569,16107135088),(1570,16242229367),(1571,1126033510593151158),(1572,132506721951920),(1573,128649974784093),(1574,102265050628118),(1575,1062978719844131005),(1576,53332421304349),(1577,1121528813870252141),(1578,864754356279836694),(1580,1117021362663121002),(1581,864791193677381665),(1582,4722915986902551584815),(1583,126456051982451),(1584,837755299107913761),(1585,15704481907),(1586,85771571437601),(1587,136355146326136),(1588,12214452247),(1589,9261310487121888723118),(1590,136351656673399),(1591,102258474082319),(1592,105562780680225),(1593,78619242397718),(1594,16241868923),(1595,1116994974384054330),(1596,1089999764898365466),(1597,137451504091187),(1598,14027415695),(1599,102266796204086),(1600,85772108308513),(1601,837755295752257558),(1602,8855491097758612250703),(1603,136351925075995),(1605,74961702850853658038632600),(1606,15705071739),(1607,1080969473349779503),(1608,936828445408493674),(1610,50031738748953),(1611,83572548124705),(1612,1053947873035296801),(1613,15436013658),(1614,15436054647),(1615,16643973210),(1616,136349911801884),(1617,136355548946544),(1618,837755300987248698),(1619,72542633429225173632286752),(1620,102259816136726),(1621,102257735761942),(1622,12483264539),(1623,8855301932278463717423),(1624,869298093652418713),(1626,136355684073591),(1627,9150675063618673688638),(1630,9150449805020075917344),(1631,1080949679992610849),(1632,4501487472134567878682),(1633,12483256398),(1635,72846082666534653650010265),(1636,1117021360918298703),(1637,132506721984672),(1638,132504104468637),(1639,136349106495504),(1640,544969643463589913),(1641,545000433883291736),(1642,1053965470992777249),(1643,563016481794588776),(1644,4353679326865904680982),(1645,8966158051953823932563),(1646,123158187950113),(1647,355818457167740945),(1648,85770228736025),(1650,123158188458017),(1651,132502896591014),(1653,105563586265121),(1654,107215268880409),(1655,4722929497701635285051),(1656,70729244411561309987405850),(1657,15704383578),(1658,8892371089403418108049),(1659,126456723005504),(1660,15435948122),(1662,1117019164310954048),(1663,5071082778171899526625495702028320),(1664,5313220789615225954336),(1665,409871001162571793),(1666,16644964481),(1667,105562780581921),(1668,783676368243613728),(1669,136349106577424),(1670,1085494517279613073),(1671,10201284631),(1672,50583642456123),(1673,8966176093294126833865),(1674,581890458266250522592830537760),(1675,8633954479007049834522),(1676,1053912689468620862),(1677,85772108152865),(1678,409860005374902286),(1679,1089998115162079377),(1680,8486322008206566809616),(1681,1080969473349779489),(1682,842259452384034894),(1683,106114617442446),(1684,1008911882129981473),(1686,355820108851134481),(1687,355818458577109018),(1688,1117015860943790113),(1689,1008906376451637281),(1690,128653062004760),(1691,63228093358139),(1692,549489187821797435),(1693,864744461010952256),(1694,72846082666532452075839521),(1695,136355683680375),(1696,136355146301551),(1697,15704490095),(1700,914297800740266010),(1701,69518547866651237655371808),(1702,132506252222621),(1703,16644497560),(1704,1116976278525599832),(1705,1116976278525190177),(1706,10201784459),(1707,4722915986902954262575),(1708,495452589161791502),(1710,68010047283621420279791773),(1711,837753101896630304),(1712,10201554968),(1713,9261278941581518512273),(1715,1126029113016270989),(1718,43433863626774),(1720,1053968769527791734),(1721,1982583),(1722,131951060025418),(1723,1085470326815842439),(1724,69518547821607545739591696),(1725,133049497796670),(1726,43433863675930)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576592 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19d239fc6830875 0xa64310867712de 0x7c43dd881b0d0e 0x134c0c780370e7e) (w 0x1eee21d82850322 0x312423a899f0d1d 0x1eec48181f10d32 0xab2249c4930322)) (q (w 0xa4c24947bb9606 0x164438c44938876 0xa4c21d45918e36 0x1a5c133867c9037) (w 0x7c4275845715ce 0x63c21d80370aee 0x644249881b050a 0xc2c577426783b6))) (q (q (w 0x99c14c89030aee 0xa140c7843b1036 0xafc0be84a084cf 0x99e13381910876) (w 0x63c13381f90df1 0x13ac22b8ae71a42 0x76c01b819103e2 0x78c21d82670432)) (q (w 0x99c0fc857d0af6 0x143c07e4191831e 0x15f42bd88648927 0x864685818f03f2) (w 0x20d40c8843b04ce 0x5ec12e418f8322 0x64621d8037057e 0x99e39185930e39)))) (q (q (q (w 0x124a250c5930de1 0x13ce1bb844709e6 0xdc3a580df0c8d 0x22ba323c1ab0876) (w 0x3044362407380e6 0x87e0c7821e8df3 0x1ca451282a50d35 0x186c5b886a0854b)) (q (w 0xa4c0b582a50b26 0x10ec12b82bf0532 0x63c13381ab1a0a 0x84c21d421f843e) (w 0xab40a787e484cf 0x95c1338b03115e 0x87c682843b006e 0x164c350418f831e))) (q (q (w 0x1144572421f8d36 0x15f42bc8a2084cf 0xb3c3b8818e854b 0x64c15242ad8596) (w 0x1a3407e86c50442 0xab42b38563140e 0x2c16486730c0e 0x76c21d8037059e)) (q (w 0x201c1f942a5831e 0x12045b589af07f2 0x22042bb86ed0fde 0x15f42bc80df0442) (w 0x63c2b180fd0b1a 0x2e444c18620855b 0xab433b8b6b07f2 0x63c2b180fd0b1a))))) (q (q (q (q (w 0x2992156c43b006e 0x1a44347869701be 0xa942bc82ad0cda 0x63c2b180fd0ace) (w 0x2daa156c43b006e 0x163423d892f129e 0xa94156818f0ac6 0x15f42bc8242855b)) (q (w 0x3f4240c1ab0442 0x128625086f68b27 0xab410f86470b25 0xab60c785670ac6) (w 0x243a240c6470901 0x2b543868b3306be 0x22bc15f807703a2 0x63c21d83e50532))) (q (q (w 0x56c03b813e8b27 0x5ac39a857d115e 0x1f5c41c870c82b7 0x84c15f81c703aa) (w 0x15e408a859302b6 0x191c0d5843b0afa 0x128424080fd0e6a 0x1144242415b831e)) (q (w 0x206c1ac88328903 0x6ac323815b043e 0xab421d857d0af2 0x115425b832682b7) (w 0x163c215842d129e 0x1e62242c1f109d6 0x10ec0c78215096e 0x2daa250c1f109d6)))) (q (q (q (w 0x56c2508485890a 0x56e152818f055a 0x2e4430187790bf5 0x12145b5856707f2) (w 0x12840f8860b06f6 0x1f940ad82a5031e 0x1eec2ed415b82b6 0x10ec0be8145006e)) (q (w 0x1cc3c441f182b6 0x10ec0be81450afa 0x6ac0f8815b05a6 0x2faa039c15b05a6) (w 0x56e2c6818f08a2 0x7c62be85790489 0x1cfa152c1c7057d 0xdc41e8407380e6))) (q (q (w 0x5ec66342198432 0x5ec218878c855b 0x121621d8d0500e6 0x3f452589f31205) (w 0xd9453a815b088e 0xab42c68485088a 0x10ec0bd8b0b0352 0x63c4128d0500e6)) (q (w 0x10ec0bd89f282b7 0x3f45be8190890b 0x16ac4d7804b0616 0x6a4412815b042a) (w 0x10ec2428903031e 0x63c25b80731a0a 0x64c0f8404b9a0a 0x12c0d4859101d2)))))) (q (q (q (q (q (w 0x12e21d807304ae 0x1ce37b85950dd1 0x56e21d82151229 0x118a0f8c18f0a8a) (w 0x3f2185c57b0af2 0x289c515880115fa 0x11d440281930616 0x85425b815b14f6)) (q (w 0x10ec01b82bb03e2 0x167a0adc04b031e 0x12c01c815b0096 0x56e4e886768097) (w 0x7ca0c7c07514ad 0x7540c841f1924e 0x74682820f0072 0x64621d857d0096))) (q (q (w 0xe4c49a858d087d 0x9a4119822101fa 0xd942ec88b3124e 0x1e345a5811514fa) (w 0x71c66589f71a4e 0x240c14281911616 0x1cfc0bd89f1057e 0x209401c80370aee)) (q (w 0x341421d820f0352 0xe62be804b003a 0x64615f8bbb12fd 0x51412b87890de5) (w 0x83c0f9806f0072 0x10ec2be804b003a 0xe401b81910576 0x12c00e843b041e)))) (q (q (q (w 0xb4c0c841a98afa 0x7401b820f0352 0xe421d857d0096 0x5ac5b8821e8323) (w 0x95c3f2861f0526 0x15f4025801d057e 0x6440d580390876 0x514074875482d7)) (q (w 0x15f4025801d02d6 0x22d20b5c1910356 0x81c0b54191806e 0x10ec2be804b003a) (w 0xd620d4c1c702d7 0x167c0d4816b0322 0x5aa0c8c43b0072 0x7421d820f054a))) (q (q (w 0x28d20d4c57d0096 0x15f412b86f301b6 0x6a416982bb0876 0x1ca0d5c0390322) (w 0x6bc40081ab022a 0x5ac2be804b003a 0xe40c881a905a6 0x162a025cb5f0073)) (q (w 0x21e45cc40738072 0x34fc4a28cc882d7 0x46402a86e50fda 0x250a0c8c76d00ba) (w 0x1fb45cc8cdb105a 0x6463b981910eda 0x5ae0c8816b0ee5 0x17dc35a82050e4d))))) (q (q (q (q (w 0x7bc04182070416 0x1594140828503ee 0x64600388790346 0x7bc015884318cd) (w 0xa140b580731062 0x159414086850556 0x9da0d4c03910f2 0xa0435a81a9052e)) (q (w 0x159414082930aca 0x159414181910ef6 0x162a0c8ca990da6 0x5ac60c41a982d6) (w 0xe40c88a99071a 0x64601c837282d7 0x6a20d5cb9506e5 0xe437a838d0aa6))) (q (q (w 0x2b1423484e88353 0x1c9c40b8783019e 0x7bc0d484c31a82 0x1b9414081cd03aa) (w 0x6a64e48726819f 0x6f40b580cf0e5d 0x8c407e40cf8ace 0x7de01c857482d7)) (q (w 0x1f64295825504ed 0x155432c42058f5a 0x307a10fc0390d6e 0x139439e8a871112) (w 0x1144686821113d6 0x59c67b87f90ac6 0x87c3e186b106e2 0x1a8c4e387d91512)))) (q (q (q (w 0x229c3dc86b4843f 0x1adc67b87f90422 0xe446d423186e2 0x28dc3538231040a) (w 0x18944e38a890d6e 0x1f0c102858a8463 0x28dc07e82310d62 0x8c601c86b70aaa)) (q (w 0x8161188205043d 0x328429c82550c41 0x9da10fc7d90296 0x9543d642318a56) (w 0x87e3ec821f0462 0x1f0c118cc1d19d5 0xe410f8a370d62 0xe4261890884d3))) (q (q (w 0x18a42618230854b 0x28dc134814b197e 0x50a118c039043e 0x2f442c542698bea) (w 0xb4e42286a48577 0x9342a9821f0cb1 0xc2e01c814b0c72 0x10ee01c85530cb1)) (q (w 0x118e2c684510b31 0x118c60f888905bd 0x18c43178d0d08a2 0x134426484cd003a) (w 0x28dc2c682d30616 0x271c1188bab0296 0x72185ca890fb2 0xccc2728211187a))))))) (q (q (q (q (q (q (w 0xc2c5b78d3d1166 0x2eac0a58639049a 0xdc410f87d9146e 0xc2e54489c70462) (w 0x139410887f90875 0x2dbc22188b30666 0x5141268371043e 0x2a243518ceb0462)) (q (w 0x8c618589c70fb2 0x59c67b840f0ff1 0x154c118858b0667 0x8143448ceb049a) (w 0xe451b821f0616 0x87e01c8908840b 0x1344199847909c1 0x1a9c352821f19ee))) (q (q (w 0x10241d78cf10d6e 0x1a9435386b7021a 0x8c61028625146e 0xc2e01c8a371a31) (w 0x1bc0cc89e30be1 0x4344ee8c39117e 0x123221dc4c90c62 0x102408684638072)) (q (w 0x10ec5da86290dbe 0x350c5e88cf3003a 0x28dc185865b164e 0xc2e5ca8231040a) (w 0x1b9c36c83af0c51 0x12160cc85828877 0x12360378081003a 0x1ecc29a871b13ba)))) (q (q (q (w 0x1bda1d7ca37075e 0x8c451b83af103a 0xebe102830b0876 0x604310848d12f9) (w 0x2c3c31586390a72 0x28dc185843b075e 0x28dc159430b840a 0xebe01c8231040a)) (q (w 0xeba21dc22d173d 0x18ba147c231051e 0xe451b862911ae 0xa3e147862b0aa6) (w 0xebe1028bbd17b2 0x17d2147c28f0dcd 0x12861d781090876 0x28dc0de893f1355))) (q (q (w 0xebc250830b040a 0x1384697801c89c3 0x12841478205146e 0x8c41028a3702be) (w 0x221c0d0415f8072 0x10ec41084e104aa 0xebc0af876d08a6 0x774347415f840a)) (q (w 0x34bc0d0c6e70db2 0xa3c1c7801c851f 0x81451b82250bea 0x57c228858d0462) (w 0x6cc19a43af8616 0xa3c00e8451066b 0x2fe41ea443b8bea 0x10ec513840f003a))))) (q (q (q (q (w 0xc2c0af83af08a2 0x57e1188205146e 0x5143e3861f02e1 0x8c61fe860482e3) (w 0x107464083e5160d 0x10ee01c81aa875f 0x147c53582cf0ee1 0xdc42c6849710d2)) (q (w 0x174615449786da 0xb2c18c805314d6 0x18d433644a186ce 0x2f6c3d987670d02) (w 0x2f4400e843b0a72 0x111c2de8ab91092 0x305c06680c3009e 0x147c12a82570616))) (q (q (w 0x3421a842d071a 0xe45e881aa89c3 0x26a42ee41ab9ae6 0x1f6c03a85f10bd6) (w 0x1bc54e801d12ca 0x134c1a78add07ce 0x4d2274c38d0cb6 0x15960f988490392)) (q (w 0x41c014825501e5 0x1a92020c9270082 0x3ce68385e90e82 0x159400e8a1507ce) (w 0x196c27480cd0082 0xe3407e8457140a 0x2a4416d842d069e 0xe421a82570862)))) (q (q (q (w 0x9545ec8d708aeb 0x2a445ca85751216 0xe4079457584ae 0x2ccc6a586ac81e7) (w 0x55435645778072 0x15dc59985798bde 0x7453d8a1501e6 0x95c2ba84f7096e)) (q (w 0x2a441a7838d0b1a 0x115453a8d708aeb 0x29722bbcb970b1a 0xc64003857b85d6) (w 0x15dc502845716fe 0x35cc26f84dd0b1a 0x147c1d0804113aa 0x71412a82570a96))) (q (q (w 0xb74548857509be 0x106218843505b6 0x29d437c891112c5 0x3c00886bb0d7e) (w 0x143426f84dd0016 0x13761a7858d0bb2 0x24ec0c682410e49 0x27f45ec821d07ce)) (q (w 0xe342c6849b0a1e 0x2ba43364241869e 0x14e451485e118b6 0x90427f827d0322) (w 0xf542c68b9517a2 0x9041298b7e8483 0x7343ad8131070a 0x152c0af81c5039e)))))) (q (q (q (q (q (w 0x163412a886304ae 0x13742188435085a 0x23545ab42418082 0x19dc33f86810d0e) (w 0x111c119895f172a 0xe342c683390a16 0xe145e88b9507aa 0x35cc0c842538072)) (q (w 0x14365e88b9504a6 0x2405c80b310f9 0x12a421a84310a1a 0xdd419783250b1a) (w 0x57c21c40b38602 0x2cc09882811512 0x86c25481cd172a 0x163412b8545038a))) (q (q (w 0xc941978435085a 0x90418083750662 0x2ce12a804109ba 0x1afc3ab8a1f0d91) (w 0x176423d84db0d76 0x2c1205cc34f0b1a 0x162a10dca150e62 0x115a120c0390fc2)) (q (w 0x904534819b15c6 0x35cc5cb80b3071a 0x10c443180b907aa 0xc5415d42418082) (w 0x2e5c1c6858d0362 0xaea18ac0391ae6 0xc5404381f30366 0xe46b98b97071a)))) (q (q (q (w 0x743f0821a862b 0xcbc1928241062a 0x218c05c83d506ea 0xd3c1c6858d05fe) (w 0x2cc12b80410862 0x86a120c03904aa 0x86e01c838d0b1a 0x74129892703e9)) (q (w 0x11442348bd10436 0xdd419c832f064a 0xe342c683010a8a 0x19b210dc8ad069e) (w 0x2c5433b8c5b12fa 0x57c0378087182e 0xc563ad88bc84a7 0x63412981f31092))) (q (q (w 0xb6419882eb08e2 0x30440af8435085a 0x21240e483148873 0x226c0c6825303e6) (w 0x10d4216843905be 0xbaa129cc1102be 0x94c0cf84711136 0x7450a834a84a7)) (q (w 0x11c4170802d03ea 0x2e9218ac3d5071a 0x6340cd801d142a 0x11445e88253062a) (w 0x904456821b0936 0x95c020834f071a 0x27f20cdc2550166 0x25fc00481af070a))))) (q (q (q (q (w 0xf9c50a801d08ca 0xf541c6858d0b7a 0x554558421b909e 0x285415e8b2b04a2) (w 0xf5410d8989003a 0x5543fa421b871a 0x1a8c62381a301d2 0x2c35d85e70ce6)) (q (w 0xe342c6821b0bb2 0x2e44fa41a3869e 0x66c0d182ff10c6 0x104059825704aa) (w 0x1dc41f340418862 0xd3c2c6806f18fa 0x1041b885d48167 0xe41c68b97188a))) (q (q (w 0xec5d6857a8337 0x4b20d1c36d0126 0x50c126810900d2 0x13d461d808106f6) (w 0x86e6b98b9701fa 0x2dd2120c0391af5 0x17d43588681197e 0x4b414182410986)) (q (w 0x2eb43d589fb0122 0x8240d98a6d10de 0x41c069821b003a 0x126c22384570346) (w 0xe342c685110a8a 0xdc41ea8435085a 0x95c218819b0082 0x355c657409184aa)))) (q (q (q (w 0xe45cb838d003a 0x68c5d682ba8347 0x2f4083811d0126 0x2441d183870182) (w 0x10d4216838d05ae 0x2e5c020837107aa 0xe46b982570862 0x1dc449589628123)) (q (w 0x4416586bf0dae 0x1634167800b001e 0x6aa049c039071a 0x6ae02080bd86e2) (w 0x2b1451681d110dd 0xdb42c6877114ea 0x347c0d141d186ce 0x152c0d581d108d2))) (q (q (w 0xb7c04880cd0742 0x95412b8d730126 0xdc41ea836706da 0x10c40cd80fd0082) (w 0x19cc29c82a48123 0x29ac5e986bf0dae 0xd9c047842d071a 0x4820cdc37107aa)) (q (w 0xe0414b852909c2 0x3341d1812d026a 0x1a424b819b0a3e 0x95412b815f0942) (w 0x10b407a80410122 0x2302020c431086a 0xf944e280c308d2 0x10421a8b0304b2)))))))) (q (q (q (q (q (q (q (w 0xdb4434854b07aa 0x2c5a048c43106e2 0x2184353419b8072 0xe342c683490336) (w 0x20ba0cdcbd107aa 0x66c358861502a2 0xdc1ea838d091a 0x7340e387a9003a)) (q (w 0x1041a7838d050a 0x12341d881428337 0xf541c68d571596 0x2f920d5c039172a) (w 0x6ac38e869b091a 0x18c43b81f9003a 0x42429481211846 0xe340cd875b0262))) (q (q (w 0x10421a842d069e 0x21a41b384bd07aa 0x1a4218837106da 0x4d20cdc03702be) (w 0x66c14b8b31072a 0x24401b815f00d2 0x24621a842d0a3e 0x2f54364854510b5)) (q (w 0x16340488a6b0d7e 0x2461b883d5069e 0x147c43482670085 0x14c16f800700be) (w 0x125c1658ac518fa 0xdc41b683670122 0x10421884350b1a 0x27cc4628b088087)))) (q (q (q (w 0xe3458182591a9a 0x4c40dc81208123 0x12ba0cdc75b03b2 0x2c640cd81c900ca) (w 0x24401b830702be 0x137c27b84b7003a 0x10d4216838d1522 0x16342a580430082)) (q (w 0x176424040918862 0x152c18080910672 0x246218858d17aa 0x205c0cd82bf02bd) (w 0xc941988bc316fe 0x10d4216858d065e 0x7450a83488337 0x2dfc10383090357))) (q (q (w 0xe342c6815f057e 0x4c20dcc435069e 0x2dfc0e78ac500ba 0x74621a842d0b1a) (w 0x2b1402e80650261 0x22840e48d6680bb 0x10b42c681b900ba 0x1e0c0d5405d886a)) (q (w 0x205c0ea8309158a 0xe342c6805d039a 0x17642783d5069e 0x19614b829302bd) (w 0x6dc0328b190e1d 0x137448a41ab8b1a 0xdd4689805c8373 0x147c020819b0372))))) (q (q (q (q (w 0x17602180910a8a 0x16f455c8a911141 0x57c12c822515d6 0x10421a842d0b1a) (w 0x246032805d0086 0x744368a151609 0xafc5e881f9040e 0x194048803713e6)) (q (w 0x10d41a7838d0b1a 0xe402e83170086 0xafc0e788a08123 0x125433b419b8532) (w 0x71c0f7818d162a 0x320c00e8207057e 0x17641ea819b118a 0x2c0c21a842d071a))) (q (q (w 0x163401b8c470082 0x242c2de80c28373 0xdc0dc8a910a3e 0x30e048805d0086) (w 0x2fbc6388b251a0d 0x4740278109050a 0x8bc12483951082 0x196c1c98507043a)) (q (w 0x2a4428f890b0b7a 0x10b41a7838d0b1a 0x1745ca8043086a 0x30c12c815f0122) (w 0x27e435d404f8082 0x4761a785d90172 0x184c2f889610d31 0x37441d41b99222)))) (q (q (q (w 0x184c2f886af03b3 0x17bc24689be8437 0x9261ea838d0be6 0x222c3018d030c09) (w 0x9261ea838d0492 0x325c2f58bed0de1 0x922128c6a70dee 0xf5410d82510372)) (q (w 0x30c12c804f023a 0x1740218041069e 0x28542d940438122 0x2f4410d801d04a2) (w 0xe342c68a75071e 0x68a027c3d5069e 0x12e440b81b31142 0xc94198804f08ae))) (q (q (w 0x9641ea8375065e 0x218c29180b910d2 0x10c421a842d0b1a 0x10c6b982ff0082) (w 0x4c40658120809f 0x21242b281b10392 0xf9c54e801d151a 0x10b41a7838d0166)) (q (w 0x17632d84df086a 0x174048c7e712e1 0x137c22a879909d2 0x10c42a589371202) (w 0x13c548804301fa 0x7202ec04104b2 0x2cc1f38965153a 0xd3c1c6865b0122)))))) (q (q (q (q (q (w 0x29d2048c04308aa 0x163422a8091096e 0x288c59d40918086 0x231412084d10bd2) (w 0x12dc00e84e303a2 0x126c5dd845709ee 0x96402e85450122 0x10c020838d0b1a)) (q (w 0x17a2027c04f1522 0x1763fc84d11642 0xf2424d880f08ad 0xbac5cf892110e2) (w 0x1634004822b0a3a 0x35c2048c36505fe 0x207c6228455144e 0xa5c45040b3972e))) (q (q (w 0x23945b287d48173 0x2f0c05c88c5122e 0xdd439883250662 0x10421a842d1522) (w 0xe3400e82ff172e 0x15c1d08a1c8173 0x137c140827d0a96 0x13740e281cf039a)) (q (w 0x163405c80910166 0xbfc2188435085a 0x7bc59f80868123 0x16346bb820b13aa) (w 0x6642ad40b3835e 0xdd44fa83251786 0x10c40d780b31522 0x1df402e40b385fe)))) (q (q (q (w 0x2cc00e809109a2 0x1041c6804f04b2 0xd644b6404f8086 0x17601b858d0526) (w 0x320a048c1c706b1 0x74548819b118a 0x10b41c68207042a 0x2ce01b8b03086a)) (q (w 0x19d43478b710c51 0x31cc69340b98c12 0x231405c8c3b003a 0x17405982bf0532) (w 0x1045818435071a 0x13e021804f006e 0x18e5628c7d00c5 0xf5404d877f1181))) (q (q (w 0x9a204dc0371606 0xafc0e9809b00de 0x2c0c02e821307ca 0x10421a838d006e) (w 0x13c1b8804305fe 0x10c05e804e80bb 0x743348bf28137 0xe3410481cd03a2)) (q (w 0x245a059c3710082 0x742688b971ae6 0x1741b883d5071a 0x1154138804f0086) (w 0x26c05980630ee2 0x10421a858d04b2 0x10602e804f0086 0x1c74394892b0de1))))) (q (q (q (q (w 0x2722021c039071a 0x734450404f8072 0x1a41ba405d839e 0xe344e4406380da) (w 0xa92059c79b0137 0xe3435b86b50a56 0x5442ed40b98082 0x2e435340bd82aa)) (q (w 0x1bc45aa86908173 0x30e35386f70bd6 0x32b42288aaf0d31 0x1d445f897d0cca) (w 0x28043df40cb8986 0x264c0aa80cb023e 0xf5402080c3071a 0xf5405c86b08197))) (q (q (w 0x17e466782a48173 0x30c05c80cb0be6 0x14942ec833907aa 0x1041c6858d165e) (w 0x264c01c80b28173 0x2ce0208b9907aa 0x179c3468d030d45 0x2cc2ec86bb0d7e)) (q (w 0x45459a40b38172 0x179c346867300ea 0xdc2ec86bb0d7e 0x2d3c2c540b98166) (w 0x1e6c1c6858d0672 0x149405c80370ee6 0x30e01c80410166 0xdc3b9879b06e5)))) (q (q (q (w 0x32e01c80b30082 0x1bc434d8c350d01 0x32c5e884c314ea 0x21b41ea80370b1a) (w 0x3f421a80b30172 0x88444840b38186 0x1046a6825a8173 0x337a061c0b31522)) (q (w 0x18842ee80cb81d2 0x18da08ec1150f72 0x30c08e868516f2 0x30e020838d01fa) (w 0x196c53e823316b1 0x13dc66581c7124e 0x57c10782bf1092 0x2cc54884350b1a))) (q (q (w 0x59c68185f0823b 0x16346a684f70337 0xe34268801d0992 0x6c66818cf68347) (w 0x6ce228886b11e9 0x7406181a30239 0x2cc548838d09a2 0x476683813c8187)) (q (w 0x248c0598d4d1521 0x19d4074811d0bd2 0x30e1c681150186 0x134408ec4f70039) (w 0x30c36c8cf30347 0x2cc548838d0b1a 0x17e465680ca8187 0xe3406186870dce))))))) (q (q (q (q (q (q (w 0x7427b86988187 0x163434784d10992 0x32e0598a91071a 0x163405984f71521) (w 0x6e61c684d1003a 0xe3a0d8c1b10bdd 0x30c0dc865b08ae 0xe34268801d0196)) (q (w 0x132401b819a8373 0x66c0d981b08337 0x2a4416d858d0372 0x32c06180370166) (w 0x13dc679419b899a 0x1634268801d0336 0x66e0598a91071a 0x66c6838b470d49))) (q (q (w 0x30e06580c3006e 0x30c37381a31a85 0x2cc548838d0b1a 0x32b469686b68187) (w 0x162a065c6e70bf2 0x22fc08a819b993e 0x39c4e541a38072 0x50c1be834b0692)) (q (w 0x190435586b50a56 0x68c6388155022a 0x93a0d1c03700ea 0x87a012c107004a) (w 0xd3c0d185eb199e 0x32c05983890f36 0xe3402080c3006e 0x104061879b173a)))) (q (q (q (w 0x5020d1c039071a 0x5541a58349003e 0x18fc2f1868900ea 0x68c34786910d2a) (w 0xe241a7838d006e 0x30c5af80c30166 0xe4020838d0f36 0xe41c68c0e803f)) (q (w 0x17c2059c0410ee6 0x13242f9801d09ee 0x17a405984c309a2 0x13da059c38d0b1a) (w 0x195c27a40c38b1a 0x2d6c207844701fa 0x1dcc00f80c30e2a 0x2aca0d1c5810082))) (q (q (w 0x19fc4f986af02aa 0x10d40d181b197a2 0x130c0598075003e 0x134400e84c9099a) (w 0x30c42741a3871a 0xdec07e81b1081e 0x1d400f84350346 0x134400e84c90166)) (q (w 0x13dc39041a3871a 0x132400e81a30e4e 0xe342c684c309a2 0x60c66c41a38082) (w 0x6dc5044187830e 0x6c600f858d102e 0x1c6432283bf1131 0xed40d88aa70e0e))))) (q (q (q (q (w 0xc240a183ef0222 0xd2c17382e31666 0x1dcc05980750346 0xd241c6834f0082) (w 0xd3c05980750346 0x6ce55380fc8363 0xb8c1d6830904ea 0x1a1c2a9834b0692)) (q (w 0x2bd431e867b0ce2 0x6c407180e901ce 0x2cc03a81a31666 0x34641a780410ee6) (w 0x1043b9838d0346 0xa5431541a38072 0x23740a48c710212 0x6c61c6858d0282))) (q (q (w 0x130c268811d0de1 0x6c208ec38d0b1a 0x1d40d18677181a 0x68e21a801f0166) (w 0xddc3048c050a15 0xee40138031079a 0x11c417082eb11ce 0x2edc58a821d031a)) (q (w 0x1b9421a84310b1a 0xf542ec836b0082 0x1043b980e90d76 0x9e0d184570cea) (w 0x3ca0d8c661003d 0x11a40d8801d13e6 0x10d41c6802709be 0x9e0d183d5003e)))) (q (q (q (w 0x28c43528b210039 0xe342c6806513e6 0x3a41ea86bb086a 0x1d6437240f38cea) (w 0x29440d8c0390cea 0x126c23a84df01e6 0xf54059801f004e 0x2f2a013c1a30082)) (q (w 0x196c01c838d0ee6 0x9e0d18041004e 0x27cc6838cff0d49 0x10d41c6858d037a) (w 0x68c35d83d5003e 0x19d2013c039004e 0x9c00e8a9d10aa 0x9e0d183d5071a))) (q (q (w 0xf5401389f31a0d 0x9e00f84350346 0x2aec07e822d0f0d 0x3f2059c03901ba) (w 0x1b9c0af86290ebe 0xe1c44a40f38db2 0x4bc09a811715d6 0x182407980cd052e)) (q (w 0x1b9435285d90166 0x10b435d86d907aa 0x7c02084350862 0x277a079c027006e) (w 0x45c03180130606 0x18e14b812f026a 0x69c0c684d103c5 0x9f4127801d10a2)))))) (q (q (q (q (q (w 0x26e4076858d0f92 0xe3403180c90026 0x9c21a8431085a 0x7c60b829701e6) (w 0x1cec5c4812e80c7 0x144c0d4412f819a 0xa5c09785d900c6 0x10d4218842d071a)) (q (w 0x2e5c07e80f3003e 0xe402085211732 0x1fdc2cb863280c7 0x18c44c58a26825f) (w 0x23f44a641a38fee 0x4bc0d185130c6e 0x2e5c00f809300c6 0x24ac1bd80411732))) (q (q (w 0xe4079838d01fa 0x24e1c688be80c7 0xd8c364412f81e6 0x26e01c809a8347) (w 0x43431c80cd1841 0x1ca42ec812f0212 0x1b5c2fc81550136 0x10d45cb8b9900c6)) (q (w 0x18e079801f0082 0x1704470897510f1 0x33401280ed01d6 0x10c4216836b0bb2) (w 0x57c0208b2f086a 0x7c112822d006e 0x2cc2012c0270b1a 0x1f3408b8525070a)))) (q (q (q (w 0x1040af80251522 0x7e0138037003e 0x18c039811d19e5 0x2e645cb80f3071a) (w 0xdd2012c041003e 0x1fec197830109b6 0x13d4223834b14ea 0xdec079834f0b1a)) (q (w 0x10435a85130d4e 0x18e01380370d6e 0x134408ec56f19ed 0x1d449586af00c6) (w 0x942f286a70d6e 0x7c07e8b971732 0x9c01b8041071a 0x353a00fc03901e6))) (q (q (w 0x7e00f80270082 0x1c52012c0390e81 0xe34488871b054a 0x7c1b883d5069e) (w 0xd7460b879a80c7 0x21b40e5819102be 0x3ce21a858d14ea 0x3cc5ca804f0e39)) (q (w 0xdc41ea838d00c6 0x122424d4063803e 0xdb4020806301e7 0x1222031c01f06e2) (w 0x7c1b8836d0082 0x1ccc1848770825f 0x1bb41728aaf0dde 0x1bdc378812f0936))))) (q (q (q (q (w 0xd3c1c6858d00c6 0x18e00f837107aa 0xdc402080f30ed9 0x72079c01f06da) (w 0xe342688bd1066a 0x4be00f837107aa 0x3cc1c680631831 0x2172031c039025e)) (q (w 0x2b2446640f386f6 0x160459c85530e5e 0x2e54621845116ee 0x15b2097c447172e) (w 0x6a601c84070962 0x6e6089831107ed 0x2e620e8c11106f9 0xd220e9c76d08a2))) (q (q (w 0x74c2c5421593a6 0xdc41ea8063025e 0xe41c68041003e 0x6740328b1083a7) (w 0x17fc0af87df08e2 0xdb41b88041006e 0x16f422b82cf003e 0x4bc5af424180c6)) (q (w 0x10400f837107aa 0x92601c8063071a 0x14ec390853d0d31 0xf5422382490482) (w 0x74c020801f06e2 0x18c097819b00c6 0x10400f837107aa 0x162a0cdc039071a)))) (q (q (q (w 0x18c097819b1946 0x10400f837107aa 0x4bc2148039071a 0x7c1b883d500c6) (w 0x66e01c838d0082 0x1c9c07e865712a9 0x16142618b4f0de2 0x18c223812f0336)) (q (w 0x10400f837107aa 0x1061058ae2803f 0x2792031c0390fe5 0x20435d412f8072) (w 0x74e28480fc8337 0x3f2120c50701f9 0x158c07e42498a16 0x94e22880fc84a3))) (q (q (w 0x115a133c77b01f9 0x13fc07e426989d6 0xa0e28180fc84e3 0xada15dc4fd01f9) (w 0xe415842b78072 0xaf601c84268563 0x150216bc0390845 0xe429f43078072)) (q (w 0xc561c080fc8623 0x3f218bc4eb0705 0xe42b643258a02 0xcc601c8572865f) (w 0x15c219ac0390849 0x13ac2b443638072 0x8b611680fc86cb 0xaca117c22f01f9))))))))) (q (q (q (q (q (q (q (q (w 0xe43ca42b38072 0xdb627587ce86d7 0x218a1b9c4eb08a9 0x234c07e437789d6) (w 0xe0643980fc86fb 0x3f21c1c03912bd 0x268407e43878b62 0xe3e48580fc8713)) (q (w 0xc821c9c74901f9 0xe455443218072 0xe8601c8b22872b 0x253a1d1c88901f9) (w 0x13ac17f43ad89d6 0xce619c80fc85ff 0x8e21d8c76501f9 0x28ac07e423989d6))) (q (q (w 0xf9e27589fe8793 0x3f2211c4eb128d 0x13ac5294425947a 0x10a601c8ab6884f) (w 0x195a216c8f501f9 0x26ac07e443189d6 0x10e659780fc886b 0x3f2228c9fd01f9)) (q (w 0xe424744559632 0x11965ac80fc88af 0x3f2240cb7301f9 0xe45d14489928a) (w 0x125601c8bde891f 0x2f8a24bc4eb1731 0x13ac62244a18072 0x12be2758cb68953)))) (q (q (q (w 0x30c2258c4eb1969 0x13ac63a44b989d6 0x137656680fc89b7 0x3f226fc4eb1a7d) (w 0x2b1c07e44e19096 0x13a658880fc89c7 0x3f227ecb1b01f9 0xe467744ff988e)) (q (w 0x140e28280fc8a03 0xd42282c4eb14a1 0xe460943518072 0x142601c89b68a0f) (w 0x3f2285c4eb12d9 0xe414f41c18382 0x14362758d1e853f 0x31e2207c40f01f9))) (q (q (w 0x290c07e450f89d6 0x148601c87868a3f 0x1d62291c0391255 0x27a407e45298072) (w 0x14fe01c8d148a7b 0x30b2024c0390091 0xf7407e45418072 0x6d60da80fc87bb)) (q (w 0x11222adc4eb172d 0x22b407e444989d6 0x159644780fc8ac7 0x3f22b4c4eb104d) (w 0x20fc07e456d905a 0x15ce01c8c5c8ae3 0x355a2bac4eb0ca1 0xe426c45778072))))) (q (q (q (q (w 0x15ee2758a0889b3 0xd5a22ec4eb08b9 0x13ac4c843578072 0xe601c8b3c8afb) (w 0x262112c22501f9 0x13ac09c409989d6 0xcce19980fc8273 0x3f2102c20501f9)) (q (w 0x57c07e430b8616 0x19603280fc82bf 0x111207ec1ab01f9 0x282a013c43f004e) (w 0x14d403941ab942a 0x160e297807289d7 0x1ca2c5c84f00e5 0x11ec32d45918a66))) (q (q (w 0x25a430d459397a2 0xa2c22b8aee8b2b 0x43e2aa810f0812 0x115e34784c90d31) (w 0x1ca2cfc4df00e5 0x66404c45ab8ab6 0x1624265801c8133 0x16261c6801c8997)) (q (w 0x4863ad81210261 0x50a2d8c14d0c61 0xbe444945b380fe 0x176e29885aa8bab) (w 0xd4a09dc13b0ba9 0x4ec34283e31606 0x1ca09dc6870776 0x95c337435394ce)))) (q (q (q (w 0x17760ab86788bab 0x19dc28089c50cd9 0xd9c22282f90f82 0x51c0a486010bc2) (w 0xd9e3108687028a 0x19e22ffc21f0d0d 0xd9e3108367029a 0x1a1c533821f0ced)) (q (w 0x2dba31ac77305f2 0x17842d3c5a7003e 0x5340a486010cf2 0x18843398367028e) (w 0x95c3b94367882a 0x1a0433b82a5082b 0x51453383710cea 0x18040a485e10d0e))) (q (q (w 0x10542804647828e 0x19fc27786808ca3 0x19b432884c90986 0x19dc3438675138a) (w 0x18040a485e10c8e 0x18840a28367028e 0x191e280866c86cf 0x18841b3814b0cdd)) (q (w 0x194656f88b286cf 0x96a05fc0bf0491 0xd9c0a2867301ca 0x49c5b4425b9a66) (w 0xabc12d4657819a 0x19661f2866e84b7 0x2da212dc36704b6 0xfc4d780cd01fe)))))) (q (q (q (q (q (w 0x1ac04b839e81ff 0x5da04bc03f135e 0x13c33a41778426 0x55c5b08678809f) (w 0x19cc14c813500da 0x96c2f08367028a 0x316a036c25b18b6 0x224c1c9439f84b6)) (q (w 0x16fc4df867d0cfe 0x1a143b7864f00ee 0xbdc33b82570aa6 0x1a041ba84c30602) (w 0xd9c343814514ce 0xd3c12d85e1073e 0x333433a806d065a 0x1de1cf8367028a))) (q (q (w 0x1dc2ee841303bd 0xd9c339806d073e 0x3522036c25b0bc2 0x2243368061022a) (w 0x19dc3b782370aa6 0x4a409381251962 0x1a1c0a2802707f2 0x19e462d806d0192)) (q (w 0x96c2f0836702ae 0x1f042a889c080c3 0x51453380610276 0x19e454d86810d0e) (w 0xd9c12d85e102ae 0xd2030c6750ce6 0x193c044820113de 0xbdc18180fb0ede)))) (q (q (q (w 0x299c0138443135e 0x130c62d8725028a 0x55c33c8a9b0d02 0x96c2f086750ce6) (w 0x1b406480610f5e 0xd6036810106ce 0xd9c030c1450c3d 0x1de20d803480db)) (q (w 0x1ac4598657020d 0xd7c21b867e81f7 0x13443b986810aa2 0x193c12b82bf199a) (w 0x316c392806d0532 0xd9c0a28a670bc2 0x1a1c01a86750b1a 0x19f41bd86b280db))) (q (q (w 0xd3458980d705c2 0x1a42c68b7f0612 0x6340e6806d06ce 0x1a1c33b855303ce) (w 0x51453380351542 0x35e0fc867509a2 0x19fc57d87610ab9 0x299c0f281a701ae)) (q (w 0x7e433b858d028a 0x19d4268806d0426 0x193c0e680351542 0x2fa06bc06d0412) (w 0xf8c29287af1736 0x111402a813b07b6 0xec07f89af025a 0x1a405280a1007e))))) (q (q (q (q (w 0x1dc00f806d01ae 0x51433980350b1a 0x54432c403586ce 0xfe01a860106ce) (w 0x1782036c0e50c69 0xd4300803f029e 0xfe54784e0806b 0x19dc2a9817306a5)) (q (w 0x26ba03bc7730d0e 0x19f400e80bf9a1a 0x133426884450d02 0x299c33982f90986) (w 0x35e33a801f02e6 0x96207fc6730209 0x5cc07f81078c3e 0x2f640394125803e))) (q (q (w 0x4961048124824f 0x193c07f89790c01 0x7c01a8675024a 0x141c2ea8b0281ff) (w 0x3fc0fc80350282 0x1dc092864f1542 0x1de0b98a6701ae 0x1b206bc17316a1)) (q (w 0x19cc03b80d702e6 0x299c0ba8a3680db 0x1d401a854700ef 0x3fe33a806d0bc2) (w 0x49629880770b55 0x237a094cb470d0d 0xd43398a9b1606 0x1a0403685e100ee)))) (q (q (q (w 0x30c09286750986 0x1344340867f0c9e 0x49433a84c30992 0x25f40368724824b) (w 0x4ee33b866d006a 0x9c17c87c10bfd 0x77e33b806d00ee 0x17120f2c1f70cfd)) (q (w 0x44c0028a41077e 0x23fc1aa80ab01ce 0x2ae59982e50282 0x11f4207825311e1) (w 0x1dcc0f280ab0cfa 0x19c431e867b0d0a 0x19dc17685e1006a 0x176450887250cea))) (q (q (w 0x4ec03680771536 0x77c4d78411024a 0x60403940ab8ce6 0x1dc01a82570cbe) (w 0x1a1c2a9813b04c2 0x77c3b9804e83bf 0x1a1c2a980ab0d02 0x13e07f867700ee)) (q (w 0x19d2055cb5b11e1 0x13c0b78b0311be 0x1dc01a806d0bc2 0x1b61298b5a809f) (w 0xc4203bc79b00e5 0x82c57340ff8a22 0x314434941df94f6 0x1bb20f2c6230d22))))))) (q (q (q (q (q (q (w 0x11d418841e783ee 0x84e52a86fa8403 0x29610b80690149 0x1ca12dc2ab0b21) (w 0x131403142f78556 0x2de05b849285f3 0xe52180c4c30d35 0x224c37a43038a26)) (q (w 0xc4606f88cb0dee 0x134437285050729 0x144c433432d8622 0x130c27b872886a7) (w 0xc5a1aac58d1a86 0x13dc37843178722 0xd7e2c684c319e6 0x7d40de82691689))) (q (q (w 0x1704527436783de 0x260438143758e2e 0x281406389508723 0xb6c23f8376818f) (w 0x1fc442b86b6873f 0x10de247801c87b7 0x1a5a247c4c700e5 0x2a5c3df44c79156)) (q (w 0x151e65e86a889c3 0xf6e1ed87f10d11 0x154637884c10dd9 0x56a2c8c1530c05) (w 0x312c16b415b806a 0xb644d788ce8b7f 0x166216ac2d505ba 0x254374459984a2)))) (q (q (q (w 0x17161558382812b 0x2a8c01b85d58cf2 0x177637e86ff097e 0x1ba440a846300e5) (w 0x1dbc316810b8216 0xaac37e87d304ba 0x1a4c14280370cf2 0xafc4f9880d0e0a)) (q (w 0x25fa231c5dd041e 0x7540e3846314f6 0xdc2ee820f057e 0x1bec0b2848e83ab) (w 0x2d2463989d482cb 0x95c30680db02ca 0xdc33c82ab0dfa 0x2a8c10781d5028a))) (q (q (w 0x18b4145810a82cb 0x254349825d0ede 0xaac37e87051546 0xdc0b287d30cf2) (w 0xdc17b8678812b 0x2a8c37e86ff097e 0xdc33c8539012a 0x2c42e4837e812b)) (q (w 0xb9423083b90716 0x50409e804700fe 0xa145dc827e8217 0x7561048bce82cb) (w 0x9fe1508883176d 0xc8c07b80a901f1 0x3de10a834a8153 0x85629c80e91751))))) (q (q (q (q (w 0x23ca145c29711f5 0x34e435e42a1841e 0x1b52155c2c50586 0x34e2155c2ab0aaa) (w 0x24e217bc2c50586 0xbda1a5c2c50586 0x11d407f42f78ac2 0xdfe45286c681ff)) (q (w 0x1a2a1c5c56100e5 0xb1c27d42ab8556 0x94c1bf4463858a 0x158c1a586c086ff) (w 0xd2e35e86d50aa6 0x19c411182530449 0x3bc10f448f842a 0x1b1c264852b0daa))) (q (q (w 0xd2c36886bd091e 0xce2077c2ab0d72 0x133410f434b8762 0x3bc36185350d72) (w 0x3be36a86bd071a 0x87c29a837f0d85 0x1af416382c3071a 0x1b5407786cb0986)) (q (w 0x88c10a8671044a 0xbdc34540ef8d72 0xd32077c6bd01de 0x3ba17bc2c30582) (w 0x2d740a0437f88c6 0x20417b42b7856e 0x1ae217bc6550d72 0xbde32a82f709a2)))) (q (q (q (w 0x119c39b81a50329 0x85400082c70582 0x5a2000c2f703b6 0x16bc00086c30332) (w 0xd34113806f0b6e 0xb041bf84f5047a 0xb1400182c70586 0xbdc07782150ce2)) (q (w 0x3ba000c2ab04c2 0x6f467340038a62 0x1b0c36386cb0332 0xbdc26684c90986) (w 0xaac00082150ce2 0x3bc2ad86b90006 0xe07e82328003 0xce416e83190ee1))) (q (q (w 0x9442c784650006 0x24359819d04a6 0x140c2324003800e 0x3be128825308a2) (w 0x103c077800d0ae1 0xc1298a070e02 0x137405b813281df 0x4c1958c4f045e)) (q (w 0xb2c18c898f093e 0x2de128877106ba 0x6561c28a451699 0x4c4099816f15ad) (w 0x26bc23f8524834b 0x65412081a50746 0x1dc4029805f094a 0x2dc007800d107a)))))) (q (q (q (q (q (w 0xe4c129825102be 0x1c0407780370006 0xca454282de8007 0x1142029c25304a2) (w 0x11941c280530156 0xb7c17d8319001a 0x94412983290912 0xbaa029c0030592)) (q (w 0xca42448319000e 0x94402982db0006 0x1514216405384a6 0x17e12982510672) (w 0xb6402f8a83070d 0xc12982510116 0xc16e808a8007 0x6ca001c25304a2))) (q (q (w 0xe0298003093e 0x14e0e18225033d 0x694217825501a1 0x67c01b81c702be) (w 0xe141be88bd0b1e 0x3c006805b00a2 0x70a028c339000e 0x23c202dc2250332)) (q (w 0xc02d83390a8a 0x1144139826f09fa 0x16c232838506fa 0x27aa02fc00300a2) (w 0x4ac20c408b8a8a 0x321403940ab885e 0x11fc23682fd013e 0x246c5e883d50116)))) (q (q (q (w 0x7b40e581c90a4a 0x17c004805303d6 0x163c00f838d00b6 0xce40018b9500a2) (w 0x14e117825880a3 0x1e7c4b18af70f4d 0x7c202dc451033a 0x3240558a77039e)) (q (w 0x104c00882df0856 0x2ec117819f020e 0x24941ea805b0012 0x7c001849306fa) (w 0x17e140842f07f2 0x149204fcb150275 0x2ae0da8a630116 0xbf404e80a30355))) (q (q (w 0x1624046854508da 0x27c01b8199084a 0x2ac4d78a7917a2 0x28ec0c6805102d6) (w 0xc945cd8009001a 0x7c1d182cd070a 0xc0da838d085e 0x212453b8086811b)) (q (w 0x187c4d7805f00a6 0x28ec0cf80ab00a2 0x137405a80bb045e 0x10bc0048011001a) (w 0x10ac1d1808d0926 0x144259808a80a7 0x2082028c065046e 0x17e2598a3b135e))))) (q (q (q (q (w 0x99a045c08b0369 0x11fc60b846d0066 0xce02f808b14c6 0x4240198d170d7d) (w 0x124c1fc845100a2 0xdf449283d5036a 0xc00f83a3011a 0x16c3fe403380a6)) (q (w 0x2a140af89af001e 0x14c0198037044a 0x124c1be892507aa 0xfe400f8003011a) (w 0x44c09f40338746 0x35406c405180f6 0x8245c540538002 0x88c2b3826880b7))) (q (q (w 0x22e0e688c680bf 0x1a6a046c2970869 0xb5c56d409f8496 0x2d62ad859e8157) (w 0x2de35381510c15 0x181a05dc0bd1499 0x118459440bd99da 0x1de427807681ab)) (q (w 0x1c1206cc38d024d 0x3be2a98d610942 0x3ba083c58d0695 0x1bdc07a841d0afe) (w 0x156c1e480fd0e0a 0x3f611f8b950f36 0x262410582091ae9 0x15fc37b83b907da)))) (q (q (q (w 0x2b2406f823f172a 0x49c3a1866a824f 0x1c6c07e84470dce 0x3f42ad8b9504a6) (w 0x49e0018b9481fb 0x94c28f80ff03a5 0x91410e818d172a 0x3fe2a6852d0486)) (q (w 0x1ac439389b30d35 0xabc560413b8e52 0x45c1298c4082d7 0x138c29e82250702) (w 0x65627480ed0446 0x13aa0cfc0e91195 0x6420d2c38d099a 0x266c4ea41ab8cb6))) (q (q (w 0xe3410f41d38416 0x62442c864483d7 0xa5c27441838306 0x7c65a386048313) (w 0xaca10ac20b09c9 0x20f41f3421f871a 0x79a113c58d149e 0xe3438986dd0952)) (q (w 0x2045ee801c83cf 0x72119c38d00de 0xdcc268865b044e 0x44d14237871a) (w 0x1bc0848a46847b 0x2772120cab311da 0x55c2f94243871a 0x5646b186fe84cf)))))))) (q (q (q (q (q (q (w 0x9be35886cd1a46 0x9ce14b81b70af5 0xc4a09fc38d027d 0x10243fb83f5015a) (w 0x1e409e84090662 0x210c00e808100fa 0x4fc0378ca703f2 0x19243948bf51886)) (q (w 0x1bc4319848b055e 0xe3425740ad871a 0xe3453788548557 0xb0e21887268583) (w 0x3ea162c38d0b15 0xcfc15e4097812e 0xb1e428829e81f7 0x1a02166c38d0715))) (q (q (w 0x310c03942d98706 0xb6e1c6853900e7 0x2f4216ec38d113d 0xb6c175c84f0006) (w 0xdc4d886b085b7 0xb6c34088370aae 0x1b8217bc615071a 0x1a6c2f9897d00ea)) (q (w 0x1bc4008883716a6 0x29dc16f42fb85ee 0x30418a8adf0ca2 0x44691826f0492) (w 0xdc17d80c18192 0xb6c34080eb045e 0xe7421f426f85ee 0x95413785250732)))) (q (q (q (w 0x9be16d868105ee 0x185416dc38d1119 0x9bc0b781450aae 0xbac16c426f906e) (w 0x111216cc38d1886 0x3042928399073a 0x54430a80eb04aa 0x8bc137801f028a)) (q (w 0x30616c80370d62 0xa1414484e90d35 0xdc35880110012 0xdc35880c1043e) (w 0x1ac2060c72905b2 0xa241c680370566 0x9be01b86b10d36 0xf340b980e50e4d))) (q (q (w 0x1bc401288cb0be6 0x4406980eb0c2a 0x92c00e80370d62 0x9bc08b822b173e) (w 0x4b2159c38d0182 0x32404b80c5062e 0x39439389bd0c2a 0xacc01285f302e6)) (q (w 0x1ac4378801106f6 0x2e7c125801d006e 0x30413781170456 0x2d4a062c729071a) (w 0x54430a8d230022 0x4b601b86b1018a 0x8ae2228a77135d 0x10ac3ad81cd0209))))) (q (q (q (q (w 0x25c096801f0456 0x54430a80c901d6 0x1ac406281451a46 0x1a02062c011006e) (w 0x3041bd80c5175e 0x3cc39340c98de2 0x1dc42238373073e 0x32422289af131e)) (q (w 0x341ea801f0086 0x1a04299855b0de2 0x358c0b780c1018a 0x445a980110e52) (w 0x50414a8d2281d7 0x1b8403a80430ace 0x17cc0b780c1022e 0x31434080e901d6))) (q (q (w 0xfe444b412d871a 0x155c34d86f10182 0x5bc0628027025a 0x2922013c0c901d6) (w 0x53c062868101d2 0xe3401386150be6 0x4b62b3824081d7 0xe341608bd1003a)) (q (w 0x1c9c1cf83728457 0x26bc4c783030ee2 0x7c02184450e52 0x32406b86e10b1a) (w 0x1a04060800d0022 0x3ac0138615018a 0x1a6c11089048087 0xc3420240c98a66)))) (q (q (q (w 0x1c42d287bd080e 0x4b455981130e3a 0x1c2c32480a713ce 0x741c680010de2) (w 0xf2c1e080c91642 0x1ac40b985f31196 0x3a4021814502ea 0x1bc406080c50d02)) (q (w 0x1ca41c680270c2a 0x9e53788dc803b 0x18cc378875f0e51 0xbac0394043803a) (w 0x1c0438e4071871a 0x18cc37886e1077a 0x74021872917ee 0x57c01b82d880e7))) (q (q (w 0x76021801d00e6 0x78a021c38d0279 0xe340f44073871a 0x3061c682b4814f) (w 0x502062c38d0561 0xe340a140d7871a 0x4f61c6824481d7 0x224a0a0c38d048d)) (q (w 0xe344b34143871a 0x7a61c681f683c7 0x16a20fbc00112d5 0x400242458002) (w 0x91e00087bc800b 0x80a137c0010b49 0x2362101c38d0002 0xe344d64295871a)))))) (q (q (q (q (q (w 0x7ee00081fa8563 0x6b2146c38d0519 0xe3455741ad8002 0xad61c684288567) (w 0x102a160c38d19a1 0x45bd42d98002 0x38600080e085ef 0x237a057c001015d)) (q (w 0xe3425042fb871a 0xc0e1c6850885fb 0xf0a186c38d0b41 0xe342914313871a) (w 0xbce00082f2862b 0x14fa18bc001063d 0x40244319871a 0xc7e1c685408093))) (q (q (w 0x2fe2192c38d082d 0xe3447f4329871a 0xcc61c687508657 0x357a19cc38d08d5) (w 0xe342bb434b871a 0xd5e0008356869b 0x9d21bec38d0b2d 0xe3433342758002)) (q (w 0xa3e1c6828e86ff 0x174a1c1c38d0fd5 0xe3401c4385871a 0x32e1c680ca8073) (w 0xa921c3c38d0919 0x41fd42a5871a 0xe4e1c687928717 0x167a0e8c38d03a1)))) (q (q (q (w 0xe342c1439d871a 0xec61c685aa8747 0x10da1dec38d0bb5 0xe342d943c3871a) (w 0x12e1c6804a8793 0xcb2188c38d0621 0xe3461f432d871a 0x41c6810a87cf)) (q (w 0x600080a88217 0x142054c38d056d 0xe3402d4051871a 0x2d61c680b480b7) (w 0x3ba03bc38d00ed 0xe3407e40ef871a 0x3fe1c680fe81fb 0x10a09dc38d0275))) (q (q (w 0x2fdc05642b781a6 0x1262b08048815b 0x8921c6c567148d 0x14ac46842258446) (w 0xfee29c814087db 0x2992202cb9116d5 0x14ac1da440b8a5e 0xece5ec83b2881f)) (q (w 0x3ca20bc9850b79 0x53402440f38a56 0x106626481908093 0xa8a1afc35f0db1) (w 0x13242ae42a384c2 0xea626183a88853 0x8e2215c5310321 0x9945b3442d833a))))) (q (q (q (w 0x2a22060c13f0182 0x642132c7771146 0x2d1c34c44318962 0x64221bc7230d5e) (w 0x37423044518ed2 0x11963cd819088c7 0x13440c844678a6a 0x11b6465800288d7)) (q (w 0x2ad21d1c55b0745 0x6542de41ad835a 0x95421281b7038e 0x544102861b011a) (w 0x1adc11682230dae 0xa1410f4195806e 0x12260408588884b 0xa1401b821f0d6d))) (q (w 0x14f408482b6891b 0x20437342b7891a 0xadc1c0818d014e 0x69c22a87230996) (w 0xade2c4848d086a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136128400828878986717133758597675522015238),(1,129208120254578),(2,1841990940500246534),(14,131956496031856),(15,15101321425),(18,35737282281489),(19,8854941588778574364694),(25,75566387139613603042926706),(26,12214255649),(27,1581239),(28,67078129016879),(31,283147166870674634071845506761082805559410),(32,132506923163814),(33,2147696662),(36,3689785713937504026653),(37,136351656657006),(39,123707273224246),(40,50033080926219),(41,1841990940970115082),(43,9187482954240879911051),(44,14832722063),(45,788223403009630223),(46,8117522252870723018904),(47,16846184635),(48,106114617417761),(49,549502383840256055),(50,1013432524389965938),(51,864774695634198560),(54,1058472918575865970),(56,1080987613546823792),(57,495422350444281894),(59,131956831895670),(68,11678122127),(69,62871522168858501610348684),(70,842273747042017394),(72,12953411744),(73,43432856993809),(74,1053965471060451424),(75,557131656484337686070839877773),(76,9261305957133176889459),(77,67078129066063),(78,594274090083949449775426945160),(79,1080964527627829306),(82,8892267480221964443784),(83,495421800352890894),(84,788221198617280534),(85,8264979065136010756118),(86,72544219988851293713604640),(87,34456525915544701768908806),(89,67404514350024402231894041),(90,136351656599662),(91,105563317551137),(92,4612203968122623287322),(93,105563317993505),(94,107215269855265),(95,596756922703666272687537496209),(96,33247858381870653994434574),(97,132506923557039),(98,4362567728),(99,1121528813870399603),(100,8855274888140710928406),(101,105565599694972),(103,9150643509288452178040),(104,56825417187140972361957516),(106,69518842834399787529543702),(107,2147663886),(108,126456052007022),(112,1751930493898776586),(114,75263934305749616066535569),(117,1745010702),(119,1008889887670059099),(121,4612235524110098907227),(123,2231312671915702632257777576329230),(125,4095614081911188881423),(126,1004370894879383577),(127,8522949771336083759126),(130,68009752072652649521160337),(131,1099002568859394162),(133,292188307457643408391294681110),(135,563008783400787997),(141,563003285842821152),(142,864791741218684974),(143,16644014199),(144,66497856892333821558620298),(146,1013409982253522998),(147,127008693510258),(148,819690870269198368),(150,1058448728513765408),(151,64878904459323),(156,1040432126954569774),(157,9150666030036105953312),(158,64874877337622),(159,2147696654),(160,531454995955236886),(161,68727597850734),(173,102266795638806),(174,1008911880117420065),(175,1013432524591038578),(176,105563317452833),(177,1008911879848984609),(178,1126002721515085879),(179,128655746261056),(180,102816082608270),(181,549504033107746863),(182,1035930730847666351),(184,1008902533999493153),(187,106115489800337),(191,1116971880478416921),(192,7084112739684938367008),(193,1035892792863875107),(194,128648968003619),(195,531454995753885718),(196,7158178974345475440754),(197,117269494144196338226946082),(199,62129319829521),(200,8188248174),(202,842273743954657313),(205,13086613519),(207,63228026224695),(208,837712416006856736),(209,13087760490),(210,8188125263),(212,4612235521361185562701),(213,128658296488054),(214,2170460491344405912926764312641542),(216,1116992770931490894),(217,129208120066162),(218,1099002568859426930),(220,549489187821838347),(221,1116958682245234713),(224,581899223236755724923204321394),(232,549504031832793107),(233,132505111224462),(234,1062952328141971601),(236,43435071578129),(238,4612095881731566329888),(239,9187564045975429071030),(241,53331615760401),(242,1008908581581832247),(243,128658296430694),(244,64878367432783),(245,68727396483163),(248,7084234340171264557080),(251,1824024376250146892),(253,1824007879146037254),(256,128101225775220),(257,20771662187726601369143032175720366114),(258,105563586183201),(265,1035951072483262497),(266,132506990543023),(268,72846082666520359931740305),(269,8633941001197073547343),(271,4362567712),(273,16845856882),(274,124257364795506),(275,71032730835086314187382899),(276,1035896640617848925),(277,8855279390091003748384),(278,102816619585650),(279,100617327632498),(280,1008911879848075288),(281,102814068629519),(282,549504033309073455),(283,69521462717971245600464975),(284,6863013045421294633075),(286,247613398214215838445227622410),(288,1126002722924322848),(289,50029926785038),(290,1823976541990764550),(291,1747451636638908488),(292,1126034061355532402),(293,1080966727188471920),(294,105563585986593),(296,16846250098),(297,129208120270962),(301,67077927714871),(306,1085489568873054241),(307,1080943082923106337),(308,15705333875),(309,1116992773615968284),(310,4501523500381562552346),(311,1751918947952836614),(312,134705409581170),(313,1058448728984363123),(314,93547250055062948451562941982407696052294377753690118),(315,1116998271174115361),(319,75564763501818758222503968),(321,138003944464498),(323,864776895597092923),(325,1058448728581857437),(326,563016478237302816),(327,837705267973193754),(330,616566985867583820107105140768),(333,5050916748228279694518374927654944),(334,70126220834231088546439313),(335,35737349513248),(336,9187564045425672986799),(337,79168796885014),(338,563014832191397967),(339,123157785567328),(340,463901001343385614),(341,1117024656701653102),(342,72846082666534653650280601),(344,6107144217),(345,68727396507755),(346,7718420587),(347,6899906537965015154720),(348,4462667441652123926058495919726737),(349,138005152817266),(350,53332220182560),(352,66524144779289),(353,1117024656835895408),(354,131956831371382),(355,8855220860884946903072),(358,64878568759355),(360,8634085111984821108816),(361,105563585888289),(362,8892344075503711551645),(363,53332488683552),(364,15053106169082507141192),(365,2147696665),(366,66524816048160),(372,63228026224710),(373,131956495761519),(377,1837523630058840140),(378,7084252321034669391886),(379,1823983689890152463),(380,4501523530068645044271),(381,43432856961041),(382,64877696344089),(383,136903225057395),(384,1080966172600033338),(385,7718420571),(386,16108036313),(387,66528373276760),(389,1053964921237373042),(390,62126769537056),(392,9150103034996130766873),(393,67078129041473),(394,563013182521303119),(395,15053052125886106181711),(396,8670843515787280916512),(397,15705137295),(399,563003285842649120),(400,4612208499212188868637),(402,129204428070927),(403,619041354937035052439700111520),(404,819740899390382112),(405,100065222066202),(406,9150103022899288203289),(407,563017031416119388),(408,102262903267360),(409,8228112650814903672896),(410,53332488618016),(411,8892321549808993648780),(412,4058657538420848672782),(413,302090920856209824533436432410),(421,102264782946336),(422,67078129066031),(424,436899196936232992),(425,4612231017210325721143),(426,1004398932493459535),(427,123314123386406114666217497),(428,106115489947808),(430,1058470172212674698),(431,122607291457626),(433,563017031415988284),(434,138004414283891),(435,8523238031952899784819),(436,1085484072456175761),(437,292766965087731744),(438,1116998268691046464),(441,15436898419),(442,71032915140390865211629706),(443,1121523865061326963),(444,1053968769125048378),(446,9150287690829002579996),(447,549489187284582419),(448,842273746773524594),(449,409871000759820310),(450,50031738667022),(451,127005874577423),(452,9187564043225643262066),(453,14315123814493904920648),(454,1058448728514576526),(455,9187564043226247241842),(456,136354475212893),(457,43432387198993),(458,66528238559257),(460,16645005529),(462,1116992771334234222),(463,1121523315305422963),(464,67078129041467),(465,7718420583),(468,4169401053255070572558),(470,9187564043225978830963),(471,106113073422369),(472,7919788142),(473,126456051728466),(478,942190),(481,11677884523),(483,7158178974346951868550),(484,43432454307847),(488,72846082666528056580374688),(490,131956496654414),(493,105565599793213),(494,75264524642091273383190642),(498,12953297041),(499,409871001162473501),(502,66525151551513),(509,30239925518358),(510,1008889883777048600),(512,1116994970222592022),(514,75264524615086169098813597),(517,517970588103991318),(519,66526359732246),(522,106115087147127),(523,72846267156486791007436975),(524,67078129016911),(528,309521584070648515997811302488),(529,1121523865396904051),(530,12684107808),(531,648584874647511056),(532,7084031659497677512730),(533,8188223598),(534,69822329095781459772366963),(536,1117019159613300846),(537,132506654998729),(539,1053947878404079648),(540,137455598067826),(541,15704440942),(542,7084369429468723765280),(548,1053968764360048690),(549,194620672491619),(550,194621209362531),(551,194621209395299),(552,128655343665262),(553,126456320417824),(555,128655343607866),(558,7919788133),(560,56630755057686),(561,56630755057689),(562,12483215470),(563,12483149927),(565,67078128787503),(566,8671010169858577596438),(567,1117024664487215270),(571,4464621033075656900687),(572,1058472918306521134),(576,75264524660127112369651826),(577,1818747),(578,127005875363982),(579,9150670557827942711496),(580,11677589519),(586,436899747497205792),(587,16643973235),(588,1058449279075868826),(589,127558852821201),(593,1080990367291924544),(595,4888645093211510583189242364878991),(596,15436013683),(604,136347428741198),(611,8486339999518284840982),(613,11677851755),(618,50031738937376),(619,309521886228307428464094838833),(620,37783101264017565820608544),(621,12483256435),(622,1126024162059640946),(623,136351656632435),(624,5030616993865470451630611880181786),(631,132506923434129),(632,9150458859503095988358),(633,1125997770021953587),(635,137455128633519),(636,531488535422394418),(638,846779546028163186),(639,1126007121710071922),(640,563014831990071355),(642,136347294523470),(643,4362469408),(645,9224218816401273864307),(646,1040427732331274355),(647,1053942376080785434),(651,74960263689512800171278358),(652,50845506442066525737877566898722750482),(653,1126002722589614234),(654,1126002723461980307),(656,1004405533186727961),(660,66528238960695),(667,1035930181091385402),(669,4612194984015730270287),(673,9150666051479267631279),(675,9150593972434954092576),(680,131956831281242),(683,131953878499355),(684,517964540790112289),(685,1007731),(689,1121528813870391410),(690,6899906522572792053874),(692,75564763627946491797192819),(693,819708464737247286),(694,842273745229897842),(695,127005874454574),(697,549504032906371119),(698,75264524642107217510154355),(700,1035933477075992609),(702,6863013050369298194547),(707,535964092939321361),(708,1425454),(712,837753100084658209),(713,136904903041135),(714,5608247097605243535384),(716,1085496717980835954),(717,544988886527975456),(718,7718002743),(721,436884902009765920),(723,8302025737250526142609),(726,72542411888153956646084663),(728,1053928081825996833),(730,4169446089253559164975),(734,15705358563),(735,1053900593431248928),(736,124804368777350),(737,50583642390587),(738,8188182583),(739,864753254016565286),(741,1035908187906162790),(744,1013431976244936864),(746,1008906380277301344),(747,1080944184179867760),(748,1085491219483205826),(751,128655075172406),(762,12483526683),(779,100065759412247),(783,106114617442461),(797,563016481593065532),(803,56221765789937918890696758),(809,4612235507614672707613),(813,15705358447),(814,128658296504431),(815,131953610055734),(817,15436054639),(833,16644579480),(846,5608458752491461664792),(871,614088988508725350115566018586),(881,126454038650904),(896,15772401778),(911,684610371184689174),(914,100065222246415),(917,136349106503695),(918,129205704024239),(924,8855274878243026100282),(926,1085496716571312273),(929,463924642990972975),(930,128655343714396),(931,1126003273486450715),(934,119303521828929),(935,126456320278555),(937,35736275566606),(942,1058448728514674830),(943,68727195000861),(945,136904701403248),(948,15704998011),(949,131957100691567),(950,16644882551),(951,106114617417881),(952,137454725906634),(953,16644489335),(954,1080990369439408224),(955,123158188392481),(960,6862733794200676147222),(962,1040455772025577647),(965,53330005139470),(966,132505111371936),(967,68725986828347),(968,1044962122311065775),(971,8892344075504450085024),(973,1523835),(974,1116994972370542650),(975,80273610948698),(976,707150362641645626),(977,80273610948732),(978,864771402066083904),(979,837749804301860922),(980,1040432131049119914),(983,819735405792378934),(984,1053965470590533728),(985,12214829175),(986,1040432131183337622),(987,136354475204704),(988,4612231017210325721117),(991,136351925067834),(994,131954281144384),(997,1058448728581857446),(1000,1116998272918937664),(1004,105563586494497),(1006,549502382632558618),(1008,1121524411997741135),(1009,1080966173405634672),(1011,12482887707),(1012,4501487489178541875259),(1014,1040432130981970062),(1019,68725584314397),(1020,105564794118208),(1022,15503745190),(1023,80273610948686),(1025,126458870489184),(1028,1053925883809448025),(1029,1117015865373171770),(1030,1053965470590263392),(1032,508960090113040416),(1033,1053965469784858720),(1034,15033663581),(1036,1126029114626105387),(1041,517946946456313882),(1044,1126003273486385203),(1045,4353927045738278764551),(1051,14899699826),(1060,12685009038),(1062,66528306159694),(1063,16108011631),(1065,1053947873034985520),(1070,37783433413511580656353362),(1071,15772401851),(1075,522480784800964663),(1080,8486326530506415587462),(1082,936852637080494216),(1083,6457081085311338004614),(1085,1004408832326369434),(1087,837755302799065120),(1096,562985691509047322),(1099,517964540789874714),(1100,2028466290842674116885172300431366),(1102,4501523526772257841178),(1106,563012083009732682),(1107,1121528813870252208),(1108,32437740716054),(1109,50031738748950),(1112,247615513981974117185715519494),(1113,1013429226861772953),(1115,16175136976),(1116,36876296263881448235851818),(1123,62871522110311706454532236),(1124,563003285641371677),(1125,63228026224662),(1126,544997684231815238),(1134,30238314774542),(1136,1022419930287661190),(1137,355820106837835793),(1139,5906153527),(1141,58033051536480717282738208),(1142,3691249690),(1143,4612235520809952845850),(1145,1121528814138876080),(1147,1085496715363197073),(1148,64874877435929),(1154,64874877435926),(1155,7919296562),(1158,8855274888140710928435),(1161,562999985160208413),(1164,4612235507614068727858),(1166,9150666051479267565703),(1167,136905372786883),(1170,136905372786896),(1171,9866182799),(1172,517970588104065103),(1174,9187564032779745771696),(1175,75264524660127665011499202),(1176,63228026224665),(1177,819740900195745819),(1179,1121530463808970968),(1182,9150404801464227528795),(1184,355814610286411801),(1188,126456320352314),(1189,1117015865776078881),(1193,102265050628110),(1196,79173159346191),(1198,436899747295928352),(1201,1053922586415644778),(1209,837749804301860987),(1211,129204361502859),(1212,43433863675929),(1213,105565599522880),(1214,50031738748942),(1215,1035927981665935530),(1219,132506655072457),(1220,1058472368484516015),(1221,8375371313497647243346),(1222,137451504287898),(1223,14832722058),(1227,1126006572424061103),(1228,32040297801453765893636102),(1230,8892344075504718160017),(1234,864776896872423488),(1236,563008783400951837),(1239,1013431425616593053),(1242,43435071758361),(1245,1040428282691068039),(1249,4612231017210325770269),(1251,123158188490785),(1253,2028466290842674116884622544617478),(1254,7158129430352400441490),(1255,68727597850649),(1258,132502896590990),(1259,123158187851809),(1260,481935743771074586),(1264,11745411214),(1265,1085463728604979342),(1269,127558852821192),(1270,4612194984015730008111),(1273,132504104689824),(1283,8523413684433464967302),(1286,481918149437308975),(1287,4353931549337905709071),(1289,864793392700719136),(1290,9664061455),(1291,6510321742),(1292,508942496047685664),(1293,5906251831),(1300,12214788186),(1303,105557411618831),(1304,9224245838549129494703),(1305,37783396492997985571397687),(1308,72544183117864100659150907),(1314,14832787602),(1315,1126002722925133966),(1317,517967839324758071),(1319,1058470169796796554),(1324,1035933473317584918),(1325,247615513981987629636415406086),(1335,131948911910927),(1336,1126032413766205615),(1337,123159598211216),(1340,132506655137993),(1341,1121528814205984944),(1344,1121528812595069073),(1348,105563586428961),(1349,864793391291703329),(1351,62870636662092568835793031),(1353,1053965468308422745),(1354,96768768655499),(1356,136354877866095),(1357,8892344075502973329561),(1358,1085491219280551951),(1359,1080963972637270070),(1360,100059182391311),(1362,132506923163790),(1365,37783433413509929845137437),(1366,481935193277063182),(1368,62126769430560),(1369,3691249678),(1373,544998782937538582),(1375,1085481871218172070),(1377,1053968769527701568),(1380,15436054599),(1384,563015378725724192),(1385,4362289177),(1388,549502382565310490),(1392,32437740740622),(1394,1126029114626941098),(1395,9187564043226314096814),(1398,1035927975088218151),(1400,10469466139),(1401,131956831387759),(1403,481935743771074619),(1404,63225878470678),(1407,1126026365847330894),(1408,102264782405655),(1409,12215058455),(1414,6862625694617493258272),(1418,450598),(1422,1117025214511497391),(1423,128657893744736),(1427,15704383535),(1428,1035911484024561697),(1430,1013416031648342161),(1435,1067467471634702478),(1440,126456722677824),(1442,127008760971407),(1443,68723839295520),(1444,1121528813869990059),(1449,8302034738949739716753),(1453,129207784399023),(1461,75264524615086170843922592),(1462,66498926925102680015872140),(1467,15436046438),(1471,137454725710001),(1472,8892267480221964443790),(1473,121502142382139),(1474,1085494517279621265),(1475,563016478237351968),(1479,936842740469186696),(1481,1126029111338328203),(1482,1917051),(1487,122608097312922),(1488,130307094700186),(1491,1040455771018879110),(1493,107215269888033),(1496,119304729878583),(1497,62871559003796005113151628),(1499,450610),(1501,136905372786877),(1503,43434400669728),(1504,15435948079),(1507,864786790261981206),(1508,123152752181295),(1510,9597018144),(1512,16108044399),(1515,837748700830187535),(1516,15436529783),(1517,128655075237994),(1524,16107036719),(1525,1126032413766205644),(1528,79171347521552),(1533,837737706519003150),(1534,1008908583326973984),(1535,1121528814003601498),(1536,68173680607246),(1537,1007675),(1539,864726316786909198),(1540,864726316787032096),(1541,864793387331870752),(1542,12214550551),(1546,9150287688078612422688),(1547,122608097140875),(1549,63225878470681),(1553,12483518599),(1554,100060792881178),(1555,102266795638811),(1556,122608499826841),(1559,1007694),(1561,127006680727726),(1563,49482385825851),(1565,43433863675926),(1572,132506721951920),(1574,102265050628118),(1577,1121528813870252141),(1578,864754356279836694),(1580,1117021362663121002),(1583,126456051982451),(1584,837755299107913761),(1585,15704481907),(1586,85771571437601),(1588,12214452247),(1589,9261310487121888723118),(1590,136351656673399),(1591,102258474082319),(1592,105562780680225),(1595,1116994974384054330),(1597,137451504091187),(1599,102266796204086),(1603,136351925075995),(1605,74961702850853658038632600),(1606,15705071739),(1607,1080969473349779503),(1608,936828445408493674),(1610,50031738748953),(1611,83572548124705),(1612,1053947873035296801),(1613,15436013658),(1614,15436054647),(1615,16643973210),(1617,136355548946544),(1618,837755300987248698),(1620,102259816136726),(1621,102257735761942),(1622,12483264539),(1631,1080949679992610849),(1632,4501487472134567878682),(1633,12483256398),(1637,132506721984672),(1638,132504104468637),(1639,136349106495504),(1641,545000433883291736),(1642,1053965470992777249),(1643,563016481794588776),(1646,123158187950113),(1648,85770228736025),(1650,123158188458017),(1653,105563586265121),(1657,15704383578),(1658,8892371089403418108049),(1659,126456723005504),(1660,15435948122),(1662,1117019164310954048),(1664,5313220789615225954336),(1667,105562780581921),(1668,783676368243613728),(1670,1085494517279613073),(1671,10201284631),(1672,50583642456123),(1677,85772108152865),(1678,409860005374902286),(1681,1080969473349779489),(1682,842259452384034894),(1684,1008911882129981473),(1688,1117015860943790113),(1690,128653062004760),(1691,63228093358139),(1693,864744461010952256),(1696,136355146301551),(1697,15704490095),(1702,132506252222621),(1704,1116976278525599832),(1705,1116976278525190177),(1706,10201784459),(1708,495452589161791502),(1710,68010047283621420279791773),(1712,10201554968),(1718,43433863626774),(1724,69518547821607545739591696),(1726,43433863675930)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576592 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88c0d7842504f9 0xadc01b86b7045a 0x4340214195832a 0x9f62618728821b) (w 0xade3cd855b0329 0x1a8437389591801 0x1adc0aa808f032a 0x169a047c687006e)) (q (w 0x186c4d78097066e 0x5140a88ceb01a6 0x1adc36b8331070a 0x1bdc0ca86a1006e) (w 0xc6c037837114f2 0x2e0467540978006 0x16241988097028a 0x65401b837119ea))) (q (q (w 0x25640aa813e812f 0xdc35b80970bf2 0x25e3738195195a 0xadc32e8c9d0321) (w 0x122c2698c90832b 0x8fc04785f906e2 0xade3b68190811f 0x1b3a047c08f0329)) (q (w 0x1efc2958c9f022a 0x45421441958322 0xc6e34486a70d5e 0x11141fc879b0329) (w 0x7c1ea830505d6 0x97c0b7802d08e2 0xa4015823902be 0x2afa0cac0370012)))) (q (q (q (w 0x29404483058416 0x7c12f816f032a 0xac11c815f0042 0x29601b80090052) (w 0x65630581d90bd5 0x69c0f781f90a0d 0x76c2b781951172 0x5140b980890436)) (q (w 0x11fc1ea89af088a 0x11ec2c9854904aa 0x111c2de8471014a 0xb43cd801f0016) (w 0xa4015823902be 0x642052c0370012 0x3420cac0bb08a6 0x766034817310ea))) (q (q (w 0x196c3cd801f032a 0x86e3b68464832b 0x11cc32d819504aa 0x840168c23014a) (w 0xa4015823902be 0x2dfa016c0370012 0x41443a8131131e 0x1634005800700d2)) (q (w 0x1da052c16f003e 0x1db405280890186 0x57c0108c2304be 0xac11c802d0006) (w 0x29601b80090052 0x30c0cac45300ed 0x9540ec80890176 0x7c0168003014a))))) (q (q (q (q (w 0x8e40af80211846 0xdc00480290056 0xae3b682c48043 0x5e405182090139) (w 0xb600f80370076 0x1ab4358818f0bc9 0xae3cd802a8077 0xc21680d30705)) (q (w 0x15bc35380898636 0xf5400480370d12 0x1e6c1d0409d8056 0x1c842da85888147) (w 0x14ac651800313c2 0x1852052c3d5092e 0x10b42be80d31576 0x130c17585890e4e))) (q (q (w 0xac1ea800917d2 0x8405280a282f3 0x5e404e802b033a 0x55401685e2814b) (w 0x7fc4da85070c06 0x29434d89e10b12 0xac0ce83d50042 0x327c04d402b813a)) (q (w 0xf543cd802b0de2 0x354c29580a28057 0x161c2fb402d843e 0x74c0b785891702) (w 0x10b4051815f0a56 0xa2408a802d01da 0x8400f8009006e 0x224352402b8056)))) (q (q (q (w 0xb600480370ade 0xb4015811f0145 0xb64f085888057 0x3b40b04089833a) (w 0x1fe4001828f085a 0x2240ed84d1164e 0x840048037022a 0x34c28b402b8056)) (q (w 0xc2c4842d0afa 0x1a3c004845709a2 0xac3df81910056 0x2834377402b8f36) (w 0x10b41278003043a 0x244da860b01da 0x1a9c14486d9033a 0xb434886f7006e))) (q (q (w 0xae010819d0056 0x1bb4016c4cd0321 0x2f040c840898db2 0x1e6c015876d013b) (w 0x28e0cb89e08057 0xae010802b0b12 0x77404440a584aa 0x180a044c79b0696)) (q (w 0x2220bcc68f136a 0x29401b81790fb2 0x1e6c04e85888113 0xc5938190831f) (w 0x28c2c4818f085a 0x28e010879b0012 0xf543cd87e10321 0xbc018847108f6)))))) (q (q (q (q (q (w 0x844f0802b0146 0x2782018c0a3005e 0xa8a017c02f0042 0x2240bc81d90176) (w 0x8c018802f0b12 0x2401b80a301a6 0xbe0528c23003e 0x342018c2c70b11)) (q (w 0x764034803d0116 0xc2004c00902e6 0x7c2b180090176 0xdc0af80a51846) (w 0x2784015802f0a62 0x2ca422940098042 0x67400440218a6a 0x26052802f0042))) (q (q (w 0x5142228a5b1705 0x22ac1dc83bb0796 0x2d04356853508c2 0x1a943558641003e) (w 0x15ba010c0dd0d4e 0x45406e80211ada 0x1a2435286a70c0a 0x5401b80a50012)) (q (w 0x2345c780ba8013 0x15b40af802301da 0x7c29881810702 0x1adc0ce800904c2) (w 0x2632010c0370d4e 0x101c1f8402b845a 0xee41e089cb047a 0x44c015837b18aa)))) (q (q (q (w 0x5406e8d6d0212 0x1aac32080090b1a 0x1a9c2a9802103a2 0xdc352856f0d6e) (w 0x144c10e84f88057 0x3b435a824f0702 0x84015860504aa 0x2401b86b70d4e)) (q (w 0xc544cc4021833a 0x7440dc84fb0c96 0xae1bd84f90a26 0xac372884d09f1) (w 0xa44062402b8ab6 0x6e413785bb0316 0xf9c27c851503a2 0x1c4432686e70e5e))) (q (q (w 0x3b4127821d0056 0x24130801504aa 0x156c010819d08be 0x112c28c401586f6) (w 0x1412285cf0b72 0xc540e881b90bfa 0x11aa015c37b136a 0x2494372402f8ab6)) (q (w 0xbc1ea86090166 0x84004801f002a 0x5423586d8802b 0x27a00ac5310ab6) (w 0x14c410583d50136 0x156c00a858906ce 0x560ce800904c2 0x240ce856d02d1))))) (q (q (q (q (w 0x2ec3a94031802a 0xc42c48b8f142a 0x234069802301da 0x541c0856d02be) (w 0x7c01b819d0042 0x102c05b40158012 0x31ec224402182c2 0x840218c3b0212)) (q (w 0xdc2de822503ce 0x2cc37240218b1a 0x2f1c61d86d90c12 0xd72011c1db006e) (w 0x3b40108373036e 0x232018c00701a6 0x84018815f036e 0x2401b80d301da))) (q (q (w 0x13945374021802a 0x1cc0fc85c7014e 0x6342de81a7093a 0xe04112815f011a) (w 0x2f04004801f006e 0x642010c021002a 0xf62ad80318952 0x8600a8bc10042)) (q (w 0x242de80310449 0x1ce5ca80150cb6 0x293c3ae83730ad9 0x842c4819700e6) (w 0x1e0038009002a 0x54437f8b530c29 0x1b3465f8d2302b2 0x32fc05640098d62)))) (q (q (q (w 0x92c03685690232 0x1ac40df800d0ace 0x155c411869a801b 0x5c0898000802b) (w 0x10c3c582d7057a 0xf5c06d815301f2 0x1ffc26185d6802f 0x1b60a28ccc8043)) (q (w 0x99c26280610b11 0x94a030cc6500da 0x1dda036c4471496 0x1ada030c41d00c2) (w 0x14e40f4407382b2 0x9444b1879f0ffe 0x22600987af09fe 0x14cc0c680e90281))) (q (q (w 0xb24239408b8442 0x22400985c10116 0x22e11f87a70f5e 0x5145d583f90241) (w 0x1e8c1bd81dd1a22 0x16240e481c70f3e 0x19cc01b87850f4a 0x4c16485c10116)) (q (w 0x6cc0e1408b8f4e 0x170404580890f0a 0x22600982cb0592 0x170416487850785) (w 0x2242b281b712c6 0x6bc503408b8026 0x22400985c10592 0x1dc40e140898116))))))) (q (q (q (q (q (q (w 0x2362a781908117 0x172c2c484cf0745 0x88c0e1409f8112 0x66c2c440a384a2) (w 0x15943d782a90026 0x28c2e082cb0116 0x2242e58589013e 0xe82045c1a70026)) (q (w 0xe8a04fc7a712e6 0x14d42e540a3899a 0x25cc3968c8c814b 0x13340528190814f) (w 0x29c04485cb0ffe 0x3562044c0130116 0x130c161408b899a 0x243434040a78a0a))) (q (q (w 0x2ce27b8588815b 0x1a92062c5270321 0x34614481150676 0x36e11384690f95) (w 0x3b636c84c30de1 0x8a207cc27d0dcd 0x48650b8663099a 0x3b41ff827d142d)) (q (w 0x7140e6828082d3 0x34ec19d418f8b1a 0x66e26881a0832f 0xe2a0cec22111f1) (w 0x1c44028859b01c2 0x24140d0c3ff0c9a 0xcfc07080d6834f 0xf3c1a88335048e)))) (q (q (q (w 0xd841c540e187a6 0x1fc08880048367 0xd5c02980d70086 0x14e028863d0cf6) (w 0x1a220e1c1110085 0x146a0e4c6a7022a 0x72e2c684e50396 0x6c178826f0715)) (q (w 0x4441f583470692 0x14cc1d841d380a2 0x79e1a6858883b3 0x1a820f4c1d90069) (w 0x6420a1c69f0286 0xdf4319422397d2 0x31bc46e42298c72 0x502013c02705f2))) (q (q (w 0x2fc42f64239831a 0x97e54582a6848f 0x188a039c0730e09 0x5542f842678296) (w 0xa066a986b484fb 0xc9c3b88059166d 0x28c1094059888a 0x8442c440a393ae)) (q (w 0x130c00e80208523 0x5dc14c8c988043 0x54c30941779932 0x1840c8415382ee) (w 0xdc5ed8b9502a6 0x1622030c5b11932 0x1842df4153964e 0xf1412b872082ef))))) (q (q (q (q (w 0xbbc15e42a382ee 0x103416c82f3076e 0x10745498176854f 0x7c45b41778546) (w 0x29e44f542a387aa 0xf1a154c2690cb6 0xebc118405780ae 0xb0e10585888463)) (q (w 0x1622162c9970b11 0x8c430642c7835e 0x1bc52385888463 0x10c06b8c3b0212) (w 0x171401a42d98b1a 0xbce08482da85df 0x6ea17cc4970761 0xdc0f841bb879a))) (q (q (w 0xc9e4558b0303e3 0x1e741a581bb0c16 0x35c119872a8377 0x8ce1e680dd0dca) (w 0x134439380c30b11 0xcde6a086e50986 0x18542c480c31011 0x182426184d10992)) (q (w 0xcde17c8337079a 0x252219fcc950d1d 0xb6c08a8557124a 0x7c19f83498986) (w 0x133449286ec867f 0x7c19f80ed0db2 0x30c2c982a8867f 0x130c26885890496)))) (q (q (q (w 0x11ec1b98afe8497 0x92c1a6c3d50546 0xcdc20d858d067e 0x11ec4a4433f877a) (w 0xb6c1a8c1150aae 0x2ffc07643578986 0x30921abc4cd06ae 0xd5e1ab835d8fce)) (q (w 0x13441a4835f0b11 0xd2600f83570546 0x16243b1899704b1 0x163426184d1046e) (w 0xcdc1de833f0692 0xef42c6834d0836 0x229a11bc41b066e 0x18542c486110416))) (q (q (w 0x182426184d1099a 0x7c19b83bd046e 0xc0c35342378836 0x1c9c05f8588866f) (w 0x51c26184d10c6e 0x2a64369817f0dca 0xeb434d40bf879a 0xfe41a888971292)) (q (w 0x134c26183d482ff 0x33dc1d686b0867f 0x3b46a6862a8693 0x5fc149850a869b) (w 0xd2401b8091069a 0x2fc2118151028e 0x8dc0a284450b1a 0xef419f83bb003e)))))) (q (q (q (q (q (w 0xfe469b40918836 0x162427b8612817f 0x185430484d10992 0x16341de833f0122) (w 0x8cc0dd40918836 0x6ee1c380d682ff 0x1bc03a88770bc5 0x22ac61d80d70b12)) (q (w 0x8ce20d8007085e 0x5cc4558bd701ad 0x7c1dd8233088a 0x24420d803702be) (w 0x1bb2119c0dd1952 0x42e3218c9b0216 0x37411986d90376 0x14e415242338122))) (q (q (w 0x8de350866d0d36 0xd2600f89251156 0xd1c4f183170d35 0x2c5444c8005031a) (w 0x1d403f82e50bc6 0x19b4089858900de 0x35c31f86950d2e 0x22ac02181c31876)) (q (w 0x28a40c841c38692 0x3741198ca90386 0x1e6c20d83c10796 0x23845cf417f82fe) (w 0x1c116822502be 0x3f434341c3806e 0x63c27240fd8aa6 0xb6408483d51742)))) (q (q (q (w 0x63e06e801f0086 0x8ce61d812d0b11 0x50418bc21d09e5 0x5fa0a0c1930e86) (w 0x6420bfc41b031e 0xd2630c83478a56 0x186c30583270c05 0x2c0c16c432782fe)) (q (w 0x5fc30483270386 0x2a620bfc0910836 0x196a193cd410006 0x24941a6cbc10166) (w 0x16341e6832706a3 0x184a1abc2eb003e 0x133426486110006 0x24420d83570c12))) (q (q (w 0x154c01b804a86af 0xf3437a872f0502 0x34421b0c35702fe 0x2a0435882a5074a) (w 0x2ec34486b70822 0x57c05e8161016e 0x51422283f9006e 0x24420d83bb003e)) (q (w 0xd5c0bf815106c2 0xd861f2862a854b 0xd5c0bf80b7192e 0x5fc15282ee86cf) (w 0x642152c79b06ae 0x14e40a3836701fa 0x24415281c3006a 0xa961ab817f0836))))) (q (q (q (q (w 0x344452d83a70791 0xd221b3c1150b86 0xdf61528d6106ae 0xd40e18d110c05) (w 0xfe40488539074a 0xd5c0bf8145088a 0xa9430583bb003e 0x140430543818836)) (q (w 0xa941ab83810c36 0x111c29d86148717 0xcc49286130743 0x514222858d0006) (w 0x182c1dd801f02fe 0x2441be86090c36 0xdf61ab841b054a 0x265c51882090175))) (q (q (w 0xee40a0858900ca 0xd41be861105ca 0xe2c30181c31606 0xa9430386090702) (w 0x106c048835702fe 0x5066a880918b1a 0x2a20bfc0911195 0x273c37b41c38332)) (q (w 0x50606e814102fe 0x1a420bfc1c905b5 0xa96465867715f2 0xd5e3488b470ded) (w 0x16221bec22d0a41 0x1a5400b4381923a 0x162200bc66d0c7e 0xa5c27e438b871a)))) (q (q (q (w 0x1a1c3af8620871b 0xe9602783a38cee 0x87c1a582890f01 0xc6408e417f82fe) (w 0x5fc01185890e5a 0xdc0488d5105f2 0x8e20d83a501ba 0x47637284630e31)) (q (w 0xbe633a84610cf9 0x1c23284250381 0xc01b8a5902be 0x283c3f341c18122) (w 0x7041be82db01ae 0x24417c803714b2 0xc3b680dd0006 0x106c2c680230872))) (q (q (w 0x37c096817e8047 0x8ac10787ca82ff 0xb040c6817f0f02 0x354419f858915f2) (w 0x8c06f8311065a 0x1b620bfc0910836 0x64423280fd0466 0x3f606f8539047e)) (q (w 0x4b43f3834507d9 0x2f042c482db01ae 0x47400180df01fa 0x244011817f0006) (w 0x1a0c14040238836 0x273c0a886b681fb 0x3f612e80fd006e 0x3740b080d514b1)))))))) (q (q (q (q (q (q (q (w 0x3f4001803701ab 0x974048841b0046 0x1cbc18a86e48047 0x1a7a07ec6f50e42) (w 0x1cbc3428b4706fa 0xc9c14085c50d6a 0x106c0118b950282 0xe4c1f285f6823b)) (q (w 0x37408e8037127a 0x115a08ec6f50dca 0x350c0b38189168e 0xc2c0038b95068e) (w 0x115c084827e82ff 0x350c0b38b4715a6 0x2e540bf804f0322 0x474295858d0872))) (q (q (w 0x8c20d81410616 0x6440a881668283 0x4742958b950282 0x24cc02140238046) (w 0x8a08ec04f0cee 0x2442ca40238d06 0xff4011860b0283 0x5fe01186050c1a)) (q (w 0x706230846d0c21 0x14ac0488513060d 0x8ae011861b0c32 0x184426680230691) (w 0x3584304822b0006 0x35a0bfc02302fe 0x70420d40fb81f6 0x5fc01b80911606)))) (q (q (q (w 0x8c30480230c16 0x22ac22681ac82ff 0x20ac028837f08c2 0x18220d6c30f0992) (w 0x184c30c852b0832 0x8e0bf80231a6a 0xf520bfc0910e3d 0x106c22985630376)) (q (w 0x6ee06e83bd0046 0x6ec11682f3173d 0xc7c0c041bb877a 0x14e433b86790f66) (w 0x8ae027815e8383 0xef429c81bb0382 0x1ba400282a68377 0x32b41f486430dd6))) (q (q (w 0xed405880470156 0x35c1db801b0086 0x2ac1168b9e8157 0x2c604880430212) (w 0x16246bc817310ed 0x1bc0408075070e 0x24402180d70fce 0xb3c0c441c1800e)) (q (w 0x1c0e08225844a 0x3740dd80b102be 0x1bac00040b1877a 0xbf416b82bd0c86) (w 0x11c1db801b0baa 0x6ec058804301ae 0x20a2000c09101ba 0x23243158bb7052e))))) (q (q (q (q (w 0x1a9c37486770dee 0x45ca80ef036e 0x6ec06e80910156 0x1192000c0b10b1a) (w 0x6000818f0376 0x1fe200dc8cb0d21 0xd7a023c5890336 0x402380911196)) (q (w 0x13dc32d40ab81ba 0x106c17580470ac6 0x4011858d0156 0x2c60c6813c8157) (w 0x147407840a98152 0x249443840ef8b1a 0xf5402b859309ee 0x92c07786bb0546))) (q (q (w 0x163420d801f000e 0x3be05580010046 0x3c62c982a917a1 0x4048893106bd) (w 0x2fa423d82a2831b 0x8c0c6858909a2 0x16220c6c41b0002 0x6341b98bc1044e)) (q (w 0x8c077841b01e2 0x2492055c0ab0002 0xd34077c2eb003e 0x1634055841b05d6) (w 0xc32000c0010046 0x24c2055c6ff0512 0x63600080b70122 0x3741c383850d11)))) (q (q (q (w 0x174463418f82a2 0x1a422283df07b2 0x1c0c4818e80bb 0x1f6405e816104b2) (w 0x63400080b719ca 0xe241cb8b6c816f 0x6260348a811776 0x2dc000809101a9)) (q (w 0x17ac4248b2c8003 0x35c1c9858900de 0x232c36c86771282 0xdc20d8b030122) (w 0x26a431040b78002 0x1ecc5ed804f0cea 0x6b206aca290a72 0xb640fd86990b9a))) (q (q (w 0xb9c4558c3b0086 0x11ca0c6c185076e 0x163422383170472 0x1bc41a088a4831f) (w 0x63437b86ef01ae 0x158c1ea811d031e 0x3541db83b505c2 0x2c0c0488003024e)) (q (w 0x106c05b8001006e 0xb6426340d58046 0x18a2085c2e50216 0x1b641ea82b11a9a) (w 0xbe405b88e70216 0xdc06a80911606 0x1bf205bc41b0002 0x81c4c440d582ee)))))) (q (q (q (q (q (w 0x325c0a383608217 0x232c08ec0b70002 0x2dc01a80df0122 0x332a0c6c001006e) (w 0xdc085419b88f6 0x1c429d86308217 0x1c61ea814719c2 0x17c42fc853b0be5)) (q (w 0x63c0a7807107ca 0xf541db83b505c2 0x244001811d0336 0xd406f8539028a) (w 0x6340008037016e 0x18ba038c0230836 0xf546bc83e508c2 0x1c40a3814f0f1a))) (q (q (w 0x14e406f841b003e 0xdc05b8145006a 0x1832000c0910002 0x8c4000860b0282) (w 0x15c3da40718002 0x7c401586030b12 0x2c0c07480e7000e 0x181c01188cb01a6)) (q (w 0x18442988d610c36 0x182c04886091252 0x272a015c00100e2 0x15641fb82e90806) (w 0xac07180e7026e 0x183c048837b1196 0x358430d860b0bfa 0x25f2015c0010c12)))) (q (q (q (w 0x6043008057870e 0x182430d860b0a72 0x314c30a40b78002 0x173c226853b0922) (w 0xdfc028882b000a 0x17f40118091016e 0x117c6b0861b003e 0xc309830f0992)) (q (w 0x182c30486050056 0xca05bc00100e2 0x2ec02e85630742 0xc30980b7028a) (w 0x186c305801f0b1a 0x1814015815f0c12 0xae01180710002 0x184429a84cd03d5))) (q (q (w 0x182430d860b0056 0x40bf402b8002 0x17601580371606 0x5d429d819b0c29) (w 0x26a450d85fb031e 0xc473861305c2 0x14e4230861100ba 0xac01b86011606)) (q (w 0x1c4305861b0c12 0x604880230002 0x35c119805b0e49 0x9540004023837a) (w 0x16e10588f28057 0x3a440580fb0d1d 0x1c6074801a80bb 0x275a048c4d70b45))))) (q (q (q (q (w 0x2c3205bccd50992 0xfca06fc6911016 0x22425540fb8ad6 0x163400580110596) (w 0x4de105816c823b 0x7f42f581dd0bc5 0x2ac40e44141853e 0xeec22241478aae)) (q (w 0x204559804e829f 0x1354350416d8652 0x19da0bfc6f70d0e 0x2b620c0c67f062a) (w 0x74430e85f504ea 0x156c298837b0fee 0x1cf44d785a6831b 0x63e00082111a1a))) (q (q (w 0x66e1f183ad0889 0x41f1839f1ab9 0xd542c441ad803e 0x6de1de86e709a2) (w 0x349428d81c50395 0x11c26887f70c52 0x7c2c680c30b12 0x1c0db837b077a)) (q (w 0x2e4c3d441bb8836 0x842c481bf0fda 0x1c0dd83d517d2 0x6ee20d83bd0b1a) (w 0x21740decc150d09 0x6fe1bd85850ab6 0x217407482fb0bed 0x111c0df818f009e)))) (q (q (q (w 0x161420d855b059e 0x16240dd81b706f6 0x18820e0c3bd09a2 0x101c20481f7033e) (w 0x116422585cd0fba 0x156c0de81bf0bea 0x6f60748400833f 0x1a340c788e30bc5)) (q (w 0x3a40de8a330d12 0x704113819f009e 0x6dc245845f0836 0xef426885890376) (w 0xef4268858900b6 0x11ec28281b080b7 0x106c02d82a308ea 0x8c064405b8376))) (q (q (w 0x3a45f4858907aa 0x106c1de833f0d02 0x2e9a011c1bb00b6 0x14a42ef405b800e) (w 0xaa4289847500b6 0x350c5e88d410b12 0x8c13480f1164e 0x1882011c3bd0836)) (q (w 0x2cc42740c9809e 0x8c0cfcbc10cb6 0x2ca011c3bd0b1a 0x33cc2c686d909a2) (w 0x8e01183bd01da 0x5542c4818f0bf1 0x1adc36b872909a2 0x2ce19f86e719d6))))))) (q (q (q (q (q (q (w 0xf5469189770041 0x8c1de833f0186 0x341a010c41b000e 0x16242688be909de) (w 0x8c1de801f0042 0x16c2c440218836 0x106c0108269164e 0xef42c6819f077a)) (q (w 0x99c0c785e28043 0x7c06d84e680b7 0x17dc21384f48187 0x1b402d80c30422) (w 0x16142ad82cf088e 0xdec0108035077a 0x400f81450336 0x30e01181550836))) (q (q (w 0x36e13b835304cd 0x63c2fb842710cd 0x66c06d815500b6 0x2cc000801f028a) (w 0x8c0108035077a 0x3c08e405b8836 0x84061822700b6 0x16142ad898a80b7)) (q (w 0x2b62061c37b077a 0x1a240e4826d1032 0x1ad428980c3044e 0x8401a855b00b6) (w 0x5140cd83bd0166 0x1634000801f0046 0x341ba405b8836 0x32fc0d680a70b5a)))) (q (q (q (w 0x1b3400e8d230d62 0xd40a2833f00b6 0x106c1de80230042 0x103c4d7814e801b) (w 0xb4c0cd847d0dca 0x13445f486bb0546 0xef420d801f0002 0x8401a80e9028a)) (q (w 0x144c100401d8046 0x350c5e88d410552 0x742c4800d01e2 0xdec1de85850836) (w 0x252408a80b8801b 0x198c67b8589044e 0x341b98bc10cb6 0x8c0108035077a))) (q (q (w 0x1bb40c78588801b 0x33cc36c84cd09a2 0x1afc1268c7101da 0xef420d8023001a) (w 0x763b78000801b 0x5ec010c01f0f19 0xc944a940238002 0x8c1ea801d040e)) (q (w 0x265a02dc41b001a 0x2372053c58d0e5a 0xd40748207064a 0xf5405385f500b6) (w 0xdc20d801d0046 0x6bc285405b801a 0x3401b858d0526 0x17d412d850e814f))))) (q (q (q (q (w 0x8c00e8bd1014e 0xdc02d8c630836 0x30a43c6405b801a 0x420d801f001a) (w 0x2ce0b683d4814f 0x106c2c480370042 0x402d800d1852 0x1a44079869e8187)) (q (w 0xafc5728af9088e 0x163414c825706b2 0x30a4000800d0ab6 0x3a401385f5195a) (w 0x162405380c3006a 0xdc000805b0ab6 0xe43774027801a 0x29c5f480270606))) (q (q (w 0x16c2ad85890a62 0x2374084887a804f 0x841ea8081014f 0x30c01a80e9004e) (w 0x16c2c4841b1852 0x3600680370002 0x23b434084c10cf9 0x9e3b78c4c8043)) (q (w 0x5b402dcc691955 0xd407480a68187 0x19b40248620814f 0x303433d863d0cf2) (w 0x1262fa804301d2 0x1a4a06dc1e50cd9 0x8244c440df81be 0x476251819081e3)))) (q (q (q (w 0x16344cb82570871 0x1ed20a7c00d0002 0x26ec00984f1045e 0x6643fe8209152a) (w 0x224434f416d801a 0xb62aa802c82f7 0x5ea0c7c3ab0579 0x14ac64f87bf022a)) (q (w 0x1494124821d0322 0x4ac09880cd148a 0x13402a8a95039a 0x32c4f08927010e) (w 0x40af816f0f36 0x106c003800d0b1a 0x1360ed856f0332 0x106c00f830505d5))) (q (q (w 0x13402ac199001a 0x2a40e4404d82da 0x8ac07487730086 0x134066c41b001a) (w 0x4c60a08a128257 0x13944d784bb0b4d 0xa7c0a381f9170a 0x10e40af801f051e)) (q (w 0x3419881310b1a 0x409585890836 0x50618d86a48263 0xc09585890262) (w 0x2ba095c00d0836 0x1ec03f823b04c6 0xd8c55988ed176e 0x8ac2a585110e8a)))))) (q (q (q (q (q (w 0xb3c16f825508fe 0xcc208841307aa 0xf8c222892507f2 0x7c2c680030256) (w 0x340af816f0f36 0x173a03dc41b0002 0x233400c844f000a 0x2fec455805103a2)) (q (w 0x2b24397871b0e52 0xf540c1800d0dee 0x1620d84530f36 0x1ec00cc45308c9) (w 0x14427b82ea80a3 0x146006858d0836 0x3404780050d41 0xa340c540058836))) (q (q (w 0x1a2434f826f053e 0x302203fc6950c7e 0x114002807f168e 0x39c438822f0026) (w 0x11c65580d301c6 0x10e403d80510b12 0x106c003800d0b1a 0x114c0d540058916)) (q (w 0x1603d80050f36 0x32a2022c1f30b11 0x3a406680d70912 0x106c00680050456) (w 0x2eca028c02b000b 0x16242f180690412 0x1d40e48cad168e 0x10c654806f0102)))) (q (q (q (w 0x163427f89af01ae 0x7c00283e3088a 0x3a40af800102de 0x106c00680510456) (w 0x401b8414800b 0x23b43238c0c80a3 0x1440bf85f5189a 0x1622028c005006e)) (q (w 0x13c0748cab003a 0x1420d803700a2 0x3401182ea803b 0x1400e80518836) (w 0x340038224800b 0x90411540078836 0x57c002858d000e 0x2f1a00ec00d0836))) (q (q (w 0x8ac29c80e902d6 0x49c00e8589000e 0x3420d815f000a 0x57c00380d8803b) (w 0x3420d801d000a 0x740968b94803b 0x106c0af80070456 0x30ba034c005001a)) (q (w 0x1c115801d177e 0x14006841b02be 0x106a00ec0690b12 0x162405980238046) (w 0x106c00e8037029e 0x2a42c4401d800a 0xccc2c28003164e 0x57c003822b01d2))))) (q (q (q (q (w 0x106c00e8051000a 0x4dc2c44069801a 0x57c00380691782 0x3400e82eb00a2) (w 0x132002c0050836 0x1a4200ec00104aa 0x1714115404d9472 0x1a620d879b001a)) (q (w 0x47c08a828909c1 0x1e6c2958c9f0f7e 0x1fe3848a5a80f7 0xc0a0807b08c9) (w 0x742c4800d0836 0x4034825500d2 0x1c6c4668728803b 0x86a034cac90e5e))) (q (q (w 0x12d4243407b803a 0x163421c88b3003e 0x420d83e1001a 0x17bc23b85f6811f) (w 0x1401d8d2302aa 0x104429281b48153 0x41a057c41b001a 0x2be05784450732)) (q (w 0x1a5a059c36714b1 0x2c52066c6ed0706 0x33607480cd0326 0x178a015c02b00f5) (w 0xec18481550b86 0x13dc0788b7f18e2 0x11141fc858d1312 0x7c000807b07c6)))) (q (q (q (w 0x3342c48005028a 0x106c015800d0456 0xa24059403b803a 0x116c10a804d046e) (w 0x14441b1832f095a 0xec2de8745036a 0xfe406681830b12 0x26bc176822b01d2)) (q (w 0xf8c222858d09fe 0x51400f800100f6 0x2f64006815f000a 0x106c3cd801d0056) (w 0xf545408d06803b 0x104401584ff003a 0x163403d83e3088a 0x140a2801f0002))) (q (q (w 0x76006841b02be 0x162402a8b1d0cb5 0x106c00e82eb09a2 0x33d40a9402b801a) (w 0x34175801f0006 0x2c742c4403b8836 0x341c01d8bc10cb6 0x7417580050056)) (q (w 0x412a841b001a 0x7b426e89cc8057 0x2afc15c80a108d2 0x169c108806b09ce) (w 0x26bc13e803b888a 0x1634001843302ce 0x140a2801f0002 0x106c00682eb02be))))))))) (q (q (q (q (q (q (q (q (w 0x13626885890992 0x11d40da851119ad 0x111410884e7082e 0x55404785ef00ab) (w 0x13467b865b0cc6 0x7c26884cd0b12 0xbac2c28005028a 0xc9c2c6802b09fe)) (q (w 0x13620d801d001a 0x2c9c4d7803b0b11 0x42c680030866 0xbac0028145003e) (w 0x15201dc41b001a 0x2f0432d8589011e 0x1343738d070076 0x140a2801f064e))) (q (q (w 0x74175858502be 0x3401584ff0836 0x7417583510b1a 0x106c00f800d0b1a) (w 0x14e40938190803b 0x57c00e80070456 0x1fa015c41b001a 0xf241f983f513b2)) (q (w 0xec084838c8077 0xc0748c71030a 0x74003822b024e 0x1420d800d02be) (w 0x26bc25e81d505da 0x740af83f90826 0xee006841b0006 0x2a2026c1131161)))) (q (q (q (w 0x111c09b80f10056 0x106c0af800716b6 0x156015801d001a 0x7c02a85bd015d) (w 0x106c0af8005028a 0x22a02ac02b001a 0xb941dc88dd07de 0x3a429c8c710af2)) (q (w 0x57c00e80070456 0x204002841b001a 0x1c540b2820280d7 0x1d0c38c87070d5a) (w 0x163446e810900d2 0x20429c81870056 0x8ac07480550b12 0x340af801d000e))) (q (q (w 0x1d0c5bb40698836 0x164176844700d2 0x7c22283f9135e 0x14003822b028a) (w 0x1ac47b858d0872 0x7401580550b12 0x166006841b02be 0x1c1c376804d0765)) (q (w 0x239c23082e305ce 0x22cc18e80e911ba 0x10e400080590776 0x20429c81870b1a) (w 0x74003822b01d2 0x162420d800d02be 0x2ba026c02b00aa 0x51420d801f001a))))) (q (q (q (q (w 0x23dc6834055800a 0x1542de804d07aa 0x106c0af80050056 0x1d1a015c01d001a) (w 0x16242a58d6d04e2 0xb3c4d7803b08fe 0x8ac07489250066 0x41f18445000e)) (q (w 0x1940028145003e 0x740af802b0b1a 0x1622019c00d0836 0x68c145810500d6) (w 0x263c2c6848b16fe 0x340af801d182e 0x401583e3088a 0x106c0028145003e))) (q (q (w 0x8ac29c843b0066 0x106c00e815f000e 0x85c4964033801a 0xcc35d83d51a0e) (w 0xac1f184450822 0x140a2801f0002 0xae006841b02be 0x9f41088297007d)) (q (w 0x51400f80010006 0x106c00682eb000a 0x4dc26885890992 0xbac003858d0872) (w 0x13442c4841b001a 0xcc07781368067 0xbac00384d10b12 0x3492003c41b001a)))) (q (q (q (w 0x16241c68211151e 0x51400f8001164e 0x106c00682eb000a 0x106c00682eb11ee) (w 0xac19980071a0e 0x106c0af8005003a 0x1442324001801a 0x401b80350a72)) (q (w 0xdc0534007800a 0xf540a785890102 0x400281450046 0xfd2000c0070836) (w 0x87a002c335067a 0x278c395400787b6 0x34240cc897d00de 0x137c37a894b0d3e))) (q (q (w 0x1bc242400d8a4e 0x1a1a00fc13f003b 0x141c883ff0342 0x642011c13f0086) (w 0x1efa006c55b001a 0x1bc4f1402b822a 0x6640f185e3027e 0x1c02019c69318ee)) (q (w 0x2b44636403b8002 0x91c57b403f8fa2 0x1bc03a89e30be2 0xfc0cc803b027e) (w 0x36006802b0066 0x1624040802b027d 0x252a006c465001a 0x34015c25f068e)))))) (q (q (q (q (q (w 0x1a9c3c786f6801b 0x3600686e90d22 0x149c1b68b470e5d 0x1a1405c872e8067) (w 0xcc097403f8d6a 0xeec2ac40338286 0x1104221804d87f2 0xcc0a2826506e2)) (q (w 0x25a028c001001a 0x1560ed856f168e 0x13c187865304d5 0xc02a8c6d18b2) (w 0x1da429c87bf1a12 0x64400680510006 0x3402880030ed2 0x26bc1a386d280ab))) (q (q (w 0xdc42208443130e 0x1540a28265040a 0x3402880030ed2 0x156c06240518002) (w 0x54454d860a80ab 0x435386bf049a 0xc4c0288c9e80b3 0x1bd402a80030ed2)) (q (w 0x3600680510d4e 0x160438183910675 0x37c08a801e80a3 0x38202ac4d10b12) (w 0xffc19d8cd30226 0x1a7c33686a10a26 0x160434986950c7e 0x8840d340658b0a)))) (q (q (q (w 0x160419d83ff0d0e 0x19e2034c1150b0a 0x45403487050172 0x1ae1ff833a80d3) (w 0x14403481970d51 0x160402a8065022a 0x6642864051801a 0xfdc1a180ea80ab)) (q (w 0x45402a803501d2 0x1441328d2906f6 0x3426885890b02 0x2c040e140518002) (w 0x2a6c4e1862280ab 0x1ff434f86a100aa 0x7ba02ac0010332 0x3402032c1990132))) (q (q (w 0x1545a380650422 0x13442c481390b1e 0x1560008051001a 0x1a3454d83950c05) (w 0x329455540658002 0x1a8428980650c46 0x1604344869f0cda 0x19602a8051001a)) (q (w 0x241a01fc115007d 0x1614003804f0442 0x181454d862480d3 0x19bc35b819d0f72) (w 0x19401f80690d46 0x144006858500aa 0x34dc346403f8002 0x84422083d107f2))))) (q (q (q (q (w 0xfc0a2826506e2 0x34268858900a2 0x2d1c6a1403f8002 0x1462b7803b08ae) (w 0x144336805d0d25 0x15600684d1007e 0x160433c806b0d0d 0x14402a811509aa)) (q (w 0x14600684d1007e 0x13240288003086d 0x29c2028c03f001a 0x15666a825304a2) (w 0x29e436485d105bd 0x15400182d506e2 0x1440a28265040a 0x13442c484c9007e))) (q (q (w 0x3372006c001001a 0x1a9c1ab803f80b2 0x2d1c373400d801a 0x34352868f00a3) (w 0x16618f867880ab 0x1aec4eb8a9b05a5 0x3aa02ec00102c2 0x17402a406580de)) (q (w 0x7c2c4400d801a 0x26c34d40559afa 0x137c035c68f00d3 0x19d405c86e680f7) (w 0x22e261831280ff 0x1a2047c0ed0321 0x34347869f0a4e 0x15c02840698ab6)))) (q (q (q (w 0x2e4394406980d2 0x1a403d81150d02 0x137c04d800d0ab6 0x45403f855b00d2) (w 0x156c006806900f6 0x3b406286f480d3 0x1a62ad800d00d2 0xc3203dcb470e51)) (q (w 0x34004407f986e 0xc0a04bc00100d2 0x1a44eb8cdd0986 0xb9c1744099812e) (w 0x112c2e681f7048a 0x3cc0d481d10372 0x1a7c3508513062a 0xdec34a863f0d1e))) (q (q (w 0x111c28284f48143 0x131426185890a86 0x156c006837b0606 0x182a053c097092e) (w 0x934054cc7116a6 0x1a40a880a70d7e 0x219a04cc0010132 0x2840c884c30a0a)) (q (w 0x3b40ec40a1892e 0x25c04c80350142 0x1a42ad800d08be 0x25e2ce803480d3) (w 0x2662f18b530c05 0x1ac42ad809b0d49 0x1a6006806906da 0x1622050c00d0275))))))) (q (q (q (q (q (q (w 0x63c45540a7890a 0x14ac372870306b6 0xcd2057cc9f0f7e 0x130c02a881103a6) (w 0x1a5431f869306b6 0x7c0f3405580ae 0x2bc02a87e71986 0x23c01d8768803f)) (q (w 0x3fa00fc0af003e 0x19b404d805581d2 0x130c16680690d3e 0x1a4050801f015e) (w 0x28400f835d001a 0xc4a059c00d00d2 0x3b437a867700aa 0x34057801f0166))) (q (q (w 0x1efa00fc0a100d2 0xa24373405580ae 0x2ce347830d015f 0x114202ac0a100aa) (w 0x3417580550006 0x64202ac069003e 0x341758055193e 0x1a400f80030ed2)) (q (w 0xbac00187690096 0x7e0068069003e 0x1622025c0690075 0x1ec34d40558ae6) (w 0x151c0d984948143 0x1ada05cc6ab0d52 0x2e400186af13da 0xbdc13785cd089a)))) (q (q (q (w 0x22ac03e807901c6 0x1a422f856f12fa 0x1ac434486a70c82 0x1a2421e800d003e) (w 0x34a200fc01f0d4e 0x1a4102868d0132 0x400f815102aa 0x1b4c5a9828080f3)) (q (w 0x81429587b7199e 0x1f6000815502b2 0xce2004c0010011 0x10a43f48589003a) (w 0x4544eb8cd5061e 0x2d4c309401d8ac2 0x6643fe815104fa 0xacc06540998002))) (q (q (w 0x34c117824e8173 0x20c04280eb0b82 0x2e4242806f168a 0x2400e81990132) (w 0x45401d807d17a2 0x7c034820500f2 0x2bc660401d801a 0x16240ff88530852)) (q (w 0x45401d8009003a 0x1a400680790ac2 0x2a466e4009803e 0x1a410280090d7e) (w 0x26000801f02a2 0x275c12f809b0dfd 0x1dcc034800d0006 0x1dcc228401d803e))))) (q (q (q (q (w 0x2400e800d17a2 0xd1a004c01f02b2 0x1ac402586af097e 0x34004897b0d6a) (w 0x36000858e8013 0x10c200ec7850b11 0x12e2ad801f8012 0x2a62011c1150045)) (q (w 0x252433182890c76 0x2402588030242 0x18bc54d86108097 0x2a6c1a540698002) (w 0x12c00380010dae 0x12e3628068800f 0x7a034c0011339 0x156c004800715e6))) (q (q (w 0x1c2a7801e800f 0x1a7c5a38006803f 0x7c004894880f3 0x12c26686ba803f) (w 0x407a81231536 0x1e45c3801e80fb 0x2467b4007800e 0xec003c0070066)) (q (w 0xce004821a803f 0x241bc80070e01 0x197203cc0010066 0x2400380330076) (w 0x25f2003c079168e 0x642002c6a5000a 0x33f44bd801f1586 0x12a003c009000e)))) (q (q (q (w 0x52c427805d099a 0xac003401f82a2 0x1c0ac80091006 0x7c00482b68057) (w 0x1c004802b0f36 0x1c67b8032800f 0x1e6c21540078012 0x9442cc8bea803f)) (q (w 0xaec2c7402b84a6 0x1e649280068067 0x11ec49b80330935 0x4003801f00f2) (w 0x1e41a782d10e9a 0x1ec2019c01f0056 0x20e40a83db052a 0x20c0998109051d))) (q (q (w 0x312414e81d70b12 0xe6c10b83dd14f6 0xda41b78389072e 0x7c015803300f2) (w 0xae003847b123e 0x178433a8c270125 0x1e61ad80a08067 0x1e4041c0b30dc1)) (q (w 0x1a4c055870480f3 0x24e08d86a0810b 0x15c03f40998d22 0x1e4041809900f6) (w 0x1ce43474057810a 0x20e514808a80ff 0x22a02bc02b00ad 0x1b9c08d879b0f66)))))) (q (q (q (q (q (w 0x1e603c811b0e52 0x1e436c80830de1 0x2ff402b802b0f36 0x24a015c01900ae) (w 0x14dc0c8405780fe 0x15e02b869080f3 0x2d203fc3a901ad 0x187c2c44083806e)) (q (w 0x10c2fa8cab02ea 0x26a4343408581d2 0x13c33f808b8c42 0xc04286770cea) (w 0x20e01b8083010b 0x2be42f1868d01c9 0x31343f3817505f6 0x404180e911da))) (q (q (w 0xc8427689128107 0x1884049c6770d0e 0xdc3368191024a 0x18a2041c0830f36) (w 0x21204cc6df021e 0x1712041c0370106 0x95c01140858f36 0x19d433680530c02)) (q (w 0x21463f86790cee 0x2032011c083006e 0x254409405382ee 0x1b6c26186fe8107) (w 0x2a6180868e8137 0x3ea055c4210d41 0xdc33b8c2706f6 0x321c1e282a4815f)))) (q (q (q (w 0x2bc07480371152 0x6a059c0230b02 0x2bc07480b31016 0x6e20e80230b02) (w 0x8c265870102ed 0x1a1a057c0010036 0x107401b867700b2 0x31343b7868280b3)) (q (w 0x16602c80af01d2 0x132c3b780170c05 0x1a4406d803b0d32 0x8c01b80590d3e) (w 0x17d200bc01b083a 0x134402d401b8ede 0x18843dc868680b3 0x197c26a80ec80b7))) (q (q (w 0x8c0548023006e 0x1c143dc862c815f 0x6742c4860d0ede 0x19e4374870309a2) (w 0x8c2c280370db6 0x49402d40b3802e 0x2cc01b86850cee 0x35c0378aa480b7)) (q (w 0x13546558cf30b12 0x16c057802301d2 0xe54013860280b7 0x144c01b866d01d2) (w 0x1a3c26885890d42 0x9e011805b0d3e 0x16e00087010105 0x33cc22b84d50bbd))))) (q (q (q (q (w 0x5c013805b0006 0x16200bc023006e 0xa841b24027806e 0x2bc01385890b1e) (w 0x9e00080170046 0x132c240856301a9 0x2f340ad4059806e 0x95c5a48b0313aa)) (q (w 0x8c01b8059041e 0x5e00b80af004e 0x42c48701164d 0x9e17780168047) (w 0x14e40974059806e 0xdc0f4801680b7 0x1663cd80588107 0x3a407581e107f5))) (q (q (w 0x16426280ad0aae 0x162401b8017006a 0xdc02d8034815b 0x25e01b809680b7) (w 0x202c34d80ab0d25 0x20c04b869f0d22 0x95c0b84083802e 0x2b400b82af0106)) (q (w 0x2ae5d880348107 0x2b644b841f1195 0x3b405580bf087d 0x20c02d8037028a) (w 0x188a02dc001002e 0x20e0a281490c3e 0x16e02d80a90779 0x202a04bc097002d)))) (q (q (q (w 0x1c401a40ab84ae 0x1a4c2c880ab006e 0x632038c017012e 0x1a3c4d786a105ce) (w 0xeec1788797087e 0x51422f88cb0772 0xdc01a80e90a72 0x1a441bd86950d1a)) (q (w 0x5c04b805b00e2 0xdc42f1405b8002 0x1624107808307a2 0x18603086fc80e3) (w 0x182029c55f00a5 0x14c2c485390072 0xe601b8017006a 0x1bc041c0b103e9))) (q (q (w 0xe402d8700812f 0x132431440398002 0x187c04a8061029a 0x51402c80390e02) (w 0xe6000805b002e 0x55c2f183e518c1 0xe601c80170d26 0x1662fa8d6d1a35)) (q (w 0x2f4401b8769004d 0x9e01c805b0006 0x1d146b680990db1 0xab454d83f90bea) (w 0x30cc01a858901d2 0x5c01c8027006e 0x347464b40958002 0x26bc6458069153a)))))))) (q (q (q (q (q (q (w 0x40a2840501d2 0x30cc04a805914f2 0x5c01a80e90b12 0x16601c8037004e) (w 0xafc2fa80651091 0x51402c820f0c3e 0x5c01b803501d2 0x402d8701004e)) (q (w 0x174453c82de80b3 0x2ab42fa834f05aa 0x1a443468c6f1ada 0x1c400086990d1e) (w 0x16434680270006 0xd4074805b0072 0x401b8017028a 0x9e62f812e802f))) (q (q (w 0x1dac01cc03701b1 0x9a029c053002e 0x14c3808017006e 0x4542a880598002) (w 0xdc010405b802e 0x8600b805900b6 0xe202cc0170071 0x2b438040398eea)) (q (w 0x14c02c8551022a 0x8401a80e9002e 0x5c01c8001006e 0x6c30b40219806) (w 0x25c06b401b806e 0x45400d8539041e 0x309a00dc8ed0042 0x1dbc0244039806e)))) (q (q (q (w 0xe402180371606 0x14e42b9401b8036 0x2a844be40398b12 0x6c2c480390cee) (w 0x42a00dc03701aa 0x1d3a01cc01b002e 0x30ec3f34049899e 0x10c01c80e90b12)) (q (w 0x133c013404381d2 0x10c38085890cfa 0x6c01b80170072 0x71c4bf401b8002) (w 0x5c01b820f057e 0x8406a8055028a 0x6c01b801717b2 0x162402480588043))) (q (q (w 0x9e00b80210216 0x20401b8aed0279 0xd40748bd911ba 0x42c2c48027006e) (w 0x120c00d80170042 0x5c03c401b8002 0x5c4a4801b006e 0x6e00084830036)) (q (w 0x102c01b80e90cd9 0x5c34b868f0d22 0x1a1a013c59d0043 0x9c33e8675005a) (w 0x5c01b8c5f0042 0x9e4558cf88043 0x862010c0210075 0x84228402d8002))))) (q (q (q (q (w 0x5c3b5803717b2 0x2a6c34140218042 0xe60008175080a 0x28542c4820f0105) (w 0x8401c801a8087 0x84016801a8073 0x17d401b832a8093 0x10a024c0490072)) (q (w 0x3a446e806f005a 0x5c024803517b2 0x17d4010801b006e 0x23b401940178072) (w 0x17d400b814502fa 0x5e00d80370072 0x7ca00dc1150d7d 0x1d42c485e7041a))) (q (q (w 0x2c00880891ada 0x237435d806f001e 0x1a34339801b01d2 0x64200bc037002e) (w 0x46c33b401b8cbe 0x422140218d0e 0xce0008440805b 0x217a01cc001106d)) (q (w 0x454d40438002 0x14e00080e48093 0xf4202ac00116d5 0x420240598002) (w 0x6000826480b7 0x1622032c20d0b11 0x6642c4406983de 0x1d64e6858880e3)))) (q (q (q (w 0x2b9a03cc7910b11 0x12642c4408383b6 0x2563da85888113 0x162204bc1db18d5) (w 0x33c2c4409996b6 0x10602085888157 0x8a023c1db008d 0x5c003402383b6)) (q (w 0x2be00b897a815b 0x18a058c0170239 0xc0c66e40b38f36 0x2e60b98052816b) (w 0xaa03bc53900ed 0x2fe00b86891292 0x72435b83ff0009 0x1600b86a90d4e))) (q (q (w 0x18c67c89190cc5 0x1e6c05f8221000a 0x1601d80170146 0x133431480490c11) (w 0x244c313804b8096 0x306c371807d19f2 0x2144a482210cc6 0x1601d800500ee)) (q (w 0x1a9a004c0170012 0x1400b868900da 0x5c015868880db 0x1f600b8d2900ef) (w 0x2cc02bc0570d25 0x34404880148147 0x26c07c87c502d2 0x1e6c00b80a301da)))))) (q (q (q (w 0x14cc047401580ae 0x5c3e2833680af 0x2d40ac809a811f 0x23e00a8017011e) (w 0x1f2048c3ff0535 0x2f2203ec68f09a2 0x1b440a819112ba 0x9640818101026a)) (q (w 0x15d453983770776 0x77c1618217039e 0x12dc4798bbb05fe 0x5448f847b124a) (w 0x243cd823f002e 0x64200ac533000a 0x14cc3cd80170f8a 0x1ae3cd806a80db))) (q (q (w 0x29cc09a810106ed 0x73c2ba816302ba 0x23cc5dd82ff042e 0x23c48f847b124a) (w 0x2400b8015028a 0x14cc0354015800a 0x18c48c80f880d7 0x1e6c035822100ae)) (w 0x5780da 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,132504037228577),(1,129208120254578),(2,129208052826167),(3,16644571322),(4,136355213951031),(6,250),(10,1058469070217568311),(11,1581242),(12,126456320344096),(13,1080963974315294774),(14,1040455772025577518),(15,12483190894),(16,819708463864528928),(17,7651319855),(18,35737282281489),(19,1035888941150240790),(21,8265006138412298149920),(22,123709555343520),(23,64878904205359),(24,126452025417838),(25,123709823778976),(26,12214255649),(27,1581239),(28,1532018),(29,1925234),(30,15435980910),(31,132504036786209),(32,132506923089966),(33,1925307),(34,96768432914478),(35,864793390485987360),(36,1085491218274820249),(37,72846267147471890405359640),(38,995414822378758177),(39,123707273224246),(40,42885316042784),(41,9187491965286881665169),(42,9187564039927376658592),(43,131953878523959),(44,8892344067806392090784),(45,9187564039925631549597),(46,132504036687905),(47,16846184635),(48,128657893703713),(50,106114751537198),(51,864774695634198560),(52,96768433111086),(56,127005875298350),(57,123158188228641),(58,7158129427602614665262),(59,1008908578494824480),(60,1044962122311065646),(61,1080925487582634016),(62,123157785034799),(63,508960089508675598),(65,9187564043226314096687),(66,12483149879),(68,1058449279075696686),(69,6715317463202126225462),(70,68727396524142),(72,5050916748228279694517825171841056),(73,6715150834411812339741),(74,1040432131183132718),(75,9261310487121888722991),(76,129207784398894),(78,126452025442351),(79,6862846396840845164654),(80,1080966172667027488),(82,1035908187906162807),(83,127005875093550),(84,131953878491194),(85,9150643509287042613294),(86,2031802),(87,12483256384),(88,8855473085557649621056),(91,1053965470992818209),(92,1121520015293784209),(93,105563317993505),(94,107215269855265),(96,33247858381870653994434574),(97,1013412182953943072),(99,1121528813870399603),(100,123707272380444),(107,2147663886),(121,4612235524110098907227),(123,2231312671915702632257777576329230),(124,16107143279),(126,136355146301555),(134,50029926785046),(144,126451287072861),(148,819690870269198368),(158,64874877337622),(179,128655746261056),(188,837753097937174575),(192,8633895950355446489142),(195,531454995753885718),(196,616566985868020706660530135154),(200,8188248174),(202,131956831895584),(210,8188125263),(258,105563586183201),(265,1035951072483262497),(273,131949583581231),(276,1117024659453141020),(282,549504033309073455),(286,247613398214215838445227622410),(289,50029926785038),(294,105563585986593),(297,129208120270962),(308,15705333875),(313,1058448728984363123),(315,1116998271174115361),(321,138003944464498),(323,864776895597092923),(328,132503030603822),(341,1117024656701653102),(346,7718420587),(353,16174686254),(354,1126006572424060974),(355,12550758446),(366,66524816048160),(378,7084252321034669391886),(385,7718420571),(390,62126769537056),(394,563013182521303119),(437,292766965087731744),(448,9150666051479267237934),(453,1058448727105191982),(455,9187564043226247241842),(462,1116992771334234222),(465,100066028052534),(470,9187564043225978830963),(478,942190),(493,105565599793213),(529,1121523865396904051),(533,8188223598),(541,15704440942),(553,126456320417824),(555,128655343607866),(558,7919788133),(562,12483215470),(563,12483149927),(565,67078128787503),(567,1117024664487215270),(572,1058472918306521134),(587,16643973235),(589,127558852821201),(595,4888645093211510583189242364878991),(604,136347428741198),(620,37783101264017565820608544),(621,12483256435),(623,136351656632435),(645,9224218816401273864307),(685,1007731),(689,1121528813870391410),(695,127005874454574),(748,1085491219483205826),(751,128655075172406),(797,563016481593065532),(813,15705358447),(817,15436054639),(846,5608458752491461664792),(881,126454038650904),(943,68727195000861),(955,123158188392481),(973,1523835),(976,707150362641645626),(1004,105563586494497),(1009,1080966173405634672),(1025,126458870489184),(1087,837755302799065120),(1102,4501523526772257841178),(1107,1121528813870252208),(1125,63228026224662),(1134,30238314774542),(1141,58033051536480717282738208),(1142,3691249690),(1143,4612235520809952845850),(1145,1121528814138876080),(1155,7919296562),(1167,136905372786883),(1170,136905372786896),(1175,75264524660127665011499202),(1188,126456320352314),(1193,102265050628110),(1201,1053922586415644778),(1212,43433863675929),(1214,50031738748942),(1234,864776896872423488),(1236,563008783400951837),(1251,123158188490785),(1253,2028466290842674116884622544617478),(1259,123158187851809),(1273,132504104689824),(1290,9664061455),(1292,508942496047685664),(1303,105557411618831),(1348,105563586428961),(1359,1080963972637270070),(1360,100059182391311),(1368,62126769430560),(1392,32437740740622),(1400,10469466139),(1423,128657893744736),(1427,15704383535),(1442,127008760971407),(1443,68723839295520),(1444,1121528813869990059),(1482,1917051),(1504,15435948079),(1512,16108044399),(1524,16107036719),(1539,864726316786909198),(1541,864793387331870752),(1583,126456051982451),(1585,15704481907),(1591,102258474082319),(1607,1080969473349779503),(1642,1053965470992777249),(1650,123158188458017),(1653,105563586265121),(1657,15704383578),(1659,126456723005504),(1660,15435948122),(1671,10201284631),(1682,842259452384034894),(1688,1117015860943790113),(1691,63228093358139),(1697,15704490095),(1705,1116976278525190177),(1706,10201784459),(1726,43433863675930)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576592 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2402b82c311e5 0x11c0c84063800a 0x5c299879b00c6 0x24bc211805480c7) (w 0x51402b891f08f6 0x14004801500c6 0x5c60540058076 0x145e880848013)) (q (w 0xdc41488058802b 0x1432d808480af 0x18e0248a8880b3 0x2c7c22b809119e5) (w 0x1400b8d4302ce 0x2b40428059002a 0x2140028017016e 0x1b613480c680d7))) (q (q (w 0x164056806b0ac6 0x1362002c005002a 0x19e4343867707fe 0x5c337866d0d02) (w 0x9546aa4015800a 0x35c4be8d0e80b3 0x21657085fa80d7 0x5c356852f0161)) (q (w 0x5c12a8ce4811f 0x136c23c808e8123 0x5c0154015802a 0x2a204dc015011f) (w 0x5404d80f9168e 0x1fc35240158076 0x1ac43548017145e 0x5c0158015002e)))) (q (q (q (w 0x1ada00ac01517d2 0x1ac435286a911d6 0x545e880170056 0x1a3c143836a802b) (w 0xa0c5a2402b802e 0x25603880a7012a 0x5c3448a2f05e9 0x6e002801a8137)) (q (w 0x5400b80b907b5 0x2a426180508147 0x1e6c00d856f08ca 0x6c2b780a1032a) (w 0x88c00dc79b032a 0x14600d8235015e 0x2860ca80030029 0x14602884db172a))) (q (q (w 0x88c5ca87e30141 0x323a00dc01b00a2 0x24c00d40518172 0x5402786210cda) (w 0x13c0454093800a 0x24c001867f0cee 0x65400a80050cea 0x15bc051830c8007)) (q (w 0x13e0568003032a 0x21a00dc5310035 0x254053802900b2 0xc006801b009e) (w 0x26a001c0ad032a 0x31bc4a9401b8172 0xa45788d7c8053 0x2e400d81ff0056))))) (q (q (q (q (w 0x6e00a80ad0006 0xa64bc80810109 0x95450a806b02f1 0x5405680c30012) (w 0x1ac2001c0030036 0xc34d801700f6 0x286414486d68007 0x1a8c34686cd003a)) (q (w 0xc16782c90ce6 0xe0028017032a 0x5602982550fb1 0x2b400b82550175) (w 0x6e0028003006a 0xc00ec0910069 0x6c00a80ad000a 0xd40568145002e))) (q (q (w 0x1a00ac0050006 0xd400b80bd04aa 0xe00a80050006 0x5c67280570175) (w 0x1ab200ac1450006 0x6e00b8cf708ce 0xec67c81211a6d 0x23c32d89491006)) (q (w 0x1d7c67c401b8036 0x196c025803b0cc6 0x3d4001801b0032 0x1b8c06e80268033) (w 0x114c00c84651292 0x2604780088033 0x1a7200dc01700cd 0xa44bc80c10172)))) (q (q (q (w 0x2e42f440278102 0x5e4013887f004a 0x115a00dc0ad0036 0x19b403b80710082) (w 0x19ba012c003000a 0x9e00280170ade 0x1e4038804104d1 0x9401381290053)) (q (w 0x96001847b000a 0x5c5178017180d 0x2b400c802500fa 0xac023808e8057) (w 0x640568017004a 0xae1618002804b 0x177c5a4807100d1 0xac453849b04a6))) (q (q (w 0x11ec0028027011e 0x8c004402b8006 0x6405680250056 0x14094866c8013) (w 0xc23d8029004e 0x6a012c0c30047 0x8c0128255008e 0x2400c80ad002e)) (q (w 0xe3c2ec89248037 0x6405680090036 0x95401a40098006 0x240568015000a) (w 0x545e0801e802b 0x1400e8008802b 0x24bc1d64005815a 0x31c134800500aa)))))) (q (q (q (q (q (w 0x2b423d8009028a 0x2002c003002a 0x84a00ac003002e 0x16c4eb8189034a) (w 0x51400a8005040a 0x5c056879b0012 0x29404f40058006 0x3c008800b099a)) (q (w 0x2600286c50d76 0x14004891f000d 0x984001c0170006 0x1e2b38002800b) (w 0xa004c1190005 0x45c001400b84f2 0x4613d8002801f 0xa00ac2c70005))) (q (q (w 0x143d04017852e 0x6601c8002800b 0xa00dc9f30005 0x3494001401d8086) (w 0x8e2858002803f 0xa012c0890005 0xb140014027812e 0xae14980028053)) (q (w 0xa01cc0990005 0x17c001403b8156 0x11e1c580028087 0x82001c2730005) (w 0x2c0064021953e 0x15c03180ba8017 0x194022404b828a 0x2e540188018808b)))) (q (q (q (w 0x10ea018c01d0cb6 0x6400e8bd109be 0x1aa44d2863a809f 0x19d2029c2dd0d6e) (w 0x1a9202ac6870302 0x15e35786a7062a 0x1740398315007d 0x51400d804b00c2)) (q (w 0x129c4e3805280b3 0xb0c0018041096e 0x11c0128029050a 0xc402780070076) (w 0x4343534003802a 0xe8c07482dd0c4a 0xa14015801701fa 0x4600180150022))) (q (q (w 0x152012c0570d6d 0x137c008821d120e 0x13c00180590006 0x2e00580038032) (w 0x4a008c8ed00a9 0x42009c00f0012 0x4600e80030212 0x8a014c0070051)) (q (w 0x932003c007002e 0x9dc223854f01e6 0xa4003803919d6 0x4a003c0110016) (w 0x112009c0310702 0xc0c46e85eb00de 0xd408480e90292 0x9a400580130452))))) (q (q (q (q (w 0xc003801117a2 0x7c44e89628027 0x4240078009000a 0x23bc126400598c6) (w 0x424002822919d6 0x9a4009838118c6 0x440018031000e 0x1e0258776800b)) (q (w 0x271c148800f00e9 0x1400d804b000e 0x2c0018011028a 0x1c423740038032) (w 0x14021800c800b 0x1a2002c0310006 0x1403880150586 0x10aa001c0310006))) (q (q (w 0x6400e8bd118c6 0x1e00e806c800b 0xc400180050032 0x156c62f809d0007) (w 0xe740f0813c800b 0x156c11140098a66 0x35a005c0030a66 0x2c0418c630012)) (q (w 0x1400e826901d2 0x90c06440098006 0x2e01086770cf2 0x9a404184df08d5) (w 0x2c343854f0cea 0x140018aa1003a 0x1fc35440098012 0x2ac435886a5145e)))) (q (q (q (w 0x2e0018009006e 0x2c38e8be90569 0x92005c01d0006 0x2ac4004801d006e) (w 0x144319400f8006 0xdc39486f11352 0xaac38e86e10006 0x2c007800317d2)) (q (w 0x1e003801d0012 0x1c00e8b270079 0xbc00140078006 0x232004c007092e) (w 0x12e4001801d164e 0x1e00486e7000e 0x260018be90779 0x51400d801d0049))) (q (q (w 0x32005c009000e 0x36001847b004e 0x272c07b832307e1 0x9da007c2e7047a) (w 0xefc6988d530092 0xee422e800d001e 0xdec46581110226 0x61c2ad803f11ba)) (q (w 0xabc02e84d10102 0x14c400180090016 0x14003803501d2 0xc5400e8cd48007) (w 0xdc01f805d00e6 0xcc026802c800b 0x401f800506e2 0xdc00381450012))))))) (w 0x1b5a000c0190006 0x1b2435f8019062a 0x86bb003a 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h15 h43 h79 h86 h92 h95 h103 h107 h109 h119 h123 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have u140 := (R Z3434 u209 209)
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
  have good : Claims4 f s2576592 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1192,Z2333,Z3923⟩,⟨(R u15 Z320 15),(R Z1497 u95 95),Z2690,Z4046⟩,⟨(R u92 Z607 92),(R u98 Z1837 98),Z2948,Z4138⟩,⟨(R Z826 u79 79),Z2100,(R u63 Z3238 63),(R Z826 u79 79)⟩⟩,⟨⟨(R u65 Z115 65),Z1248,(R (R Z2456 u47 47) u176 176),Z3944⟩,⟨Z403,(R u63 (R u15 Z1563 15) 63),Z2744,(R Z4064 u126 126)⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 Z1911 34),(R (R (R Z3013 u90 90) u114 114) u126 126),Z4160⟩,⟨(R (R Z966 u81 81) u84 84),(R u98 Z2163 98),(R u63 Z3273 63),(R (R Z966 u81 81) u84 84)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z1363 u28 28) u155 155),(R Z2485 u128 128),Z3987⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1663 1) 34),(R u63 Z2811 63),Z4085⟩,⟨(R (R (R u15 Z749 15) u47 47) u143 143),Z1971,(R (R Z3094 u28 28) u188 188),(R (R (R u15 Z749 15) u47 47) u143 143)⟩,⟨Z1069,(R u43 Z2227 43),Z3635,Z1069⟩⟩,⟨⟨Z244,Z1447,(R Z2615 u179 179),Z4028⟩,⟨(R u15 Z524 15),Z1746,(R (R Z2906 u119 119) u128 128),(R Z4110 u103 103)⟩,⟨Z793,Z2028,(R u63 Z3140 63),Z793⟩,⟨Z1148,Z2267,Z3901,Z1148⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u86 Z1211 86),Z2339,(R Z3928 u103 103)⟩,⟨(R (R Z350 u79 79) u103 103),Z1504,(R (R Z2699 u84 84) u114 114),Z4050⟩,⟨Z618,Z1852,(R Z2960 u123 123),Z4143⟩,⟨(R u18 (R u1 Z840 1) 18),Z2117,(R u63 Z3245 63),(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z125 65),Z1260,(R Z2461 u176 176),(R Z3949 u103 103)⟩,⟨(R u1 Z411 1),(R u63 Z1571 63),(R Z2750 u119 119),Z4070⟩,⟨Z716,(R u98 Z1937 98),(R u63 Z3023 63),(R Z4164 u126 126)⟩,⟨Z1038,(R u43 Z2179 43),Z3325,Z1038⟩⟩,⟨⟨(R u1 Z207 1),(R u92 Z1369 92),Z2499,Z4009⟩,⟨Z486,(R u98 (R u65 Z1689 65) 98),(R u63 Z2820 63),Z4094⟩,⟨(R u15 Z779 15),(R (R Z1982 u47 47) u167 167),(R u92 Z3117 92),(R u15 Z779 15)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u43 Z2231 43),Z3706,(R u86 (R u82 Z1108 82) 86)⟩⟩,⟨⟨(R u86 Z287 86),(R Z1470 u157 157),Z2624,Z4032⟩,⟨(R u43 (R u15 Z531 15) 43),Z1782,(R Z2911 u128 128),(R Z4124 u109 109)⟩,⟨Z797,Z2053,(R (R Z3175 u109 109) u126 126),Z797⟩,⟨(R Z1155 u151 151),Z2283,(R Z3906 u103 103),(R Z1155 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1218,Z2368,Z3934⟩,⟨Z383,(R Z1525 u22 22),(R Z2721 u181 181),(R Z4055 u109 109)⟩,⟨(R u15 Z631 15),Z1867,Z2965,(R Z4151 u126 126)⟩,⟨Z934,(R u98 Z2148 98),(R u63 Z3265 63),Z934⟩⟩,⟨⟨(R u65 Z129 65),Z1280,Z2466,Z3956⟩,⟨(R u1 Z424 1),(R (R Z1628 u28 28) u160 160),Z2767,Z4075⟩,⟨Z721,(R u98 Z1944 98),(R u63 (R u43 Z3030 43) 63),Z721⟩,⟨(R u86 Z1052 86),(R u43 Z2190 43),Z3496,(R u86 Z1052 86)⟩⟩,⟨⟨(R u65 Z226 65),(R u92 Z1426 92),Z2525,Z4018⟩,⟨(R (R Z509 u66 66) u90 90),(R u34 (R Z1729 u2 2) 34),(R u63 Z2826 63),Z4099⟩,⟨(R u15 Z783 15),Z2013,(R u63 Z3126 63),(R u15 Z783 15)⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2236,Z3799,(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨(R u15 Z305 15),Z1479,(R (R Z2645 u119 119) u123 123),Z4036⟩,⟨(R (R Z560 u79 79) u107 107),(R u34 Z1801 34),Z2928,(R Z4129 u109 109)⟩,⟨Z817,Z2057,(R Z3200 u190 190),Z817⟩,⟨(R Z1178 u119 119),(R (R Z2297 u47 47) u173 173),Z3913,(R Z1178 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1228,(R (R Z2380 u109 109) u126 126),Z3938⟩,⟨Z395,(R u86 Z1540 86),Z2731,Z4060⟩,⟨Z652,(R (R Z1900 u103 103) u109 109),Z2972,Z4156⟩,⟨Z961,(R u98 Z2157 98),(R u63 Z3269 63),Z961⟩⟩,⟨⟨Z159,(R (R Z1286 u81 81) u90 90),Z2476,(R Z3960 u126 126)⟩,⟨(R u65 Z443 65),(R u92 Z1643 92),(R u86 Z2789 86),(R Z4079 u103 103)⟩,⟨(R u15 Z736 15),Z1959,(R u63 (R u43 Z3037 43) 63),(R u15 Z736 15)⟩,⟨(R u86 Z1059 86),(R (R (R u43 Z2196 43) u47 47) u171 171),Z3560,(R u86 Z1059 86)⟩⟩,⟨⟨(R u65 Z233 65),(R u92 (R (R Z1441 u84 84) u90 90) 92),(R u34 (R u18 Z2551 18) 34),(R Z4022 u103 103)⟩,⟨(R u15 Z517 15),(R u98 Z1735 98),Z2875,(R (R Z4104 u103 103) u109 109)⟩,⟨(R u15 Z787 15),Z2017,(R u63 Z3136 63),(R u15 Z787 15)⟩,⟨(R u86 Z1126 86),Z2261,Z3866,(R u86 Z1126 86)⟩⟩,⟨⟨(R u15 Z314 15),Z1493,Z2673,Z4041⟩,⟨(R (R Z590 u28 28) u140 140),(R u98 Z1827 98),(R Z2935 u185 185),Z4133⟩,⟨Z821,(R u43 Z2065 43),(R u63 Z3233 63),Z821⟩,⟨Z1182,Z2329,(R Z3917 u126 126),Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1200,Z2335,Z3924⟩,⟨Z329,(R Z1499 u95 95),(R Z2694 u114 114),Z4047⟩,⟨(R u92 Z610 92),(R u98 Z1838 98),Z2956,Z4139⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2111 u107 107) u109 109),(R u63 Z3240 63),(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z116 65),Z1251,(R (R Z2458 u47 47) u176 176),Z3945⟩,⟨Z404,(R u63 Z1566 63),(R Z2747 u119 119),Z4066⟩,⟨Z671,(R u34 Z1916 34),(R (R (R Z3016 u90 90) u114 114) u126 126),(R Z4161 u126 126)⟩,⟨(R (R Z967 u81 81) u84 84),Z2166,(R u63 Z3274 63),(R (R Z967 u81 81) u84 84)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1364 u28 28) u155 155),(R Z2486 u128 128),(R Z3997 u109 109)⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1666 1) 34),(R u63 Z2814 63),Z4091⟩,⟨(R (R (R u15 Z750 15) u47 47) u143 143),Z1974,(R (R Z3096 u28 28) u188 188),(R (R (R u15 Z750 15) u47 47) u143 143)⟩,⟨(R Z1075 u81 81),(R u43 Z2228 43),Z3639,(R Z1075 u81 81)⟩⟩,⟨⟨(R u86 Z276 86),Z1453,(R Z2616 u179 179),Z4029⟩,⟨(R u43 (R u15 Z525 15) 43),(R u43 Z1751 43),(R (R Z2907 u119 119) u128 128),(R Z4111 u103 103)⟩,⟨Z794,Z2031,(R u127 Z3161 127),Z794⟩,⟨(R Z1151 u151 151),Z2268,Z3902,(R Z1151 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u86 Z1212 86),Z2341,(R Z3930 u109 109)⟩,⟨(R (R Z351 u79 79) u103 103),Z1510,Z2700,Z4051⟩,⟨(R u15 Z621 15),Z1854,(R Z2961 u123 123),Z4145⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u34 Z2119 34),(R (R u63 (R Z3247 u47 47) 63) u191 191),(R (R u18 (R Z900 u2 2) 18) u22 22)⟩⟩,⟨⟨(R u65 Z126 65),Z1273,Z2462,(R Z3951 u109 109)⟩,⟨(R u1 Z417 1),(R u63 (R u15 Z1572 15) 63),(R Z2752 u119 119),Z4071⟩,⟨Z718,(R u98 Z1938 98),(R u63 (R u43 Z3024 43) 63),Z4165⟩,⟨Z1039,(R u43 Z2180 43),Z3327,Z1039⟩⟩,⟨⟨(R u1 Z211 1),(R u92 Z1370 92),Z2511,Z4013⟩,⟨Z492,(R u98 (R u65 Z1692 65) 98),(R u63 Z2821 63),Z4095⟩,⟨(R u15 Z780 15),(R (R Z1983 u47 47) u167 167),(R (R Z3118 u123 123) u128 128),(R u15 Z780 15)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u43 Z2232 43),Z3756,(R u86 (R u82 Z1109 82) 86)⟩⟩,⟨⟨Z288,(R Z1471 u157 157),Z2636,(R Z4033 u126 126)⟩,⟨Z541,(R (R Z1794 u103 103) u107 107),Z2912,(R Z4125 u109 109)⟩,⟨Z814,Z2054,Z3197,Z814⟩,⟨Z1156,Z2285,(R Z3908 u109 109),Z1156⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u86 Z1222 86),Z2370,Z3935⟩,⟨Z386,(R u86 Z1528 86),(R Z2722 u181 181),Z4056⟩,⟨(R u15 Z633 15),Z1875,Z2966,Z4153⟩,⟨Z935,(R u98 Z2151 98),(R u63 Z3266 63),Z935⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1282 u81 81) u90 90),Z2468,Z3957⟩,⟨(R u65 Z437 65),(R (R Z1629 u28 28) u160 160),(R Z2776 u22 22),Z4076⟩,⟨Z722,(R u98 Z1948 98),(R u63 Z3031 63),Z722⟩,⟨(R u86 Z1053 86),(R (R (R u43 Z2191 43) u47 47) u171 171),Z3503,(R u86 Z1053 86)⟩⟩,⟨⟨(R u65 Z227 65),(R u92 Z1427 92),(R (R Z2537 u81 81) u114 114),Z4019⟩,⟨Z512,(R u98 Z1730 98),Z2859,Z4100⟩,⟨(R u15 Z784 15),Z2014,(R u63 Z3127 63),(R u15 Z784 15)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2240,Z3813,(R u86 (R u82 Z1119 82) 86)⟩⟩,⟨⟨(R u15 Z308 15),Z1490,(R (R Z2646 u119 119) u123 123),Z4037⟩,⟨(R (R Z564 u79 79) u107 107),(R u34 Z1810 34),Z2932,(R Z4130 u109 109)⟩,⟨Z818,(R Z2059 u103 103),(R Z3201 u190 190),Z818⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2299 u47 47) u173 173),Z3914,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1233 u84 84),(R (R (R (R Z2430 u79 79) u103 103) u107 107) u109 109),(R Z3939 u126 126)⟩,⟨Z400,(R u63 Z1557 63),Z2732,Z4061⟩,⟨(R (R Z666 u79 79) u109 109),(R (R Z1904 u103 103) u109 109),Z2977,(R Z4157 u126 126)⟩,⟨Z962,(R u98 Z2158 98),(R u63 Z3270 63),Z962⟩⟩,⟨⟨Z172,(R u18 Z1293 18),Z2479,Z3981⟩,⟨(R u65 Z446 65),(R u92 Z1644 92),(R u86 Z2795 86),(R Z4080 u103 103)⟩,⟨(R (R (R u15 Z746 15) u47 47) u143 143),Z1961,Z3071,(R (R (R u15 Z746 15) u47 47) u143 143)⟩,⟨Z1063,Z2223,Z3598,Z1063⟩⟩,⟨⟨(R u65 Z237 65),(R u92 (R (R Z1442 u84 84) u90 90) 92),(R u34 (R u18 Z2560 18) 34),(R Z4024 u109 109)⟩,⟨(R u15 Z518 15),(R u98 Z1736 98),Z2897,(R Z4105 u103 103)⟩,⟨Z788,Z2019,(R u63 Z3137 63),Z788⟩,⟨Z1129,Z2262,Z3895,Z1129⟩⟩,⟨⟨(R u15 Z315 15),(R Z1494 u95 95),Z2678,Z4042⟩,⟨(R u92 Z594 92),(R u98 Z1828 98),(R Z2938 u185 185),Z4135⟩,⟨Z822,(R u43 Z2076 43),(R u63 Z3234 63),Z822⟩,⟨Z1187,Z2330,Z3918,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1202,Z2336,Z3925⟩,⟨Z332,Z1500,(R (R Z2696 u84 84) u114 114),Z4048⟩,⟨(R u92 Z611 92),(R u98 Z1839 98),Z2958,(R Z4140 u126 126)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2112 u107 107) u109 109),(R u63 Z3241 63),(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z117 65),Z1254,(R (R Z2459 u47 47) u176 176),Z3946⟩,⟨Z405,(R u63 Z1568 63),(R Z2748 u119 119),(R Z4067 u103 103)⟩,⟨Z704,(R u98 Z1932 98),(R (R (R Z3017 u90 90) u114 114) u126 126),Z4162⟩,⟨(R u18 Z974 18),(R u43 Z2173 43),Z3317,(R u18 Z974 18)⟩⟩,⟨⟨Z194,(R (R Z1366 u28 28) u155 155),(R Z2487 u128 128),Z4005⟩,⟨Z455,(R u34 (R u1 Z1668 1) 34),(R u63 Z2815 63),Z4092⟩,⟨Z777,Z1977,(R u92 Z3112 92),Z777⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u43 Z2229 43),Z3641,(R u86 (R u82 Z1103 82) 86)⟩⟩,⟨⟨(R u86 Z281 86),Z1455,(R Z2619 u179 179),Z4030⟩,⟨(R u15 Z529 15),(R u43 Z1763 43),(R (R Z2909 u119 119) u128 128),(R Z4112 u103 103)⟩,⟨Z795,Z2051,(R u127 Z3163 127),Z795⟩,⟨(R Z1153 u151 151),Z2269,Z3903,(R Z1153 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1216,Z2343,Z3931⟩,⟨(R (R Z352 u79 79) u103 103),Z1513,Z2703,Z4052⟩,⟨(R u15 Z622 15),Z1860,(R Z2962 u123 123),Z4147⟩,⟨Z917,(R u34 Z2135 34),(R u127 Z3255 127),Z917⟩⟩,⟨⟨(R u65 Z127 65),Z1274,Z2463,Z3952⟩,⟨(R u1 Z421 1),(R u63 (R u15 Z1573 15) 63),Z2753,Z4073⟩,⟨Z719,(R u98 Z1942 98),(R u63 Z3025 63),(R Z4166 u126 126)⟩,⟨(R Z1044 u22 22),(R u43 Z2185 43),Z3328,(R Z1044 u22 22)⟩⟩,⟨⟨(R u65 Z221 65),(R u92 Z1375 92),Z2512,(R Z4015 u126 126)⟩,⟨Z498,(R u98 (R u65 Z1694 65) 98),(R u63 Z2823 63),Z4096⟩,⟨(R u15 Z781 15),(R (R Z1984 u47 47) u167 167),Z3124,(R u15 Z781 15)⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u43 Z2233 43),Z3773,(R u86 (R u82 Z1113 82) 86)⟩⟩,⟨⟨(R u86 Z293 86),(R Z1473 u157 157),(R (R Z2641 u119 119) u123 123),Z4034⟩,⟨Z546,Z1799,Z2916,(R Z4127 u109 109)⟩,⟨Z815,Z2055,(R Z3198 u190 190),Z815⟩,⟨Z1167,Z2293,Z3909,Z1167⟩⟩⟩,⟨⟨⟨Z88,(R u86 Z1223 86),(R (R Z2378 u109 109) u126 126),Z3936⟩,⟨Z388,Z1529,(R Z2724 u181 181),Z4057⟩,⟨(R u15 Z634 15),Z1888,Z2969,Z4154⟩,⟨Z938,(R u98 Z2152 98),(R u63 Z3267 63),Z938⟩⟩,⟨⟨Z139,(R (R Z1283 u81 81) u90 90),Z2470,Z3958⟩,⟨(R u65 Z440 65),(R Z1630 u160 160),Z2782,Z4077⟩,⟨Z723,(R u98 Z1950 98),(R u63 (R u43 Z3035 43) 63),Z723⟩,⟨(R u86 Z1057 86),(R (R (R u43 Z2193 43) u47 47) u171 171),Z3524,(R u86 Z1057 86)⟩⟩,⟨⟨(R u65 Z231 65),(R u92 Z1430 92),(R (R Z2538 u81 81) u114 114),Z4020⟩,⟨(R u15 Z513 15),(R u98 Z1731 98),Z2862,(R Z4101 u126 126)⟩,⟨(R u15 Z785 15),Z2015,(R u63 Z3128 63),(R u15 Z785 15)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2241,Z3823,(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨(R u15 Z309 15),Z1491,Z2647,(R Z4038 u103 103)⟩,⟨Z565,(R u34 Z1812 34),(R Z2933 u185 185),(R Z4131 u109 109)⟩,⟨Z819,(R Z2060 u103 103),(R Z3202 u190 190),Z819⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2300 u47 47) u173 173),Z3915,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1235,Z2435,Z3941⟩,⟨Z401,(R u63 Z1560 63),Z2733,Z4062⟩,⟨(R (R Z667 u79 79) u109 109),Z1905,Z2978,Z4158⟩,⟨Z963,(R u98 Z2160 98),(R u63 Z3271 63),Z963⟩⟩,⟨⟨Z174,(R u18 Z1297 18),(R Z2482 u128 128),Z3983⟩,⟨(R u65 Z447 65),(R u92 Z1649 92),(R (R Z2800 u114 114) u126 126),(R Z4083 u109 109)⟩,⟨(R (R (R u15 Z747 15) u47 47) u143 143),Z1962,(R Z3092 u188 188),(R (R (R u15 Z747 15) u47 47) u143 143)⟩,⟨Z1064,(R u43 Z2224 43),Z3613,Z1064⟩⟩,⟨⟨(R u65 Z238 65),(R u92 (R (R Z1444 u84 84) u90 90) 92),(R u34 (R u18 Z2561 18) 34),Z4025⟩,⟨(R u43 (R u15 Z519 15) 43),(R u98 Z1739 98),Z2901,(R Z4108 u103 103)⟩,⟨Z791,Z2020,(R u63 Z3138 63),Z791⟩,⟨Z1132,Z2265,Z3896,Z1132⟩⟩,⟨⟨(R u15 Z317 15),(R Z1495 u95 95),Z2679,Z4044⟩,⟨(R u92 Z599 92),(R u98 Z1829 98),Z2943,Z4136⟩,⟨Z823,(R u43 Z2077 43),(R u63 Z3236 63),Z823⟩,⟨Z1190,Z2331,Z3920,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u86 Z1210 86),Z2337,Z3927⟩,⟨(R (R Z348 u79 79) u103 103),Z1503,(R (R Z2697 u84 84) u114 114),(R Z4049 u126 126)⟩,⟨Z613,(R u98 Z1841 98),(R Z2959 u123 123),Z4141⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2116 u107 107) u109 109),(R u63 Z3243 63),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z118 65),Z1256,(R (R Z2460 u47 47) u176 176),Z3948⟩,⟨Z406,(R u63 (R u15 Z1569 15) 63),(R Z2749 u119 119),(R Z4069 u109 109)⟩,⟨Z715,(R u98 Z1936 98),(R u63 Z3019 63),Z4163⟩,⟨Z1023,(R u43 Z2174 43),Z3318,Z1023⟩⟩,⟨⟨(R u1 Z205 1),(R Z1367 u155 155),Z2488,Z4007⟩,⟨Z471,(R u34 (R u1 Z1669 1) 34),(R u63 Z2817 63),Z4093⟩,⟨(R u15 Z778 15),(R (R Z1979 u47 47) u167 167),(R u92 Z3113 92),(R u15 Z778 15)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u43 Z2230 43),Z3670,(R u86 (R u82 Z1107 82) 86)⟩⟩,⟨⟨(R u86 Z283 86),(R Z1469 u157 157),(R Z2620 u179 179),Z4031⟩,⟨(R u43 (R u15 Z530 15) 43),(R u43 Z1764 43),(R (R Z2910 u119 119) u128 128),(R (R Z4113 u103 103) u126 126)⟩,⟨Z796,Z2052,(R u127 Z3165 127),Z796⟩,⟨(R Z1154 u151 151),(R Z2273 u107 107),Z3905,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1217,Z2345,Z3932⟩,⟨Z353,Z1516,Z2710,(R Z4053 u103 103)⟩,⟨Z628,Z1866,(R Z2964 u123 123),Z4149⟩,⟨Z922,(R u98 Z2145 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z922⟩⟩,⟨⟨(R u65 Z128 65),Z1277,Z2465,Z3955⟩,⟨(R u1 Z423 1),Z1606,Z2755,Z4074⟩,⟨Z720,(R u98 Z1943 98),(R u63 Z3029 63),(R Z4167 u126 126)⟩,⟨(R u86 Z1051 86),(R u43 Z2186 43),Z3488,(R u86 Z1051 86)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1393 u95 95) u123 123),Z2513,Z4017⟩,⟨(R (R Z506 u66 66) u90 90),(R u98 (R u65 Z1695 65) 98),(R u63 Z2824 63),Z4098⟩,⟨(R u15 Z782 15),Z2011,(R u63 Z3125 63),(R u15 Z782 15)⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2235,Z3774,(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨Z300,Z1478,(R (R Z2642 u119 119) u123 123),Z4035⟩,⟨(R Z559 u79 79),(R u34 Z1800 34),Z2922,(R Z4128 u109 109)⟩,⟨Z816,Z2056,(R Z3199 u190 190),Z816⟩,⟨(R (R Z1177 u95 95) u119 119),Z2294,Z3912,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u86 Z1224 86),(R (R Z2379 u109 109) u126 126),Z3937⟩,⟨Z392,(R u86 Z1534 86),(R Z2726 u181 181),Z4059⟩,⟨Z650,(R (R Z1899 u103 103) u109 109),Z2971,Z4155⟩,⟨Z960,(R u98 Z2154 98),(R u63 Z3268 63),Z960⟩⟩,⟨⟨Z158,(R (R Z1285 u81 81) u90 90),Z2472,Z3959⟩,⟨(R u65 Z441 65),(R (R Z1631 u28 28) u160 160),(R u86 Z2783 86),(R Z4078 u126 126)⟩,⟨(R u15 Z725 15),Z1955,(R u63 Z3036 63),(R u15 Z725 15)⟩,⟨(R u86 Z1058 86),(R (R (R u43 Z2195 43) u47 47) u171 171),Z3559,(R u86 Z1058 86)⟩⟩,⟨⟨(R u65 Z232 65),(R u92 Z1439 92),(R (R Z2539 u81 81) u114 114),Z4021⟩,⟨(R u43 Z516 43),(R u98 Z1732 98),Z2863,(R Z4102 u126 126)⟩,⟨(R u15 Z786 15),Z2016,(R u63 Z3135 63),(R u15 Z786 15)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2242,Z3854,(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨Z310,Z1492,Z2652,(R Z4040 u109 109)⟩,⟨(R (R Z588 u28 28) u140 140),(R u98 Z1826 98),(R Z2934 u185 185),(R (R Z4132 u109 109) u126 126)⟩,⟨Z820,Z2064,(R u63 Z3232 63),Z820⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2302 u47 47) u173 173),Z3916,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1239,Z2448,Z3943⟩,⟨Z402,(R u63 Z1562 63),Z2736,Z4063⟩,⟨(R (R Z668 u79 79) u109 109),(R u34 Z1906 34),Z2994,Z4159⟩,⟨(R (R Z964 u81 81) u84 84),(R u98 Z2161 98),(R u63 Z3272 63),(R (R Z964 u81 81) u84 84)⟩⟩,⟨⟨Z185,Z1341,(R Z2484 u128 128),Z3985⟩,⟨(R u65 Z449 65),(R (R Z1656 u95 95) u128 128),(R u63 Z2808 63),(R Z4084 u109 109)⟩,⟨(R (R (R u15 Z748 15) u47 47) u143 143),Z1968,(R (R Z3093 u28 28) u188 188),(R (R (R u15 Z748 15) u47 47) u143 143)⟩,⟨Z1065,(R u43 Z2226 43),Z3632,Z1065⟩⟩,⟨⟨(R u65 Z239 65),(R u92 (R (R Z1446 u84 84) u90 90) 92),Z2594,Z4026⟩,⟨(R u43 Z522 43),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2904,(R Z4109 u103 103)⟩,⟨Z792,Z2021,(R u63 Z3139 63),Z792⟩,⟨Z1135,Z2266,Z3900,Z1135⟩⟩,⟨⟨(R u15 Z318 15),(R Z1496 u95 95),Z2681,Z4045⟩,⟨Z606,(R u98 Z1836 98),Z2947,Z4137⟩,⟨(R Z825 u79 79),Z2089,(R u63 Z3237 63),(R Z825 u79 79)⟩,⟨Z1191,Z2332,Z3922,Z1191⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
